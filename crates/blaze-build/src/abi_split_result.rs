//! Split the return of a private monomorphic outline.
//!
//! A source item can be reified by const data, a vtable, a shim or another body.
//! Even a Rust item with private visibility can escape. Neither Conv::C (also
//! used by Rust) nor the absence of a local FuncAddr proves otherwise.
//! Only body_lower/outline.rs creates calls to MONO_OUTLINE_ITEM. There is no
//! source FnDef for that symbol. mono_outline::lower_region validates its
//! region key and synthesizes a Rust entry. The only value-producing region
//! is a root suffix, whose output on both sides is the owner's concrete
//! signature output. Other regions diverge. Both sides use the same layout
//! query and budget, independent of which sink builds the body.
//!
//! Wire tags are variant indices. Memory tags may instead be arbitrary
//! discriminants or a reserved value inside the payload. Copying it installs its own
//! niche scalar. Never overwrite that scalar with the wire tag.

use core::alloc::Allocator;

use blaze_lir::builder::{MemAttrs, Param, Sink};
use blaze_lir::func::SlotKind;
use blaze_lir::{BlockKind, Builder, Flags, IntCond, Op, Ty, Value};
use blaze_own::blaze_int::idx;
use blaze_own::cap::Vec as CapVec;
use blaze_typeck::{AdtKind, CtorKind, Name, PNode, PTy, Variant};

use crate::abi::air_column_start;
use crate::layout::{Fields, LayoutArch, LayoutCx, Layouts, Prim, TagEncoding, Tail, Variants};
use crate::{Abi, BuildError, Instance, MONO_OUTLINE_ITEM};

pub use blaze_emit::opt::abi::SplitColdVariantAbi;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Payload {
    pub offset: u32,
    pub size: u32,
    /// Stack slot alignment, log2 bytes.
    pub align: u8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ColdVariantReason {
    ResultErr,
    ControlFlowBreak,
    ColdAttr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VariantColdness {
    Hot,
    Cold(ColdVariantReason),
}

/// An explicit attribute works at any index. Infer coldness only for
/// complete tuple-constructor pairs, never from field size or a lone Err.
pub fn cold_variants(variants: &[Variant], index: usize) -> VariantColdness {
    use ColdVariantReason::{ColdAttr, ControlFlowBreak, ResultErr};
    use VariantColdness::{Cold, Hot};
    if variants.get(index).map_or(false, |variant| variant.is_cold) {
        return Cold(ColdAttr);
    }
    let [first, second] = variants else { return Hot };
    if index != 1 || first.ctor != CtorKind::Tuple || second.ctor != CtorKind::Tuple
        || first.fields.len != 1 || second.fields.len != 1
    {
        return Hot;
    }
    if first.name == Name::of("Ok") && second.name == Name::of("Err") {
        Cold(ResultErr)
    } else if first.name == Name::of("Continue") && second.name == Name::of("Break") {
        Cold(ControlFlowBreak)
    } else {
        Hot
    }
}

#[derive(Clone, Copy, Debug)]
struct Arm {
    index: u32,
    bits: Option<u128>,
    payload: Payload,
    coldness: VariantColdness,
    // A bit per initialized hot byte, excluding inter-field padding.
    initialized: u16,
}

pub struct SplitColdVariantPlan<A: Allocator> {
    alloc: A,
    arms: CapVec<Arm>,
    tag_offset: i32,
    tag_ty: Ty,
    returns: [Param; 3],
    return_count: usize,
    cold_size: u32,
    cold_align: u8,
}

impl<A: Allocator> Drop for SplitColdVariantPlan<A> {
    fn drop(&mut self) {
        let erased = blaze_own::Erased::new(&self.alloc);
        with alloc = erased.handle() { self.arms.clear_and_free(); }
    }
}

// Walk only initialized leaves. A word-sized load spanning tuple padding,
// a union or an inactive enum field would introduce poison. Pointer lanes
// must agree across arms so the LIR signature keeps their provenance.
fn hot_field<A: Allocator + Copy>(
    layouts: &mut Layouts<A>, cx: &mut LayoutCx<'_, '_>, ty: PTy, at: u64,
    initialized: &mut u16, lanes: &mut [Option<Ty>; 2], pending: &mut CapVec<(PTy, u64)>,
) -> Result<bool, BuildError> {
    let id = layouts.of(ty, cx).map_err(crate::shims::layout_error)?;
    let field = *layouts.get(id);
    if field.size == 0 {
        return Ok(true);
    }
    let Some(end) = at.checked_add(field.size).filter(|&end| end <= 16) else {
        return Ok(false);
    };
    let node = cx.ground.view().node(ty).map_err(BuildError::Erasure)?;
    let pointer = matches!(node, PNode::Ref(..) | PNode::Ptr(..) | PNode::FnPtr(..) | PNode::OutRef(_));
    if pointer {
        if at % 8 != 0 || !matches!(field.size, 8 | 16) {
            return Ok(false);
        }
    } else if !matches!(node, PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)) {
        if let Fields::Array { elem, stride, count } = field.fields {
            if count > 16 || stride == 0 { return Ok(false); }
            let element = layouts.get(elem).ty;
            for i in 0..count {
                let Some(offset) = i.checked_mul(stride).and_then(|n| at.checked_add(n)) else {
                    return Ok(false);
                };
                with alloc = cx.scratch { pending.push((element, offset)); }
            }
            return Ok(true);
        }
        let Fields::Struct { len, .. } = field.fields else { return Ok(false) };
        let plain = matches!(node, PNode::Tuple(_) | PNode::Record(..))
            || matches!(node, PNode::Adt(key, _) if cx.facts.adt(key).map_or(false, |d| d.kind == AdtKind::Struct));
        if !plain {
            return Ok(false);
        }
        let mut children = crate::guarded::scratch(CapVec::new(), cx.scratch);
        with alloc = cx.scratch { layouts.field_types(ty, cx, &mut children) }.map_err(crate::shims::layout_error)?;
        if children.len() != idx(len) {
            return Ok(false);
        }
        for (i, &child) in children.iter().enumerate() {
            let i = u32::try_from(i).map_err(|_| malformed())?;
            let Some(offset) = layouts.field_offset(id, i).and_then(|n| at.checked_add(n)) else {
                return Ok(false);
            };
            if layouts.field_bit_layout(id, i).is_some() {
                return Ok(false);
            }
            with alloc = cx.scratch { pending.push((child, offset)); }
        }
        return Ok(true);
    }
    *initialized |= (u16::MAX >> (16 - field.size)) << at;
    for lane in at / 8..end / 8 + u64::from(end % 8 != 0) {
        let ptr = pointer && (lane == at / 8 || field.pair.map_or(false, |(_, m)| m.prim == Prim::Ptr));
        let ty = if ptr { Ty::PTR } else { Ty::I64 };
        let slot = lanes.get_mut(usize::try_from(lane).map_err(|_| malformed())?).ok_or_else(malformed)?;
        if slot.map_or(false, |old| old != ty) {
            return Ok(false);
        }
        *slot = Some(ty);
    }
    Ok(true)
}

impl<A: Allocator + Copy> SplitColdVariantPlan<A> {
    /// Both ends must have the same closed identity, layout and attribute facts.
    pub fn new(
        target: SplitColdVariantAbi, instance: Instance, abi: Abi, result: PTy, layouts: &mut Layouts<A>,
        cx: &mut LayoutCx<'_, '_>,
    ) -> Result<Option<SplitColdVariantPlan<A>>, BuildError> {
        if abi != Abi::Rust || instance.item != MONO_OUTLINE_ITEM
            || crate::mono_outline_of(instance, cx.ground.view()).is_none()
            || layouts.ptr_bytes() != 8
            || (target == SplitColdVariantAbi::Aarch64Fast && layouts.arch() != LayoutArch::Aarch64)
        {
            return Ok(None);
        }
        let Ok(PNode::Adt(item, _)) = cx.ground.view().node(result) else { return Ok(None) };
        let facts = cx.facts;
        let adt = facts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
        if adt.kind != AdtKind::Enum || adt.variants.len() < 2 {
            return Ok(None);
        }
        let id = layouts.of(result, cx).map_err(crate::shims::layout_error)?;
        let row = *layouts.get(id);
        let Variants::Multiple { tag, tag_offset, encoding, count, .. } = row.variants else {
            return Ok(None);
        };
        if !matches!(row.rust_pass(cx.ground.view()), Ok(crate::abi::Pass::Ref))
            || i32::try_from(row.size).is_err() || idx(count) != adt.variants.len()
            || encoding == TagEncoding::TbiTopByte
        {
            return Ok(None);
        }
        let tag_ty = match tag.prim {
            Prim::Int { bytes: 1, .. } => Ty::I8,
            Prim::Int { bytes: 2, .. } => Ty::I16,
            Prim::Int { bytes: 4, .. } => Ty::I32,
            Prim::Int { bytes: 8, .. } => Ty::I64,
            Prim::Ptr => Ty::PTR,
            Prim::Int { .. } | Prim::F16 | Prim::F32 | Prim::F64 | Prim::F128 => return Ok(None),
        };
        let malformed = || BuildError::Malformed { what: "invalid split enum layout" };
        let tag_offset = i32::try_from(tag_offset).map_err(|_| malformed())?;
        let mut types = crate::guarded::scratch(CapVec::new(), cx.scratch);
        with alloc = cx.scratch { layouts.field_types(result, cx, &mut types) }.map_err(crate::shims::layout_error)?;
        let owner = layouts.alloc();
        let erased = blaze_own::Erased::new(&owner);
        let arena = erased.handle();
        let mut arms = with alloc = arena {
            crate::guarded::scratch(CapVec::with_capacity(adt.variants.len()), arena)
        };
        let mut lanes = [None; 2];
        // The byte budget does not bound the depth of nested one-field wrappers.
        let mut pending = crate::guarded::scratch(CapVec::new(), cx.scratch);
        let mut max_hot = 0;
        let mut cold_size = 0;
        let mut cold_align = 0;
        for (i, def) in adt.variants.iter().enumerate() {
            let index = u32::try_from(i).map_err(|_| malformed())?;
            let variant = layouts.variant(id, index).ok_or_else(malformed)?;
            let v = *layouts.get(variant);
            if v.uninhabited {
                continue;
            }
            let bits = layouts.tag_write(id, index).map(|w| w.value);
            if bits.is_none() && !matches!(encoding, TagEncoding::Niche { untagged, .. } if untagged == index)
                || tag_ty == Ty::PTR && bits.map_or(false, |value| value != 0)
            {
                return Ok(None);
            }
            let coldness = cold_variants(adt.variants, i);
            let fields = crate::checked_lookup::list(&types, def.fields).ok_or_else(malformed)?;
            let mut start = row.size;
            let mut end = 0u64;
            let mut align = 0;
            for (n, &ty) in fields.iter().enumerate() {
                let n = u32::try_from(n).map_err(|_| malformed())?;
                if layouts.field_bit_layout(variant, n).is_some() {
                    return Ok(None);
                }
                let offset = layouts.field_offset(variant, n).ok_or_else(malformed)?;
                let field = layouts.of(ty, cx).map_err(crate::shims::layout_error)?;
                let field = layouts.get(field);
                let field_end = offset.checked_add(field.size).ok_or_else(malformed)?;
                if field.tail != Tail::Sized || field.uninhabited || field_end > row.size {
                    return Ok(None);
                }
                if field.size != 0 {
                    start = start.min(offset);
                    end = end.max(field_end);
                    align = align.max(field.align);
                }
            }
            let size = u32::try_from(end.saturating_sub(start)).map_err(|_| malformed())?;
            let payload = Payload { offset: u32::try_from(start).map_err(|_| malformed())?, size, align };
            let mut initialized = 0;
            if coldness == VariantColdness::Hot {
                if target.return_count(size).is_none() {
                    return Ok(None);
                }
                max_hot = max_hot.max(size);
                for (n, &ty) in fields.iter().enumerate() {
                    let field = layouts.of(ty, cx).map_err(crate::shims::layout_error)?;
                    let field = layouts.get(field);
                    if field.size == 0 {
                        continue;
                    }
                    let n = u32::try_from(n).map_err(|_| malformed())?;
                    let at = layouts.field_offset(variant, n).and_then(|offset| offset.checked_sub(start))
                        .ok_or_else(malformed)?;
                    with alloc = cx.scratch { pending.push((ty, at)); }
                    while let Some((child, offset)) = pending.pop() {
                        if !hot_field(layouts, cx, child, offset, &mut initialized, &mut lanes, &mut pending)? {
                            return Ok(None);
                        }
                    }
                }
            } else {
                cold_size = cold_size.max(size);
                cold_align = cold_align.max(align);
            }
            with alloc = arena { arms.push(Arm { index, bits, payload, coldness, initialized }); }
        }
        if cold_size <= 16 || !arms.iter().any(|a| a.coldness == VariantColdness::Hot) {
            return Ok(None);
        }
        // Test every written tag before the untagged niche carrier. Direct
        // layouts can use the last valid discriminant as the default too.
        if let Some(i) = arms.iter().position(|arm| arm.bits.is_none()) {
            let last = arms.len() - 1;
            arms.swap(i, last);
        }
        let wire = if count <= 256 { Ty::I8 } else { Ty::I32 };
        let [first, second] = lanes;
        let returns = [Param::of(wire), Param::of(first.unwrap_or(Ty::I64)),
            Param::of(second.unwrap_or(Ty::I64))];
        let Some(return_count) = target.return_count(max_hot) else { return Ok(None) };
        Ok(Some(SplitColdVariantPlan {
            alloc: owner, arms: blaze_own::LinearGuard::dismiss(arms),
            tag_offset, tag_ty, returns, return_count, cold_size, cold_align,
        }))
    }
}

impl Arm {
    fn chunks(self, returns: &[Param; 3]) -> impl Iterator<Item = (usize, i32, Ty, u128)> {
        let mut mask = u32::from(self.initialized);
        let [_, first, second] = returns;
        let lanes = (first.ty, second.ty);
        core::iter::from_fn(move || {
            if mask == 0 {
                return None;
            }
            let at = mask.trailing_zeros();
            let lane = idx(at / 8);
            let available = (mask >> at).trailing_ones().min(8 - at % 8);
            let (width, ty) = match available {
                // The first set bit of a nonzero mask always contributes a byte.
                0..=1 => (1, Ty::I8),
                2..=3 => (2, Ty::I16),
                4..=7 => (4, Ty::I32),
                8.. => (8, if lane == 0 { lanes.0 } else { lanes.1 }),
            };
            mask &= !(((1u32 << width) - 1) << at);
            Some((lane + 1, i32::from_ne_bytes((self.payload.offset + at).to_ne_bytes()), ty, u128::from(at % 8) * 8))
        })
    }

    fn offset_addr<A: Allocator + Clone, S: Sink<A>>(self, b: &mut Builder<A, S>, base: Value) -> Value {
        let offset = b.iconst(Ty::I64, u128::from(self.payload.offset));
        b.ptr_add(Flags::NONE, base, offset)
    }

    fn copy<A: Allocator + Clone, S: Sink<A>>(self, b: &mut Builder<A, S>, dst: Value, src: Value) {
        if self.payload.size != 0 {
            let size = b.iconst(Ty::I64, u128::from(self.payload.size));
            b.bulk(Op::Memcpy, Flags::NONE, dst, src, size, MemAttrs::default());
        }
    }
}

fn merge_chunk<A: Allocator + Clone, S: Sink<A>>(
    b: &mut Builder<A, S>, word: Value, mut part: Value, ty: Ty, shift: u128,
) -> Value {
    if ty != Ty::I64 && ty != Ty::PTR {
        part = b.convert(Op::Zext, Flags::NONE, Ty::I64, part);
    }
    if shift == 0 {
        return part;
    }
    let count = b.iconst(Ty::I64, shift);
    let shifted = b.binary(Op::Shl, Flags::NONE, part, count);
    b.binary(Op::Or, Flags::NONE, word, shifted)
}

impl<P: Allocator> SplitColdVariantPlan<P> {
    fn wire_ty(&self) -> Ty {
        let [wire, ..] = &self.returns;
        wire.ty
    }

    fn wire_bytes(&self) -> u64 { if self.wire_ty() == Ty::I8 { 1 } else { 4 } }

    pub fn returns(&self) -> &[Param] {
        self.return_prefix(&self.returns)
    }

    fn return_prefix<'a, T>(&self, lanes: &'a [T; 3]) -> &'a [T] {
        let [one @ .., _, _] = lanes;
        let [two @ .., _] = lanes;
        match self.return_count {
            1 => one,
            2 => two,
            _ => lanes,
        }
    }

    pub fn cold_slot<A: Allocator + Clone, S: Sink<A>>(&self, b: &mut Builder<A, S>) -> Value {
        let slot = b.slot(self.cold_size, self.cold_align, SlotKind::Temp);
        b.slot_addr(slot)
    }

    fn physical<A: Allocator + Clone, S: Sink<A>>(&self, b: &mut Builder<A, S>, bits: u128) -> Value {
        if self.tag_ty == Ty::PTR { b.null() } else { b.iconst(self.tag_ty, bits) }
    }

    fn dispatch<A: Allocator + Clone, S: Sink<A>>(
        &self, b: &mut Builder<A, S>, tag: Value, wire: bool,
        mut emit: impl FnMut(&mut Builder<A, S>, Arm),
    ) {
        for (i, &arm) in self.arms.iter().enumerate() {
            let kind = if arm.coldness == VariantColdness::Hot { BlockKind::Normal } else { BlockKind::Cold };
            let target = b.create_block(kind);
            let Some(bits) = arm.bits.filter(|_| i + 1 < self.arms.len()) else {
                b.jump((target, &[]));
                b.begin(target);
                emit(b, arm);
                break;
            };
            let next = b.create_block(BlockKind::Normal);
            let expected = if wire {
                b.iconst(self.wire_ty(), u128::from(arm.index))
            } else {
                self.physical(b, bits)
            };
            let hit = b.icmp(IntCond::Eq, tag, expected);
            b.br(Flags::NONE, hit, (target, &[]), (next, &[]));
            b.begin(target);
            emit(b, arm);
            b.begin(next);
        }
    }

    pub fn emit_return<A: Allocator + Clone, S: Sink<A>>(
        &self, b: &mut Builder<A, S>, result: Value, cold_out_ptr: Value,
    ) {
        self.finish(b, result, cold_out_ptr, true);
    }

    fn finish<A: Allocator + Clone, S: Sink<A>>(
        &self, b: &mut Builder<A, S>, result: Value, out: Value, split: bool,
    ) {
        let mem = MemAttrs::default();
        let bits = b.load(self.tag_ty, Flags::NONE, result, self.tag_offset, mem);
        self.dispatch(b, bits, false, |b, arm| {
            if arm.coldness != VariantColdness::Hot && arm.payload.size != 0 {
                let src = arm.offset_addr(b, result);
                let dst = if split { out } else { arm.offset_addr(b, out) };
                arm.copy(b, dst, src);
            }
            if !split {
                for (_, offset, ty, _) in arm.chunks(&self.returns) {
                    let part = b.load(ty, Flags::NONE, result, offset, mem);
                    b.store(Flags::NONE, part, out, offset, mem);
                }
                if arm.bits.is_some() {
                    b.store(Flags::NONE, bits, out, self.tag_offset, mem);
                }
                b.ret(&[]);
                return;
            }
            let tag = b.iconst(self.wire_ty(), u128::from(arm.index));
            let mut values = [tag; 3];
            for (value, lane) in values.iter_mut().zip(self.returns()).skip(1) {
                *value = if lane.ty == Ty::PTR { b.null() } else { b.iconst(Ty::I64, 0) };
            }
            for (lane, offset, ty, shift) in arm.chunks(&self.returns) {
                let part = b.load(ty, Flags::NONE, result, offset, mem);
                let Some(word) = values.get_mut(lane) else { return b.trap(blaze_code::trap::ABORT) };
                *word = merge_chunk(b, *word, part, ty, shift);
            }
            b.ret(self.return_prefix(&values));
        });
    }

    pub fn reconstruct<A: Allocator + Clone, S: Sink<A>>(
        &self, b: &mut Builder<A, S>, dest: Value, cold_out_ptr: Value, values: &[Value],
    ) {
        let Some(&tag) = values.first().filter(|_| values.len() == self.returns().len()) else {
            return b.trap(blaze_code::trap::ABORT);
        };
        let done = b.create_block(BlockKind::Normal);
        let mem = MemAttrs::default();
        self.dispatch(b, tag, true, |b, arm| {
            if arm.coldness != VariantColdness::Hot && arm.payload.size != 0 {
                let dst = arm.offset_addr(b, dest);
                arm.copy(b, dst, cold_out_ptr);
            }
            for (lane, offset, ty, shift) in arm.chunks(&self.returns) {
                let Some(mut part) = values.get(lane).copied() else { return b.trap(blaze_code::trap::ABORT) };
                if shift != 0 {
                    let count = b.iconst(Ty::I64, shift);
                    part = b.binary(Op::Lshr, Flags::NONE, part, count);
                }
                if ty != Ty::I64 && ty != Ty::PTR {
                    part = b.convert(Op::Trunc, Flags::NONE, ty, part);
                }
                b.store(Flags::NONE, part, dest, offset, mem);
            }
            if let Some(bits) = arm.bits {
                let physical = self.physical(b, bits);
                b.store(Flags::NONE, physical, dest, self.tag_offset, mem);
            }
            b.jump((done, &[]));
        });
        b.begin(done);
    }
}

// Stage B's CallPass describes either registers or a hidden parameter. Make
// the cold output pointer an ordinary first parameter in a borrowed AIR overlay,
// leaving the original statement and place numbers intact for DropAnalysis.
// Only the verified overlay is fed to the normal Stage B emitter.
use blaze_lir::func::Ext;
use blaze_own::Alloc;
use blaze_typeck::typed_body::{
    AirTy, Block, BlockDecl, Callee, CalleeId, Local, LocalDecl, LocalKind, LoweringView,
    Operand, Place, PlaceId, PortableTy, PortableTys, Proj, Range, Statement, StmtKind,
    Unwind, VerifiedLowering, verify_lowering_in,
};
use crate::lower_lir::{
    CallPass, IntrinsicResult, IntrinsicValue, LayoutKind, StageBError, StageBIntrinsic, TypeLayout,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Boundary {
    Entry,
    Call { statement: u32 },
}

pub(crate) struct Transport<P: Allocator> {
    plan: SplitColdVariantPlan<P>,
    pointer: AirTy,
    unit: AirTy,
    wire: AirTy,
    operation: CalleeId,
    pub(crate) boundary: Boundary,
}

impl<P: Allocator> Transport<P> {
    pub(crate) fn layout(&self, ty: AirTy) -> Option<TypeLayout<'static>> {
        let (kind, size, align) = if ty == self.unit {
            (LayoutKind::Scalar(Ty::NONE), 0, 1)
        } else if ty == self.pointer {
            (LayoutKind::Scalar(Ty::PTR), 8, 8)
        } else if ty != self.wire {
            return None;
        } else if self.plan.return_count == 1 {
            (LayoutKind::Scalar(self.plan.wire_ty()), self.plan.wire_bytes(), self.plan.wire_bytes())
        } else {
            (LayoutKind::Aggregate, 16, 8)
        };
        Some(TypeLayout { kind, size, align, stride: size, fields: &[] })
    }

    pub(crate) fn pass(&self, ty: AirTy) -> Option<CallPass> {
        if ty == self.unit {
            Some(CallPass::Ignore)
        } else if ty == self.pointer {
            Some(CallPass::Scalar { ty: Ty::PTR, ext: Ext::None, aggregate: false })
        } else if ty != self.wire {
            None
        } else if self.plan.return_count == 1 {
            Some(CallPass::Scalar { ty: self.plan.wire_ty(), ext: Ext::None, aggregate: false })
        } else {
            Some(CallPass::Pair {
                first: self.plan.wire_ty(), second: self.plan.returns().get(1)?.ty, second_offset: 8, last_bytes: None,
            })
        }
    }

    // Only bypass the return place when the constructor is the last
    // operation in the same block. No cleanup or other use may intervene.
    fn direct_hot(&self, view: LoweringView<'_>, stmt: u32) -> Option<(Arm, Range)> {
        use blaze_typeck::typed_body::{AggregateKind, Value as AirValue};
        let previous = idx(stmt.checked_sub(1)?);
        if previous >= view.stmt_len() {
            return None;
        }
        let previous = view.statement_at(previous);
        let (place, index, args) = if let StmtKind::SetDiscriminant { place, variant } = previous.kind {
            (place, variant, Range::EMPTY)
        } else if let StmtKind::Assign {
            dest, value: AirValue::Aggregate { kind: AggregateKind::Adt(index), operands, .. },
        } = previous.kind {
            (dest, index, operands)
        } else {
            return None;
        };
        let root = view.places.get(place.index())?;
        if root.local != Local(0) || root.parent.is_some() {
            return None;
        }
        let arm = *self.plan.arms.iter().find(|a| a.index == index)?;
        if arm.coldness != VariantColdness::Hot || args.range().len() > 1
            || (args.is_empty() && arm.payload.size != 0)
        {
            return None;
        }
        Some((arm, args))
    }

    pub(crate) fn handles(&self, callee: CalleeId) -> bool {
        callee == self.operation
    }

    pub(crate) fn emit<A: Allocator + Clone, S: Sink<A>>(
        &self, b: &mut Builder<A, S>, request: StageBIntrinsic<'_>, view: LoweringView<'_>,
    ) -> Result<IntrinsicResult, StageBError> {
        let bad = || StageBError::Unsupported {
            statement: request.statement, operation: "malformed split enum transport",
        };
        if request.diverges && self.boundary == Boundary::Entry && request.inputs.len() < 2 {
            let (arm, _) = self.direct_hot(view, request.statement).ok_or_else(bad)?;
            let tag = b.iconst(self.plan.wire_ty(), u128::from(arm.index));
            let [_, lane] = self.plan.returns() else {
                b.ret(&[tag]);
                return Ok(IntrinsicResult::Diverges);
            };
            let input = request.inputs.first().map_or(IntrinsicValue::None, |pair| pair.1);
            let word = match input {
                IntrinsicValue::None => {
                    if lane.ty == Ty::PTR { b.null() } else { b.iconst(Ty::I64, 0) }
                }
                IntrinsicValue::Scalar(value) => {
                    let mut word = value;
                    let ty = b.ty(word);
                    if ty.is_float() {
                        let int = Ty::int(ty.bits(64)).ok_or_else(bad)?;
                        word = b.convert(Op::Bitcast, Flags::NONE, int, word);
                    }
                    if b.ty(word) != lane.ty {
                        word = b.convert(Op::Zext, Flags::NONE, lane.ty, word);
                    }
                    word
                }
                IntrinsicValue::At(addr) => {
                    let mut word = if lane.ty == Ty::PTR { b.null() } else { b.iconst(Ty::I64, 0) };
                    for (_, offset, ty, shift) in arm.chunks(&self.plan.returns) {
                        let at = offset - i32::try_from(arm.payload.offset).map_err(|_| bad())?;
                        let part = b.load(ty, Flags::NONE, addr, at, MemAttrs::default());
                        word = merge_chunk(b, word, part, ty, shift);
                    }
                    word
                }
            };
            b.ret(&[tag, word]);
            return Ok(IntrinsicResult::Diverges);
        }
        if request.diverges {
            let [(_, IntrinsicValue::At(source)), (_, IntrinsicValue::Scalar(out))] =
                request.inputs else { return Err(bad()) };
            if self.boundary == Boundary::Entry {
                self.plan.emit_return(b, *source, *out);
            } else {
                self.plan.finish(b, *source, *out, false);
            }
            return Ok(IntrinsicResult::Diverges);
        }
        match self.boundary {
            Boundary::Entry => Err(bad()),
            Boundary::Call { statement } if request.statement == statement => {
                Ok(IntrinsicResult::Value(IntrinsicValue::Scalar(self.plan.cold_slot(b))))
            }
            Boundary::Call { .. } => {
                let [(_, wire), (_, IntrinsicValue::Scalar(out)), (_, IntrinsicValue::At(dest))] =
                    request.inputs else { return Err(bad()) };
                match *wire {
                    IntrinsicValue::Scalar(tag) if self.plan.return_count == 1 => {
                        self.plan.reconstruct(b, *dest, *out, &[tag]);
                    }
                    IntrinsicValue::At(addr) if self.plan.return_count != 1 => {
                        let tag = b.load(self.plan.wire_ty(), Flags::NONE, addr, 0, MemAttrs::default());
                        let word = b.load(self.plan.returns().get(1).ok_or_else(bad)?.ty, Flags::NONE, addr, 8, MemAttrs::default());
                        self.plan.reconstruct(b, *dest, *out, &[tag, word]);
                    }
                    IntrinsicValue::None | IntrinsicValue::Scalar(_) | IntrinsicValue::At(_) => {
                        return Err(bad());
                    }
                }
                Ok(IntrinsicResult::Value(IntrinsicValue::None))
            }
        }
    }
}

fn local(ty: AirTy, kind: LocalKind) -> LocalDecl {
    LocalDecl { ty, kind, mutable: true, drop_context: None, region_alloc: false }
}

fn root(local: Local, ty: AirTy) -> Place {
    Place { local, parent: None, projection: None, ty }
}

fn malformed() -> BuildError {
    BuildError::Malformed { what: "inconsistent monomorphic outline split enum AIR" }
}

// Reproduce type ordinals, including the lists and full-width constants.
// The new transport types have no source identity and use Transport::layout.
fn extend_types<P: Allocator>(
    view: LoweringView<'_>, tys: &mut PortableTys, plan: SplitColdVariantPlan<P>, boundary: Boundary,
) -> Result<Transport<P>, BuildError> using alloc: Alloc<'_> {
    air_column_start(view.tys.list_words().len(), 0)?;
    let types = air_column_start(view.tys.len(), 4)?;
    let operation = CalleeId(air_column_start(view.callees.len(), 1)?);
    for &word in view.tys.list_words() {
        tys.push_list(&[AirTy(word)]);
    }
    for i in 0..types {
        let ty = view.tys.get(AirTy(i)).ok_or_else(malformed)?;
        if let PortableTy::ConstValue { ty, bits } = ty {
            tys.push_const(ty, view.tys.const_bits(bits).ok_or_else(malformed)?);
        } else {
            tys.push(ty);
        }
    }
    let byte = tys.push(PortableTy::U8);
    let pointer = tys.push(PortableTy::RawMut(byte));
    let wire = if plan.return_count == 2 {
        tys.push(PortableTy::Array(byte, 16))
    } else if plan.wire_bytes() == 1 {
        byte
    } else {
        tys.push(PortableTy::U32)
    };
    let unit = tys.push(PortableTy::Unit);
    Ok(Transport { plan, pointer, wire, unit, operation, boundary })
}

pub(crate) fn lower<R, P: Allocator>(
    body: VerifiedLowering<'_>, plan: SplitColdVariantPlan<P>, boundary: Boundary, scratch: Alloc<'_>,
    emit: impl FnOnce(VerifiedLowering<'_>, Transport<P>, Option<(PlaceId, PlaceId)>) -> Result<R, BuildError>,
) -> Result<R, BuildError> {
    if plan.returns().len() > 2 {
        return Err(BuildError::UnsupportedSig { what: "Stage B split transport requires at most two registers" });
    }
    let view = body.view();
    let call = matches!(boundary, Boundary::Call { .. });
    let original_locals = air_column_start(view.locals.len(), if call { 4 } else { 2 })?;
    let original_places = air_column_start(view.places.len(), if call { 5 } else { 3 })?;
    let original_operands = air_column_start(view.operands.len(), 2)?;
    let mut tys = crate::guarded::guard(PortableTys::new(), scratch);
    let transport = with alloc = scratch { extend_types(view, &mut tys.0, plan, boundary) }?;
    let Transport { pointer, wire, operation, .. } = transport;
    let mut locals = crate::guarded::scratch(CapVec::new(), scratch);
    let mut places = crate::guarded::scratch(CapVec::new(), scratch);
    let mut blocks = crate::guarded::scratch(CapVec::new(), scratch);
    let mut statements = crate::guarded::scratch(CapVec::new(), scratch);
    let mut operands = crate::guarded::scratch(CapVec::new(), scratch);
    let mut callees = crate::guarded::scratch(CapVec::new(), scratch);
    with alloc = scratch {
        places.extend_from_slice(view.places);
        blocks.extend_from_slice(view.blocks);
        statements.extend_from_iter((0..view.stmt_len()).map(|i| *view.statement_at(i)));
        operands.extend_from_slice(view.operands);
        callees.extend_from_slice(view.callees);
    }
    let mut flag_alias = None;
    let return_ty = match boundary {
        Boundary::Entry => wire,
        Boundary::Call { .. } => transport.unit,
    };
    let (result, rest) = view.locals.split_first().ok_or_else(malformed)?;
    let result_ty = result.ty;
    with alloc = scratch {
        // Local 0 remains the ABI return. Insert cold_out_ptr at 1 and move
        // the source result to the end, after all original parameters.
        let end = Local(original_locals + 1);
        let shift = |id: Local| if id.0 == 0 { end } else { Local(id.0 + 1) };
        locals.push(local(return_ty, LocalKind::Return));
        locals.push(local(pointer, LocalKind::Param(0)));
        for mut row in rest.iter().copied() {
            if let LocalKind::Param(n) = row.kind {
                row.kind = LocalKind::Param(n.checked_add(1).ok_or_else(malformed)?);
            }
            if let LocalKind::DropFlag(id) = row.kind {
                row.kind = LocalKind::DropFlag(shift(id));
            }
            if let Some(ctx) = &mut row.drop_context {
                ctx.binding = shift(ctx.binding);
            }
            locals.push(row);
        }
        let ty = result_ty;
        locals.push(local(ty, LocalKind::Temp(0)));
        for place in places.iter_mut() {
            place.local = shift(place.local);
            if let Some(Proj::Index(id)) = &mut place.projection {
                *id = shift(*id);
            }
        }
        let src = PlaceId(original_places);
        places.push(root(end, ty));
        let out = PlaceId(original_places + 1);
        places.push(root(Local(1), pointer));
        places.push(root(Local(0), return_ty));
        let start = original_operands;
        operands.extend_from_slice(&[Operand::Copy(src), Operand::Copy(out)]);
        for row in statements.iter_mut() {
            if let StmtKind::StorageLive(id) | StmtKind::StorageDead(id)
                | StmtKind::DropWith { ctx: id, .. } = &mut row.kind
            {
                *id = shift(*id);
            }
            if matches!(row.kind, StmtKind::TailCall { .. }) {
                return Err(BuildError::UnsupportedSig { what: "tail call inside a split outline" });
            }
            if row.kind == StmtKind::Return {
                row.kind = StmtKind::Intrinsic {
                    callee: operation, args: Range { start, end: start + 2 }, dest: None,
                    next: None, unwind: Unwind::Unreachable,
                };
            }
        }
    }
    if boundary == Boundary::Entry {
        for block in blocks.iter() {
            if block.stmts.range().len() < 2 {
                continue;
            }
            let last = block.stmts.end.checked_sub(1).ok_or_else(malformed)?;
            let index = idx(last);
            if index >= view.stmt_len() {
                return Err(malformed());
            }
            // The overlay already replaced returns with intrinsics.
            if view.statement_at(index).kind != StmtKind::Return {
                continue;
            }
            if let Some((_, args)) = transport.direct_hot(view, last) {
                let previous = index.checked_sub(1).ok_or_else(malformed)?;
                statements.get_mut(previous).ok_or_else(malformed)?.kind = StmtKind::Nop;
                statements.get_mut(index).ok_or_else(malformed)?.kind = StmtKind::Intrinsic {
                    callee: operation, args, dest: None, next: None, unwind: Unwind::Unreachable,
                };
            }
        }
    }
    if let Boundary::Call { statement } = boundary {
        with alloc = scratch {
            let call = Block(air_column_start(blocks.len(), 2)?);
            let call_stmt = air_column_start(statements.len(), 2)?;
            let row = statements.get_mut(idx(statement)).ok_or_else(malformed)?;
            let StmtKind::CallPoly {
                callee, witness_args, using_args, args, dest: Some(dest), next: Some(next), unwind,
            } = row.kind else { return Err(malformed()) };
            let span = row.span;
            if places.get(dest.index()).ok_or_else(malformed)?.ty != result_ty {
                return Err(malformed());
            }
            let out = PlaceId(original_places + 3);
            places.push(root(Local(original_locals + 2), pointer));
            locals.push(local(pointer, LocalKind::Temp(0)));
            let reply = PlaceId(original_places + 4);
            places.push(root(Local(original_locals + 3), wire));
            locals.push(local(wire, LocalKind::Temp(0)));
            flag_alias = Some((reply, dest));
            let unpack = Block(call.0 + 1);
            row.kind = StmtKind::Intrinsic {
                callee: operation, args: Range::EMPTY, dest: Some(out), next: Some(call),
                unwind: Unwind::Unreachable,
            };
            let start = air_column_start(operands.len(), args.range().len() + 4)?;
            operands.push(Operand::Copy(out));
            operands.extend_from_slice(view.operands.get(args.range()).ok_or_else(malformed)?);
            let args = Range { start, end: start + 1 + args.len() };
            let start = call_stmt;
            statements.push(Statement {
                span, kind: StmtKind::CallPoly {
                    callee, witness_args, using_args, args, dest: Some(reply), next: Some(unpack), unwind,
                },
            });
            // Aggregate operands in Stage B are addresses. The last operand
            // supplies the destination address without reading its contents.
            let from = args.end;
            operands.extend_from_slice(&[Operand::Copy(reply), Operand::Copy(out), Operand::Copy(dest)]);
            statements.push(Statement {
                span, kind: StmtKind::Intrinsic {
                    callee: operation, args: Range { start: from, end: from + 3 },
                    dest: None, next: Some(next), unwind: Unwind::Unreachable,
                },
            });
            for at in [start, start + 1] {
                blocks.push(BlockDecl {
                    stmts: Range { start: at, end: at + 1 },
                    kind: blaze_typeck::typed_body::BlockKind::Normal,
                });
            }
        }
    }
    let Some(PortableTy::Adt { item, args }) = view.tys.get(result_ty) else { return Err(malformed()) };
    // This private, body-local operation is identified by its fresh callee
    // index. Its type reference never enters the function reference table.
    with alloc = scratch { callees.push(Callee::Intrinsic { item, args }); }
    let overlay = LoweringView {
        tys: tys.0.view(), locals: &locals, places: &places, blocks: &blocks,
        statements: &statements, stmt_order: None, operands: &operands, callees: &callees, ..view
    };
    let verified = verify_lowering_in(overlay, scratch).map_err(BuildError::AirBody)?;
    emit(verified, transport, flag_alias)
}

#[cfg(test)]
mod tests {
    use super::{
        Abi, AdtKind, Alloc, Block, BlockDecl, BlockKind, BuildError, Builder, Callee, CalleeId,
        ColdVariantReason, Flags, Instance, IntCond, LayoutArch, LayoutCx, Layouts, Local, LocalKind,
        MONO_OUTLINE_ITEM, MemAttrs, Name, Op, Operand, PNode, PTy, Param, PlaceId, PortableTy,
        PortableTys, Range, SlotKind, SplitColdVariantAbi, SplitColdVariantPlan, Statement, StmtKind,
        Ty, Unwind, Variant, VariantColdness, local, root,
    };
    use crate::layout::tests::{F, G, World};
    use crate::layout::{LayoutFacts, ReprAttrs};
    use crate::{Adts, CalleeTarget, LoweredAir, MonoOutlineTarget, Subst, UsingCapList};
    use blaze_lir::body::{Bodies, BodyId};
    use blaze_lir::builder::Variadic;
    use blaze_lir::eval::{Outcome, Val, run_calls_in};
    use blaze_lir::func::{Conv, RefId, RefKind, SigId};
    use blaze_lir::{VerifiedFunc, View};
    use blaze_typeck::typed_body::{
        AggregateKind, AirBodyBuilder, ConstDecl, ConstId, ConstKind, ItemId, RefEntry, Span,
        Value as AirValue, ref_kind,
    };
    use blaze_typeck::{Adt, ItemKey, List, UintTy};

    const OWNER: ItemKey = ItemKey(123);
    const BYTE: PNode = PNode::Uint(UintTy::U8);

    fn outline(g: &mut G) -> Instance {
        match crate::mono_outline_instance(MonoOutlineTarget {
            owner: OWNER, region_index: 0, region_key: ItemKey(109), caps: UsingCapList::EMPTY,
        }, &mut g.t) {
            Ok(instance) => instance,
            Err(err) => panic!("failed to create outline: {err:?}"),
        }
    }

    #[derive(Default)]
    struct Facts {
        world: World,
        variants: Vec<Vec<Variant>>,
    }

    impl Facts {
        fn define(&mut self, fields: &[&[F]], names: &[&str]) -> ItemKey {
            let key = self.world.def(AdtKind::Enum, 2, fields, ReprAttrs::RUST);
            let Some(adt) = self.world.adt(key) else { panic!("missing enum definition") };
            let mut variants = adt.variants.to_vec();
            assert_eq!(names.len(), variants.len());
            for (variant, name) in variants.iter_mut().zip(names) {
                variant.name = Name::of(name);
            }
            self.variants.push(variants);
            key
        }
    }

    impl LayoutFacts for Facts {
        fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
            let adt = self.world.adt(key)?;
            let variants = self.variants.iter().find(|v| v[0].key == adt.variants[0].key)?;
            Some(Adt { variants, ..adt })
        }

        fn repr(&self, key: ItemKey) -> Result<ReprAttrs, crate::layout::Missing> {
            self.world.repr(key)
        }

        fn discriminant(&self, key: ItemKey, variant: u32) -> Result<Option<i128>, crate::layout::Missing> {
            self.world.discriminant(key, variant)
        }

        fn valid_range(&self, key: ItemKey) -> Result<crate::layout::ValidRange, crate::layout::Missing> {
            self.world.valid_range(key)
        }
    }

    fn result_type(world: &mut Facts) -> ItemKey {
        world.define(&[&[F::P(0)], &[F::P(1)]], &["Ok", "Err"])
    }

    fn plan(
        abi: SplitColdVariantAbi, world: &Facts, g: &mut G, result: PTy,
    ) -> Option<SplitColdVariantPlan<Alloc<'static>>> {
        let entry = outline(g);
        let scratch = Alloc::global();
        let mut cx = LayoutCx { ground: &mut g.t, facts: world, scratch };
        let arch = match abi {
            SplitColdVariantAbi::NativePair => LayoutArch::Other,
            SplitColdVariantAbi::Aarch64Fast => LayoutArch::Aarch64,
        };
        let mut layouts = Layouts::with_target_in(8, arch, scratch);
        match SplitColdVariantPlan::new(abi, entry, Abi::Rust, result, &mut layouts, &mut cx) {
            Ok(plan) => plan,
            Err(err) => panic!("split planning failed: {err:?}"),
        }
    }

    #[test]
    fn split_only_a_closed_rust_outline_with_two_live_payloads() {
        let mut world = Facts::default();
        let key = result_type(&mut world);
        let mut g = G::new();
        let byte = g.n(BYTE);
        let large = g.array(byte, 400);
        let result = g.adt(key, &[byte, large]);
        let entry = outline(&mut g);
        let native = SplitColdVariantAbi::NativePair;
        let scratch = Alloc::global();
        let mut layouts = Layouts::new_in(scratch);
        let mut cx = LayoutCx { ground: &mut g.t, facts: &world, scratch };
        assert_eq!(Abi::from_typeck(blaze_typeck::Abi::System), Some((Abi::C, true)));
        for arch in [LayoutArch::Other, LayoutArch::X86_64] {
            let mut other = Layouts::with_target_in(8, arch, scratch);
            assert!(matches!(SplitColdVariantPlan::new(
                SplitColdVariantAbi::Aarch64Fast, entry, Abi::Rust, result, &mut other, &mut cx,
            ), Ok(None)));
        }
        for abi in Abi::ALL {
            let answer = match SplitColdVariantPlan::new(native, entry, abi, result, &mut layouts, &mut cx) {
                Ok(answer) => answer,
                Err(err) => panic!("ABI planning failed: {err:?}"),
            };
            assert_eq!(answer.is_some(), abi == Abi::Rust);
        }
        // no_mangle, export_name, link_name, imports, address-taken and
        // vtable methods all have ordinary item identities here. Even
        // copying the full outline argument list cannot grant eligibility.
        for rejected in [
            Instance { item: OWNER, args: List::EMPTY },
            Instance { item: OWNER, args: entry.args },
            Instance { item: crate::VTABLE_SHIM_ITEM, args: entry.args },
            Instance { item: crate::REIFY_SHIM_ITEM, args: entry.args },
            Instance { item: MONO_OUTLINE_ITEM, args: List::EMPTY },
        ] {
            assert!(matches!(SplitColdVariantPlan::new(
                native, rejected, Abi::Rust, result, &mut layouts, &mut cx,
            ), Ok(None)));
        }
        let small = g.array(byte, 16);
        let too_big = g.array(byte, 17);
        let word = g.n(PNode::Uint(UintTy::U64));
        let padded = g.tuple(&[byte, word]);
        let padded_result = g.adt(key, &[padded, large]);
        let Some(padded_plan) = plan(SplitColdVariantAbi::Aarch64Fast, &world, &mut g, padded_result) else {
            panic!("expected padded result split")
        };
        assert_eq!(padded_plan.arms[0].initialized.count_ones(), 9);
        verify_leaf(&padded_plan, 1);
        let three = world.define(&[&[F::P(0)], &[F::P(1)], &[]], &["Small", "LargeHot", "Empty"]);
        for ty in [
            g.adt(key, &[too_big, large]), g.adt(key, &[byte, small]),
            g.adt(three, &[byte, large]), g.tuple(&[]),
        ] {
            assert!(plan(SplitColdVariantAbi::Aarch64Fast, &world, &mut g, ty).is_none());
        }
    }

    #[test]
    fn physical_discriminants_and_niches_are_separate_from_wire_tags() {
        let mut world = Facts::default();
        let key = result_type(&mut world);
        world.world.def_mut(key).discrs = vec![Some(7), Some(91)];
        let mut g = G::new();
        let byte = g.n(BYTE);
        let large = g.array(byte, 400);
        let result = g.adt(key, &[byte, large]);
        let Some(direct) = plan(SplitColdVariantAbi::NativePair, &world, &mut g, result) else {
            panic!("expected direct result split")
        };
        assert_eq!((direct.arms[0].bits, direct.arms[1].bits), (Some(7), Some(91)));
        round_trip(&direct, 1);
        assert_eq!((direct.arms[0].index, direct.arms[1].index), (0, 1));

        let key = result_type(&mut world);
        let reference = g.r(byte);
        let error = g.tuple(&[reference, large]);
        let unit = g.tuple(&[]);
        let result = g.adt(key, &[unit, error]);
        let Some(niche) = plan(SplitColdVariantAbi::NativePair, &world, &mut g, result) else {
            panic!("expected niche result split")
        };
        assert_eq!(niche.arms[1].index, 1);
        assert_eq!(niche.arms[1].bits, None);
        assert_eq!(niche.tag_ty, Ty::PTR);
    }

    #[test]
    fn control_flow_uses_variant_order_not_generic_order() {
        let mut facts = Facts::default();
        let key = facts.define(&[&[F::P(1)], &[F::P(0)]], &["Continue", "Break"]);
        let mut g = G::new();
        let byte = g.n(BYTE);
        let large = g.array(byte, 400);
        let slice = g.n(PNode::Slice(byte));
        for (n, hot) in [g.tuple(&[]), g.n(PNode::Uint(UintTy::U64)), g.r(slice)].into_iter().enumerate() {
            let ty = g.adt(key, &[large, hot]);
            let Some(p) = plan(SplitColdVariantAbi::Aarch64Fast, &facts, &mut g, ty) else {
                panic!("expected AArch64 split for case {n}")
            };
            assert_eq!(p.returns().len(), n + 1);
            assert_eq!(p.arms[0].coldness, VariantColdness::Hot);
            assert_eq!(p.arms[1].coldness, VariantColdness::Cold(ColdVariantReason::ControlFlowBreak));
            assert_eq!(p.cold_size, 400);
            verify_leaf(&p, 1);
            round_trip(&p, 1);
        }
    }

    #[test]
    fn large_variants_require_positive_cold_evidence() {
        let mut facts = Facts::default();
        let mut g = G::new();
        let byte = g.n(BYTE);
        let word = g.n(PNode::Uint(UintTy::U64));
        let large = g.array(byte, 400);
        let pair = facts.define(&[&[F::P(0)], &[F::P(1)]], &["Small", "LargeHot"]);
        for first in [byte, large] {
            let ty = g.adt(pair, &[first, large]);
            assert!(plan(SplitColdVariantAbi::Aarch64Fast, &facts, &mut g, ty).is_none());
        }
        let key = facts.define(&[&[F::P(0)], &[], &[F::P(1)]], &["Hit", "Empty", "Diagnostic"]);
        let ty = g.adt(key, &[word, large]);
        assert!(plan(SplitColdVariantAbi::NativePair, &facts, &mut g, ty).is_none());
        facts.variants[1][2].is_cold = true;
        let Some(p) = plan(SplitColdVariantAbi::NativePair, &facts, &mut g, ty) else {
            panic!("expected three-variant split")
        };
        assert_eq!(p.returns().len(), 2);
        assert_eq!(p.arms[1].payload.size, 0);
        assert_eq!(p.arms[2].coldness, VariantColdness::Cold(ColdVariantReason::ColdAttr));
        round_trip(&p, 1);
        let four = facts.define(&[&[F::P(1)], &[], &[F::P(0)], &[F::P(1)]],
            &["Error", "Empty", "Hit", "Diagnostic"]);
        facts.variants[2][0].is_cold = true;
        facts.variants[2][3].is_cold = true;
        let ty = g.adt(four, &[word, large]);
        let Some(p) = plan(SplitColdVariantAbi::NativePair, &facts, &mut g, ty) else {
            panic!("expected four-variant split")
        };
        round_trip(&p, 2);

        let niche_key = facts.define(&[&[F::P(1)], &[F::P(0)], &[]], &["Diagnostic", "Hit", "Empty"]);
        facts.variants[3][0].is_cold = true;
        let boolean = g.n(PNode::Bool);
        let carrier = g.tuple(&[large, boolean]);
        let ty = g.adt(niche_key, &[byte, carrier]);
        let Some(niche) = plan(SplitColdVariantAbi::NativePair, &facts, &mut g, ty) else {
            panic!("expected niche split")
        };
        let Some(last) = niche.arms.last() else { panic!("missing niche carrier") };
        assert_eq!(last.bits, None);
        assert_eq!(last.index, 0);
        round_trip(&niche, 1);
    }

    fn verify_leaf(p: &SplitColdVariantPlan<Alloc<'static>>, copies: usize) {
        let mut b: Builder<Alloc<'_>> = Builder::new_in(64, Alloc::global());
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 2], p.returns());
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let out = b.param(Ty::PTR);
        let source = b.param(Ty::PTR);
        p.emit_return(&mut b, source, out);
        let leaf = match b.finish_verified() {
            Ok(leaf) => leaf,
            Err(err) => panic!("invalid leaf: {err:?}"),
        };
        assert!(!leaf.view().ops.contains(&Op::Store.to_byte()));
        only_cold_copies(leaf.view(), copies);
    }

    fn only_cold_copies(view: View<'_>, expected: usize) {
        let mut copies = 0;
        for index in 0..view.blocks() {
            let Ok(index) = u32::try_from(index) else { panic!("block index exceeds u32") };
            let block = blaze_lir::Block(index);
            for i in view.block(block) {
                if matches!(view.op(i), Op::Memcpy | Op::Memmove) {
                    assert_eq!(view.block_kind(block), BlockKind::Cold);
                    copies += 1;
                }
            }
        }
        assert_eq!(copies, expected);
    }

    struct Program<'a>(View<'a>);

    impl Bodies for Program<'_> {
        fn callee(&self, _: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
            (reference == RefId(0)).then_some((BodyId([1; 32]), self.0))
        }
    }

    #[test]
    fn dynamic_return_round_trips_every_width_and_writes_error_only_when_cold() {
        let mut world = Facts::default();
        let key = result_type(&mut world);
        let mut g = G::new();
        let byte = g.n(BYTE);
        let error = g.array(byte, 400);
        let slice = g.n(PNode::Slice(byte));
        let wide = g.r(slice);
        let result = g.adt(key, &[wide, error]);
        assert!(plan(SplitColdVariantAbi::NativePair, &world, &mut g, result).is_none());
        let Some(wide) = plan(SplitColdVariantAbi::Aarch64Fast, &world, &mut g, result) else {
            panic!("expected wide result split")
        };
        assert_eq!(wide.returns(), &[Param::of(Ty::I8), Param::of(Ty::PTR), Param::of(Ty::I64)]);
        verify_leaf(&wide, 1);
        round_trip(&wide, 1);
        for size in 0..=16u64 {
            let hot = match size {
                0 => g.tuple(&[]),
                1 => byte,
                2.. => g.array(byte, size),
            };
            let result = g.adt(key, &[hot, error]);
            let Some(p) = plan(SplitColdVariantAbi::Aarch64Fast, &world, &mut g, result) else {
                panic!("expected split for payload size {size}")
            };
            let Ok(words) = usize::try_from(size.div_ceil(8)) else { panic!("word count exceeds usize") };
            assert_eq!(p.returns().len(), 1 + words);
            assert_eq!(p.cold_size, 400);
            round_trip(&p, 1);
        }
    }

    fn round_trip(p: &SplitColdVariantPlan<Alloc<'static>>, copies: usize) {
        let alloc = Alloc::global();
        let params = [Param::of(Ty::PTR), Param::of(Ty::PTR)];
        let mut b: Builder<Alloc<'_>> = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &params, p.returns());
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let out = b.param(Ty::PTR);
        let source = b.param(Ty::PTR);
        p.emit_return(&mut b, source, out);
        let leaf = match b.finish_verified() {
            Ok(leaf) => leaf,
            Err(err) => panic!("invalid round-trip leaf: {err:?}"),
        };
        only_cold_copies(leaf.view(), copies);

        for arm in p.arms.iter() {
            let cold = arm.coldness != VariantColdness::Hot;
            let mut b: Builder<Alloc<'_>> = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I8)]);
            b.set_signature(sig);
            let call_sig = b.sig(Conv::C, Variadic::No, &params, p.returns());
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let src = b.slot(512, 4, SlotKind::Temp);
            let dst = b.slot(512, 4, SlotKind::Temp);
            let src = b.slot_addr(src);
            let dst = b.slot_addr(dst);
            let out = p.cold_slot(&mut b);
            let mem = MemAttrs::default();
            let payload = arm.payload;
            // The untagged test carrier has a bool niche, with 1 a valid payload.
            let tag = b.iconst(p.tag_ty, arm.bits.unwrap_or(1));
            let slice = !cold && p.returns[1].ty == Ty::PTR;
            let offset = |i: u32| match i32::try_from(payload.offset + i) {
                Ok(value) => value,
                Err(err) => panic!("payload offset exceeds i32: {err:?}"),
            };
            let pattern = |i: u32| {
                if slice { u128::from(i == 8) }
                else if arm.bits.is_none() && offset(i) == p.tag_offset { 1 }
                else { u128::from(i & 0xff) }
            };
            let sentinel = b.iconst(Ty::I8, 201);
            let Ok(cold_size) = i32::try_from(p.cold_size) else { panic!("cold size exceeds i32") };
            let last = cold_size - 1;
            b.store(Flags::NONE, sentinel, out, last, mem);
            let first_byte = if slice {
                b.store(Flags::NONE, src, src, offset(0), mem);
                8
            } else {
                0
            };
            for i in first_byte..payload.size {
                let byte = b.iconst(Ty::I8, pattern(i));
                b.store(Flags::NONE, byte, src, offset(i), mem);
            }
            b.store(Flags::NONE, tag, src, p.tag_offset, mem);
            let reference = b.reference(RefKind::Func, 0);
            let reply = b.call(Flags::NONE, reference, call_sig, &[out, src]);
            let mut lanes = [reply; 3];
            if p.returns().len() > 1 {
                for i in 0..p.returns().len() {
                    let Ok(lane) = u32::try_from(i) else { panic!("lane index exceeds u32") };
                    lanes[i] = b.project(reply, lane);
                }
            }
            p.reconstruct(&mut b, dst, out, &lanes[..p.returns().len()]);
            let actual = b.load(p.tag_ty, Flags::NONE, dst, p.tag_offset, mem);
            let mismatch = b.icmp(IntCond::Ne, actual, tag);
            let mut diff = b.convert(Op::Zext, Flags::NONE, Ty::I8, mismatch);
            let index = b.iconst(p.returns[0].ty, u128::from(arm.index));
            let wrong_arm = b.icmp(IntCond::Ne, lanes[0], index);
            let wrong_arm = b.convert(Op::Zext, Flags::NONE, Ty::I8, wrong_arm);
            diff = b.binary(Op::Or, Flags::NONE, diff, wrong_arm);
            if slice {
                let data = b.load(Ty::PTR, Flags::NONE, dst, offset(0), mem);
                let changed = b.icmp(IntCond::Ne, data, src);
                let changed = b.convert(Op::Zext, Flags::NONE, Ty::I8, changed);
                diff = b.binary(Op::Or, Flags::NONE, diff, changed);
            }
            for i in first_byte..payload.size {
                let got = b.load(Ty::I8, Flags::NONE, dst, offset(i), mem);
                let want = b.iconst(Ty::I8, pattern(i));
                let delta = b.binary(Op::Xor, Flags::NONE, got, want);
                diff = b.binary(Op::Or, Flags::NONE, diff, delta);
            }
            if !cold {
                let got = b.load(Ty::I8, Flags::NONE, out, last, mem);
                let delta = b.binary(Op::Xor, Flags::NONE, got, sentinel);
                diff = b.binary(Op::Or, Flags::NONE, diff, delta);
            }
            b.ret(&[diff]);
            let caller = match b.finish_verified() {
                Ok(caller) => caller,
                Err(err) => panic!("invalid round-trip caller: {err:?}"),
            };
            only_cold_copies(caller.view(), copies);
            let result = match run_calls_in(
                caller.view(), BodyId([0; 32]), &[], 10000, &Program(leaf.view()), alloc,
            ) {
                Ok(outcome) => outcome,
                Err(err) => panic!("round-trip call failed: {err:?}"),
            };
            assert!(matches!(result, Outcome::Returned(v) if v.as_slice() == [Val::Int(0)]));
        }
    }

    impl Adts for Facts {
        fn adt(&self, key: ItemKey) -> Option<Adt<'_>> { LayoutFacts::adt(self, key) }
        fn facts(&self) -> &dyn LayoutFacts { self }
        fn overflow_checks(&self) -> crate::OverflowChecks { crate::OverflowChecks::Off }
        fn ub_checks(&self) -> crate::UbChecks { crate::UbChecks::Off }
        fn abi(&self, _: ItemKey) -> Option<Abi> { Some(Abi::Rust) }
        fn fn_attrs(&self, _: ItemKey) -> blaze_lir::func::FnAttrs {
            blaze_lir::func::FnAttrs(blaze_lir::func::FnAttrs::PURE)
        }
        fn drop_impl(
            &self, _: PTy, _: &mut blaze_typeck::PortableTys<'_>,
        ) -> Result<Option<ItemKey>, BuildError> {
            Ok(None)
        }
    }

    fn stage(
        facts: &Facts, g: &mut G, key: ItemKey, entry: Instance, caller: bool, zst: bool,
        hot_index: u32,
    ) -> VerifiedFunc<Alloc<'static>> {
        let alloc = Alloc::global();
        with alloc = alloc {
            let mut tys = PortableTys::new();
            let byte = tys.push(PortableTy::U8);
            let hot = if zst { tys.push(PortableTy::Unit) } else { byte };
            let large = tys.push(PortableTy::Array(byte, 400));
            let args = tys.push_list(&[hot, large]);
            let result = tys.push(PortableTy::Adt { item: ItemId(0), args });
            let mut ground_types = blaze_own::Vec::new_in(alloc);
            let byte = g.n(BYTE);
            ground_types.push(byte);
            let ok = if zst {
                let unit = g.tuple(&[]);
                ground_types.push(unit);
                unit
            } else {
                byte
            };
            let err = g.array(byte, 400);
            ground_types.push(err);
            ground_types.push(g.adt(key, &[ok, err]));
            let mut body = AirBodyBuilder::new(tys);
            body.refs.push(RefEntry::new(blaze_ids::Fingerprint(1), Range::EMPTY, 2, ref_kind::ADT, 0));
            body.locals.push(local(result, LocalKind::Return));
            body.places.push(root(Local(0), result));
            let mut refs = blaze_own::Vec::new_in(alloc);
            refs.push(key);
            let mut callees = blaze_own::Vec::new_in(alloc);
            let span = Span::default();
            let kind = blaze_typeck::typed_body::BlockKind::Normal;
            if caller {
                body.refs.push(RefEntry::new(blaze_ids::Fingerprint(2), Range::EMPTY, 0, ref_kind::FN, 0));
                refs.push(MONO_OUTLINE_ITEM);
                callees.push(CalleeTarget::Direct(entry));
                body.callees.push(Callee::FnItem { item: ItemId(1), args: Range::EMPTY });
                body.statements.push(Statement {
                    span, kind: StmtKind::CallPoly {
                        callee: CalleeId(0), args: Range::EMPTY, witness_args: Range::EMPTY,
                        using_args: Range::EMPTY, dest: Some(PlaceId(0)), next: Some(Block(1)),
                        unwind: if zst { Unwind::Continue } else { Unwind::Cleanup(Block(2)) },
                    },
                });
                body.blocks.push(BlockDecl { kind, stmts: Range { start: 0, end: 1 } });
            } else if zst {
                body.statements.push(Statement {
                    span, kind: StmtKind::SetDiscriminant { place: PlaceId(0), variant: hot_index },
                });
            } else {
                body.consts.push(ConstDecl { ty: hot, kind: ConstKind::Scalar { bits: 42 } });
                body.operands.push(Operand::Const(ConstId(0)));
                body.statements.push(Statement {
                    span, kind: StmtKind::Assign {
                        dest: PlaceId(0), value: AirValue::Aggregate {
                            kind: AggregateKind::Adt(hot_index), ty: result, operands: Range { start: 0, end: 1 },
                        },
                    },
                });
            }
            body.statements.push(Statement { span, kind: StmtKind::Return });
            body.blocks.push(BlockDecl { kind, stmts: Range { start: u32::from(caller), end: 2 } });
            if caller && !zst {
                body.statements.push(Statement { span, kind: StmtKind::Resume });
                body.blocks.push(BlockDecl {
                    kind: blaze_typeck::typed_body::BlockKind::Cleanup,
                    stmts: Range { start: 2, end: 3 },
                });
            }
            let owner = Instance { item: OWNER, args: List::EMPTY };
            let air = crate::guarded::guard(LoweredAir {
                body: body.finish(), owner: OWNER, entry: Some(if caller { owner } else { entry }),
                using_caps: UsingCapList::EMPTY, refs, callees, ground_types,
            }, alloc);
            let mut subst = Subst { args: &[], ground: &mut g.t, scratch: alloc };
            let stage = match crate::build_air_stage_b(&air.0, &mut subst, facts, None, alloc, alloc) {
                Ok(stage) => stage,
                Err(err) => panic!("Stage B lowering failed: {err:?}"),
            };
            stage.lir.into_parts().0
        }
    }

    #[test]
    fn stage_b_splits_custom_cold_variants_in_either_order() {
        for cold in [0usize, 1] {
            let mut facts = Facts::default();
            let key = if cold == 0 {
                facts.define(&[&[F::P(1)], &[F::P(0)]], &["Err", "Ok"])
            } else {
                facts.define(&[&[F::P(0)], &[F::P(1)]], &["Fast", "Slow"])
            };
            let mut g = G::new();
            let word = g.n(PNode::Uint(UintTy::U64));
            let large = g.array(word, 16);
            let result = g.adt(key, &[word, large]);
            let abi = SplitColdVariantAbi::NativePair;
            assert!(plan(abi, &facts, &mut g, result).is_none());
            facts.variants[0][cold].is_cold = true;
            let Some(p) = plan(abi, &facts, &mut g, result) else {
                panic!("expected split for cold variant {cold}")
            };
            assert_eq!(p.cold_size, 128);
            assert_eq!(p.arms[cold].coldness, VariantColdness::Cold(ColdVariantReason::ColdAttr));
            round_trip(&p, 1);

            // Exercise the real outline boundary as well as the planner.
            let entry = outline(&mut g);
            let Ok(cold_index) = u32::try_from(cold) else { panic!("cold index exceeds u32") };
            let hot = 1 - cold_index;
            let leaf = stage(&facts, &mut g, key, entry, false, false, hot);
            let owner = stage(&facts, &mut g, key, entry, true, false, hot);
            let callee = leaf.view();
            assert_eq!(callee.sig(SigId(callee.head.sig)).rets.len(), 2);
            only_cold_copies(callee, 0);
            only_cold_copies(owner.view(), 2);
        }
    }

    #[test]
    fn stage_b_keeps_the_source_entry_indirect_and_splits_the_private_edge() {
        let mut facts = Facts::default();
        let key = result_type(&mut facts);
        let mut g = G::new();
        let entry = outline(&mut g);
        for zst in [true, false] {
            let leaf = stage(&facts, &mut g, key, entry, false, zst, 0);
            let owner = stage(&facts, &mut g, key, entry, true, zst, 0);
            let callee = leaf.view();
            let caller = owner.view();
            let sig = callee.sig(SigId(callee.head.sig));
            assert_eq!(callee.head.attrs & blaze_lir::func::FnAttrs::PURE, 0);
            assert_eq!(caller.head.attrs & blaze_lir::func::FnAttrs::PURE, 0);
            assert_eq!(sig.params.len(), 1);
            assert_eq!(Ty(sig.params[0].ty), Ty::PTR);
            assert_eq!(sig.rets.len(), if zst { 1 } else { 2 });
            assert_eq!(Ty(sig.rets[0].ty), Ty::I8);
            if !zst {
                assert_eq!(Ty(sig.rets[1].ty), Ty::I64);
            }
            let original = caller.sig(SigId(caller.head.sig));
            assert_eq!(original.params.len(), 1);
            assert!(original.rets.is_empty());
            only_cold_copies(callee, 0);
            assert!(!callee.ops.contains(&Op::Store.to_byte()));
            only_cold_copies(caller, 2);
            let call = if zst { Op::Call } else { Op::Invoke };
            assert!(caller.ops.contains(&call.to_byte()));
            assert_eq!(caller.ops.contains(&Op::Resume.to_byte()), !zst);
        }
    }
}
