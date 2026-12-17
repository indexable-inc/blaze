//! Reading a value's record back through emitted code (the `testing` feature): the harness in
//! which code the builder emits loads a constant's bytes at [`crate::layout`]'s offsets, so the
//! constant evaluator's writes and the builder's reads cannot drift apart unseen.
//!
//! [`read_back`] places the record's allocations in memory (its `Local` relocations filled),
//! builds one LIR function `fn(base: ptr, out: ptr)` that loads every scalar leaf of the value
//! and stores each, zero-extended, to `out[k]`, emits it with blaze-emit, runs it and returns the
//! leaves. The order is depth first:
//!
//! - a struct's or tuple's fields by declaration index, an array's elements in order;
//! - an enum: its tag's raw bits (low then high word for 128 bits, the top byte for a TBI
//!   enum), then the fields of the variant
//!   [`Layouts::variant_of_tag`] decodes from the record's tag; an enum without a tag
//!   (`Variants::Single`) has no tag leaf;
//! - `&T` of a sized `T`: no leaf for the address (it differs per run), then `T`'s leaves
//!   through the pointer the code loaded;
//! - `&[T]` and `&str`: the length, then each element's leaves through the data pointer the
//!   code loaded (`str`: one `u8` leaf a byte);
//! - `bool`, `char` and integers to 64 bits: one leaf each.
//!
//! Which variant and how many elements are read from the placed bytes on the host side, by
//! the same layout; the loads that give the leaves are the emitted code's.

#![blaze::host_glue]

use alloc::vec::Vec;
use core::alloc::Allocator;

use blaze_emit::{Arch, Isa, Named, Names, Os, Outside, RecordEmitError, RoutinePlaces, emit_opt_record_measured};
use blaze_launch_rt::exec::Executable;
use blaze_lir::builder::{MemAttrs, Param, Variadic};
use blaze_lir::func::{BlockKind, Conv};
use blaze_lir::{Builder, Flags, Full, Op, Ty, Value};
use blaze_own::cap::Vec as CapVec;
use blaze_typeck::{PNode, PTy, UintTy};

use crate::data::{DataRecord, DataTarget};
use crate::layout::{Fields, LayoutCx, LayoutError, Layouts, Prim, TBI_ADDR_MASK, TBI_TAG_SHIFT, Tail, Variants};

/// Why a value was not read back.
#[derive(Debug)]
pub enum ReadBackError {
    Layout(LayoutError),
    Data(crate::data::DataError),
    Allocation(blaze_own::AllocFailure),
    Ground { ty: PTy, cause: blaze_typeck::CheckError },
    Map(blaze_launch_rt::sys::SysError),
    /// A part of the value the harness does not read, named.
    Refused { ty: PTy, why: &'static str },
    /// The record breaks its form (a relocation past its allocation, a bad local).
    Record { why: &'static str },
    Build(blaze_lir::BuildError),
    Emit(RecordEmitError),
    /// The harness emits arm64 code and runs it here: this host is not arm64.
    NotArm64Host,
}

impl core::fmt::Display for ReadBackError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ReadBackError::Layout(e) => write!(f, "{e}"),
            ReadBackError::Data(e) => write!(f, "the record: {e}"),
            ReadBackError::Allocation(e) => write!(f, "allocating read-back storage: {e}"),
            ReadBackError::Ground { ty, cause } => write!(f, "reading ground type {}: {cause}", ty.0),
            ReadBackError::Map(e) => write!(f, "mapping the read-back function: {e}"),
            ReadBackError::Refused { ty, why } => write!(f, "type {}: the read-back harness does not read {why}", ty.0),
            ReadBackError::Record { why } => write!(f, "the record: {why}"),
            ReadBackError::Build(e) => write!(f, "the read-back function: {e}"),
            ReadBackError::Emit(e) => write!(f, "emitting the read-back function: {e}"),
            ReadBackError::NotArm64Host => f.write_str("the read-back harness runs arm64 code, and this host is not arm64"),
        }
    }
}

impl core::error::Error for ReadBackError {}

impl From<LayoutError> for ReadBackError {
    fn from(e: LayoutError) -> ReadBackError {
        ReadBackError::Layout(e)
    }
}

struct ReadBackNames;

impl Names for ReadBackNames {
    fn name(&self, _: Outside) -> Option<Named<'_>> {
        None
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

/// One value to read: its type, the LIR pointer it is reached through and the byte offset from
/// it, and its location within the record.
#[derive(Clone, Copy)]
struct Part {
    ty: PTy,
    ptr: Value,
    off: i64,
    allocation: usize,
    offset: u64,
    tbi: bool,
}

fn host_read(bytes: &[u8], offset: usize, width: usize) -> Result<u64, ReadBackError> {
    let invalid = ReadBackError::Record { why: "a word outside its value" };
    let mut word = [0u8; 8];
    let Some(src) = bytes.get(offset..).and_then(|tail| tail.get(..width)) else {
        return Err(invalid);
    };
    word.get_mut(..width).ok_or(invalid)?.copy_from_slice(src);
    Ok(u64::from_le_bytes(word))
}

fn int_ty(bytes: u64) -> Option<Ty> {
    match bytes {
        1 => Some(Ty::I8),
        2 => Some(Ty::I16),
        4 => Some(Ty::I32),
        8 => Some(Ty::I64),
        _ => None,
    }
}

// The harness emits straight-line code per visited part. Charge the root
// and every child before enqueueing, including pending siblings and repeated
// references to the same allocation. Popping a part never refunds work.
const MAX_READ_PARTS: u64 = 1 << 16;

fn charge_parts(remaining: &mut u64, count: u64, ty: PTy) -> Result<(), ReadBackError> {
    *remaining = remaining.checked_sub(count).ok_or(ReadBackError::Refused {
        ty,
        why: "more than 65536 read-back parts (possibly cyclic references)",
    })?;
    Ok(())
}

/// The value of type `ty` that `record` holds, read back through emitted code (module doc).
/// The placed allocations, LIR function and returned leaves use `layouts`' allocator.
/// Emission uses `cx.scratch`. The arm64 harness requires 64-bit target pointers
/// and refuses walks exceeding 65,536 parts.
pub fn read_back<A: Allocator + Clone>(
    ty: PTy,
    record: &DataRecord<A>,
    layouts: &mut Layouts<A>,
    cx: &mut LayoutCx<'_, '_>,
) -> Result<Vec<u64, A>, ReadBackError> {
    // Placement and emitted loads use native arm64 addresses and metadata.
    // Even an empty slice with no relocations contains both words.
    if layouts.ptr_bytes() != crate::layout::DEFAULT_PTR_BYTES {
        return Err(ReadBackError::Refused { ty, why: "layouts with non-64-bit pointers" });
    }
    record.check().map_err(ReadBackError::Data)?;
    let alloc = layouts.alloc();
    let erased = blaze_own::Erased::new(alloc.clone());
    let arena = erased.handle();
    // Place every allocation at its alignment in one buffer of 16-byte words, then fill its
    // relocations: each word is the target allocation's address plus the addend it holds.
    let mut at = crate::guarded::scratch(CapVec::new(), arena);
    let mut end = 0u64;
    let too_large = || ReadBackError::Record { why: "an image too large for host storage" };
    with alloc = arena { at.try_reserve_exact(record.allocs.len()) }.map_err(ReadBackError::Allocation)?;
    let host_size = |n: u64| usize::try_from(n).map_err(|_| too_large());
    let limit = u64::try_from(isize::MAX).map_err(|_| too_large())? - 32;
    for a in record.allocs.iter() {
        if a.align > 4 {
            return Err(ReadBackError::Record { why: "an allocation aligned past 16 bytes" });
        }
        let mask = 1u64.checked_shl(u32::from(a.align)).ok_or_else(too_large)? - 1;
        let start = end.checked_add(mask).ok_or_else(too_large)? & !mask;
        with alloc = arena { at.push(start); }
        let len = u64::try_from(a.bytes.len()).map_err(|_| too_large())?;
        end = start.checked_add(len).filter(|&n| n <= limit).ok_or_else(too_large)?;
    }
    let mut words = crate::guarded::scratch(CapVec::new(), arena);
    let end = host_size(end)?;
    let word_count = end / 16 + usize::from(end % 16 != 0) + 1;
    with alloc = arena {
        words.try_reserve_exact(word_count).map_err(ReadBackError::Allocation)?;
        words.try_resize(word_count, 0u128).map_err(ReadBackError::Allocation)?;
    }
    let buf = blaze_own::pod::as_bytes_slice_mut(words.as_mut_slice()).get_mut(..end).ok_or_else(too_large)?;
    let base = blaze_own::blaze_int::Cast::<usize, u64>::widen(buf.as_ptr().expose_provenance());
    for (a, &start) in record.allocs.iter().zip(at.iter()) {
        let placed = buf.get_mut(host_size(start)?..).and_then(|rest| rest.get_mut(..a.bytes.len())).ok_or_else(too_large)?;
        placed.copy_from_slice(&a.bytes);
        for r in a.relocs.iter() {
            let word = host_size(u64::from(r.offset))?;
            let slot = placed.get_mut(word..).and_then(|rest| rest.get_mut(..8))
                .ok_or(ReadBackError::Record { why: "a relocation past its allocation's end" })?;
            let DataTarget::Local(k) = r.target else {
                return Err(ReadBackError::Record { why: "a relocation to a static or a fn (only a record's own allocations are placed here)" });
            };
            let to = *at.get(host_size(u64::from(k))?).ok_or(ReadBackError::Record { why: "a relocation to an allocation the record lacks" })?;
            let mut addend = [0u8; 8];
            addend.copy_from_slice(slot);
            let value = (base + to).wrapping_add_signed(i64::from_le_bytes(addend));
            slot.copy_from_slice(&value.to_le_bytes());
        }
    }

    let mut b = Builder::<A, Full>::new_in(64, alloc.clone());
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let root = b.param(Ty::PTR);
    let out = b.param(Ty::PTR);
    let mut leaves = 0u32;
    let enqueue = |stack: &mut CapVec<Part>, part| {
        with alloc = arena { stack.try_push(part) }.map_err(|r| ReadBackError::Allocation(r.why))
    };
    let mut stack = crate::guarded::scratch(CapVec::new(), arena);
    let mut remaining = MAX_READ_PARTS;
    charge_parts(&mut remaining, 1, ty)?;
    enqueue(&mut stack, Part { ty, ptr: root, off: 0, allocation: 0, offset: 0, tbi: false })?;
    let mut parts = crate::guarded::scratch(CapVec::new(), arena);
    let leaf = |b: &mut Builder<A, Full>, v: Value, leaves: &mut u32| -> Result<(), ReadBackError> {
        let wide = match b.ty(v) == Ty::I64 {
            true => v,
            false => b.convert(Op::Zext, Flags::NONE, Ty::I64, v),
        };
        let dst = i32::try_from(u64::from(*leaves) * 8)
            .map_err(|_| ReadBackError::Record { why: "a leaf offset past 2 GiB" })?;
        b.store(Flags::NONE, wide, out, dst, MemAttrs::aligned(3));
        *leaves += 1;
        Ok(())
    };
    // Packed fields and relocation addends can leave only byte alignment
    // for input loads. The output is a separate array of aligned u64 words.
    while let Some(p) = stack.pop() {
        let refused = |why| ReadBackError::Refused { ty: p.ty, why };
        let id = layouts.of(p.ty, cx)?;
        let l = *layouts.get(id);
        if l.uninhabited {
            return Err(refused("an uninhabited value"));
        }
        if l.is_zst() {
            continue;
        }
        let outside = || ReadBackError::Record { why: "a value past its allocation" };
        let allocation = record.allocs.get(p.allocation).ok_or_else(outside)?;
        let start = *at.get(p.allocation).ok_or_else(outside)?;
        let placed = buf.get(host_size(start)?..).and_then(|rest| rest.get(..allocation.bytes.len())).ok_or_else(outside)?;
        let size = host_size(l.size)?;
        let value = placed.get(host_size(p.offset)?..).and_then(|rest| rest.get(..size)).ok_or_else(outside)?;
        let off = i32::try_from(p.off).map_err(|_| refused("a part past 2 GiB from its pointer"))?;
        let node = cx.ground.view().node(p.ty).map_err(|cause| ReadBackError::Ground { ty: p.ty, cause })?;
        match node {
            PNode::Ref(_, inner) | PNode::OutRef(inner) => {
                let (addr, host) = if p.tbi {
                    let bits = b.load(Ty::I64, Flags::NONE, p.ptr, off, MemAttrs::aligned(0));
                    (crate::intrinsics::strip_tbi_ptr(&mut b, bits), host_read(value, 0, 8)? & TBI_ADDR_MASK)
                } else {
                    (b.load(Ty::PTR, Flags::NONE, p.ptr, off, MemAttrs::aligned(0)), host_read(value, 0, 8)?)
                };
                // A nonempty referent must stay within the allocation named by
                // the relocation, even when a second allocation follows directly.
                let target = |size: u64| -> Result<(usize, u64), ReadBackError> {
                    let bad = || ReadBackError::Record { why: "a reference outside its local allocation" };
                    let Ok(i) = allocation.relocs.binary_search_by_key(&p.offset, |r| u64::from(r.offset)) else {
                        return Err(bad());
                    };
                    let reloc = allocation.relocs.get(i).ok_or_else(bad)?;
                    let DataTarget::Local(k) = reloc.target else { return Err(bad()) };
                    let k = host_size(u64::from(k))?;
                    let start = *at.get(k).ok_or_else(bad)?;
                    let offset = host.checked_sub(base + start).ok_or_else(bad)?;
                    let bytes = &record.allocs.get(k).ok_or_else(bad)?.bytes;
                    let len = u64::try_from(bytes.len()).map_err(|_| too_large())?;
                    if offset > len || size > len - offset {
                        return Err(bad());
                    }
                    Ok((k, offset))
                };
                let inner_node = cx.ground.view().node(inner).map_err(|cause| ReadBackError::Ground { ty: inner, cause })?;
                let elem = if let PNode::Slice(e) = inner_node {
                    Some(e)
                } else if inner_node == PNode::Str {
                    Some(cx.ground.intern(PNode::Uint(UintTy::U8)).map_err(|cause| ReadBackError::Ground { ty: inner, cause })?)
                } else {
                    None
                };
                match elem {
                    None => {
                        let inner_id = layouts.of(inner, cx)?;
                        let referent = layouts.get(inner_id);
                        if referent.tail != Tail::Sized {
                            return Err(refused("an unsized referent other than a slice or str"));
                        }
                        if referent.uninhabited {
                            return Err(refused("an uninhabited referent"));
                        }
                        if !referent.is_zst() {
                            let (allocation, offset) = target(referent.size)?;
                            charge_parts(&mut remaining, 1, p.ty)?;
                            enqueue(&mut stack, Part { ty: inner, ptr: addr, off: 0, allocation, offset, tbi: false })?;
                        }
                    }
                    Some(e) => {
                        let len_off = off.checked_add(8).ok_or_else(|| refused("slice metadata past 2 GiB"))?;
                        let len = b.load(Ty::I64, Flags::NONE, p.ptr, len_off, MemAttrs::aligned(0));
                        leaf(&mut b, len, &mut leaves)?;
                        let n = host_read(value, 8, 8)?;
                        let eid = layouts.of(e, cx)?;
                        let element = layouts.get(eid);
                        if element.tail != Tail::Sized {
                            return Err(refused("an unsized slice element"));
                        }
                        if n != 0 && element.uninhabited {
                            return Err(refused("a nonempty slice of an uninhabited type"));
                        }
                        if element.is_zst() || n == 0 {
                            continue;
                        }
                        let stride = element.size;
                        let size = n.checked_mul(stride).ok_or_else(|| refused("an overflowing slice length"))?;
                        let (allocation, offset) = target(size)?;
                        charge_parts(&mut remaining, n, p.ty)?;
                        for i in (0..n).rev() {
                            let delta = i * stride;
                            let off = i64::try_from(delta).map_err(|_| refused("an overflowing slice offset"))?;
                            enqueue(&mut stack, Part { ty: e, ptr: addr, off, allocation, offset: offset + delta, tbi: false })?;
                        }
                    }
                }
            }
            PNode::Ptr(..) => return Err(refused("a raw pointer (it may dangle)")),
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) => {
                let Some(s) = l.scalar else { return Err(refused("a primitive with no scalar layout")) };
                let Prim::Int { bytes, .. } = s.prim else { return Err(refused("a float")) };
                let t = int_ty(u64::from(bytes)).ok_or(refused("an integer of 128 bits"))?;
                let v = b.load(t, Flags::NONE, p.ptr, off, MemAttrs::aligned(0));
                leaf(&mut b, v, &mut leaves)?;
            }
            PNode::Float(_) => return Err(refused("a float")),
            PNode::Array(..) | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Adt(..) => {
                parts.clear();
                with alloc = arena { layouts.field_types(p.ty, cx, &mut parts) }?;
                // The fields of the variant the record holds, and that variant's layout.
                let (first, vid, tbi) = match l.variants {
                    Variants::Single { index: 0 } => (0, id, p.tbi),
                    Variants::Single { .. } => {
                        return Err(refused("an enum laid out as its one present variant when that is not its first"));
                    }
                    Variants::Multiple { .. } => {
                        let (tag_off, tag) = layouts.read_tag(id).ok_or(refused("an enum with no tag to read"))?;
                        let wide = tag.prim.size() == 16;
                        let width = if wide { 8 } else { tag.prim.size() };
                        let t = if tag.prim == Prim::Ptr {
                            Ty::PTR
                        } else {
                            int_ty(width).ok_or(refused("a tag of no integer width"))?
                        };
                        let delta = i32::try_from(tag_off).map_err(|_| refused("a tag past 2 GiB"))?;
                        let tag_at = off.checked_add(delta).ok_or_else(|| refused("a tag past 2 GiB"))?;
                        let v = b.load(t, Flags::NONE, p.ptr, tag_at, MemAttrs::aligned(0));
                        let v = if t == Ty::PTR {
                            // Only the native harness's raw tag leaf needs the address.
                            b.convert(Op::Expose, Flags::NONE, Ty::I64, v)
                        } else if layouts.is_tbi_top_byte(id) {
                            let shift = b.iconst(Ty::I64, u128::from(TBI_TAG_SHIFT));
                            b.binary(Op::Lshr, Flags::NONE, v, shift)
                        } else {
                            v
                        };
                        leaf(&mut b, v, &mut leaves)?;
                        let start = host_size(tag_off)?;
                        let mut bits = u128::from(host_read(value, start, host_size(width)?)?);
                        if wide {
                            let high_at = tag_at.checked_add(8).ok_or_else(|| refused("a tag past 2 GiB"))?;
                            let high = b.load(Ty::I64, Flags::NONE, p.ptr, high_at, MemAttrs::aligned(0));
                            leaf(&mut b, high, &mut leaves)?;
                            // Reading the low word above proved start + 8 is in bounds.
                            bits |= u128::from(host_read(value, start + 8, 8)?) << 64;
                        }
                        let index = layouts.variant_of_tag(id, bits).ok_or(refused("a tag no variant has"))?;
                        let vid = layouts.variant(id, index).ok_or(refused("a missing variant layout"))?;
                        if layouts.get(vid).uninhabited {
                            return Err(refused("a tag for an uninhabited variant"));
                        }
                        (variant_first(layouts, id, index), vid, layouts.is_tbi_ptr_variant(id, index))
                    }
                };
                match l.fields {
                    Fields::Array { elem: _, stride, count } => {
                        let e = *parts.first().ok_or_else(|| refused("an array with no element type"))?;
                        charge_parts(&mut remaining, count, p.ty)?;
                        for i in (0..count).rev() {
                            let delta = i.checked_mul(stride).ok_or_else(|| refused("an overflowing array offset"))?;
                            let off = p.off.checked_add_unsigned(delta).ok_or_else(|| refused("an overflowing array offset"))?;
                            let offset = p.offset.checked_add(delta).ok_or_else(outside)?;
                            enqueue(&mut stack, Part { ty: e, ptr: p.ptr, off, allocation: p.allocation, offset, tbi: false })?;
                        }
                    }
                    Fields::Struct { .. } | Fields::Primitive => {
                        let Fields::Struct { len, .. } = layouts.get(vid).fields else { continue };
                        charge_parts(&mut remaining, u64::from(len), p.ty)?;
                        for i in (0..len).rev() {
                            // A byte load at the rounded offset would include neighbouring bits.
                            if let Some(span) = layouts.field_bit_layout(vid, i) {
                                if span.bit_offset % 8 != 0 || !matches!(span.bit_width, 8 | 16 | 32 | 64) {
                                    return Err(refused("a bit-packed field requiring bit extraction"));
                                }
                            }
                            let fo = layouts.field_offset(vid, i).ok_or(refused("a field the layout lacks"))?;
                            let index = host_size(first + u64::from(i))?;
                            let ft = *parts.get(index).ok_or(refused("a field type the layout lacks"))?;
                            let off = p.off.checked_add_unsigned(fo).ok_or_else(|| refused("an overflowing field offset"))?;
                            let offset = p.offset.checked_add(fo).ok_or_else(outside)?;
                            enqueue(&mut stack, Part { ty: ft, ptr: p.ptr, off, allocation: p.allocation, offset, tbi })?;
                        }
                    }
                    Fields::Union { .. } => return Err(refused("a union (which field is live is not in the layout)")),
                }
            }
            PNode::Str | PNode::Never | PNode::Slice(_) | PNode::Pat(..) | PNode::FnDef(..)
            | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
            | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
            | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..)
            | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) => return Err(refused("this kind of type")),
        }
    }
    b.ret(&[]);
    let func = b.finish_verified().map_err(ReadBackError::Build)?;
    if !cfg!(target_arch = "aarch64") {
        return Err(ReadBackError::NotArm64Host);
    }
    let isa = Isa {
        arch: Arch::Arm64,
        lse: cfg!(target_os = "macos"),
        os: if cfg!(target_os = "macos") { Os::MacOs } else { Os::Linux },
    };
    let (emitted, _, _) =
        emit_opt_record_measured(func.verified(), &ReadBackNames, &RoutinePlaces::NONE, isa, &[], cx.scratch)
            .map_err(ReadBackError::Emit)?;
    if !emitted.relocs.is_empty() || !emitted.words.is_empty() || !emitted.relro.is_empty() {
        return Err(ReadBackError::Record { why: "a read-back function with parts to place (it calls nothing)" });
    }
    let exec = Executable::written(emitted.code.len(), 0, |o, _| o.copy_from_slice(&emitted.code))
        .map_err(ReadBackError::Map)?;
    let mut got: Vec<u64, A> = Vec::new_in(alloc);
    got.resize(host_size(u64::from(leaves))?, 0);
    #[expect(unsafe_code, reason = "invoke the read-back entry with its checked buffers")]
    // SAFETY: the verified, relocation-free entry has the C signature set above.
    // The first allocation starts at zero for every alignment. The walk
    // bounds each load in its allocation and checks every followed relocation.
    // Each leaf writes one distinct word of `got`; both buffers and `exec` live
    // through this call.
    unsafe {
        let f: unsafe extern "C" fn(*const u8, *mut u64) = exec.as_fn();
        f(buf.as_ptr(), got.as_mut_ptr());
    }
    drop(words);
    Ok(got)
}

/// Where variant `index`'s fields start in `field_types`' list of a tagged enum: after the
/// fields of the variants before it.
fn variant_first<A: Allocator + Clone>(layouts: &Layouts<A>, id: crate::layout::LayoutId, index: u32) -> u64 {
    // At most u32::MAX variants, each with at most u32::MAX fields.
    let mut first = 0u64;
    for v in 0..index {
        if let Some(vid) = layouts.variant(id, v) {
            if let Fields::Struct { len, .. } = layouts.get(vid).fields {
                first += u64::from(len);
            }
        }
    }
    first
}

// The harness runs the arm64 code it emits.
#[cfg(all(test, target_arch = "aarch64"))]
mod tests;

#[cfg(test)]
#[test]
fn a_tag_cannot_select_an_uninhabited_zst_payload() {
    use alloc::alloc::Global;
    use blaze_own::Alloc;
    use blaze_typeck::AdtKind;
    use crate::layout::{IntRepr, ReprAttrs, tests::{F, G, World}};

    let mut world = World::default();
    let mut ground = G::new();
    let repr = ReprAttrs { int: Some(IntRepr::Unsigned(UintTy::U8)), ..ReprAttrs::RUST };
    let key = world.def(AdtKind::Enum, 0, &[&[], &[F::Leaf(PNode::Never)]], repr);
    let ty = ground.adt(key, &[]);
    let mut layouts = Layouts::new_in(Global);
    let mut cx = LayoutCx { ground: &mut ground.t, facts: &world, scratch: Alloc::global() };
    let record = DataRecord::literal(&[1], Global);
    assert!(matches!(read_back(ty, &record, &mut layouts, &mut cx),
        Err(ReadBackError::Refused { why: "a tag for an uninhabited variant", .. })));
}

#[cfg(test)]
#[test]
fn queued_parts_share_one_nonrefundable_budget_on_every_host() -> Result<(), ReadBackError> {
    let mut remaining = MAX_READ_PARTS;
    charge_parts(&mut remaining, 1, PTy(0))?;
    charge_parts(&mut remaining, MAX_READ_PARTS - 2, PTy(1))?;
    assert!(matches!(charge_parts(&mut remaining, 2, PTy(2)),
        Err(ReadBackError::Refused { ty: PTy(2), .. })));
    charge_parts(&mut remaining, 1, PTy(2))?;
    assert!(charge_parts(&mut remaining, 1, PTy(2)).is_err());
    assert!(charge_parts(&mut remaining, u64::MAX, PTy(2)).is_err());
    Ok(())
}
