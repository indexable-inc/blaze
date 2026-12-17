//! The reference evaluator's memory: one store of bytes for the whole run, every stack slot of
//! every frame an allocation in it, and pointers as provenance plus offset (docs/plan/design
//! /lir.md, "Memory, pointers and provenance": "`ptr` [is] the target's pointer, distinct from
//! its integer. This is what carries provenance"; "Bytes may be uninitialized and pointers carry
//! provenance, as in Rust's abstract machine").
//!
//! A slot is named by a run-wide id: a frame's slot `k` is the frame's base plus `k`, and a call
//! opens its callee's slots at the next free ids, which are never used again in the run. So
//! `Val::Ptr { slot, offset }` is the same pointer in every frame: a pointer passes into and out
//! of calls as any value does, and one into a returned call's slot names an id no allocation
//! holds any more, which an access refuses as undefined behaviour by name. A stack save consumes
//! a fresh id too, but names no allocation. Its provenance cannot come from `from_exposed`.
//!
//! Each byte is its value, whether it is initialized, and the provenance of the pointer whose
//! byte it is: each pointer fragment names the slot, the full offset and its place in the
//! pointer. A load takes them back only whole and in order. An
//! integer or float load of a pointer's bytes is refused (the evaluator gives a slot no address,
//! so it has no integer to give). `memcpy`, `memmove` and `memset` work on these bytes, so a copy
//! keeps provenance as Rust's typed and untyped copies do.
//!
//! A pointer of no provenance (`null`, `from_exposed`, a pointer loaded from bytes no pointer
//! wrote) has `slot == Val::NO_SLOT` and its address as `offset`. Nothing in a run is ever
//! exposed (`expose` of a slot's pointer is refused), so `from_exposed` has no provenance to
//! pick, and an access of a non-zero size through such a pointer is undefined behaviour (the
//! library's `with_exposed_provenance`: "If there is no previously 'exposed' provenance that
//! justifies the way the returned pointer will be used, the program has undefined behavior").
//!
//! Memory promises: an access's alignment is checked against its slot's; a load's `range`,
//! `nonnull` and pointee alignment (`!align`) are checked on the loaded value, each broken one
//! undefined behaviour by name; `noundef` asks what every scalar load already asks; an
//! `invariant` load is refused, since the evaluator does not check that memory never changes.
//!
//! The program's data and functions (eval/data.rs) are allocations too, placed once per run
//! with ids from the same count, their bytes before every stack slot's; no frame's return
//! closes them. A function's allocation has no bytes: an access through it is undefined.
//!

use core::{alloc::Allocator, ops::Range};

use super::{
    EvalError, Run, Val,
    data::{Data, Kind},
    promises,
};
use crate::{
    Flags, IntCond, Op, Ty, Value, View,
    arith::{compare, mask, sext},
    func::{MemAttrsRec, SlotId},
};

impl Val {
    /// The `slot` of a pointer with no provenance; its `offset` is then its address. No slot
    /// has this id.
    pub const NO_SLOT: u32 = u32::MAX;
}

/// Even two pointers to the same slot cannot have their bytes spliced:
/// adding the unknown base may carry across the splice.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Byte {
    Uninit,
    Plain(u8),
    Pointer { slot: u32, offset: i64, index: u8 },
}

pub(super) fn put_pointer(bytes: &mut [Byte], slot: u32, offset: i64) {
    for (index, byte) in (0u8..=u8::MAX).zip(bytes.iter_mut()) {
        *byte = Byte::Pointer { slot, offset, index };
    }
}

/// One allocation of a run: a stack slot of one frame, a datum or a function (eval/data.rs).
#[derive(Clone, Copy, Debug)]
pub(super) struct Alloc {
    pub(super) id: u32,
    /// First byte in `Memory::bytes`. The backing store is capped at 256 MiB.
    pub(super) start: u32,
    pub(super) size: u32,
    /// What it is: a datum is never dead and no frame's return closes it.
    pub(super) kind: Kind,
    /// The log2 of its alignment.
    pub(super) align: u8,
    pub(super) live: bool,
}

const _: () = assert!(core::mem::size_of::<Alloc>() == 24);

/// The slots of every frame of a run, the innermost frame's last, and the data and functions
/// the run placed (eval/data.rs), whose bytes come first.
pub(super) struct Memory<'s, A: Allocator> {
    pub(super) grant: blaze_own::Alloc<'s>,
    /// The stack slots, by id ascending.
    pub(super) allocs: crate::GuardedVec<'s, Alloc>,
    pub(super) bytes: crate::GuardedVec<'s, Byte>,
    /// The next run-wide provenance id. Never rewound, even on restore.
    pub(super) next: u32,
    /// Active (save id, frame base) pairs in issue order.
    saved_stacks: crate::GuardedVec<'s, (u32, u32)>,
    /// Public `Val::Ptr` arguments may name arbitrary ids. Never issue those ids.
    input_slots: crate::GuardedVec<'s, u32>,
    /// The data and functions placed.
    pub(super) data: Data<'s, A>,
}

impl<'s, A: Allocator + Clone> Memory<'s, A> {
    // Guest slot sizes can be arbitrary u32 values even for tiny verified bodies.
    // Bound the expanded representation across all active frames and data.
    pub(super) fn reserve_bytes(&mut self, additional: usize) -> Option<()> {
        const MAX_BYTES: usize = (256 * 1024 * 1024) / core::mem::size_of::<Byte>();
        let needed = self.bytes.len().checked_add(additional)?;
        if needed > MAX_BYTES {
            return None;
        }
        if needed > self.bytes.capacity() {
            let target = needed.max(self.bytes.capacity().saturating_mul(2)).min(MAX_BYTES);
            let additional_capacity = target - self.bytes.len();
            if self.bytes.try_reserve_exact(additional_capacity).is_err() {
                return None;
            }
        }
        Some(())
    }

    pub(super) fn new_in(alloc: A, grant: blaze_own::Alloc<'s>) -> Memory<'s, A> {
        Memory {
            grant,
            allocs: crate::guard_vec(blaze_own::cap::Vec::new(), grant),
            bytes: crate::guard_vec(blaze_own::cap::Vec::new(), grant),
            next: 1,
            saved_stacks: crate::guard_vec(blaze_own::cap::Vec::new(), grant),
            input_slots: crate::guard_vec(blaze_own::cap::Vec::new(), grant),
            data: Data::new_in(alloc, grant),
        }
    }

    pub(super) fn reserve_inputs(&mut self, inputs: &[Val]) -> Option<()> {
        for &input in inputs {
            if let Val::Ptr { slot, .. } = input {
                if slot != Val::NO_SLOT {
                    if self.input_slots.try_reserve(1).is_err() {
                        return None;
                    }
                    self.input_slots.push(slot);
                }
            }
        }
        self.input_slots.sort_unstable();
        Some(())
    }

    /// Frame-local slot numbers must be relative to a single base. Skip any
    /// interval containing an input id so no argument can alias a fresh allocation.
    pub(super) fn fresh_ids(&mut self, count: u32) -> Option<u32> {
        let mut base = self.next;
        let first = self.input_slots.partition_point(|&id| id < base);
        for &reserved in self.input_slots.get(first..)? {
            if reserved >= base.checked_add(count)? {
                break;
            }
            base = reserved.checked_add(1)?;
        }
        self.next = base.checked_add(count)?;
        Some(base)
    }

    /// Consuming an id puts even an empty callee's base above all caller saves.
    pub(super) fn stack_save(&mut self, base: u32) -> Option<Val> {
        if self.saved_stacks.try_reserve(1).is_err() {
            return None;
        }
        let id = self.fresh_ids(1)?;
        self.saved_stacks.push((id, base));
        Some(Val::Ptr { slot: id, offset: 0 })
    }

    pub(super) fn stack_restore(&mut self, base: u32, token: Val) -> Result<(), &'static str> {
        let Val::Ptr { slot, offset: 0 } = token else {
            return Err("`stack_restore` pointer did not come from `stack_save`");
        };
        if self.saved_stacks.binary_search(&(slot, base)).is_err() {
            return Err("`stack_restore` requires an active `stack_save` in the current frame");
        }
        // A save reserves its id, so the following id is its watermark.
        self.close(slot + 1);
        Ok(())
    }

    /// Opens the slots of a frame of `view`, live and uninitialized: the id of its slot 0, or
    /// `None` if provenance ids, target offsets or backing storage run out.
    pub(super) fn open(&mut self, view: View<'_>) -> Option<u32> {
        let Ok(count) = u32::try_from(view.slots.len()) else { return None };
        let mut total = 0usize;
        for slot in view.slots.iter() {
            if view.head.ptr_bits == 32 && slot.size > i32::MAX.unsigned_abs() {
                return None;
            }
            total = total.checked_add(crate::index(slot.size))?;
        }
        if self.reserve_bytes(total).is_none() || self.allocs.try_reserve(view.slots.len()).is_err() {
            return None;
        }
        let base = self.fresh_ids(count)?;
        let Ok(mut start) = u32::try_from(self.bytes.len()) else { return None };
        for (id, slot) in (base..self.next).zip(view.slots.iter()) {
            self.allocs.push(Alloc { id, start, size: slot.size, align: slot.align, live: true, kind: Kind::Stack });
            start += slot.size;
        }
        self.bytes.resize(crate::index(start), Byte::Uninit);
        Some(base)
    }

    /// Allocates one dynamic stack allocation (`Op::DynAlloca`) in the active frame, live and
    /// uninitialized, returning its run-wide slot id (automatically closed on frame return or
    /// matching `Op::StackRestore`).
    pub(super) fn dyn_alloc(&mut self, size: u32, align: u8) -> Option<u32> {
        let Ok(start) = u32::try_from(self.bytes.len()) else { return None };
        let end = start.checked_add(size)?;
        if self.reserve_bytes(crate::index(size)).is_none() || self.allocs.try_reserve(1).is_err() {
            return None;
        }
        let id = self.fresh_ids(1)?;
        self.allocs.push(Alloc { id, start, size, align, live: true, kind: Kind::Stack });
        self.bytes.resize(crate::index(end), Byte::Uninit);
        Some(id)
    }

    /// Discard slots and saves at or beyond a frame base or restore watermark.
    pub(super) fn close(&mut self, base: u32) {
        let kept = self.saved_stacks.partition_point(|&(id, _)| id < base);
        self.saved_stacks.truncate(kept);
        let first = self.allocs.partition_point(|it| it.id < base);
        if let Some(alloc) = self.allocs.get(first) {
            self.bytes.truncate(crate::index(alloc.start));
        }
        self.allocs.truncate(first);
    }

    /// The allocation `id` names: an open frame's slot, or a datum or function placed.
    pub(super) fn find(&self, id: u32) -> Option<Alloc> {
        if let Ok(at) = self.allocs.binary_search_by_key(&id, |it| it.id) {
            return self.allocs.get(at).copied();
        }
        match self.data.fixed.binary_search_by_key(&id, |it| it.id) {
            Ok(at) => self.data.fixed.get(at).copied(),
            Err(_) => None,
        }
    }
}

/// How an access ends: the bytes it touches, or the undefined behaviour it is.
type Access = Result<Range<usize>, &'static str>;

impl<A: Allocator + Clone> Run<'_, '_, A> {
    pub(super) fn refuse(&self, inst: usize, what: &'static str) -> EvalError {
        EvalError::Unsupported { inst, op: self.view.op(inst), what }
    }

    /// `offset` as an address of the target's width.
    fn address(&self, offset: i128) -> u128 {
        u128::from_ne_bytes(offset.to_ne_bytes()) & mask(self.view.head.ptr_bits)
    }

    /// The offset `ptr_add inbounds` of a pointer `offset` bytes into slot `slot` steps to by
    /// `by` bytes, by the slot's size and liveness (`promises::inbounds_step`); or the promise
    /// it breaks. A pointer of no provenance, or into a returned call's slot, takes only a zero
    /// step ("`self` must be derived from a pointer to some allocation").
    pub(super) fn inbounds(
        &self, inst: usize, slot: u32, offset: i128, by: i128,
    ) -> Result<Result<i128, &'static str>, EvalError> {
        Ok(match self.memory.find(slot) {
            Some(alloc) if by != 0 && matches!(alloc.kind, Kind::Func { .. }) => {
                Err("an `inbounds` step of a function pointer")
            }
            Some(alloc) => promises::inbounds_step(offset, by, i128::from(alloc.size), alloc.live),
            None if by == 0 => Ok(offset),
            None if slot == Val::NO_SLOT => Err("an `inbounds` step of a pointer with no provenance"),
            None if self.memory.input_slots.binary_search(&slot).is_ok() => {
                return Err(self.refuse(inst, "an `inbounds` step with unknown external bounds"));
            }
            None => Err("an `inbounds` step of a pointer into a returned call's slot"),
        })
    }

    /// `slot_live` or `slot_dead` of the running frame's slot `slot`: its bytes uninitialized.
    pub(super) fn restart(&mut self, inst: usize, slot: SlotId, live: bool) -> Result<(), EvalError> {
        let id = self.base + slot.0;
        let at = self.memory.allocs.binary_search_by_key(&id, |it| it.id);
        let Ok(at) = at else { return Err(self.refuse(inst, "a slot its frame did not open")) };
        let Some(alloc) = self.memory.allocs.get_mut(at) else {
            return Err(self.refuse(inst, "a missing frame allocation"));
        };
        alloc.live = live;
        let (start, size) = (crate::index(alloc.start), crate::index(alloc.size));
        let Some(bytes) = self.memory.bytes.get_mut(start..).and_then(|tail| tail.get_mut(..size)) else {
            return Err(self.refuse(inst, "a slot beyond the backing store"));
        };
        bytes.fill(Byte::Uninit);
        Ok(())
    }

    /// The bytes an access of `size` bytes at `ptr` plus `at`, which says it is aligned to
    /// `1 << align`, touches.
    pub(super) fn access(&self, inst: usize, ptr: Val, at: i128, size: u64, align: u8) -> Result<Access, EvalError> {
        let Val::Ptr { slot, offset } = ptr else {
            return Err(self.refuse(inst, "an access through a value that is not a pointer"));
        };
        let offset = if self.view.flags(inst).contains(Flags::INBOUNDS) {
            match self.inbounds(inst, slot, offset, at)? {
                Ok(result) => result,
                Err(why) => return Ok(Err(why)),
            }
        } else {
            sext(u128::from_ne_bytes(offset.wrapping_add(at).to_ne_bytes()), self.view.head.ptr_bits)
        };
        // Empty bulk operations touch no allocation. Alignment promises still
        // constrain the address, even when the range is empty.
        if size == 0 && align == 0 {
            return Ok(Ok(0..0));
        }
        if slot == Val::NO_SLOT {
            let address = self.address(offset);
            return Ok(match (address, size) {
                (0, 1..) => Err("an access through a null pointer"),
                (_, 0) if address.trailing_zeros() < u32::from(align) => Err("an access less aligned than it says"),
                (_, 0) => Ok(0..0),
                (_, 1..) => Err("an access through a pointer with no provenance"),
            });
        }
        let Some(alloc) = self.memory.find(slot) else {
            if size == 0 {
                return Err(self.refuse(inst, "an alignment promise on a pointer of unknown address"));
            }
            if self.memory.input_slots.binary_search(&slot).is_ok() {
                return Err(self.refuse(inst, "an access to external memory absent from the run"));
            }
            return match (1..self.memory.next).contains(&slot) {
                true => Ok(Err("an access through a pointer to a returned call's slot")),
                false => Err(self.refuse(inst, "a pointer to no slot of the run")),
            };
        };
        if let Kind::Func { .. } = alloc.kind {
            if size == 0 {
                return Err(self.refuse(inst, "an alignment promise on a function pointer"));
            }
            return Ok(Err("an access through a function pointer"));
        }
        let size = i128::from(size);
        if size != 0 {
            if !alloc.live {
                return Ok(Err("an access to a dead slot"));
            }
            if offset < 0 || offset.checked_add(size).map_or(true, |end| end > i128::from(alloc.size)) {
                return Ok(Err("an access out of its slot"));
            }
        }
        if (u128::from_ne_bytes(offset.to_ne_bytes())).trailing_zeros() < u32::from(align.min(alloc.align)) {
            return Ok(Err("an access less aligned than it says"));
        }
        if align > alloc.align {
            return Err(self.refuse(inst, "an access requiring more alignment than the known base guarantees"));
        }
        if size == 0 {
            return Ok(Ok(0..0));
        }
        // All bulk operations, including copy_within, consume this checked span.
        let Ok(offset) = usize::try_from(offset) else {
            return Err(self.refuse(inst, "an offset beyond host address space"));
        };
        let Ok(size) = usize::try_from(size) else {
            return Err(self.refuse(inst, "a size beyond host address space"));
        };
        let first = crate::index(alloc.start).checked_add(offset)
            .ok_or_else(|| self.refuse(inst, "an access offset beyond host address space"))?;
        let end = first.checked_add(size)
            .filter(|&end| end <= self.memory.bytes.len())
            .ok_or_else(|| self.refuse(inst, "an access beyond the evaluator's backing store"))?;
        Ok(Ok(first..end))
    }

    /// The bytes of a load or store of `ty`: a scalar of whole bytes.
    fn scalar_bytes(&self, inst: usize, ty: Ty) -> Result<u64, EvalError> {
        if !ty.is_scalar() {
            return Err(self.refuse(inst, "an access of a vector or compound value"));
        }
        let bits = ty.bits(self.view.head.ptr_bits);
        if bits % 8 != 0 {
            return Err(self.refuse(inst, "an access of a width not of whole bytes"));
        }
        Ok(u64::from(bits / 8))
    }

    /// The alignment of a store or bulk operation and of a copy's source: one told no load's
    /// promise.
    fn plain_attrs(&self, inst: usize) -> Result<(u8, u8), EvalError> {
        match self.view.mem_attrs(inst) {
            None => Ok((0, 0)),
            Some(attrs) if attrs.range == 0 && attrs.pointee_align == 0 && attrs.bits == 0 => {
                Ok((attrs.align, attrs.src_align))
            }
            Some(_) => Err(self.refuse(inst, "a load's memory promise on another operation")),
        }
    }

    /// `load`: the scalar at its pointer plus its offset (lir.md: "A load reads the bytes there";
    /// "A load of uninitialized bytes as a scalar is UB in Rust and poison in LIR").
    pub(super) fn load(&self, inst: usize) -> Result<Result<Val, &'static str>, EvalError> {
        let mut o = self.view.operands(inst);
        let ptr = self.get(inst, o.value())?;
        let at = i128::from(o.offset());
        let ty = self.result_ty(inst)?;
        let width = ty.bits(self.view.head.ptr_bits);
        let size = self.scalar_bytes(inst, ty)?;
        let (align, range, pointee, bits) = match self.view.mem_attrs(inst) {
            None => (0, 0, 0, 0),
            Some(attrs) => (attrs.align, attrs.range, attrs.pointee_align, attrs.bits),
        };
        // Read-only data never changes, so an `invariant` load of it (a vtable's) keeps its
        // promise; elsewhere that the memory never changes is not checked.
        if bits & MemAttrsRec::INVARIANT != 0 && !self.read_only(ptr) {
            return Err(self.refuse(inst, "an `invariant` load of other than read-only data: that memory never changes is not checked"));
        }
        let span = match self.access(inst, ptr, at, size, align)? {
            Ok(it) => it,
            Err(why) => return Ok(Err(why)),
        };
        let bytes = self.memory.bytes.get(span)
            .ok_or_else(|| self.refuse(inst, "a load beyond the backing store"))?;
        if bytes.contains(&Byte::Uninit) {
            return Ok(Err("a load of uninitialized bytes"));
        }
        let loaded = if let Some(&Byte::Pointer { slot, offset, .. }) = bytes.first() {
            if !ty.is_ptr() {
                return Err(self.refuse(inst, "an integer or float load of a pointer's bytes: a slot has no address"));
            }
            let whole = (0u8..=u8::MAX).zip(bytes).all(|(index, &byte)| {
                byte == Byte::Pointer { slot, offset, index }
            });
            if !whole {
                return Err(self.refuse(inst, "a pointer loaded from parts of pointers"));
            }
            Val::Ptr { slot, offset: i128::from(offset) }
        } else {
            let mut value = 0u128;
            for &byte in bytes.iter().rev() {
                let Byte::Plain(byte) = byte else {
                    let why = if ty.is_ptr() {
                        "a pointer loaded from parts of pointers"
                    } else {
                        "an integer or float load of a pointer's bytes: a slot has no address"
                    };
                    return Err(self.refuse(inst, why));
                };
                value = (value << 8) | u128::from(byte);
            }
            if ty.is_ptr() { Val::Ptr { slot: Val::NO_SLOT, offset: i128::from_ne_bytes(value.to_ne_bytes()) } } else { Val::Int(value) }
        };
        if range != 0 {
            let Some(rec) = self.view.range(range) else {
                return Err(self.refuse(inst, "a load's range that the function's ranges lack"));
            };
            let (true, Val::Int(value)) = (ty.is_int(), loaded) else {
                return Err(self.refuse(inst, "a range on a load not of an integer"));
            };
            // `start..=end`, wrapping past the type's maximum when `start > end` (`RangeRec`).
            let span = rec.end.wrapping_sub(rec.start) & mask(width);
            if value.wrapping_sub(rec.start) & mask(width) > span {
                return Ok(Err("a load outside its promised range"));
            }
        }
        if bits & MemAttrsRec::NONNULL != 0 || pointee != 0 {
            let Val::Ptr { slot, offset } = loaded else {
                return Err(self.refuse(inst, "a pointer's promise on a load not of a pointer"));
            };
            let (address, align) = if slot == Val::NO_SLOT {
                (self.address(offset), u8::MAX)
            } else {
                match self.memory.find(slot) {
                    Some(alloc) if pointee != 0 && matches!(alloc.kind, Kind::Func { .. }) => {
                        return Err(self.refuse(inst, "a pointee alignment promised of a function pointer"));
                    }
                    Some(alloc) if bits & MemAttrsRec::NONNULL != 0 && !(0..=i128::from(alloc.size)).contains(&offset) => {
                        return Err(self.refuse(inst, "a nonnull promise on a pointer outside its allocation"));
                    }
                    Some(alloc) => (u128::from_ne_bytes(offset.to_ne_bytes()), alloc.align),
                    None => return Err(self.refuse(inst, "a pointer's promise on a pointer to a returned call's slot")),
                }
            };
            if bits & MemAttrsRec::NONNULL != 0 && slot == Val::NO_SLOT && address == 0 {
                return Ok(Err("a null pointer loaded where `nonnull` promised none"));
            }
            if address.trailing_zeros() < u32::from(pointee.min(align)) {
                return Ok(Err("a pointer loaded less aligned than `!align` promised"));
            }
            if pointee > align {
                return Err(self.refuse(inst, "a pointee alignment beyond the known base alignment"));
            }
        }
        Ok(Ok(loaded))
    }

    /// `store`: the value's bytes at its pointer plus its offset, a pointer's with its
    /// provenance, `uninit`'s uninitialized.
    pub(super) fn store(&mut self, inst: usize) -> Result<Result<(), &'static str>, EvalError> {
        let mut o = self.view.operands(inst);
        let stored = o.value();
        let ptr = self.get(inst, o.value())?;
        let at = i128::from(o.offset());
        let size = self.scalar_bytes(inst, self.view.ty(stored))?;
        let (align, _) = self.plain_attrs(inst)?;
        let value = self.get(inst, stored)?;
        let span = match self.access(inst, ptr, at, size, align)? {
            Ok(it) => it,
            Err(why) => return Ok(Err(why)),
        };
        if self.read_only(ptr) {
            return Ok(Err("a write to read-only data"));
        }
        let Some(bytes) = self.memory.bytes.get_mut(span) else {
            return Err(self.refuse(inst, "a store beyond the backing store"));
        };
        let bits = match value {
            Val::Int(bits) => bits,
            Val::Ptr { slot: Val::NO_SLOT, offset } => u128::from_ne_bytes(offset.to_ne_bytes()),
            Val::Ptr { slot, offset } => {
                let Ok(offset) = i64::try_from(offset) else {
                    return Err(self.refuse(inst, "a pointer offset beyond i64"));
                };
                put_pointer(bytes, slot, offset);
                return Ok(Ok(()));
            }
            Val::Uninit => {
                bytes.fill(Byte::Uninit);
                return Ok(Ok(()));
            }
            Val::Pair(..) | Val::Tuple { .. } => return Err(self.refuse(inst, "a store of a compound value")),
        };
        for (byte, octet) in bytes.iter_mut().zip(bits.to_le_bytes()) {
            *byte = Byte::Plain(octet);
        }
        Ok(Ok(()))
    }

    /// `memcpy`, `memmove` or `memset` (lir.md's operations: "The destination, the source and the
    /// length"; "The destination, the byte (`i8`) and the length"). Bytes keep their provenance.
    pub(super) fn bulk(&mut self, inst: usize, op: Op) -> Result<Result<(), &'static str>, EvalError> {
        let mut o = self.view.operands(inst);
        let (dst, src, len) = (o.value(), o.value(), o.value());
        let dst = self.get(inst, dst)?;
        let (len, _) = self.int(inst, len)?;
        let (align, src_align) = self.plain_attrs(inst)?;
        let Ok(len) = u64::try_from(len) else { return Ok(Err("an access out of its slot")) };
        let to = match self.access(inst, dst, 0, len, align)? {
            Ok(it) => it,
            Err(why) => return Ok(Err(why)),
        };
        if len != 0 && self.read_only(dst) {
            return Ok(Err("a write to read-only data"));
        }
        if op == Op::Memset {
            let (byte, _) = self.int(inst, src)?;
            let Some(bytes) = self.memory.bytes.get_mut(to) else {
                return Err(self.refuse(inst, "a memset beyond the backing store"));
            };
            let [low, ..] = byte.to_le_bytes();
            bytes.fill(Byte::Plain(low));
            return Ok(Ok(()));
        }
        let src = self.get(inst, src)?;
        let from = match self.access(inst, src, 0, len, src_align)? {
            Ok(it) => it,
            Err(why) => return Ok(Err(why)),
        };
        if op == Op::Memcpy && from.start < to.end && to.start < from.end {
            return Ok(Err("a `memcpy` of overlapping bytes"));
        }
        self.memory.bytes.copy_within(from, to.start);
        Ok(Ok(()))
    }

    /// `memcmp`: -1, 0 or 1 as the first differing byte of `a` is below or above `b`'s (LIR: "an
    /// `i32` below, equal to or above 0": machine code may give another value of the same sign).
    pub(super) fn memcmp(&self, inst: usize) -> Result<Result<Val, &'static str>, EvalError> {
        let mut o = self.view.operands(inst);
        let (a, b, len) = (o.value(), o.value(), o.value());
        let (a, b) = (self.get(inst, a)?, self.get(inst, b)?);
        let (len, _) = self.int(inst, len)?;
        let (align, src_align) = self.plain_attrs(inst)?;
        let Ok(len) = u64::try_from(len) else { return Ok(Err("an access out of its slot")) };
        let a = match self.access(inst, a, 0, len, align)? {
            Ok(it) => it,
            Err(why) => return Ok(Err(why)),
        };
        let b = match self.access(inst, b, 0, len, src_align)? {
            Ok(it) => it,
            Err(why) => return Ok(Err(why)),
        };
        let (Some(a), Some(b)) = (self.memory.bytes.get(a), self.memory.bytes.get(b)) else {
            return Err(self.refuse(inst, "a memcmp beyond the backing store"));
        };
        let mut order = core::cmp::Ordering::Equal;
        for (&left, &right) in a.iter().zip(b) {
            if left == Byte::Uninit || right == Byte::Uninit {
                return Ok(Err("a `memcmp` of uninitialized bytes"));
            }
            let (Byte::Plain(x), Byte::Plain(y)) = (left, right) else {
                return Err(self.refuse(inst, "a `memcmp` of a pointer's bytes: a slot has no address"));
            };
            if order.is_eq() {
                order = x.cmp(&y);
            }
        }
        Ok(Ok(Val::Int(match order {
            core::cmp::Ordering::Less => u128::from(u32::MAX),
            core::cmp::Ordering::Equal => 0,
            core::cmp::Ordering::Greater => 1,
        })))
    }

    /// `null`, `ptr_addr`, `expose`, `from_exposed` and `ptr_with_addr` (lir.md's table: `addr`,
    /// `expose_provenance`, `with_exposed_provenance`, `with_addr`).
    pub(super) fn pointer(&self, inst: usize, op: Op) -> Result<Val, EvalError> {
        let mut o = self.view.operands(inst);
        if op == Op::Null {
            return Ok(Val::Ptr { slot: Val::NO_SLOT, offset: 0 });
        }
        let first = o.value();
        if op == Op::FromExposed {
            let (address, _) = self.int(inst, first)?;
            return Ok(Val::Ptr { slot: Val::NO_SLOT, offset: i128::from_ne_bytes(address.to_ne_bytes()) });
        }
        let Val::Ptr { slot, offset } = self.get(inst, first)? else {
            return Err(self.refuse(inst, "a pointer operand that holds no pointer"));
        };
        if slot != Val::NO_SLOT {
            return Err(self.refuse(inst, "the address of a slot's pointer: a slot has no address"));
        }
        if op.pointer_derivation() == crate::op::PtrDerivation::WithAddr {
            let (address, _) = self.int(inst, o.value())?;
            return Ok(Val::Ptr { slot, offset: i128::from_ne_bytes(address.to_ne_bytes()) });
        }
        Ok(Val::Int(self.address(offset)))
    }

    /// `icmp` of two pointers. Addresses are known only for pointers of no provenance; two
    /// pointers into one slot, within it or one past its end, compare by offset; a pointer
    /// inside a slot is never null nor equal to one inside another slot (Rust's allocations are
    /// disjoint and never at address 0). Anything else needs addresses the evaluator does not
    /// give, and is refused.
    pub(super) fn ptr_compare(&self, inst: usize, cond: IntCond, a: Value, b: Value) -> Result<Val, EvalError> {
        let (Val::Ptr { slot: sa, offset: oa }, Val::Ptr { slot: sb, offset: ob }) =
            (self.get(inst, a)?, self.get(inst, b)?)
        else {
            return Err(self.refuse(inst, "a pointer comparison of a value that is not a pointer"));
        };
        if let Some(it) = self.func_compare(inst, cond, (sa, oa), (sb, ob)) {
            return it;
        }
        let width = self.view.head.ptr_bits;
        let equality = matches!(cond, IntCond::Eq | IntCond::Ne);
        let unsigned = matches!(cond, IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge);
        // The offset of a pointer inside its open slot, `end` allowing one past it.
        let inside = |slot: u32, offset: i128, end: bool| {
            self.memory.find(slot).filter(|_| slot != Val::NO_SLOT).is_some_and(|it| {
                offset >= 0 && (offset < i128::from(it.size) || (end && offset == i128::from(it.size)))
            })
        };
        let null = |slot: u32, offset: i128| slot == Val::NO_SLOT && self.address(offset) == 0;
        let (x, y) = if sa == sb && (sa == Val::NO_SLOT || equality) {
            (self.address(oa), self.address(ob))
        } else if sa == sb && unsigned && inside(sa, oa, true) && inside(sb, ob, true) {
            (u128::from_ne_bytes(oa.to_ne_bytes()), u128::from_ne_bytes(ob.to_ne_bytes()))
        } else if equality
            && ((null(sa, oa) && inside(sb, ob, true))
                || (null(sb, ob) && inside(sa, oa, true))
                || (inside(sa, oa, false) && inside(sb, ob, false)))
        {
            return Ok(Val::Int(u128::from(cond == IntCond::Ne)));
        } else {
            return Err(self.refuse(inst, "a comparison of pointers whose addresses a slot's lack decides"));
        };
        Ok(Val::Int(u128::from(compare(cond, x, y, width))))
    }
}
