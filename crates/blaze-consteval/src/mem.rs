//! Compile-time memory: allocations with provenance (consteval.md, "Values and memory").
//!
//! An address is an allocation and an offset ([`Pointer`]), never a number. Each allocation
//! keeps its bytes, which of them were written, and where pointers are stored in it (a pointer
//! slot holds its target-width little-endian offset and a relocation naming the allocation).
//! Reading bytes never written, outside the allocation, from an allocation that has ended, or
//! part of a pointer is a typed refusal; so is reading a pointer as an integer.
//!
//! The machine sets the target pointer width before allocating any memory.

use core::alloc::Allocator;

use blaze_build::InstanceKey;
use blaze_ids::bits::words_for;
use blaze_own::{Alloc, AllocFailure, DropWith, Erased, cap::Vec, replace_linear};
use blaze_typeck::{ItemKey, PTy};

use crate::arith::integer_overflow;
use crate::error::Refusal;
use crate::{PtrBytes, TargetLayout, host_count, host_index};

/// Default pointer width in bytes for standalone memory.
pub const PTR: u64 = PtrBytes::B8.bytes_u64();

/// An allocation of one evaluation, by its index.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AllocId(pub u32);

// The two highest IDs encode non-pointer words in the machine's packed places.
pub(crate) const INT_META: u32 = u32::MAX - 1;
pub(crate) const NO_ALLOC: u32 = u32::MAX;

/// An address: an allocation and an offset in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pointer {
    pub alloc: AllocId,
    pub offset: u64,
}

impl Pointer {
    /// Project forward within an allocation. Overflow stays out of bounds even
    /// on a subsequent projection: every allocation fits in `isize::MAX`.
    pub fn at(self, delta: u64) -> Pointer {
        Pointer { alloc: self.alloc, offset: self.offset.saturating_add(delta) }
    }
}

/// A scalar as memory holds it: integer bits (of the width the type says) or a pointer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scalar {
    Int(u128),
    Ptr(Pointer),
}

/// Where an allocation's memory came from: what it may become in the record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    /// A temporary, a literal or a value read from another constant's record: interned into
    /// this record as one of its own allocations if the value points to it.
    Data,
    /// A local binding of a frame: ends when its frame returns.
    Local,
    /// A static, by item: its bytes are read from its record when first used (`loaded`).
    Static(ItemKey),
    /// A fn instance (a fn pointer's target): no bytes.
    Fn(InstanceKey),
    /// A vtable (`&dyn Tr`'s second word): no bytes.
    Vtable(blaze_build::vtable::VtableKey),
}

/// One allocation: a region of the evaluation's heap.
pub struct Allocation {
    /// Where its bytes start in `Memory::heap`.
    start: u64,
    len: u64,
    pub align_log2: u8,
    pub(crate) mutable: bool,
    pub(crate) live: bool,
    pub origin: Origin,
    /// A static's bytes have been read from its record.
    pub(crate) loaded: bool,
    /// A `static mut`: its address may be taken (`&raw const` / `&raw mut`), while reading or
    /// writing it in a constant is refused with `Refusal::MutableStatic`.
    pub(crate) mut_static: bool,
    /// A loaded static can change at runtime. This invalidates a publication
    /// shortcut, but never grants interpreter writes.
    pub(crate) record_mutable: bool,
    /// A shared temporary with interior mutation permits exclusive references
    /// only within cells of this root type.
    pub(crate) shared_root: Option<PTy>,
    /// A borrow of a constant's root gets a fresh copy. Its children retain identity.
    pub(crate) decoded_root: bool,
}

impl Allocation {
    pub(crate) fn len(&self) -> u64 {
        self.len
    }
}

/// The memory of one evaluation, under a bound on live bytes. Every allocation's bytes are a
/// region of one heap, with one bit per heap byte for written or not. Regions are handed out
/// at the heap's end and given back in stack order: a dead region at the end is cut off, as
/// temporaries and locals die last made, first ended. An allocation's id is never reused, so a
/// pointer to an ended one stays `Dangling` whatever its region holds now.
///
/// One `Memory` serves every evaluation of a unit, kept with its code ([`crate::Codes`]):
/// [`Memory::reset`] empties it and keeps its vectors' room, so an evaluation grows nothing it
/// grew before.
pub struct Memory<A: Allocator + Clone> {
    layout: TargetLayout,
    pub(crate) allocs: Vec<Allocation>,
    /// Each allocation's pointer slots, sorted by offset, by id. The vectors outlive
    /// [`Memory::reset`] with their room, so storing a pointer allocates nothing once warm.
    relocs: Vec<Vec<(u64, AllocId)>>,
    heap: Vec<u8>,
    /// Logical end of the heap (`0..heap_len` is active); `heap.len()` is the high-water mark so
    /// recycled regions never zero-fill `heap` again (unwritten reads are guarded by `init`).
    heap_len: usize,
    /// One bit per heap byte: written or not.
    init: Vec<u64>,
    /// The allocations with a region, in heap order.
    regions: Vec<AllocId>,
    /// Pointer slots in transit (`copy`).
    scratch: Vec<(u64, AllocId)>,
    live_bytes: u64,
    limit: u64,
    // One allocator for the heap and all its tables. A handle borrows this
    // header only for the duration of a growth or teardown operation.
    alloc: Erased<A>,
}

impl<A: Allocator + Clone> Drop for Memory<A> {
    fn drop(&mut self) {
        let alloc = self.alloc.handle();
        replace_linear(&mut self.scratch, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.regions, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.init, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.heap, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.relocs, Vec::new()).drop_with_alloc_elems(alloc);
        replace_linear(&mut self.allocs, Vec::new()).drop_with(alloc);
    }
}

fn memory_failure(error: AllocFailure, limit: u64) -> Refusal<'static> {
    match error {
        AllocFailure::CapacityOverflow { .. } => Refusal::Unsupported { what: "constant memory exceeds host capacity" },
        AllocFailure::Refused { .. } => Refusal::MemoryLimit { limit },
    }
}

/// Both the alignment and extent must fit in the target's `isize`.
pub(crate) fn check_extent(layout: TargetLayout, size: u64, align_log2: u8) -> Result<(), Refusal<'static>> {
    let ptr_bits = layout.ptr_bits();
    if u32::from(align_log2) >= ptr_bits - 1 || size >= (1u64 << (ptr_bits - 1)) {
        return Err(Refusal::Malformed { what: "an alignment or extent outside the target address space" });
    }
    Ok(())
}

fn heap_index(offset: u64) -> Result<usize, Refusal<'static>> {
    usize::try_from(offset).map_err(integer_overflow(Refusal::Malformed { what: "heap offset outside host range" }))
}

const BAD_HEAP: Refusal<'static> = Refusal::Malformed { what: "heap range" };
const BAD_MASK: Refusal<'static> = Refusal::Malformed { what: "initialization mask range" };
const BAD_RELOC: Refusal<'static> = Refusal::Malformed { what: "relocation range" };

impl<A: Allocator + Clone> Memory<A> {
    /// An empty memory holding at most `limit` live bytes, its vectors in `alloc`.
    pub fn new_in(limit: u64, alloc: A) -> Memory<A> {
        Self::new_for_layout_in(limit, TargetLayout::new(PtrBytes::B8), alloc)
    }

    /// An empty memory whose pointer slots use the target width.
    pub fn new_for_layout_in(limit: u64, layout: TargetLayout, alloc: A) -> Memory<A> {
        Memory {
            layout,
            allocs: Vec::new(),
            relocs: Vec::new(),
            heap: Vec::new(),
            heap_len: 0,
            init: Vec::new(),
            regions: Vec::new(),
            scratch: Vec::new(),
            live_bytes: 0,
            limit,
            alloc: Erased::new(alloc),
        }
    }

    pub const fn target_layout(&self) -> TargetLayout {
        self.layout
    }

    /// Select the layout for a fresh evaluation, before any allocations.
    pub(crate) fn set_target_layout(&mut self, layout: TargetLayout) {
        self.layout = layout;
    }

    /// The machine's persistent columns share the heap lifetime and allocator.
    pub(crate) fn storage(&self) -> Alloc<'_> {
        self.alloc.handle()
    }

    /// Empty, for a new evaluation under `limit`: no allocation is live and none is known.
    pub(crate) fn reset(&mut self, limit: u64) {
        let used = self.allocs.len().min(self.relocs.len());
        for r in self.relocs.iter_mut().take(used) {
            r.clear();
        }
        self.allocs.clear();
        self.heap_len = 0;
        self.regions.clear();
        self.scratch.clear();
        self.live_bytes = 0;
        self.limit = limit;
    }

    /// The live bytes now: what the bound is held against.
    pub fn live_bytes(&self) -> u64 {
        self.live_bytes
    }

    #[inline]
    fn is_init(&self, i: u64) -> bool {
        let Ok(w) = heap_index(i / 64) else { return false };
        self.init.get(w).is_some_and(|w| w >> (i % 64) & 1 == 1)
    }

    /// Whether every heap byte of `from..to` is written: single-word fast path, then word by word.
    #[inline]
    fn all_init(&self, from: u64, to: u64) -> bool {
        if from == to {
            return true;
        }
        let Ok(w0) = heap_index(from / 64) else { return false };
        let b0 = from % 64;
        let n = to - from;
        if b0 + n <= 64 {
            let m = if n == 64 { u64::MAX } else { ((1u64 << n) - 1) << b0 };
            return self.init.get(w0).is_some_and(|&x| x & m == m);
        }
        self.all_init_slow(from, to)
    }

    fn all_init_slow(&self, from: u64, to: u64) -> bool {
        let mut i = from;
        while i < to {
            let Ok(w) = heap_index(i / 64) else { return false };
            let b = i % 64;
            let n = (64 - b).min(to - i);
            let m = if n == 64 { u64::MAX } else { ((1u64 << n) - 1) << b };
            if self.init.get(w).map_or(true, |&x| x & m != m) {
                return false;
            }
            i += n;
        }
        true
    }

    /// Bit zero belongs to byte zero of the allocation, regardless of its heap position.
    /// Called after `bytes` has checked that this is a live allocation.
    pub(crate) fn init_mask<B: Allocator>(&self, id: AllocId, alloc: B) -> Result<blaze_own::Vec<u64, B>, Refusal<'static>> {
        let a = self.get(id)?;
        let words = words_for(heap_index(a.len)?);
        let mut mask = blaze_own::Vec::try_with_capacity_in(words, alloc)
            .map_err(|error| memory_failure(error, self.limit))?;
        mask.resize(words, 0u64);
        copy_init_bits(&self.init, a.start, &mut mask, 0, a.len)?;
        Ok(mask)
    }

    /// Zeroes unwritten bytes in a copy of a live allocation or its prefix.
    pub fn zero_unwritten(&self, id: AllocId, out: &mut [u8]) -> Result<(), Refusal<'static>> {
        let len = host_count(out.len());
        let a = self.checked(Pointer { alloc: id, offset: 0 }, len)?;
        let end = a.start.checked_add(len).ok_or(BAD_HEAP)?;
        if self.all_init(a.start, end) {
            return Ok(());
        }
        // A word of written-bits at a time; only a word with a gap is looked at bit by bit.
        let mut k = 0u64;
        while k < len {
            let i = a.start + k;
            let w = heap_index(i / 64)?;
            let bit = i % 64;
            let n = (64 - bit).min(len - k);
            let m = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
            let word = self.init.get(w).copied().ok_or(BAD_MASK)? >> bit;
            if word & m != m {
                for j in 0..n {
                    if word >> j & 1 == 0 {
                        let index = heap_index(k + j)?;
                        *out.get_mut(index).ok_or(BAD_HEAP)? = 0;
                    }
                }
            }
            k += n;
        }
        Ok(())
    }

    /// Marks heap bytes `from..to` written (`on`) or not.
    #[inline]
    fn set_init(&mut self, from: u64, to: u64, on: bool) -> Result<(), Refusal<'static>> {
        let mut i = from;
        while i < to {
            let word = self.init.get_mut(heap_index(i / 64)?).ok_or(BAD_MASK)?;
            let b = i % 64;
            let n = (64 - b).min(to - i);
            let m = if n == 64 { u64::MAX } else { ((1u64 << n) - 1) << b };
            if on {
                *word |= m;
            } else {
                *word &= !m;
            }
            i += n;
        }
        Ok(())
    }

    /// A fresh region of `size` bytes at the heap's logical end, none written.
    /// Thus every checked subrange fits usize and has a corresponding init
    /// word. Live regions are disjoint, so their total also fits the heap.
    fn region(&mut self, size: u64) -> Result<u64, Refusal<'static>> {
        let limit = self.limit;
        let live = self.live_bytes.checked_add(size).filter(|&n| n <= limit)
            .ok_or(Refusal::MemoryLimit { limit })?;
        let start = host_count(self.heap_len);
        let end = start.checked_add(size).filter(|&n| n <= host_count(usize::MAX >> 1))
            .ok_or(Refusal::MemoryLimit { limit })?;
        let end = heap_index(end)?;
        let words = words_for(end);
        if end > self.heap.len() {
            with alloc = self.alloc.handle() {
                self.heap.try_reserve(end - self.heap.len()).map_err(|error| memory_failure(error, limit))?;
                self.init.try_resize(words, 0u64).map_err(|error| memory_failure(error, limit))?;
                self.heap.resize(end, 0u8);
            }
        }
        self.set_init(start, host_count(end), false)?;
        self.heap_len = end;
        self.live_bytes = live;
        Ok(start)
    }

    /// A new allocation of `size` bytes, none written.
    pub fn allocate(&mut self, size: u64, align_log2: u8, mutable: bool, origin: Origin) -> Result<AllocId, Refusal<'static>> {
        check_extent(self.layout, size, align_log2)?;
        if self.allocs.len() >= host_index(INT_META) {
            return Err(Refusal::MemoryLimit { limit: self.limit });
        }
        let limit = self.limit;
        with alloc = self.alloc.handle() {
            self.allocs.try_reserve(1).map_err(|error| memory_failure(error, limit))?;
            self.regions.try_reserve(1).map_err(|error| memory_failure(error, limit))?;
            if self.relocs.len() == self.allocs.len() {
                self.relocs.try_reserve(1).map_err(|error| memory_failure(error, limit))?;
            }
        }
        let id = AllocId(u32::try_from(self.allocs.len()).map_err(integer_overflow(Refusal::MemoryLimit { limit }))?);
        let start = self.region(size)?;
        with alloc = self.alloc.handle() {
            self.allocs.push(Allocation {
                start, len: size, align_log2, mutable, live: true, origin, loaded: true,
                mut_static: false, record_mutable: false, shared_root: None, decoded_root: false,
            });
            if self.relocs.len() < self.allocs.len() {
                self.relocs.push(Vec::new());
            }
            self.regions.push(id);
        }
        Ok(id)
    }

    /// Ends an allocation: later uses of a pointer into it are `Dangling`. Dead regions at the
    /// heap's end go back to it without shrinking or zeroing the backing buffer.
    pub fn kill(&mut self, id: AllocId) {
        if let Some(a) = self.allocs.get_mut(host_index(id.0)) {
            if a.live {
                self.live_bytes = self.live_bytes.saturating_sub(a.len);
                a.live = false;
                if let Some(r) = self.relocs.get_mut(host_index(id.0)) {
                    r.clear();
                }
            }
        }
        while let Some(&top) = self.regions.last() {
            let Ok(a) = self.get(top) else { break };
            if a.live {
                break;
            }
            let Ok(start) = heap_index(a.start) else { break };
            self.heap_len = start;
            self.regions.pop();
        }
    }

    /// The pointer slots of allocation `id`, sorted by offset.
    pub fn relocs(&self, id: AllocId) -> Result<&[(u64, AllocId)], Refusal<'static>> {
        // The backing vectors survive reset, but their previous IDs do not.
        self.get(id)?;
        self.relocs.get(host_index(id.0)).map(|r| r.as_slice()).ok_or(Refusal::Malformed { what: "a pointer to no allocation" })
    }

    /// The bytes of a live allocation.
    pub fn bytes(&self, id: AllocId) -> Result<&[u8], Refusal<'static>> {
        let a = self.get(id)?;
        if !a.live {
            return Err(Refusal::Dangling);
        }
        self.heap.get(heap_index(a.start)?..heap_index(a.start + a.len)?).ok_or(BAD_HEAP)
    }

    /// Allocation `id`, live or ended.
    pub fn get(&self, id: AllocId) -> Result<&Allocation,Refusal<'static>> {
        self.allocs.get(host_index(id.0)).ok_or(Refusal::Malformed { what: "a pointer to no allocation" })
    }

    pub(crate) fn get_mut(&mut self, id: AllocId) -> Result<&mut Allocation,Refusal<'static>> {
        self.allocs.get_mut(host_index(id.0)).ok_or(Refusal::Malformed { what: "a pointer to no allocation" })
    }

    /// The allocation `p` points into, checked live and holding `size` bytes at its offset.
    fn checked(&self, p: Pointer, size: u64) -> Result<&Allocation,Refusal<'static>> {
        let a = self.get(p.alloc)?;
        if !a.live {
            return Err(Refusal::Dangling);
        }
        if p.offset.checked_add(size).map_or(true, |end| end > a.len()) {
            return Err(Refusal::OutOfBounds { offset: p.offset, size, len: a.len() });
        }
        Ok(a)
    }

    /// Checks that `size` bytes at `p` may be read (the offset is in bounds of a live allocation).
    pub(crate) fn check_access(&self, p: Pointer, size: u64) -> Result<(), Refusal<'static>> {
        self.checked(p, size).map(|_| ())
    }

    /// Reads a scalar of `size` bytes at `p`. A pointer slot read whole is a pointer.
    pub fn read(&self, p: Pointer, size: u64) -> Result<Scalar, Refusal<'static>> {
        let a = self.checked(p, size)?;
        if size > 16 {
            return Err(Refusal::Malformed { what: "scalar read wider than 128 bits" });
        }
        if size == 0 {
            return Ok(Scalar::Int(0));
        }
        let end = p.offset + size;
        if !self.all_init(a.start + p.offset, a.start + end) {
            let first = (p.offset..end).find(|&i| !self.is_init(a.start + i)).unwrap_or(p.offset);
            return Err(Refusal::Uninit { offset: first });
        }
        let r = self.relocs.get(host_index(p.alloc.0)).ok_or(BAD_RELOC)?;
        let mut ptr = None;
        if !r.is_empty() {
            let width = self.layout.ptr_bytes.bytes_u64();
            let lo = r.partition_point(|&(at, _)| at.saturating_add(width) <= p.offset);
            if let Some(&(at, target)) = r.get(lo) {
                if at < end {
                    if at == p.offset && size == width && r.get(lo + 1).map_or(true, |&(at2, _)| at2 >= end) {
                        ptr = Some(target);
                    } else {
                        return Err(Refusal::PartialPointer { offset: at });
                    }
                }
            }
        }
        let s = self.heap.get(heap_index(a.start + p.offset)?..heap_index(a.start + end)?).ok_or(BAD_HEAP)?;
        let mut bytes = [0u8; 16];
        bytes.get_mut(..s.len()).ok_or(BAD_HEAP)?.copy_from_slice(s);
        let bits = u128::from_le_bytes(bytes);
        Ok(match ptr {
            // Relocations cover one target pointer, at most eight bytes.
            Some(alloc) => Scalar::Ptr(Pointer { alloc, offset: u64::try_from(bits).map_err(integer_overflow(BAD_RELOC))? }),
            None => Scalar::Int(bits),
        })
    }

    /// Reads `size` initialized, provenance-free bytes at `p` directly as a slice (zero copy).
    pub fn read_bytes(&self, p: Pointer, size: u64) -> Result<&[u8], Refusal<'static>> {
        let a = self.checked(p, size)?;
        if size == 0 {
            return Ok(&[]);
        }
        let end = p.offset + size;
        if !self.all_init(a.start + p.offset, a.start + end) {
            let first = (p.offset..end).find(|&i| !self.is_init(a.start + i)).unwrap_or(p.offset);
            return Err(Refusal::Uninit { offset: first });
        }
        let r = self.relocs.get(host_index(p.alloc.0)).ok_or(BAD_RELOC)?;
        if !r.is_empty() {
            let width = self.layout.ptr_bytes.bytes_u64();
            let lo = r.partition_point(|&(at, _)| at.saturating_add(width) <= p.offset);
            if let Some(&(at, _)) = r.get(lo) {
                if at < end {
                    return Err(Refusal::PartialPointer { offset: at });
                }
            }
        }
        self.heap.get(heap_index(a.start + p.offset)?..heap_index(a.start + end)?).ok_or(BAD_HEAP)
    }

    /// The start of a writable allocation's region, `size` bytes at `p` checked.
    fn writable(&self, p: Pointer, size: u64) -> Result<u64, Refusal<'static>> {
        let a = self.checked(p, size)?;
        if !a.mutable {
            return Err(Refusal::WriteToImmutable);
        }
        Ok(a.start)
    }

    /// Reserve the replacement slots before mutating bytes or provenance.
    fn prepare_relocs(&mut self, p: Pointer, end: u64, incoming: usize) -> Result<(usize, usize), Refusal<'static>> {
        let limit = self.limit;
        let r = self.relocs.get_mut(host_index(p.alloc.0)).ok_or(BAD_RELOC)?;
        if p.offset == end {
            return Ok((0, 0));
        }
        let width = self.layout.ptr_bytes.bytes_u64();
        let lo = r.partition_point(|&(at, _)| at.saturating_add(width) <= p.offset);
        let hi = lo + r.get(lo..).ok_or(BAD_RELOC)?.partition_point(|&(at, _)| at < end);
        if incoming > hi - lo {
            with alloc = self.alloc.handle() {
                r.try_reserve(incoming - (hi - lo))
                    .map_err(|error| memory_failure(error, limit))?;
            }
        }
        Ok((lo, hi))
    }

    /// Fragments of overwritten pointers must not become initialized integers.
    /// Only the outermost ends can leave fragments in sorted, fixed-width slots.
    fn deinit_clobbered_reloc_fragments(&mut self, p: Pointer, end: u64, lo: usize, hi: usize) -> Result<(), Refusal<'static>> {
        if lo < hi {
            let r = self.relocs.get(host_index(p.alloc.0)).ok_or(BAD_RELOC)?;
            let a = self.get(p.alloc)?;
            let start = a.start;
            let first = r.get(lo).ok_or(BAD_RELOC)?.0;
            let width = self.layout.ptr_bytes.bytes_u64();
            let last_end = r.get(hi - 1).ok_or(BAD_RELOC)?.0.saturating_add(width).min(a.len);
            if first < p.offset {
                self.set_init(start + first, start + p.offset, false)?;
            }
            if end < last_end {
                self.set_init(start + end, start + last_end, false)?;
            }
        }
        Ok(())
    }

    /// Writes scalar `v` in `size` bytes at `p`.
    pub fn write(&mut self, p: Pointer, size: u64, v: Scalar) -> Result<(), Refusal<'static>> {
        let start = self.writable(p, size)?;
        if size > 16 {
            return Err(Refusal::Malformed { what: "scalar write wider than 128 bits" });
        }
        let bits = match v {
            Scalar::Int(b) => b,
            Scalar::Ptr(q) => {
                if size != self.layout.ptr_bytes.bytes_u64() {
                    return Err(Refusal::PointerAsInt);
                }
                if self.layout.ptr_bytes == PtrBytes::B4 && q.offset > u64::from(u32::MAX) {
                    return Err(Refusal::Malformed { what: "pointer offset outside target width" });
                }
                self.get(q.alloc)?;
                u128::from(q.offset)
            }
        };
        let end = p.offset + size;
        let (lo, hi) = self.prepare_relocs(p, end, usize::from(matches!(v, Scalar::Ptr(_))))?;
        self.deinit_clobbered_reloc_fragments(p, end, lo, hi)?;
        let r = self.relocs.get_mut(host_index(p.alloc.0)).ok_or(BAD_RELOC)?;
        with alloc = self.alloc.handle() {
            match v {
                Scalar::Int(_) => splice_relocs_shifted(r, lo, hi, &[], p.offset)?,
                Scalar::Ptr(q) if lo + 1 == hi => {
                    *r.get_mut(lo).ok_or(BAD_RELOC)? = (p.offset, q.alloc);
                }
                Scalar::Ptr(q) => splice_relocs_shifted(r, lo, hi, &[(0, q.alloc)], p.offset)?,
            }
        }
        let dst = self.heap.get_mut(heap_index(start + p.offset)?..heap_index(start + end)?).ok_or(BAD_HEAP)?;
        let bytes = bits.to_le_bytes();
        dst.copy_from_slice(bytes.get(..dst.len()).ok_or(BAD_HEAP)?);
        self.set_init(start + p.offset, start + end, true)?;
        Ok(())
    }

    /// Marks `size` bytes at `p` never written and drops the pointers in them: a later read is
    /// `Uninit` (MIR's `Deinit`).
    pub fn deinit(&mut self, p: Pointer, size: u64) -> Result<(), Refusal<'static>> {
        if size == 0 {
            return self.check_access(p, 0);
        }
        let start = self.writable(p, size)?;
        let end = p.offset + size;
        let (lo, hi) = self.prepare_relocs(p, end, 0)?;
        self.deinit_clobbered_reloc_fragments(p, end, lo, hi)?;
        let r = self.relocs.get_mut(host_index(p.alloc.0)).ok_or(BAD_RELOC)?;
        with alloc = self.alloc.handle() { splice_relocs_shifted(r, lo, hi, &[], p.offset)?; }
        self.set_init(start + p.offset, start + end, false)?;
        Ok(())
    }

    /// Fills `size` bytes at `p` with `byte`, marking them initialized and clearing relocations
    /// in the range (`intrinsics::write_bytes`).
    pub fn memset(&mut self, p: Pointer, size: u64, byte: u8) -> Result<(), Refusal<'static>> {
        if size == 0 {
            return self.check_access(p, 0);
        }
        let start = self.writable(p, size)?;
        let end = p.offset + size;
        let alloc_ix = host_index(p.alloc.0);
        let (lo, hi) = self.prepare_relocs(p, end, 0)?;
        self.deinit_clobbered_reloc_fragments(p, end, lo, hi)?;
        let r = self.relocs.get_mut(alloc_ix).ok_or(Refusal::Malformed { what: "allocation index" })?;
        with alloc = self.alloc.handle() { splice_relocs_shifted(r, lo, hi, &[], p.offset)?; }
        let lo = heap_index(start + p.offset)?;
        let hi = heap_index(start + end)?;
        let dst = self.heap.get_mut(lo..hi).ok_or(Refusal::Malformed { what: "heap range" })?;
        dst.fill(byte);
        self.set_init(start + p.offset, start + end, true)?;
        Ok(())
    }

    /// Copies `size` bytes from `src` to `dst`, with which were written and the pointers in them.
    pub fn copy(&mut self, src: Pointer, dst: Pointer, size: u64) -> Result<(), Refusal<'static>> {
        if size == 0 {
            self.check_access(src, 0)?;
            return self.check_access(dst, 0);
        }
        let from = self.checked(src, size)?.start + src.offset;
        self.scratch.clear();
        let src_end = src.offset + size;
        let src_r = self.relocs.get(host_index(src.alloc.0)).ok_or(BAD_RELOC)?;
        if !src_r.is_empty() {
            let width = self.layout.ptr_bytes.bytes_u64();
            let lo = src_r.partition_point(|&(at, _)| at.saturating_add(width) <= src.offset);
            for &(at, t) in src_r.iter().skip(lo) {
                if at >= src_end {
                    break;
                }
                if at >= src.offset && at + width <= src_end {
                    with alloc = self.alloc.handle() {
                        self.scratch.try_push((at - src.offset, t))
                            .map_err(|error| memory_failure(error.why, self.limit))?;
                    }
                } else {
                    return Err(Refusal::PartialPointer { offset: at });
                }
            }
        }
        let to = self.writable(dst, size)? + dst.offset;
        let (lo, hi) = self.prepare_relocs(dst, dst.offset + size, self.scratch.len())?;
        if from != to {
            let source = heap_index(from)?..heap_index(from + size)?;
            let dest = heap_index(to)?;
            if source.end > self.heap.len() || heap_index(to + size)? > self.heap.len() {
                return Err(BAD_HEAP);
            }
            self.heap.copy_within(source, dest);
            // The written bits: whole runs when the source is all written, as nearly always;
            // reverse order when destination overlaps the tail of the source.
            if self.all_init(from, from + size) {
                self.set_init(to, to + size, true)?;
            } else if to > from && to < from + size {
                for k in (0..size).rev() {
                    let on = self.is_init(from + k);
                    self.set_init(to + k, to + k + 1, on)?;
                }
            } else {
                for k in 0..size {
                    let on = self.is_init(from + k);
                    self.set_init(to + k, to + k + 1, on)?;
                }
            }
        }
        // A destination fragment can be part of the source until the copy is complete.
        self.deinit_clobbered_reloc_fragments(dst, dst.offset + size, lo, hi)?;
        let d = self.relocs.get_mut(host_index(dst.alloc.0)).ok_or(BAD_RELOC)?;
        with alloc = self.alloc.handle() {
            splice_relocs_shifted(d, lo, hi, &self.scratch, dst.offset)?;
        }
        Ok(())
    }

    /// Each literal site has its own provenance. Unpack directly into its final
    /// allocation after checking the evaluation's byte limit.
    pub(crate) fn literal(&mut self, bytes: blaze_ty::unified::BytesRef<'_>) -> Result<AllocId, Refusal<'static>> {
        let len = host_count(bytes.len());
        let id = self.allocate(len, 0, false, Origin::Data)?;
        let start = self.get(id)?.start;
        for (i, out) in self.heap.get_mut(heap_index(start)?..heap_index(start + len)?).ok_or(BAD_HEAP)?.iter_mut().enumerate() {
            *out = bytes.get(i).ok_or(Refusal::Malformed { what: "a string past its code's bytes" })?;
        }
        self.set_init(start, start + len, true)?;
        Ok(id)
    }

    /// Restore a record's written bits independently of the zeros used for unwritten bytes.
    pub(crate) fn fill_masked(
        &mut self,
        id: AllocId,
        bytes: &[u8],
        relocs: &[(u64, AllocId)],
        mask: &[u64],
    ) -> Result<(), Refusal<'static>> {
        if mask.len() != words_for(bytes.len()) {
            return Err(Refusal::Malformed { what: "a record's initialization mask of the wrong length" });
        }
        let start = self.fill_data(id, bytes, relocs, Some(mask))?;
        copy_init_bits(mask, 0, &mut self.init, start, host_count(bytes.len()))?;
        Ok(())
    }

    /// Fills an allocation's bytes, every byte written, the pointer slots given.
    pub fn fill(&mut self, id: AllocId, bytes: &[u8], relocs: &[(u64, AllocId)]) -> Result<(), Refusal<'static>> {
        let start = if relocs.windows(2).all(|pair| matches!(pair, [a, b] if a.0 <= b.0)) {
            self.fill_data(id, bytes, relocs, None)?
        } else {
            let mut sorted = with alloc = self.alloc.handle() { Vec::try_from_slice(relocs) }
                .map_err(|error| memory_failure(error, self.limit))?;
            sorted.sort_unstable_by_key(|&(at, _)| at);
            let result = self.fill_data(id, bytes, &sorted, None);
            sorted.drop_with(self.alloc.handle());
            result?
        };
        self.set_init(start, start + host_count(bytes.len()), true)?;
        Ok(())
    }

    fn fill_data(
        &mut self,
        id: AllocId,
        bytes: &[u8],
        relocs: &[(u64, AllocId)],
        mask: Option<&[u64]>,
    ) -> Result<u64, Refusal<'static>> {
        let (start, len) = {
            let a = self.get(id)?;
            if !a.live {
                return Err(Refusal::Dangling);
            }
            (a.start, a.len)
        };
        if host_count(bytes.len()) != len {
            return Err(Refusal::Malformed { what: "a record's allocation of another size than its type" });
        }
        let width = self.layout.ptr_bytes.bytes_u64();
        let mut end = 0;
        for &(at, target) in relocs {
            if at < end || at.checked_add(width).map_or(true, |n| n > len) {
                return Err(Refusal::Malformed { what: "a record's overlapping or out-of-bounds relocation" });
            }
            self.get(target)?;
            end = at + width;
            if let Some(mask) = mask {
                // fill_masked requires one bit per byte, and end <= bytes.len().
                for i in at..end {
                    if mask.get(heap_index(i / 64)?).ok_or(BAD_MASK)? >> (i % 64) & 1 == 0 {
                        return Err(Refusal::Malformed { what: "a record's partially initialized pointer" });
                    }
                }
            }
        }
        let limit = self.limit;
        let r = self.relocs.get_mut(host_index(id.0)).ok_or(BAD_RELOC)?;
        with alloc = self.alloc.handle() {
            r.try_reserve(relocs.len().saturating_sub(r.len())).map_err(|error| memory_failure(error, limit))?;
            self.heap.get_mut(heap_index(start)?..heap_index(start + len)?).ok_or(BAD_HEAP)?.copy_from_slice(bytes);
            r.clear();
            r.extend_from_slice(relocs);
        }
        self.get_mut(id)?.loaded = true;
        Ok(start)
    }

    /// Gives a not yet loaded static's allocation (of no bytes) a region of its record's size.
    pub(crate) fn resize_unloaded(&mut self, id: AllocId, size: u64) -> Result<(), Refusal<'static>> {
        let a = self.get(id)?;
        if !a.live {
            return Err(Refusal::Dangling);
        }
        if a.loaded || a.len != 0 {
            return Err(Refusal::Malformed { what: "a static's allocation resized twice" });
        }
        let i = self.regions.iter().rposition(|&r| r == id).ok_or(BAD_HEAP)?;
        let start = self.region(size)?;
        // Its region is now the heap's last: keep `regions` in heap order.
        self.regions.get_mut(i..).ok_or(BAD_HEAP)?.rotate_left(1);
        let a = self.get_mut(id)?;
        a.start = start;
        a.len = size;
        Ok(())
    }
}

/// Copy between heap-relative and allocation-relative masks. Stop at the next
/// word boundary of either side, preserving bits belonging to adjacent allocations.
fn copy_init_bits(src: &[u64], mut from: u64, dst: &mut [u64], mut to: u64, mut len: u64) -> Result<(), Refusal<'static>> {
    while len != 0 {
        let (read, write) = (from % 64, to % 64);
        let n = len.min(64 - read.max(write));
        let mask = u64::MAX >> (64 - n);
        let bits = (src.get(heap_index(from / 64)?).ok_or(BAD_MASK)? >> read) & mask;
        let word = dst.get_mut(heap_index(to / 64)?).ok_or(BAD_MASK)?;
        *word = (*word & !(mask << write)) | (bits << write);
        from += n;
        to += n;
        len -= n;
    }
    Ok(())
}

/// Replaces `r[lo..hi]` with `src` (each offset shifted by `base`), preserving sorted order in O(N + M).
fn splice_relocs_shifted(
    r: &mut Vec<(u64, AllocId)>,
    lo: usize,
    hi: usize,
    src: &[(u64, AllocId)],
    base: u64,
) -> Result<(), Refusal<'static>> using alloc: Alloc<'_> {
    let old = r.get(lo..hi).ok_or(BAD_RELOC)?.len();
    let new = src.len();
    if old == 0 && new == 0 {
        return Ok(());
    }
    let len = r.len();
    if new < old {
        r.copy_within(hi..len, lo + new);
        r.truncate(len - (old - new));
    } else if new > old {
        let grow = new - old;
        let next = len.checked_add(grow).ok_or(BAD_RELOC)?;
        // prepare_relocs reserved before any data or provenance changed.
        if next > r.capacity() {
            return Err(BAD_RELOC);
        }
        r.resize(next, (0, AllocId(0)));
        r.copy_within(hi..len, lo + new);
    }
    let slots = r.get_mut(lo..lo + new).ok_or(BAD_RELOC)?;
    for (slot, &(at, target)) in slots.iter_mut().zip(src) {
        *slot = (base.checked_add(at).ok_or(BAD_RELOC)?, target);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Memory, Origin, PTR, Pointer, Refusal, Scalar};
    use crate::{PtrBytes, TargetLayout};

    #[test]
    fn allocation_checks_target_bounds_before_memory_limit() {
        let target = TargetLayout::new(PtrBytes::B4);
        let mut mem = Memory::new_for_layout_in(1, target, blaze_own::testing::heap().alloc());
        assert!(matches!(mem.allocate(1, 32, true, Origin::Local), Err(Refusal::Malformed { .. })));
        assert!(matches!(mem.allocate(1, 31, true, Origin::Local), Err(Refusal::Malformed { .. })));
        assert!(matches!(mem.allocate(1 << 31, 0, true, Origin::Local), Err(Refusal::Malformed { .. })));
        assert_eq!(mem.live_bytes(), 0);
        assert!(matches!(mem.allocate((1 << 31) - 1, 0, true, Origin::Local), Err(Refusal::MemoryLimit { .. })));
        assert!(mem.allocate(1, 30, true, Origin::Local).is_ok());
    }

    #[test]
    fn invalid_ranges_do_not_wrap_or_modify_memory() -> Result<(), Refusal<'static>> {
        let mut mem = Memory::new_in(u64::MAX, blaze_own::testing::heap().alloc());
        assert!(matches!(mem.allocate(u64::MAX, 0, true, Origin::Data), Err(Refusal::Malformed { .. })));
        assert_eq!(mem.live_bytes(), 0);
        let id = mem.allocate(17, 0, true, Origin::Data)?;
        let p = Pointer { alloc: id, offset: 0 };
        let mut prefix = [1; 3];
        assert_eq!(mem.zero_unwritten(id, &mut prefix), Ok(()));
        assert_eq!(prefix, [0; 3]);
        let mut oversized = [1; 18];
        assert!(matches!(mem.zero_unwritten(id, &mut oversized), Err(Refusal::OutOfBounds { .. })));
        assert_eq!(oversized, [1; 18]);
        mem.fill(id, &[1; 17], &[(0, id)])?;
        assert!(matches!(mem.read(p.at(u64::MAX).at(1), 1), Err(Refusal::OutOfBounds { .. })));
        assert_eq!(mem.read(p.at(1), 0), Ok(Scalar::Int(0)));
        assert!(matches!(mem.write(p, 17, Scalar::Int(0)), Err(Refusal::Malformed { .. })));
        assert!(matches!(mem.fill(id, &[0; 17], &[(0, id), (7, id)]), Err(Refusal::Malformed { .. })));
        assert_eq!(mem.relocs(id)?, &[(0, id)]);
        assert_eq!(mem.bytes(id)?, &[1; 17]);
        mem.fill(id, &[1; 17], &[])?;
        assert!(matches!(mem.read(p, 17), Err(Refusal::Malformed { .. })));
        mem.kill(id);
        assert_eq!(mem.zero_unwritten(id, &mut prefix), Err(Refusal::Dangling));
        mem.reset(17);
        assert!(matches!(mem.zero_unwritten(id, &mut prefix), Err(Refusal::Malformed { .. })));
        assert!(matches!(mem.relocs(id), Err(Refusal::Malformed { .. })));
        Ok(())
    }

    #[test]
    fn record_mask_preserves_pointer_fragments_and_cross_word_slots() -> Result<(), Refusal<'static>> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut mem = Memory::new_in(4096, alloc);
        let target = mem.allocate(3, 0, false, Origin::Data)?;
        let src = mem.allocate(69, 0, true, Origin::Data)?;
        let base = Pointer { alloc: src, offset: 0 };
        let value = Scalar::Ptr(Pointer { alloc: target, offset: 1 });
        mem.write(base, PTR, value)?;
        mem.write(base, 1, Scalar::Int(42))?;
        mem.write(base.at(60), PTR, value)?;
        let mask = mem.init_mask(src, alloc)?;
        assert_eq!(mask.as_slice(), &[1 | (15u64 << 60), 15]);
        let mut bytes = [0; 69];
        bytes.copy_from_slice(mem.bytes(src)?);
        assert_eq!(mem.zero_unwritten(src, &mut bytes), Ok(()));
        let dst = mem.allocate(69, 0, false, Origin::Data)?;
        let out = Pointer { alloc: dst, offset: 0 };
        mem.fill_masked(dst, &bytes, &[(60, target)], &mask)?;
        assert_eq!(mem.read(out, 1), Ok(Scalar::Int(42)));
        assert_eq!(mem.read_bytes(out.at(1), 1), Err(Refusal::Uninit { offset: 1 }));
        assert_eq!(mem.read(out.at(60), PTR), Ok(value));
        assert_eq!(mem.read(out.at(68), 1), Err(Refusal::Uninit { offset: 68 }));
        assert_eq!(mem.read(base.at(60), PTR), Ok(value));
        assert!(matches!(mem.fill_masked(dst, &bytes, &[(60, target)], &[u64::MAX, 0]), Err(Refusal::Malformed { .. })));
        Ok(())
    }

    #[test]
    fn record_mask_distinguishes_empty_unwritten_and_zero() -> Result<(), Refusal<'static>> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut mem = Memory::new_in(4096, alloc);
        let empty = mem.allocate(0, 0, false, Origin::Data)?;
        assert!(mem.init_mask(empty, alloc)?.is_empty());
        mem.fill_masked(empty, &[], &[], &[])?;
        let id = mem.allocate(64, 0, false, Origin::Data)?;
        let p = Pointer { alloc: id, offset: 0 };
        let mask = mem.init_mask(id, alloc)?;
        mem.fill_masked(id, &[0; 64], &[], &[u64::MAX])?;
        assert_eq!(mem.read(p, 1), Ok(Scalar::Int(0)));
        mem.fill_masked(id, &[0; 64], &[], &mask)?;
        assert_eq!(mem.read(p, 1), Err(Refusal::Uninit { offset: 0 }));
        assert!(matches!(mem.fill_masked(id, &[0; 64], &[], &[]), Err(Refusal::Malformed { .. })));
        Ok(())
    }

    #[test]
    fn partial_writes_invalidate_every_remaining_pointer_byte() -> Result<(), Refusal<'static>> {
        let mut mem = Memory::new_in(4096, blaze_own::testing::heap().alloc());
        let target = mem.allocate(8, 3, false, Origin::Data)?;
        let value = Scalar::Ptr(Pointer { alloc: target, offset: 3 });
        let buf = mem.allocate(48, 3, true, Origin::Local)?;
        let base = Pointer { alloc: buf, offset: 0 };
        for at in [0u64, 8, 16, 24, 32, 40] {
            mem.write(base.at(at), PTR, value)?;
        }

        mem.write(base, 1, Scalar::Int(0x12))?;
        mem.deinit(base.at(8), 1)?;
        mem.memset(base.at(16), 1, 0x34)?;
        mem.copy(base, base.at(24), 1)?;
        assert_eq!(mem.read(base, 1), Ok(Scalar::Int(0x12)));
        assert_eq!(mem.read(base.at(8), 1), Err(Refusal::Uninit { offset: 8 }));
        assert_eq!(mem.read(base.at(16), 1), Ok(Scalar::Int(0x34)));
        assert_eq!(mem.read(base.at(24), 1), Ok(Scalar::Int(0x12)));

        // Straddle two slots, leaving a four-byte fragment on each side.
        mem.write(base.at(36), PTR, value)?;
        assert_eq!(mem.read(base.at(36), PTR), Ok(value));
        for (start, end) in [(1u64, 8u64), (9, 16), (17, 24), (25, 32), (32, 36), (44, 48)] {
            for offset in start..end {
                assert_eq!(mem.read(base.at(offset), 1), Err(Refusal::Uninit { offset }));
                assert_eq!(mem.read_bytes(base.at(offset), 1), Err(Refusal::Uninit { offset }));
            }
        }
        Ok(())
    }

    #[test]
    fn overlapping_copy_reads_pointer_before_invalidating_its_fragment() -> Result<(), Refusal<'static>> {
        let mut mem = Memory::new_in(4096, blaze_own::testing::heap().alloc());
        let buf = mem.allocate(16, 3, true, Origin::Local)?;
        let base = Pointer { alloc: buf, offset: 0 };
        let value = Scalar::Ptr(base.at(7));
        mem.write(base, PTR, value)?;
        mem.write(base.at(8), 4, Scalar::Int(0x1234_5678))?;

        mem.copy(base, base.at(4), 12)?;
        assert_eq!(mem.read(base, 4), Err(Refusal::Uninit { offset: 0 }));
        assert_eq!(mem.read_bytes(base, 4), Err(Refusal::Uninit { offset: 0 }));
        assert_eq!(mem.read(base.at(4), PTR), Ok(value));
        assert_eq!(mem.read(base.at(12), 4), Ok(Scalar::Int(0x1234_5678)));
        Ok(())
    }
}
