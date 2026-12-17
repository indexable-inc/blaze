//! Constant data and statics: the one form of a value's initial bytes ([`DataRecord`], agreed
//! with the constant evaluator, crates/blaze-consteval, which makes them for every initialiser
//! that is not a plain literal), and the image a program's statics are placed in
//! ([`StaticImage`]).
//!
//! # The form
//!
//! A record is a list of allocations; the first is the value itself, the rest what it points
//! to (a `&[&str]`'s slice and strings, a `&'static T`'s target). Each allocation is its bytes
//! (padding and uninitialised bytes written 0), its alignment, whether it may be written (a
//! `static mut`, or a static with interior mutability), and its relocations. At `offset`, a
//! little-endian pointer word holds the *addend* and becomes the target address plus that
//! addend. The target ABI determines the word size (4 or 8 bytes). Records do not store it.
//! [`StaticImage`] places 64-bit records only.
//!
//! A string or byte string literal is a record of one allocation of its bytes, alignment 1, no
//! relocation ([`DataRecord::literal`]); a function using one keeps it in its own data row
//! (blaze-lir's `data`, placed after its code by blaze-emit) and builds `&str` as (address,
//! length) per [`crate::layout`]'s wide-pointer rule.
//!
//! # Statics
//!
//! A program's statics are placed in one image ([`StaticImage::new`]): sorted by item key (a
//! deterministic order, rule 25), each record's allocations one after another, each at its
//! alignment. A relocation to a static or to an allocation of the image is resolved at once to
//! an offset in the image; one to a fn is left for placement. [`StaticImage::fill`] writes the
//! image at the address it is placed at: every relocation word becomes an absolute address.
//! The image is one writable block: immutable statics in read-only pages is a later hardening,
//! not a meaning (writing an immutable static is UB already).

use alloc::vec::Vec;
use core::alloc::Allocator;
use core::fmt;

use blaze_own::{AllocFailure, Erased, cap::Vec as CapVec};
use blaze_typeck::ItemKey;

use crate::InstanceKey;

/// The most alignment an allocation may ask: a page.
pub const MOST_ALIGN: u8 = 12;

/// What a relocation word becomes the address of.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DataTarget {
    /// Allocation `n` of the same record.
    Local(u32),
    /// The static item's first byte.
    Static(ItemKey),
    /// The fn instance's entry.
    Fn(InstanceKey),
    /// A vtable's first word (crate::vtable): a supertrait's table from a table, or a
    /// `&dyn Tr` in a constant.
    Vtable(crate::vtable::VtableKey),
}

/// At `offset`, a target pointer word holding the addend to the target's address.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct DataReloc {
    pub offset: u32,
    pub target: DataTarget,
}

/// One allocation of a record.
pub struct DataAlloc<A: Allocator> {
    pub bytes: Vec<u8, A>,
    /// log2 of the alignment.
    pub align: u8,
    pub mutable: bool,
    /// Sorted by offset, none overlapping.
    pub relocs: Vec<DataReloc, A>,
}

/// A value's initial bytes and what they point to: `allocs[0]` is the value.
pub struct DataRecord<A: Allocator> {
    pub allocs: Vec<DataAlloc<A>, A>,
}

/// A record or an image that breaks the form, named.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DataError {
    /// A record with no allocation.
    Empty,
    /// Allocation `alloc` asks an alignment past [`MOST_ALIGN`].
    Align { alloc: u32 },
    /// Relocation `reloc` of allocation `alloc` is past its end, overlaps the one before, or
    /// is out of order.
    Reloc { alloc: u32, reloc: u32 },
    /// A `Local` target past the record's allocations.
    Local { alloc: u32, target: u32 },
    /// A relocation names a static the image does not hold.
    NoStatic { static_: ItemKey },
    /// Two records for one static.
    Twice { static_: ItemKey },
    /// The image passed 4 GiB.
    TooLarge,
    Memory(AllocFailure),
    /// Placement found no address for a fn instance a static points to.
    NoFn { key: InstanceKey },
    /// Invalid placement, address range or relocation metadata.
    Placement,
    /// Placement found no address for a vtable a static points to.
    NoVtable { key: crate::vtable::VtableKey },
}

impl fmt::Display for DataError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DataError::Empty => write!(f, "a data record with no allocation"),
            DataError::Align { alloc } => write!(f, "allocation {alloc}: alignment past 4 KiB"),
            DataError::Reloc { alloc, reloc } => {
                write!(f, "allocation {alloc}, relocation {reloc}: past the end, overlapping or out of order")
            }
            DataError::Local { alloc, target } => write!(f, "allocation {alloc}: a relocation to allocation {target}, which the record lacks"),
            DataError::NoStatic { static_ } => write!(f, "a relocation to static {:#x}, which the program does not place", static_.0),
            DataError::Twice { static_ } => write!(f, "static {:#x} has two records", static_.0),
            DataError::Memory(error) => write!(f, "static image: {error}"),
            DataError::TooLarge => write!(f, "the statics' image passes 4 GiB"),
            DataError::NoFn { key } => write!(f, "a static points to fn instance {:?}, which placement has no address for", key.0),
            DataError::Placement => write!(f, "invalid static image length, alignment, address range or relocation"),
            DataError::NoVtable { key } => write!(f, "a static points to vtable {:?}, which placement has no address for", key.0),
        }
    }
}

impl core::error::Error for DataError {}

impl DataError {
    /// Lowering diagnostics whose public format only carries a static description.
    pub(crate) fn reason(self) -> &'static str {
        match self {
            Self::Empty => "a missing allocation",
            Self::Align { .. } => "an invalid allocation alignment",
            Self::Reloc { .. } => "an invalid relocation span or order",
            Self::Local { .. } => "a relocation to a missing allocation",
            Self::NoStatic { .. } => "a relocation to a missing static",
            Self::Twice { .. } => "duplicate static records",
            Self::TooLarge => "a static image past 4 GiB",
            Self::Memory(_) => "a static image allocation failure",
            Self::NoFn { .. } => "an unplaced function",
            Self::Placement => "invalid static placement",
            Self::NoVtable { .. } => "an unplaced vtable",
        }
    }
}

impl<A: Allocator + Copy> DataRecord<A> {
    /// A literal's bytes: one allocation, alignment 1, immutable, no relocation.
    pub fn literal(bytes: &[u8], alloc: A) -> DataRecord<A> {
        let mut b = Vec::with_capacity_in(bytes.len(), alloc);
        b.extend_from_slice(bytes);
        let mut allocs = Vec::with_capacity_in(1, alloc);
        allocs.push(DataAlloc { bytes: b, align: 0, mutable: false, relocs: Vec::new_in(alloc) });
        DataRecord { allocs }
    }
}

impl<A: Allocator> DataRecord<A> {
    /// Checks the form for 64-bit placement. See [`DataRead::check_for_ptr_size`] for other targets.
    pub fn check(&self) -> Result<(), DataError> {
        DataRead::check(self)
    }
}

/// One allocation of a record as read, whatever allocator holds the record.
#[derive(Clone, Copy)]
pub struct DataAllocRef<'r> {
    pub bytes: &'r [u8],
    /// log2 of the alignment.
    pub align: u8,
    pub mutable: bool,
    /// Sorted by offset, none overlapping.
    pub relocs: &'r [DataReloc],
}

/// A record read through its allocations, whatever allocator holds it: what the builder reads
/// of a constant's, a const block's and a promoted borrow's value ([`crate::Adts::const_record`]
/// and its two neighbours), so the world that keeps the records chooses where they live.
pub trait DataRead {
    /// How many allocations the record has (`0` breaks the form: [`DataRead::check`]).
    fn allocs(&self) -> usize;

    /// Allocation `k` (`0` is the value itself), or none past the record's end.
    fn alloc(&self, k: usize) -> Option<DataAllocRef<'_>>;

    /// Checks the form for 64-bit placement.
    fn check(&self) -> Result<(), DataError> {
        self.check_for_ptr_size(8)
    }

    /// Checks allocations, alignments, sorted disjoint pointer slots and local targets.
    /// Packed fields may have unaligned slots. Use the target's pointer size in bytes
    /// even when padding would accommodate a wider slot.
    fn check_for_ptr_size(&self, ptr_bytes: u64) -> Result<(), DataError> {
        if !matches!(ptr_bytes, 4 | 8) {
            return Err(DataError::Placement);
        }
        let n = self.allocs();
        if n == 0 {
            return Err(DataError::Empty);
        }
        let last = u32::try_from(n - 1).map_err(|_| DataError::TooLarge)?;
        for a in 0..=last {
            let alloc = self.alloc(usize::try_from(a).map_err(|_| DataError::TooLarge)?).ok_or(DataError::Empty)?;
            if alloc.align > MOST_ALIGN {
                return Err(DataError::Align { alloc: a });
            }
            let len = blaze_own::blaze_int::Cast::<usize, u64>::widen(alloc.bytes.len());
            let mut next = 0u64;
            for (r, reloc) in alloc.relocs.iter().enumerate() {
                let at = u64::from(reloc.offset);
                let end = at + ptr_bytes;
                if at < next || end > len {
                    let reloc = u32::try_from(r).map_err(|_| DataError::TooLarge)?;
                    return Err(DataError::Reloc { alloc: a, reloc });
                }
                next = end;
                if let DataTarget::Local(t) = reloc.target {
                    if usize::try_from(t).map_err(|_| DataError::Local { alloc: a, target: t })? >= n {
                        return Err(DataError::Local { alloc: a, target: t });
                    }
                }
            }
        }
        Ok(())
    }
}

impl<A: Allocator> DataRead for DataRecord<A> {
    fn allocs(&self) -> usize {
        self.allocs.len()
    }

    fn alloc(&self, k: usize) -> Option<DataAllocRef<'_>> {
        let a = self.allocs.get(k)?;
        Some(DataAllocRef { bytes: &a.bytes, align: a.align, mutable: a.mutable, relocs: &a.relocs })
    }
}

/// Where an image's relocation points.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ImageTarget {
    /// A byte of the image.
    Image(u32),
    Fn(InstanceKey),
    Vtable(crate::vtable::VtableKey),
}

/// An absolute address word of the image: at `at`, the target plus `addend`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ImageReloc {
    pub at: u32,
    pub target: ImageTarget,
    pub addend: i64,
}

/// A program's statics laid out in one block.
pub struct StaticImage<A: Allocator> {
    /// The initial bytes, each relocation word 0 until [`StaticImage::fill`].
    pub bytes: Vec<u8, A>,
    /// log2 of the block's alignment.
    pub align: u8,
    pub relocs: Vec<ImageReloc, A>,
    /// Each static's first byte, sorted by key.
    pub statics: Vec<(ItemKey, u32), A>,
}

impl<A: Allocator + Copy> StaticImage<A> {
    /// Lays out `statics` (each a static item and its checked record).
    pub fn new<B: Allocator>(statics: &[(ItemKey, &DataRecord<B>)], alloc: A) -> Result<StaticImage<A>, DataError> {
        let erased = Erased::new(alloc);
        let scratch = erased.handle();
        let mut order = crate::guarded::scratch(CapVec::new(), scratch);
        with alloc = scratch {
            order.try_reserve_exact(statics.len()).map_err(DataError::Memory)?;
            for row in statics {
                order.push(row);
            }
        }
        order.sort_unstable_by_key(|row| row.0);
        for (left, right) in order.iter().zip(order.iter().skip(1)) {
            if left.0 == right.0 {
                return Err(DataError::Twice { static_: left.0 });
            }
        }
        // Pass 1: every allocation's offset; the statics' roots.
        // Keep offsets contiguous in record order. Pass 2 consumes one slice per record.
        let mut at_of = crate::guarded::scratch(CapVec::new(), scratch);
        let mut roots: Vec<(ItemKey, u32), A> = Vec::with_capacity_in(statics.len(), alloc);
        let mut end = 0u64;
        let mut align = 0u8;
        for row in order.iter() {
            let (key, record) = **row;
            record.check()?;
            let first = at_of.len();
            for a in record.allocs.iter() {
                // record.check() bounded the alignment exponent by MOST_ALIGN.
                let mask = 1u64.checked_shl(u32::from(a.align)).ok_or(DataError::TooLarge)? - 1;
                let at = end.checked_add(mask).ok_or(DataError::TooLarge)? & !mask;
                let len = u64::try_from(a.bytes.len()).map_err(|_| DataError::TooLarge)?;
                end = at.checked_add(len).ok_or(DataError::TooLarge)?;
                if end > u64::from(u32::MAX) || isize::try_from(end).is_err() {
                    return Err(DataError::TooLarge);
                }
                align = align.max(a.align);
                let offset = u32::try_from(at).map_err(|_| DataError::TooLarge)?;
                with alloc = scratch {
                    at_of.try_push(offset).map_err(|err| DataError::Memory(err.why))?;
                }
            }
            roots.push((key, *at_of.get(first).ok_or(DataError::Empty)?));
        }
        let root_of = |key: ItemKey| {
            let missing = DataError::NoStatic { static_: key };
            let k = roots.binary_search_by_key(&key, |r| r.0).map_err(|_| missing)?;
            roots.get(k).map(|r| r.1).ok_or(missing)
        };
        // Pass 2: the bytes and the relocations.
        let len = usize::try_from(end).map_err(|_| DataError::TooLarge)?;
        let mut bytes = Vec::new_in(alloc);
        let layout = core::alloc::Layout::array::<u8>(len).map_err(|_| DataError::TooLarge)?;
        bytes.try_reserve_exact(len).map_err(|_| DataError::Memory(AllocFailure::Refused {
            what: "static image bytes", layout,
        }))?;
        bytes.resize(len, 0);
        let mut relocs = Vec::new_in(alloc);
        let mut remaining = at_of.as_slice();
        for row in order.iter() {
            let count = row.1.allocs.len();
            let offsets = remaining.get(..count).ok_or(DataError::Placement)?;
            remaining = remaining.get(count..).ok_or(DataError::Placement)?;
            for (a, &offset) in row.1.allocs.iter().zip(offsets.iter()) {
                let at = usize::try_from(offset).map_err(|_| DataError::TooLarge)?;
                let dest = bytes.get_mut(at..at + a.bytes.len()).ok_or(DataError::Placement)?;
                dest.copy_from_slice(&a.bytes);
                for r in a.relocs.iter() {
                    let pos = usize::try_from(r.offset).map_err(|_| DataError::TooLarge)?;
                    let word = dest.get_mut(pos..pos + 8).ok_or(DataError::Placement)?;
                    let mut addend = [0u8; 8];
                    addend.copy_from_slice(word);
                    word.fill(0);
                    let target = match r.target {
                        DataTarget::Local(t) => {
                            let index = usize::try_from(t).map_err(|_| DataError::TooLarge)?;
                            ImageTarget::Image(*offsets.get(index).ok_or(DataError::Placement)?)
                        }
                        DataTarget::Static(key) => ImageTarget::Image(root_of(key)?),
                        DataTarget::Fn(key) => ImageTarget::Fn(key),
                        DataTarget::Vtable(key) => ImageTarget::Vtable(key),
                    };
                    let at = offset.checked_add(r.offset).ok_or(DataError::TooLarge)?;
                    relocs.push(ImageReloc { at, target, addend: i64::from_le_bytes(addend) });
                }
            }
        }
        Ok(StaticImage { bytes, align, relocs, statics: roots })
    }

    /// Static `key`'s offset in the image.
    pub fn static_at(&self, key: ItemKey) -> Option<u32> {
        let Ok(k) = self.statics.binary_search_by_key(&key, |r| r.0) else { return None };
        self.statics.get(k).map(|row| row.1)
    }

    /// Writes the image into `out`, which is placed at address `base` (aligned to the image),
    /// every relocation word made absolute; `fn_at` gives each fn instance's address and
    /// `vtable_at` gives each vtable's address.
    pub fn fill(
        &self,
        base: u64,
        out: &mut [u8],
        mut fn_at: impl FnMut(InstanceKey) -> Option<u64>,
        mut vtable_at: impl FnMut(crate::vtable::VtableKey) -> Option<u64>,
    ) -> Result<(), DataError> {
        // The public columns can be edited after construction. Prove all word
        // spans and image addresses before writing bytes or resolving symbols.
        let len = u64::try_from(out.len()).map_err(|_| DataError::Placement)?;
        if out.len() != self.bytes.len()
            || self.align > MOST_ALIGN
            || base & ((1u64 << self.align) - 1) != 0
            || base.checked_add(len).is_none()
        {
            return Err(DataError::Placement);
        }
        let mut next = 0;
        for r in self.relocs.iter() {
            let at = u64::from(r.at);
            if at < next || at + 8 > len {
                return Err(DataError::Placement);
            }
            next = at + 8;
            // A trailing zero-sized allocation can start at the exclusive end.
            if let ImageTarget::Image(off) = r.target {
                if u64::from(off) > len {
                    return Err(DataError::Placement);
                }
            }
        }
        out.copy_from_slice(&self.bytes);
        for r in self.relocs.iter() {
            let to = match r.target {
                ImageTarget::Image(off) => base + u64::from(off),
                ImageTarget::Fn(key) => fn_at(key).ok_or(DataError::NoFn { key })?,
                ImageTarget::Vtable(key) => vtable_at(key).ok_or(DataError::NoVtable { key })?,
            };
            let at = usize::try_from(r.at).map_err(|_| DataError::Placement)?;
            let dest = out.get_mut(at..at + 8).ok_or(DataError::Placement)?;
            dest.copy_from_slice(&to.wrapping_add_signed(r.addend).to_le_bytes());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use blaze_ids::ContentId;
    use blaze_own::testing::TestHeap;
    use blaze_typeck::ItemKey;

    use super::{DataAlloc, DataError, DataRead, DataRecord, DataReloc, DataTarget, StaticImage};
    use crate::InstanceKey;

    fn alloc(bytes: &[u8], align: u8, relocs: &[DataReloc]) -> DataAlloc<TestHeap> {
        DataAlloc { bytes: bytes.to_vec_in(TestHeap), align, mutable: false, relocs: relocs.to_vec_in(TestHeap) }
    }

    fn record(allocs: Vec<DataAlloc<TestHeap>>) -> DataRecord<TestHeap> {
        let mut v = Vec::new_in(TestHeap);
        v.extend(allocs);
        DataRecord { allocs: v }
    }

    /// `static A: &[u8] = b"hey";` (a wide pointer to a local allocation), `static B: &&[u8] =
    /// &A` with addend, `static F: fn() = f`, and `static D: &dyn Tr = &A`: each word becomes
    /// base + offset + addend, fn address, or vtable address.
    #[test]
    fn statics_point_at_each_other_their_allocations_and_fns() {
        let (a, b, f, d) = (ItemKey(3), ItemKey(1), ItemKey(2), ItemKey(4));
        let mut wide = [0u8; 16];
        wide[8..].copy_from_slice(&3u64.to_le_bytes());
        let ra = record(vec![alloc(&wide, 3, &[DataReloc { offset: 0, target: DataTarget::Local(1) }]), alloc(b"hey", 0, &[])]);
        let mut word = [0u8; 8];
        word.copy_from_slice(&4i64.to_le_bytes());
        let rb = record(vec![alloc(&word, 3, &[DataReloc { offset: 0, target: DataTarget::Static(a) }])]);
        let key = InstanceKey(ContentId::of("test fn", b"f"));
        let rf = record(vec![alloc(&[0; 8], 3, &[DataReloc { offset: 0, target: DataTarget::Fn(key) }])]);
        let vkey = crate::vtable::VtableKey(ContentId::of("test vtable", b"v"));
        let rd = record(vec![alloc(&[0; 16], 3, &[DataReloc { offset: 0, target: DataTarget::Static(a) }, DataReloc { offset: 8, target: DataTarget::Vtable(vkey) }])]);
        let image = match StaticImage::new(&[(a, &ra), (b, &rb), (f, &rf), (d, &rd)], TestHeap) {
            Ok(image) => image,
            Err(err) => panic!("lays out: {err:?}"),
        };
        // Sorted by key: B (1) at 0, F (2) at 8, A (3) at 16, A's text at 32 (len 3 -> pad to 40), D (4) at 40.
        assert_eq!((image.static_at(b), image.static_at(f), image.static_at(a), image.static_at(d)), (Some(0), Some(8), Some(16), Some(40)));
        let base = 0x1_0000u64;
        let mut out = vec![0u8; image.bytes.len()];
        assert_eq!(
            image.fill(base, &mut out, |k| (k == key).then_some(0xF00D), |v| (v == vkey).then_some(0xBEEF)),
            Ok(()),
            "fills",
        );
        let word = |at: usize| match out[at..at + 8].try_into() {
            Ok(bytes) => u64::from_le_bytes(bytes),
            Err(err) => panic!("reading word at {at}: {err:?}"),
        };
        assert_eq!(word(0), base + 16 + 4, "B: A's address plus the addend 4");
        assert_eq!(word(8), 0xF00D, "F: the fn's address");
        assert_eq!(word(16), base + 32, "A's pointer: its text");
        assert_eq!(word(24), 3, "A's length is kept");
        assert_eq!(&out[32..35], b"hey");
        assert_eq!(word(40), base + 16, "D's data pointer: A's address");
        assert_eq!(word(48), 0xBEEF, "D's vtable pointer: the vtable's address");
    }

    #[test]
    fn placement_proves_address_range_and_word_spans_before_writing() {
        let r = record(vec![
            alloc(&[0; 8], 0, &[DataReloc { offset: 0, target: DataTarget::Local(1) }]),
            alloc(&[], 0, &[]),
        ]);
        let mut image = match StaticImage::new(&[(ItemKey(1), &r)], TestHeap) {
            Ok(image) => image,
            Err(err) => panic!("static image layout failed: {err:?}"),
        };
        let mut out = [0; 8];
        let base = u64::MAX - 8;
        assert_eq!(image.fill(base, &mut out, |_| None, |_| None), Ok(()));
        assert_eq!(out, u64::MAX.to_le_bytes());
        let refused = |image: &StaticImage<TestHeap>, base| {
            let mut out = [42; 8];
            assert_eq!(image.fill(base, &mut out, |_| None, |_| None), Err(DataError::Placement));
            assert_eq!(out, [42; 8]);
        };
        refused(&image, base + 1);
        image.align = 64;
        refused(&image, 0);
        image.align = 0;
        image.relocs[0].target = super::ImageTarget::Image(9);
        refused(&image, 0);
        image.relocs[0].target = super::ImageTarget::Image(0);
        image.relocs[0].at = u32::MAX;
        refused(&image, 0);
        image.relocs[0].at = 0;
        let duplicate = image.relocs[0];
        image.relocs.push(duplicate);
        refused(&image, 0);
    }

    #[test]
    fn broken_forms_are_refused_by_name() {
        let r = record(vec![alloc(&[0; 12], 0, &[DataReloc { offset: 8, target: DataTarget::Local(0) }])]);
        assert_eq!(r.check(), Err(DataError::Reloc { alloc: 0, reloc: 0 }), "a word past the end");
        let r = record(vec![alloc(&[0; 16], 0, &[DataReloc { offset: 0, target: DataTarget::Local(0) }, DataReloc { offset: 4, target: DataTarget::Local(0) }])]);
        assert_eq!(r.check(), Err(DataError::Reloc { alloc: 0, reloc: 1 }), "overlapping words");
        let r = record(vec![alloc(&[0; 8], 0, &[DataReloc { offset: 0, target: DataTarget::Local(5) }])]);
        assert_eq!(r.check(), Err(DataError::Local { alloc: 0, target: 5 }));
        let r = record(vec![alloc(&[0; 8], 0, &[DataReloc { offset: 0, target: DataTarget::Static(ItemKey(9)) }])]);
        assert!(matches!(StaticImage::new(&[(ItemKey(1), &r)], TestHeap), Err(DataError::NoStatic { .. })));
        let lit = DataRecord::literal(b"x", TestHeap);
        assert!(matches!(StaticImage::new(&[(ItemKey(1), &lit), (ItemKey(1), &lit)], TestHeap), Err(DataError::Twice { .. })));
    }

    #[test]
    fn relocation_spans_use_the_target_pointer_size() {
        let local = |offset| DataReloc { offset, target: DataTarget::Local(0) };
        let word = record(vec![alloc(&[0; 4], 2, &[local(0)])]);
        let read: &dyn DataRead = &word;
        assert_eq!(read.check_for_ptr_size(4), Ok(()));
        assert_eq!(read.check(), Err(DataError::Reloc { alloc: 0, reloc: 0 }));
        for width in [0, 2, 16] {
            assert_eq!(read.check_for_ptr_size(width), Err(DataError::Placement));
        }

        let pair = record(vec![alloc(&[0; 8], 2, &[local(0), local(4)])]);
        assert_eq!(pair.check_for_ptr_size(4), Ok(()));
        assert_eq!(pair.check_for_ptr_size(8), Err(DataError::Reloc { alloc: 0, reloc: 1 }));
        let packed = record(vec![alloc(&[0; 5], 0, &[local(1)])]);
        assert_eq!(packed.check_for_ptr_size(4), Ok(()));
        let overlap = record(vec![alloc(&[0; 8], 2, &[local(0), local(3)])]);
        assert_eq!(overlap.check_for_ptr_size(4), Err(DataError::Reloc { alloc: 0, reloc: 1 }));
        for offset in [1, u32::MAX] {
            let past = record(vec![alloc(&[0; 4], 2, &[local(offset)])]);
            assert_eq!(past.check_for_ptr_size(4), Err(DataError::Reloc { alloc: 0, reloc: 0 }));
        }
    }

    /// A record read through [`DataRead`] (what the walk reads, allocator erased) gives the
    /// record's own allocations and none past them, and checks as the record does.
    #[test]
    fn a_record_reads_the_same_through_data_read() {
        let r = record(vec![alloc(&[7; 16], 3, &[DataReloc { offset: 8, target: DataTarget::Local(1) }]), alloc(b"ab", 0, &[])]);
        let read: &dyn DataRead = &r;
        assert_eq!(read.allocs(), 2);
        let Some(root) = read.alloc(0) else { panic!("the root") };
        assert_eq!((root.bytes, root.align, root.mutable, root.relocs.len()), (&[7u8; 16][..], 3, false, 1));
        assert_eq!(read.alloc(1).map(|a| a.bytes), Some(&b"ab"[..]));
        assert!(read.alloc(2).is_none(), "nothing past the record's end");
        assert_eq!(read.check(), Ok(()));
        // Control: a `Local` target past the end is refused through the view as by the record.
        let bad = record(vec![alloc(&[0; 8], 0, &[DataReloc { offset: 0, target: DataTarget::Local(1) }])]);
        let read: &dyn DataRead = &bad;
        assert_eq!(read.check(), Err(DataError::Local { alloc: 0, target: 1 }));
    }
}
