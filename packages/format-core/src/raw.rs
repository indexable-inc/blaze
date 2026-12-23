//! The format's unsafe code, behind a safe API (compiler/src/rust/unsafe.md): records viewed
//! in place in a buffer, and the bytes of records. The safe version would copy every record a
//! reader touches out of the buffer, which is what "the bytes in memory are the bytes on disk"
//! exists to avoid: a mapped buffer is read where it sits.
//!
//! Every view checks before it casts: size and alignment here, the value by [`Record::check`],
//! whose contract (`unsafe trait Record`) makes what it accepts a valid value. Each one first
//! names [`Record::VERIFIED`], so a record declared in safe code ([`crate::declared`]) is
//! never viewed until the compiler has checked its declaration against the type itself.
#![blaze::sans_io]

use core::mem::{MaybeUninit, size_of, size_of_val};
use blaze_own::{Alloc, AllocFailure, cap::Vec as CapVec};

use crate::declared::{ByteEnum, FromByte, Layout};
use crate::writer::Block;
use crate::{FormatError, Offset, Record, Rel, Slice, Text};

/// A type every bit pattern of whose size is a value, viewed in place without a check of its
/// own: a [`Rel`] or a [`Slice`] (an `i32`, a `u32` and a zero-sized marker), whose targets
/// are checked when followed.
///
/// # Safety
///
/// Every `size_of::<Self>()` bytes at `align_of::<Self>()` are a valid `Self`.
pub(crate) unsafe trait AnyBits: Sized {}

// SAFETY: `#[repr(C)]` of an `O` (an `i8`, `i16` or `i32`) and a `PhantomData`: every
// `size_of::<O>()` bytes are one.
unsafe impl<T, O: Offset> AnyBits for Rel<T, O> {}
// SAFETY: `#[repr(C)]` of an `O`, an `O::Len` (the unsigned integer of `O`'s width, so no
// padding) and a `PhantomData`: every `2 * size_of::<O>()` bytes are one.
unsafe impl<T, O: Offset> AnyBits for Slice<T, O> {}
// SAFETY: `#[repr(transparent)]` over a `Slice<u8, O>`, which any bits are.
unsafe impl<O: Offset> AnyBits for Text<O> {}

pub(crate) fn offset_in(bytes: &[u8], buffer: &[u8]) -> u64 {
    crate::derive_record::usize_to_u64(bytes.as_ptr().addr().wrapping_sub(buffer.as_ptr().addr()))
}

/// Layout only. A typed read still requires Record validation or AnyBits.
pub(super) struct AlignedProof<'a, T> {
    bytes: &'a [u8],
    len: usize,
    of: core::marker::PhantomData<T>,
}

pub(super) fn fits<'a, T>(
    bytes: &'a [u8], len: usize, buffer: &[u8],
) -> Result<AlignedProof<'a, T>, FormatError> {
    match prefix::<T>(bytes, len) {
        Some(layout) if layout.bytes.len() == bytes.len() => Ok(layout),
        Some(_) | None => Err(FormatError::Invalid {
            at: offset_in(bytes, buffer),
            what: "a record of the wrong size or alignment",
        }),
    }
}

/// The caller bounds the available bytes (for a backward edge, at the field).
/// Multiplication and slicing establish the exact extent without adding endpoints.
pub(super) fn prefix<T>(available: &[u8], len: usize) -> Option<AlignedProof<'_, T>> {
    let bytes = available.get(..size_of::<T>().checked_mul(len)?)?;
    if bytes.as_ptr().addr() % core::mem::align_of::<T>() != 0 {
        return None;
    }
    Some(AlignedProof { bytes, len, of: core::marker::PhantomData })
}

/// The bytes of `values`.
pub(crate) fn bytes_of<T: Record>(values: &[T]) -> &[u8] {
    const { T::VERIFIED };
    // SAFETY: `values` is `size_of_val(values)` bytes, all initialised since `Record`'s
    // contract rules out padding (for a declared record, `VERIFIED` above refuses to compile
    // one whose fields don't fill it); `u8` needs no alignment, and the bytes borrow `values`.
    unsafe { core::slice::from_raw_parts(values.as_ptr().cast::<u8>(), size_of_val(values)) }
}

/// `bytes`, a part of `buffer`, as a `T`, once [`Record::check`] accepts them when `DEEP`
/// (with all they reach: what [`crate::open`] runs), else [`Record::check_shallow`] (which
/// a [`Record::SHALLOW_PLAIN`] `T` needs none of).
pub(super) fn view<'a, T: Record, const DEEP: bool>(
    layout: &AlignedProof<'a, T>, buffer: &[u8],
) -> Result<&'a T, FormatError> {
    const { T::VERIFIED };
    let bytes = layout.bytes;
    if layout.len != 1 {
        return Err(FormatError::OutOfBounds { at: offset_in(bytes, buffer) });
    }
    match DEEP {
        true => T::check(bytes, buffer)?,
        false if !T::SHALLOW_PLAIN => T::check_shallow(bytes, buffer)?,
        false => {}
    }
    // SAFETY: `fits` checked `bytes` is `size_of::<T>()` bytes at `T`'s alignment, and
    // `T::check` or `T::check_shallow` accepted them, or `T::SHALLOW_PLAIN` makes any of them
    // one, which `Record`'s contract makes a valid `T`; the reference borrows `bytes`.
    Ok(unsafe { &*bytes.as_ptr().cast::<T>() })
}

/// `bytes`, a part of `buffer`, as `len` `T`s, once each is checked as [`view`] checks one
/// (or at once for a [`Record::PLAIN`] `T`, or one [`Record::SHALLOW_PLAIN`] when not `DEEP`,
/// which any bytes are).
pub(super) fn view_slice<'a, T: Record, const DEEP: bool>(
    layout: &AlignedProof<'a, T>, buffer: &[u8],
) -> Result<&'a [T], FormatError> {
    check_slice::<T, DEEP>(layout, buffer)?;
    let (bytes, len) = (layout.bytes, layout.len);
    // SAFETY: check_slice checked size, alignment and the validity of each element,
    // including the single shared range for zero-sized elements. The slice borrows bytes.
    Ok(unsafe { core::slice::from_raw_parts(bytes.as_ptr().cast::<T>(), len) })
}

/// Arrays and slices validate the same sequence of element ranges.
pub(super) fn check_slice<T: Record, const DEEP: bool>(
    layout: &AlignedProof<'_, T>, buffer: &[u8],
) -> Result<(), FormatError> {
    const { T::VERIFIED };
    if layout.len == 0 || T::PLAIN || (!DEEP && T::SHALLOW_PLAIN) {
        return Ok(());
    }
    let validate = |item: &[u8]| match DEEP {
        true => T::check(item, buffer),
        false => T::check_shallow(item, buffer),
    };
    // ZSTs share one empty range. Otherwise size is a multiple of alignment,
    // so each complete chunk inherits the first element's layout proof.
    match size_of::<T>() {
        0 => validate(layout.bytes),
        size => layout.bytes.chunks_exact(size).try_for_each(validate),
    }
}

impl<'a, T> AlignedProof<'a, T> {
    pub(super) fn bytes(&self) -> &'a [u8] {
        self.bytes
    }

    pub(super) fn count(&self) -> usize {
        self.len
    }
}

/// `bytes`, a part of `buffer`, as an `H`, which any bytes of its size are.
pub(crate) fn in_place<'a, H: AnyBits>(
    bytes: &'a [u8],
    buffer: &[u8],
) -> Result<&'a H, FormatError> {
    let layout = fits::<H>(bytes, 1, buffer)?;
    // SAFETY: `fits` checked size and alignment, and `AnyBits` makes every such bytes an `H`.
    Ok(unsafe { &*layout.bytes.as_ptr().cast::<H>() })
}

/// The one byte of `value`, a fieldless enum one byte long: its discriminant. What a
/// [`ByteEnum`] record's check compares a byte with, so it accepts only the bytes of values.
pub(crate) fn enum_byte<S: FromByte>(value: &S) -> u8 {
    const { <ByteEnum as Layout<S>>::VERDICT.assert() };
    // SAFETY: the verdict above refuses to compile unless `S` is an enum one byte long whose
    // variants hold no fields, so its one byte is its discriminant, always initialised; `u8`
    // needs no alignment, and `value` is a valid `S` borrowed for the read.
    unsafe { *core::ptr::from_ref(value).cast::<u8>() }
}

/// The first `len` bytes of `blocks`.
pub(crate) fn blocks_bytes(blocks: &[Block], len: usize) -> &[u8] {
    let len = len.min(size_of_val(blocks));
    // SAFETY: a `Block` is `ALIGN` initialised bytes with no padding, so `blocks` holds at
    // least `len` of them (bounded above) in a row; the bytes borrow `blocks`.
    unsafe { core::slice::from_raw_parts(blocks.as_ptr().cast::<u8>(), len) }
}

/// Round without adding to `len`. Vec checks the array layout against isize::MAX before
/// allocating, so the returned block count times ALIGN fits even for a partial final block.
fn block_count(len: usize) -> usize {
    len / crate::ALIGN + usize::from(len % crate::ALIGN != 0)
}

fn try_block_storage(len: usize) -> Result<CapVec<MaybeUninit<Block>>, AllocFailure>
using alloc: Alloc<'_>
{
    CapVec::try_from_elem(MaybeUninit::uninit(), block_count(len))
}

pub(crate) fn try_copy_into_blocks(bytes: &[u8]) -> Result<CapVec<Block>, AllocFailure>
using alloc: Alloc<'_>
{
    let slots = try_block_storage(bytes.len())?;
    // SAFETY: try_block_storage rounded the source length up to whole blocks.
    Ok(unsafe { initialize_blocks(bytes, slots) })
}

pub(crate) fn copy_into_blocks(bytes: &[u8]) -> CapVec<Block> using alloc: Alloc<'_> {
    let slots = CapVec::from_elem(MaybeUninit::uninit(), block_count(bytes.len()));
    // SAFETY: slots holds exactly the rounded source length in blocks.
    unsafe { initialize_blocks(bytes, slots) }
}

/// Copies `bytes` into the fewest aligned blocks with a single bulk
/// copy and zeros only the trailing `< ALIGN` padding bytes of the final block (avoiding a
/// redundant full-buffer zero-fill and per-block loop).
///
/// # Safety
/// `slots.len()` must be `block_count(bytes.len())`.
unsafe fn initialize_blocks(
    bytes: &[u8],
    #[blaze::consumes] mut slots: CapVec<MaybeUninit<Block>>,
) -> CapVec<Block> {
    if !slots.is_empty() {
        let total = size_of_val(slots.as_slice());
        let tail = total - bytes.len();
        let dst = slots.as_mut_ptr().cast::<u8>();
        // SAFETY: the slots exclusively own `total` bytes, at least bytes.len(),
        // disjoint from the live source slice. Both pointers need only byte alignment.
        unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), dst, bytes.len()) };
        if tail > 0 {
            let padding = dst.wrapping_add(bytes.len());
            // SAFETY: this suffix ends exactly at `total` in the same allocation.
            unsafe { core::ptr::write_bytes(padding, 0, tail) };
        }
    }
    // SAFETY: all bytes of every block were copied or zeroed. Block has no padding.
    unsafe { slots.assume_init() }
}

#[cfg(test)]
mod tests {
    use super::{bytes_of, in_place, try_block_storage};
    use crate::{FormatError, Record, Rel, Slice, must_ok};
    use blaze_own::AllocFailure;

    fn view<'a, T: Record, const DEEP: bool>(bytes: &'a [u8], buffer: &[u8]) -> Result<&'a T, FormatError> {
        super::view::<T, DEEP>(&super::fits(bytes, 1, buffer)?, buffer)
    }

    fn view_slice<'a, T: Record, const DEEP: bool>(
        bytes: &'a [u8], count: usize, buffer: &[u8],
    ) -> Result<&'a [T], FormatError> {
        super::view_slice::<T, DEEP>(&super::fits(bytes, count, buffer)?, buffer)
    }
    /// 64 bytes at an address aligned to 16, as a buffer is.
    #[repr(C, align(16))]
    struct Buffer([u8; 64]);

    impl Buffer {
        fn of(bytes: &[u8]) -> Buffer {
            let mut buffer = Buffer([0; 64]);
            buffer.0[..bytes.len()].copy_from_slice(bytes);
            buffer
        }
    }

    #[test]
    fn views_read_the_words_stored_in_little_endian_order() {
        let values: [u32; 16] = core::array::from_fn(|n| {
            must_ok(u32::try_from(n), "16 words").wrapping_mul(2_654_435_761)
        });
        let bytes = bytes_of(&values);
        assert!(bytes.iter().copied().eq(values.iter().flat_map(|it| it.to_le_bytes())));
        let buffer = Buffer::of(bytes);
        let buffer = &buffer.0[..];
        for len in [0, 1, 7, 16] {
            assert_eq!(
                must_ok(view_slice::<u32, true>(&buffer[..4 * len], len, buffer), "deep view"),
                &values[..len]
            );
            assert_eq!(
                must_ok(view_slice::<u32, false>(&buffer[..4 * len], len, buffer), "shallow view"),
                &values[..len]
            );
        }
        assert_eq!(*must_ok(view::<u32, true>(&buffer[8..12], buffer), "deep word"), values[2]);
        assert_eq!(*must_ok(view::<u32, false>(&buffer[8..12], buffer), "shallow word"), values[2]);
        assert_eq!(
            *must_ok(view::<u64, true>(&buffer[8..16], buffer), "double word"),
            u64::from_le_bytes(must_ok(buffer[8..16].try_into(), "eight bytes"))
        );
        let slice = must_ok(in_place::<Slice<u32>>(&buffer[16..24], buffer), "slice header");
        assert_eq!(
            (slice.offset, slice.len),
            (i32::from_le_bytes(must_ok(buffer[16..20].try_into(), "offset bytes")), values[5])
        );
    }

    #[test]
    fn a_view_of_the_wrong_size_or_alignment_is_refused() {
        let buffer = Buffer::of(&[]);
        let buffer = &buffer.0[..];
        assert!(view::<u32, true>(&buffer[1..5], buffer).is_err());
        assert!(view::<u32, false>(&buffer[1..5], buffer).is_err());
        assert!(view::<u32, true>(&buffer[0..3], buffer).is_err());
        assert!(view::<u64, false>(&buffer[4..12], buffer).is_err());
        assert!(view_slice::<u32, true>(&buffer[0..8], 3, buffer).is_err());
        assert!(view_slice::<u32, false>(&buffer[2..10], 2, buffer).is_err());
        assert!(view_slice::<u32, false>(&buffer[0..8], usize::MAX, buffer).is_err());
        assert!(
            view_slice::<Slice<u32>, false>(&buffer[2..10], 1, buffer).is_err(),
            "a Slice off its alignment"
        );
        assert!(in_place::<Rel<u32>>(&buffer[2..6], buffer).is_err());
        let two = Buffer::of(&[2]);
        let two = &two.0[..1];
        assert!(view::<bool, true>(two, two).is_err(), "a bool of 2");
        assert!(view::<bool, false>(two, two).is_err(), "a bool of 2, shallow");
    }

    #[test]
    fn nonplain_zero_sized_sequences_validate_one_shared_range() {
        use core::sync::atomic::{AtomicUsize, Ordering};

        static VISITS: AtomicUsize = AtomicUsize::new(0);
        #[derive(Clone, Copy)]
        #[repr(C)]
        struct Empty;
        // SAFETY: an inhabited unit struct with no bytes or references.
        unsafe impl Record for Empty {
            const SCHEMA: crate::SchemaHash = crate::schema("zero-sized validation probe");
            fn check(bytes: &[u8], _: &[u8]) -> Result<(), FormatError> {
                assert!(bytes.is_empty());
                VISITS.fetch_add(1, Ordering::Relaxed);
                Ok(())
            }
        }

        must_ok(<[Empty; 17]>::check(&[], &[]), "deep array check");
        must_ok(<[Empty; 17]>::check_shallow(&[], &[]), "shallow array check");
        assert_eq!(must_ok(view_slice::<Empty, true>(&[], 17, &[]), "deep slice").len(), 17);
        assert_eq!(must_ok(view_slice::<Empty, false>(&[], 17, &[]), "shallow slice").len(), 17);
        assert!(must_ok(view_slice::<Empty, true>(&[], 0, &[]), "empty slice").is_empty());
        assert_eq!(VISITS.load(Ordering::Relaxed), 4);
    }

    #[test]
    fn rounded_block_layout_overflow_precedes_allocation() {
        // Exercise the length calculation without fabricating an invalid slice.
        let inline = blaze_own::Inline::<1>::new();
        let erased = blaze_own::Erased::new(&inline);
        for len in [usize::MAX >> 1, usize::MAX] {
            let result = with alloc = erased.handle() { try_block_storage(len) };
            match result {
                Err(AllocFailure::CapacityOverflow { .. }) => {}
                Err(other) => panic!("expected layout overflow, got {other:?}"),
                Ok(slots) => {
                    with alloc = erased.handle() { slots.free() };
                    panic!("oversized layout accepted");
                }
            }
        }
    }

    #[test]
    fn blocks_give_their_first_bytes() {
        let bytes: [u8; 256] = core::array::from_fn(|n| must_ok(u8::try_from(n), "byte index"));
        let alloc = blaze_own::testing::heap().alloc();
        for len in [0, 1, 15, 16, 17, 255] {
            let aligned = must_ok(crate::AlignedIn::try_copy_from(&bytes[..len], alloc), "aligned copy");
            assert_eq!(&*aligned, &bytes[..len]);
            assert!(aligned.as_ptr().addr() % crate::ALIGN == 0 || len == 0);
        }
    }
}
