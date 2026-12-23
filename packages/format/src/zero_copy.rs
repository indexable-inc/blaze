//! Fixed-width columns in an immutable BZEX01 payload. The enclosing extent
//! authenticates these bytes. The directory checks layout and canonical padding.
//! All loads use byte arrays, so a moved or unaligned mapping needs no scratch.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use core::marker::PhantomData;
use core::mem::{align_of, size_of};

use crate::ALIGN;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZeroCopyError {
    BadMagic,
    UnsupportedVersion,
    UnsupportedEndian,
    Truncated,
    OffsetOutOfBounds,
    LengthOverflow,
    UnalignedSection,
    BadPadding,
    TrailingBytes,
    SectionCount,
    ColumnType,
    LengthMismatch,
    UnsortedKeys,
}

use ZeroCopyError::{
    BadMagic, BadPadding, ColumnType, LengthMismatch, LengthOverflow, OffsetOutOfBounds,
    SectionCount, TrailingBytes, Truncated, UnalignedSection, UnsortedKeys, UnsupportedEndian,
    UnsupportedVersion,
};

mod private {
    pub trait Sealed {}
}

/// Every bit pattern is valid. The only implementors have an exact-size byte
/// array and spell out the byte order of each field, independent of host ABI.
pub trait FlatPod: private::Sealed + Copy + 'static {
    type Bytes: Default + AsRef<[u8]> + AsMut<[u8]>;
    const SIZE: usize = size_of::<Self>();
    const ALIGN: usize = align_of::<Self>();
    const TAG: u16;
    fn decode_le(bytes: Self::Bytes) -> Self;
    fn encode_le(self) -> Self::Bytes;
}

impl private::Sealed for u8 {}
impl FlatPod for u8 {
    type Bytes = [u8; 1];
    const TAG: u16 = 1;
    fn decode_le(bytes: Self::Bytes) -> Self { Self::from_le_bytes(bytes) }
    fn encode_le(self) -> Self::Bytes { self.to_le_bytes() }
}

impl private::Sealed for u16 {}
impl FlatPod for u16 {
    type Bytes = [u8; 2];
    const TAG: u16 = 2;
    fn decode_le(bytes: Self::Bytes) -> Self { Self::from_le_bytes(bytes) }
    fn encode_le(self) -> Self::Bytes { self.to_le_bytes() }
}

impl private::Sealed for u32 {}
impl FlatPod for u32 {
    type Bytes = [u8; 4];
    const TAG: u16 = 3;
    fn decode_le(bytes: Self::Bytes) -> Self { Self::from_le_bytes(bytes) }
    fn encode_le(self) -> Self::Bytes { self.to_le_bytes() }
}

impl private::Sealed for u64 {}
impl FlatPod for u64 {
    type Bytes = [u8; 8];
    const TAG: u16 = 4;
    fn decode_le(bytes: Self::Bytes) -> Self { Self::from_le_bytes(bytes) }
    fn encode_le(self) -> Self::Bytes { self.to_le_bytes() }
}

impl private::Sealed for i32 {}
impl FlatPod for i32 {
    type Bytes = [u8; 4];
    const TAG: u16 = 5;
    fn decode_le(bytes: Self::Bytes) -> Self { Self::from_le_bytes(bytes) }
    fn encode_le(self) -> Self::Bytes { self.to_le_bytes() }
}

impl private::Sealed for i64 {}
impl FlatPod for i64 {
    type Bytes = [u8; 8];
    const TAG: u16 = 6;
    fn decode_le(bytes: Self::Bytes) -> Self { Self::from_le_bytes(bytes) }
    fn encode_le(self) -> Self::Bytes { self.to_le_bytes() }
}

impl private::Sealed for [u8; 4] {}
impl FlatPod for [u8; 4] {
    type Bytes = Self;
    const TAG: u16 = 7;
    fn decode_le(bytes: Self::Bytes) -> Self { bytes }
    fn encode_le(self) -> Self::Bytes { self }
}

impl private::Sealed for [u8; 8] {}
impl FlatPod for [u8; 8] {
    type Bytes = Self;
    const TAG: u16 = 8;
    fn decode_le(bytes: Self::Bytes) -> Self { bytes }
    fn encode_le(self) -> Self::Bytes { self }
}

impl private::Sealed for [u8; 16] {}
impl FlatPod for [u8; 16] {
    type Bytes = Self;
    const TAG: u16 = 9;
    fn decode_le(bytes: Self::Bytes) -> Self { bytes }
    fn encode_le(self) -> Self::Bytes { self }
}

impl private::Sealed for [u8; 32] {}
impl FlatPod for [u8; 32] {
    type Bytes = Self;
    const TAG: u16 = 10;
    fn decode_le(bytes: Self::Bytes) -> Self { bytes }
    fn encode_le(self) -> Self::Bytes { self }
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct FlatIndexPair {
    pub start: u32,
    pub end: u32,
}

const _: () = assert!(size_of::<FlatIndexPair>() == 8 && align_of::<FlatIndexPair>() == align_of::<u32>());

impl private::Sealed for FlatIndexPair {}
impl FlatPod for FlatIndexPair {
    type Bytes = [u8; 8];
    const TAG: u16 = 11;
    fn decode_le([a, b, c, d, e, f, g, h]: Self::Bytes) -> Self {
        Self { start: u32::from_le_bytes([a, b, c, d]), end: u32::from_le_bytes([e, f, g, h]) }
    }
    fn encode_le(self) -> Self::Bytes {
        let [a, b, c, d] = self.start.to_le_bytes();
        let [e, f, g, h] = self.end.to_le_bytes();
        [a, b, c, d, e, f, g, h]
    }
}

fn end_of(offset: usize, count: usize, width: usize) -> Result<usize, ZeroCopyError> {
    offset.checked_add(count.checked_mul(width).ok_or(LengthOverflow)?).ok_or(LengthOverflow)
}

/// Round up to a nonzero power of two without wrapping.
pub fn align_up(offset: usize, alignment: usize) -> Result<usize, ZeroCopyError> {
    if !alignment.is_power_of_two() {
        return Err(UnalignedSection);
    }
    let mask = alignment - 1;
    Ok(offset.checked_add(mask).ok_or(LengthOverflow)? & !mask)
}

#[derive(Clone, Copy, Debug)]
pub struct ZeroCopySlice<'a, T: FlatPod> {
    bytes: &'a [u8],
    kind: PhantomData<T>,
}

impl<'a, T: FlatPod> ZeroCopySlice<'a, T> {
    /// For a column of an existing record whose own header defines its schema.
    /// For a standalone section directory use [`FlatSectionDir::section`].
    pub fn from_bytes(bytes: &'a [u8], offset: usize, count: usize) -> Result<Self, ZeroCopyError> {
        let end = end_of(offset, count, T::SIZE)?;
        if offset > bytes.len() {
            return Err(OffsetOutOfBounds);
        }
        Ok(Self { bytes: bytes.get(offset..end).ok_or(Truncated)?, kind: PhantomData })
    }

    pub fn as_bytes(&self) -> &'a [u8] { self.bytes }
    pub fn len(&self) -> usize { self.bytes.len() / T::SIZE }
    pub fn is_empty(&self) -> bool { self.bytes.is_empty() }
    pub fn is_aligned(&self) -> bool { self.bytes.as_ptr().addr().is_multiple_of(T::ALIGN) }

    #[inline]
    fn load(chunk: &[u8]) -> T {
        let mut bytes = T::Bytes::default();
        bytes.as_mut().copy_from_slice(chunk);
        T::decode_le(bytes)
    }

    // Only called with i < len(). Admission proved len() * SIZE fits.
    #[inline]
    fn at(&self, i: usize) -> T {
        let start = i * T::SIZE;
        Self::load(&self.bytes[start..start + T::SIZE])
    }

    pub fn get(&self, i: usize) -> Option<T> {
        if i < self.len() { Some(self.at(i)) } else { None }
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = T> + DoubleEndedIterator + 'a {
        self.bytes.chunks_exact(T::SIZE).map(Self::load)
    }
}

/// Parallel columns, strictly increasing keys. Ordering is checked once at admission.
#[derive(Clone, Copy, Debug)]
pub struct ZeroCopyTable<'a, K: FlatPod + Ord, V: FlatPod> {
    keys: ZeroCopySlice<'a, K>,
    values: ZeroCopySlice<'a, V>,
}

impl<'a, K: FlatPod + Ord, V: FlatPod> ZeroCopyTable<'a, K, V> {
    fn check_keys(keys: impl ExactSizeIterator<Item = K>, count: usize) -> Result<(), ZeroCopyError> {
        if keys.len() != count {
            return Err(LengthMismatch);
        }
        let mut previous = None;
        for key in keys {
            if previous.is_some_and(|p| p >= key) {
                return Err(UnsortedKeys);
            }
            previous = Some(key);
        }
        Ok(())
    }

    pub fn new(keys: ZeroCopySlice<'a, K>, values: ZeroCopySlice<'a, V>) -> Result<Self, ZeroCopyError> {
        Self::check_keys(keys.iter(), values.len())?;
        Ok(Self { keys, values })
    }

    pub fn encode_flat_aligned(
        bytes: &'a mut [u8], magic: [u8; 8], keys: &[K], values: &[V],
    ) -> Result<&'a [u8], ZeroCopyError> {
        Self::check_keys(keys.iter().copied(), values.len())?;
        let mut writer = FlatSectionWriter::new(bytes, magic, 2)?;
        writer.push(keys)?;
        writer.push(values)?;
        writer.finish()
    }

    pub fn from_bytes(bytes: &'a [u8], magic: [u8; 8]) -> Result<Self, ZeroCopyError> {
        let mut columns = [None, None];
        let dir = FlatSectionDir::scan(bytes, magic, &mut columns)?;
        if dir.len() != 2 {
            return Err(SectionCount);
        }
        let [keys, values] = columns;
        Self::new(keys.ok_or(SectionCount)?.typed()?, values.ok_or(SectionCount)?.typed()?)
    }

    pub fn len(&self) -> usize { self.keys.len() }
    pub fn is_empty(&self) -> bool { self.keys.is_empty() }
    pub fn get(&self, i: usize) -> Option<(K, V)> {
        Some((self.keys.get(i)?, self.values.at(i)))
    }
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (K, V)> + 'a {
        self.keys.iter().zip(self.values.iter())
    }

    pub fn binary_search(&self, key: &K) -> Result<usize, usize> {
        let mut lo = 0;
        let mut hi = self.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match self.keys.at(mid).cmp(key) {
                Ordering::Less => lo = mid + 1,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return Ok(mid),
            }
        }
        Err(lo)
    }

    pub fn lookup(&self, key: &K) -> Option<V> {
        match self.binary_search(key) {
            Ok(i) => Some(self.values.at(i)),
            Err(_) => None,
        }
    }
}

// Header: magic[8], version:u16, endian:u16, column count:u32.
// Entry: offset:u64, element count:u32, stride:u16, FlatPod tag:u16.
const HEADER: usize = 16;
const ENTRY: usize = 16;
const VERSION: u16 = 1;
const ENDIAN: u16 = 0x1234;

// Check every entry, including columns a reader never requests. Keep the
// wire tag and stride sourced from the same implementation as the writer.
const fn layout<T: FlatPod>() -> (u16, usize) {
    (T::TAG, T::SIZE)
}

const COLUMNS: &[(u16, usize)] = &[
    layout::<u8>(), layout::<u16>(), layout::<u32>(), layout::<u64>(),
    layout::<i32>(), layout::<i64>(), layout::<[u8; 4]>(), layout::<[u8; 8]>(),
    layout::<[u8; 16]>(), layout::<[u8; 32]>(), layout::<FlatIndexPair>(),
];

#[derive(Clone, Copy, Debug)]
pub struct FlatSectionDir<'a> {
    bytes: &'a [u8],
    header_end: usize,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<FlatSectionDir<'static>>() == 24);

fn length_overflow(_: core::num::TryFromIntError) -> ZeroCopyError {
    LengthOverflow
}

fn entry(bytes: &[u8; ENTRY]) -> Result<(usize, usize, usize, u16), ZeroCopyError> {
    let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = *bytes;
    let offset = u64::from_le_bytes([a, b, c, d, e, f, g, h]);
    let offset = usize::try_from(offset).map_err(length_overflow)?;
    let count = usize::try_from(u32::from_le_bytes([i, j, k, l])).map_err(length_overflow)?;
    let width = usize::from(u16::from_le_bytes([m, n]));
    let tag = u16::from_le_bytes([o, p]);
    Ok((offset, count, width, tag))
}

/// Borrow only the payload of a column admitted by the directory walk.
/// Each sealed tag fixes a unique stride, already checked against COLUMNS.
struct CheckedSection<'a> {
    bytes: &'a [u8],
    tag: u16,
}

impl<'a> CheckedSection<'a> {
    fn typed<T: FlatPod>(self) -> Result<ZeroCopySlice<'a, T>, ZeroCopyError> {
        if self.tag != T::TAG {
            return Err(ColumnType);
        }
        Ok(ZeroCopySlice { bytes: self.bytes, kind: PhantomData })
    }
}

impl<'a> FlatSectionDir<'a> {
    pub fn from_bytes(bytes: &'a [u8], magic: [u8; 8]) -> Result<Self, ZeroCopyError> {
        Self::scan(bytes, magic, &mut [])
    }

    fn scan(
        bytes: &'a [u8],
        magic: [u8; 8],
        columns: &mut [Option<CheckedSection<'a>>],
    ) -> Result<Self, ZeroCopyError> {
        let (prefix, rest) = bytes.split_first_chunk::<8>().ok_or(Truncated)?;
        if prefix != &magic {
            return Err(BadMagic);
        }
        let (version, rest) = rest.split_first_chunk().ok_or(Truncated)?;
        if u16::from_le_bytes(*version) != VERSION {
            return Err(UnsupportedVersion);
        }
        let (endian, rest) = rest.split_first_chunk().ok_or(Truncated)?;
        if u16::from_le_bytes(*endian) != ENDIAN {
            return Err(UnsupportedEndian);
        }
        let count = rest.first_chunk().ok_or(Truncated)?;
        let count = usize::try_from(u32::from_le_bytes(*count)).map_err(length_overflow)?;
        let header_end = end_of(HEADER, count, ENTRY)?;
        let entries = bytes.get(HEADER..header_end).ok_or(Truncated)?.as_chunks::<ENTRY>().0;
        let mut next = header_end;
        for (index, record) in entries.iter().enumerate() {
            let (offset, len, width, tag) = entry(record)?;
            if !offset.is_multiple_of(ALIGN) {
                return Err(UnalignedSection);
            }
            if offset != next {
                return Err(OffsetOutOfBounds);
            }
            if !COLUMNS.contains(&(tag, width)) {
                return Err(ColumnType);
            }
            let end = end_of(offset, len, width)?;
            next = align_up(end, ALIGN)?;
            if bytes.get(end..next).ok_or(Truncated)?.iter().any(|&b| b != 0) {
                return Err(BadPadding);
            }
            if let Some(slot) = columns.get_mut(index) {
                *slot = Some(CheckedSection { bytes: bytes.get(offset..end).ok_or(Truncated)?, tag });
            }
        }
        if next != bytes.len() {
            return Err(TrailingBytes);
        }
        Ok(Self { bytes, header_end })
    }

    pub fn len(&self) -> usize { (self.header_end - HEADER) / ENTRY }
    pub fn is_empty(&self) -> bool { self.header_end == HEADER }

    pub fn section<T: FlatPod>(&self, index: usize) -> Result<ZeroCopySlice<'a, T>, ZeroCopyError> {
        let directory = self.bytes.get(HEADER..self.header_end).ok_or(Truncated)?;
        let entries = directory.as_chunks::<ENTRY>().0;
        let (offset, len, width, tag) = entry(entries.get(index).ok_or(SectionCount)?)?;
        if width != T::SIZE || tag != T::TAG {
            return Err(ColumnType);
        }
        ZeroCopySlice::from_bytes(self.bytes, offset, len)
    }
}

/// Appends whole columns to caller-owned storage. A failed push leaves the
/// writer at the same section. Only finish exposes the completed image.
pub struct FlatSectionWriter<'a> {
    bytes: &'a mut [u8],
    next: usize,
    // Track sections in the same domain as the checked header count.
    index: u32,
    count: u32,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<FlatSectionWriter<'static>>() == 32);

impl<'a> FlatSectionWriter<'a> {
    pub fn new(bytes: &'a mut [u8], magic: [u8; 8], count: usize) -> Result<Self, ZeroCopyError> {
        let header_end = end_of(HEADER, count, ENTRY)?;
        let n = u32::try_from(count).map_err(length_overflow)?;
        if header_end > bytes.len() {
            return Err(Truncated);
        }
        // Invalidate even a reused image until every entry and payload is complete.
        // The enclosing extent still owns durable publication and authentication.
        bytes[8..10].fill(0);
        bytes[..8].copy_from_slice(&magic);
        bytes[10..12].copy_from_slice(&ENDIAN.to_le_bytes());
        bytes[12..16].copy_from_slice(&n.to_le_bytes());
        Ok(Self { bytes, next: header_end, index: 0, count: n })
    }

    pub fn push<T: FlatPod>(&mut self, column: &[T]) -> Result<(), ZeroCopyError> {
        if self.index == self.count {
            return Err(SectionCount);
        }
        let count = u32::try_from(column.len()).map_err(length_overflow)?;
        let offset = u64::try_from(self.next).map_err(length_overflow)?;
        let width = u16::try_from(T::SIZE).map_err(length_overflow)?;
        let end = end_of(self.next, column.len(), T::SIZE)?;
        let next = align_up(end, ALIGN)?;
        if next > self.bytes.len() {
            return Err(Truncated);
        }
        let index = usize::try_from(self.index).map_err(length_overflow)?;
        let directory = self.bytes.get_mut(HEADER..).ok_or(Truncated)?;
        let row = directory.as_chunks_mut::<ENTRY>().0.get_mut(index).ok_or(Truncated)?;
        row[..8].copy_from_slice(&offset.to_le_bytes());
        row[8..12].copy_from_slice(&count.to_le_bytes());
        row[12..14].copy_from_slice(&width.to_le_bytes());
        row[14..].copy_from_slice(&T::TAG.to_le_bytes());
        for (chunk, value) in self.bytes[self.next..end].chunks_exact_mut(T::SIZE).zip(column) {
            chunk.copy_from_slice(value.encode_le().as_ref());
        }
        self.bytes[end..next].fill(0);
        self.index += 1;
        self.next = next;
        Ok(())
    }

    pub fn finish(self) -> Result<&'a [u8], ZeroCopyError> {
        if self.index != self.count {
            return Err(SectionCount);
        }
        self.bytes[8..10].copy_from_slice(&VERSION.to_le_bytes());
        Ok(&self.bytes[..self.next])
    }
}

#[cfg(test)]
mod tests {
    use super::{
        BadMagic, BadPadding, ColumnType, FlatIndexPair, FlatSectionDir, FlatSectionWriter,
        LengthMismatch, LengthOverflow, OffsetOutOfBounds, SectionCount, TrailingBytes, Truncated,
        UnalignedSection, UnsortedKeys, UnsupportedEndian, UnsupportedVersion, ZeroCopySlice,
        ZeroCopyTable, align_of, align_up,
    };
    use crate::must_ok;

    #[global_allocator]
    static ALLOC: blaze_alloc_count::Counting = blaze_alloc_count::Counting;

    const MAGIC: [u8; 8] = *b"BZTEST01";
    type Table<'a> = ZeroCopyTable<'a, u32, FlatIndexPair>;
    const PAIRS: [FlatIndexPair; 2] = [
        FlatIndexPair { start: 0, end: 7 },
        FlatIndexPair { start: 7, end: u32::MAX },
    ];

    fn image(buf: &mut [u8]) -> &[u8] {
        must_ok(Table::encode_flat_aligned(buf, MAGIC, &[4, 256], &PAIRS), "encode_flat_aligned")
    }

    #[test]
    fn aligned_and_unaligned_subslices_borrow_the_same_columns() {
        assert!(blaze_alloc_count::installed());
        #[repr(align(16))]
        struct Buffer([u8; 96]);
        let mut buffer = Buffer([0xff; 96]);
        let mut expected = [0; 80];
        image(&mut expected);
        for shift in [0usize, 1, 2, 3, 7] {
            let bytes = image(&mut buffer.0[shift..]);
            assert_eq!(bytes, &expected[..]);
            assert_eq!(&bytes[48..56], &[4, 0, 0, 0, 0, 1, 0, 0]);
            blaze_alloc_count::assert_at_most(0, "borrowed flat table", || {
                let table = must_ok(Table::from_bytes(bytes, MAGIC), "from_bytes");
                assert_eq!(table.keys.as_bytes().as_ptr(), bytes[48..].as_ptr());
                assert_eq!(table.values.as_bytes().as_ptr(), bytes[64..].as_ptr());
                assert_eq!(table.keys.is_aligned(), shift.is_multiple_of(align_of::<u32>()));
                assert_eq!(table.len(), 2);
                assert!(!table.is_empty());
                assert_eq!(table.lookup(&256), Some(PAIRS[1]));
                assert_eq!(table.binary_search(&5), Err(1));
                assert_eq!(table.lookup(&0), None);
                assert_eq!(table.get(usize::MAX), None);
                assert!(table.iter().eq([(4, PAIRS[0]), (256, PAIRS[1])]));
            });
        }
    }

    #[test]
    fn single_key_and_slice_boundaries() {
        let mut buf = [0xff; 80];
        let bytes = must_ok(Table::encode_flat_aligned(&mut buf, MAGIC, &[7], &PAIRS[..1]), "encode_flat_aligned");
        let table = must_ok(Table::from_bytes(bytes, MAGIC), "from_bytes");
        assert_eq!(table.binary_search(&6), Err(0));
        assert_eq!(table.binary_search(&7), Ok(0));
        assert_eq!(table.binary_search(&8), Err(1));
        let mut rows = table.iter();
        assert_eq!(rows.len(), 1);
        assert_eq!(rows.next(), Some((7, PAIRS[0])));
        assert_eq!(rows.len(), 0);
        assert_eq!(rows.next(), None);
        assert_eq!(table.keys.iter().next_back(), Some(7));
        let empty = must_ok(ZeroCopySlice::<u64>::from_bytes(bytes, bytes.len(), 0), "from_bytes");
        assert!(empty.is_empty());
        assert_eq!(empty.get(0), None);
        assert_eq!(ZeroCopySlice::<u64>::from_bytes(bytes, usize::MAX, 0).err(), Some(OffsetOutOfBounds));
    }

    #[test]
    fn reject_bad_headers_sections_and_key_order() {
        let mut good = [0; 80];
        image(&mut good);
        for end in 0..good.len() {
            assert_eq!(Table::from_bytes(&good[..end], MAGIC).err(), Some(Truncated));
        }
        for (at, byte, error) in [
            (0, 0, BadMagic),
            (8, 2, UnsupportedVersion),
            (10, 0, UnsupportedEndian),
            (16, 49, UnalignedSection),
            (16, 96, OffsetOutOfBounds),
            (28, 0, ColumnType),
            (30, 5, ColumnType),
            (32, 48, OffsetOutOfBounds),
            (56, 1, BadPadding),
            (53, 0, UnsortedKeys),
        ] {
            let mut bad = good;
            bad[at] = byte;
            assert_eq!(Table::from_bytes(&bad, MAGIC).err(), Some(error), "at {at}");
        }
        let mut duplicate = good;
        duplicate[52..56].copy_from_slice(&4_u32.to_le_bytes());
        assert_eq!(Table::from_bytes(&duplicate, MAGIC).err(), Some(UnsortedKeys));
        assert_eq!(ZeroCopySlice::<u64>::from_bytes(&good, 0, usize::MAX).err(), Some(LengthOverflow));
        assert_eq!(ZeroCopySlice::<u64>::from_bytes(&good, usize::MAX, 1).err(), Some(LengthOverflow));
        assert_eq!(align_up(usize::MAX, 16), Err(LengthOverflow));
        assert_eq!(align_up(8, 0), Err(UnalignedSection));
        assert_eq!(align_up(usize::MAX, 1), Ok(usize::MAX));
        assert_eq!(align_up(8, 3), Err(UnalignedSection));
    }

    #[test]
    fn directory_validates_unrequested_columns() {
        let mut bytes = [0; 81];
        image(&mut bytes);
        let dir = must_ok(FlatSectionDir::from_bytes(&bytes[..80], MAGIC), "directory");
        assert_eq!(dir.len(), 2);
        assert_eq!(dir.section::<u32>(2).err(), Some(SectionCount));
        assert_eq!(dir.section::<u32>(usize::MAX).err(), Some(SectionCount));
        assert_eq!(FlatSectionDir::from_bytes(&bytes, MAGIC).err(), Some(TrailingBytes));
        let mut bad = bytes;
        bad[46] = 0xff;
        assert_eq!(FlatSectionDir::from_bytes(&bad[..80], MAGIC).err(), Some(ColumnType));
        bad = bytes;
        bad[44] = 4;
        assert_eq!(FlatSectionDir::from_bytes(&bad[..80], MAGIC).err(), Some(ColumnType));
        bad = bytes;
        bad[32..40].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(FlatSectionDir::from_bytes(&bad[..80], MAGIC).is_err());
    }

    #[test]
    fn incomplete_and_empty_tables_are_distinct() {
        let mut bytes = [0; 48];
        assert_eq!(Table::encode_flat_aligned(&mut bytes, MAGIC, &[5], &PAIRS), Err(LengthMismatch));
        assert_eq!(Table::encode_flat_aligned(&mut bytes, MAGIC, &[5, 4], &PAIRS), Err(UnsortedKeys));
        let mut w = must_ok(FlatSectionWriter::new(&mut bytes, MAGIC, 2), "new");
        assert_eq!(w.push(&[1_u32]), Err(Truncated));
        must_ok(w.push::<u32>(&[]), "push empty section");
        assert_eq!(w.finish(), Err(SectionCount));
        let mut w = must_ok(FlatSectionWriter::new(&mut bytes, MAGIC, 2), "new");
        must_ok(w.push::<u32>(&[]), "push empty section");
        must_ok(w.push::<FlatIndexPair>(&[]), "push empty section");
        assert_eq!(w.push::<u8>(&[]), Err(SectionCount));
        let table = must_ok(Table::from_bytes(must_ok(w.finish(), "finish table"), MAGIC), "from_bytes");
        assert!(table.is_empty());
        assert_eq!(table.lookup(&0), None);
        // The old second entry still describes a valid empty column.
        let mut w = must_ok(FlatSectionWriter::new(&mut bytes, MAGIC, 2), "reuse");
        must_ok(w.push::<u32>(&[]), "replace first section");
        assert_eq!(w.finish(), Err(SectionCount));
        assert_eq!(Table::from_bytes(&bytes, MAGIC).err(), Some(UnsupportedVersion));
    }
}
