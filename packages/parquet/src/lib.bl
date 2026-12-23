//! Flat Parquet files with one Zstandard PLAIN data page per column per group.
//! Concatenate every group and the final footer. Discard the file on any error.
#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

use blaze_own::{AllocFailure, Vec};
use blaze_zstd::{CompressOpts, ZstdEncoder, ZstdError};
use core::{alloc::Allocator, fmt};

#[derive(Clone, Copy, PartialEq)]
pub enum Type {
    Utf8,
    Integer,
    OptionalInteger,
}

impl Type {
    fn physical(self) -> u32 {
        match self {
            Self::Utf8 => 6, // BYTE_ARRAY
            Self::Integer | Self::OptionalInteger => 2, // INT64
        }
    }
}

pub enum Column<'a, S> {
    Utf8(&'a [S]),
    Integer(&'a [i64]),
    OptionalInteger(&'a [Option<i64>]),
}

#[derive(Debug)]
pub enum Error {
    InvalidSchema,
    WrongGroup,
    TooLarge,
    Allocation(AllocFailure),
    Compression(ZstdError),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Parquet write failed: {self:?}")
    }
}
impl core::error::Error for Error {}

impl From<AllocFailure> for Error {
    fn from(e: AllocFailure) -> Self { Self::Allocation(e) }
}
impl From<ZstdError> for Error {
    fn from(e: ZstdError) -> Self { Self::Compression(e) }
}

type Result<T> = core::result::Result<T, Error>;

fn size(n: usize) -> Result<u32> {
    let signed = i32::try_from(n).map_err(|_| Error::TooLarge)?;
    u32::try_from(signed).map_err(|_| Error::TooLarge)
}

// Thrift compact protocol. Each field tag packs the field id delta and wire type.
// All integer metadata here is nonnegative, so zigzag encoding is a left shift.
struct Bytes<A: Allocator>(Vec<u8, A>);

impl<A: Allocator> Bytes<A> {
    fn put(&mut self, bytes: &[u8]) -> Result<()> {
        self.0.try_extend_from_slice(bytes)?;
        Ok(())
    }

    fn unsigned(&mut self, mut n: u64) -> Result<()> {
        while n >= 128 {
            self.put(&[n.to_le_bytes()[0] | 128])?;
            n >>= 7;
        }
        self.put(&[n.to_le_bytes()[0]])
    }

    fn int(&mut self, value: u32) -> Result<()> {
        self.put(&[0x15])?;
        self.unsigned(u64::from(value) << 1)
    }

    fn long(&mut self, value: u64) -> Result<()> {
        self.put(&[0x16])?;
        self.unsigned(value.checked_mul(2).ok_or(Error::TooLarge)?)
    }

    fn structs(&mut self, n: u32) -> Result<()> {
        if n < 15 {
            self.put(&[0x19, (n.to_le_bytes()[0] << 4) | 12])
        } else {
            self.put(&[0x19, 0xfc])?;
            self.unsigned(n.into())
        }
    }

    fn name(&mut self, name: &str) -> Result<()> {
        self.unsigned(size(name.len())?.into())?;
        self.put(name.as_bytes())
    }

    fn page<S: AsRef<str>>(&mut self, column: &Column<'_, S>) -> Result<()> {
        self.0.clear();
        match column {
            Column::Utf8(values) => {
                for value in values.iter() {
                    let text = value.as_ref();
                    size(self.0.len().checked_add(4).and_then(|n| n.checked_add(text.len())).ok_or(Error::TooLarge)?)?;
                    self.put(&size(text.len())?.to_le_bytes())?;
                    self.put(text.as_bytes())?;
                }
            }
            Column::Integer(values) => {
                size(values.len().checked_mul(8).ok_or(Error::TooLarge)?)?;
                for n in values.iter() {
                    self.put(&n.to_le_bytes())?;
                }
            }
            Column::OptionalInteger(values) => {
                // One bit-packed run, one definition bit per row, padded to eight.
                let bytes = size(values.len())?.div_ceil(8);
                let run = (u64::from(bytes) << 1) | 1;
                let width = 64u32.saturating_sub(run.leading_zeros()).div_ceil(7);
                let levels = bytes.checked_add(width).ok_or(Error::TooLarge)?;
                let header = usize::try_from(levels.checked_add(4).ok_or(Error::TooLarge)?).map_err(|_| Error::TooLarge)?;
                size(values.iter().flatten().count().checked_mul(8).and_then(|n| n.checked_add(header)).ok_or(Error::TooLarge)?)?;
                self.put(&levels.to_le_bytes())?;
                self.unsigned(run)?;
                for chunk in values.chunks(8) {
                    let mut bits = 0u8;
                    for (bit, n) in chunk.iter().enumerate() {
                        bits |= u8::from(n.is_some()).wrapping_shl(bit as u32); // bit < 8
                    }
                    self.put(&[bits])?;
                }
                for n in values.iter().flatten() {
                    self.put(&n.to_le_bytes())?;
                }
            }
        }
        Ok(())
    }

    fn chunk(&mut self, name: &str, kind: Type, rows: u32, offset: u64, raw: u64, stored: u64) -> Result<()> {
        self.put(&[0x26, 0, 0x1c])?; // deprecated file_offset = 0, inline ColumnMetaData
        self.int(kind.physical())?;
        self.put(&[0x19, 0x25, 0, 6])?; // encodings [PLAIN, RLE]
        self.put(&[0x19, 0x18])?; // path_in_schema [name]
        self.name(name)?;
        self.int(6)?; // ZSTD
        self.long(rows.into())?;
        self.long(raw)?;
        self.long(stored)?;
        self.put(&[0x26])?; // field 9: data_page_offset
        self.unsigned(offset.checked_mul(2).ok_or(Error::TooLarge)?)?;
        self.put(&[0, 0])
    }
}

pub struct Writer<'a, A: Allocator + Copy> {
    table: &'a str,
    fields: &'a [(&'a str, Type)],
    encoder: ZstdEncoder<A>,
    groups: Bytes<A>,
    count: u32,
    total: u64,
    offset: u64,
}

impl<'a, A: Allocator + Copy> Writer<'a, A> {
    pub fn new_in(table: &'a str, fields: &'a [(&'a str, Type)], alloc: A) -> Result<Self> {
        if table.is_empty() || fields.is_empty() { return Err(Error::InvalidSchema); }
        size(fields.len().checked_add(1).ok_or(Error::TooLarge)?)?;
        for (i, &(name, _)) in fields.iter().enumerate() {
            if name.is_empty() || fields.iter().take(i).any(|f| f.0 == name) {
                return Err(Error::InvalidSchema);
            }
        }
        Ok(Self {
            table, fields, encoder: ZstdEncoder::try_new_in(alloc)?,
            groups: Bytes(Vec::new_in(alloc)), count: 0, total: 0, offset: 4,
        })
    }

    /// Return bytes to append to the file. Failed groups leave the file position unchanged.
    pub fn group<S: AsRef<str>>(&mut self, columns: &[Column<'_, S>]) -> Result<Vec<u8, A>> {
        if columns.len() != self.fields.len() { return Err(Error::WrongGroup); }
        let alloc = *self.groups.0.allocator();
        let mut out = Bytes(Vec::new_in(alloc));
        let mut metadata = Bytes(Vec::new_in(alloc));
        let mut page = Bytes(Vec::new_in(alloc));
        if self.count == 0 { out.put(b"PAR1")?; }
        let mut offset = self.offset;
        let mut raw = 0u64;
        let mut rows = 0u32;
        metadata.structs(size(columns.len())?)?;
        for (&(name, kind), column) in self.fields.iter().zip(columns) {
            let (actual, len) = match column {
                Column::Utf8(v) => (Type::Utf8, v.len()),
                Column::Integer(v) => (Type::Integer, v.len()),
                Column::OptionalInteger(v) => (Type::OptionalInteger, v.len()),
            };
            let n = size(len)?;
            if kind != actual || n == 0 || (rows != 0 && n != rows) {
                return Err(Error::WrongGroup);
            }
            rows = n;
            page.page(column)?;
            let plain = size(page.0.len())?;
            let compressed = self.encoder.compress(page.0.as_slice(), CompressOpts::DEFAULT)?;
            let packed = size(compressed.len())?;
            let start = out.0.len();
            out.int(0)?; // DATA_PAGE
            out.int(plain)?;
            out.int(packed)?;
            out.put(&[0x2c])?; // field 5: DataPageHeader
            out.int(rows)?;
            out.int(0)?; // PLAIN
            out.int(3)?; // RLE definition levels
            out.int(3)?; // RLE repetition levels
            out.put(&[0, 0])?;
            let header = u64::from(size(out.0.len().saturating_sub(start))?);
            out.put(compressed.as_slice())?;
            let uncompressed = header + u64::from(plain);
            let stored = header + u64::from(packed);
            metadata.chunk(name, kind, rows, offset, uncompressed, stored)?;
            raw = raw.checked_add(uncompressed).ok_or(Error::TooLarge)?;
            offset = offset.checked_add(stored).ok_or(Error::TooLarge)?;
        }
        metadata.long(raw)?;
        metadata.long(rows.into())?;
        metadata.put(&[0])?;
        let total = self.total.checked_add(rows.into()).ok_or(Error::TooLarge)?;
        i64::try_from(total).map_err(|_| Error::TooLarge)?;
        let count = self.count.checked_add(1).ok_or(Error::TooLarge)?;
        i32::try_from(count).map_err(|_| Error::TooLarge)?;
        self.groups.put(metadata.0.as_slice())?;
        self.offset = offset;
        self.total = total;
        self.count = count;
        Ok(out.0)
    }

    /// Emit file metadata and the trailer, including the header for an empty table.
    pub fn finish(self) -> Result<Vec<u8, A>> {
        let mut out = Bytes(Vec::new_in(*self.groups.0.allocator()));
        if self.count == 0 { out.put(b"PAR1")?; }
        let start = out.0.len();
        out.int(1)?; // FileMetaData.version
        let n = size(self.fields.len())?;
        out.structs(n.checked_add(1).ok_or(Error::TooLarge)?)?;
        out.put(&[0x48])?; // root SchemaElement.name
        out.name(self.table)?;
        out.int(n)?;
        out.put(&[0])?;
        for &(name, kind) in self.fields {
            out.int(kind.physical())?;
            out.put(&[0x25])?; // field 3: repetition_type
            out.unsigned(if kind == Type::OptionalInteger { 2 } else { 0 })?;
            out.put(&[0x18])?;
            out.name(name)?;
            if kind == Type::Utf8 {
                out.put(&[0x25, 0])?; // field 6: converted_type UTF8
            }
            out.put(&[0])?;
        }
        out.long(self.total)?;
        out.structs(self.count)?;
        out.put(self.groups.0.as_slice())?;
        out.put(&[0])?;
        let len = size(out.0.len().saturating_sub(start))?;
        out.put(&len.to_le_bytes())?;
        out.put(b"PAR1")?;
        Ok(out.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::testing::heap;

    #[test]
    fn nullable_page_packs_little_endian_bits_and_skips_nulls() {
        let mut page = Bytes(Vec::new_in(heap().alloc()));
        let values = [None, Some(5), None, None, None, None, None, None, Some(-1)];
        let col: Column<'_, &str> = Column::OptionalInteger(&values);
        page.page(&col).expect("page");
        assert_eq!(page.0.as_slice(), &[
            3, 0, 0, 0, 5, 2, 1, 5, 0, 0, 0, 0, 0, 0, 0,
            255, 255, 255, 255, 255, 255, 255, 255,
        ]);
    }

    #[test]
    fn empty_table_keeps_schema() {
        let file = Writer::new_in("t", &[("x", Type::Integer)], heap().alloc())
            .expect("schema").finish().expect("footer");
        assert_eq!(file.as_slice(), &[
            80, 65, 82, 49, 0x15, 2, 0x19, 0x2c,
            0x48, 1, b't', 0x15, 2, 0,
            0x15, 4, 0x25, 0, 0x18, 1, b'x', 0,
            0x16, 0, 0x19, 0x0c, 0, 23, 0, 0, 0, 80, 65, 82, 49,
        ]);
    }

    #[test]
    fn failed_group_does_not_advance_offsets() {
        let fields = [("s", Type::Utf8), ("n", Type::Integer)];
        let mut writer = Writer::new_in("t", &fields, heap().alloc()).expect("schema");
        let bad = [Column::Utf8(&["ok"]), Column::Integer(&[])];
        assert!(matches!(writer.group(&bad), Err(Error::WrongGroup)));
        let good = [Column::Utf8(&["ok"]), Column::Integer(&[3])];
        let first = writer.group(&good).expect("first");
        let second = writer.group(&good).expect("second");
        assert_eq!(first.as_slice().strip_prefix(b"PAR1"), Some(second.as_slice()));
        assert_eq!(writer.total, 2);
        assert_eq!(writer.offset, u64::try_from(first.len() + second.len()).expect("offset"));
        assert!(writer.finish().expect("footer").as_slice().ends_with(b"PAR1"));
    }
}
