//! Parquet's footer and page headers (parquet-format's `parquet.thrift`), the fields this crate
//! writes and reads: each struct encoded and decoded by hand in the compact protocol. A field
//! a reader has no use for is skipped; a field of a known id and another type is refused.

use core::{alloc::Allocator, mem::size_of};

use blaze_int::Int;
use blaze_own::{DropWith, Erased, String, Vec, cap, replace_linear};

use crate::{
    ParquetError,
    thrift::{BINARY, BYTE, ByteSink, I16, I32, I64, In, LIST, STRUCT, Struct},
};

/// `Type`: a leaf's physical type.
pub mod physical {
    pub const BOOLEAN: i32 = 0;
    pub const INT32: i32 = 1;
    pub const INT64: i32 = 2;
    pub const INT96: i32 = 3;
    pub const FLOAT: i32 = 4;
    pub const DOUBLE: i32 = 5;
    pub const BYTE_ARRAY: i32 = 6;
    pub const FIXED_LEN_BYTE_ARRAY: i32 = 7;
}

/// `FieldRepetitionType`.
pub mod repetition {
    pub const REQUIRED: i32 = 0;
    pub const OPTIONAL: i32 = 1;
    pub const REPEATED: i32 = 2;
}

/// `ConvertedType`, the annotations older readers read.
pub mod converted {
    pub const UTF8: i32 = 0;
    pub const MAP: i32 = 1;
    pub const MAP_KEY_VALUE: i32 = 2;
    pub const LIST: i32 = 3;
    pub const DECIMAL: i32 = 5;
    pub const DATE: i32 = 6;
    pub const TIME_MILLIS: i32 = 7;
    pub const TIMESTAMP_MILLIS: i32 = 9;
    pub const TIMESTAMP_MICROS: i32 = 10;
    pub const UINT_8: i32 = 11;
    pub const UINT_16: i32 = 12;
    pub const UINT_32: i32 = 13;
    pub const UINT_64: i32 = 14;
    pub const INT_8: i32 = 15;
    pub const INT_16: i32 = 16;
    pub const INT_32: i32 = 17;
    pub const INT_64: i32 = 18;
}

/// `Encoding`.
pub mod encoding {
    pub const PLAIN: i32 = 0;
    pub const PLAIN_DICTIONARY: i32 = 2;
    pub const RLE: i32 = 3;
    pub const BIT_PACKED: i32 = 4;
    pub const DELTA_BINARY_PACKED: i32 = 5;
    pub const DELTA_LENGTH_BYTE_ARRAY: i32 = 6;
    pub const DELTA_BYTE_ARRAY: i32 = 7;
    pub const RLE_DICTIONARY: i32 = 8;
}

/// `CompressionCodec`.
pub mod codec {
    pub const UNCOMPRESSED: i32 = 0;
    pub const ZSTD: i32 = 6;
    pub const LZ4_RAW: i32 = 7;
}

/// `PageType`.
pub mod page {
    pub const DATA_PAGE: i32 = 0;
    pub const INDEX_PAGE: i32 = 1;
    pub const DICTIONARY_PAGE: i32 = 2;
    pub const DATA_PAGE_V2: i32 = 3;
}

/// `TimeUnit`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TimeUnit {
    Millis,
    Micros,
    Nanos,
}

/// `LogicalType`, the union, its arms this crate names; another arm is `Other` by its id.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Logical {
    String,
    Map,
    List,
    Enum,
    Decimal { scale: i32, precision: i32 },
    Date,
    Time { utc: bool, unit: TimeUnit },
    Timestamp { utc: bool, unit: TimeUnit },
    Integer { bits: i8, signed: bool },
    Unknown,
    Json,
    Bson,
    Uuid,
    Float16,
    Other(i16),
}

/// `SchemaElement`: a node of the schema's tree, depth first.
pub struct SchemaElement<A: Allocator> {
    pub ty: Option<i32>,
    pub type_length: Option<i32>,
    pub repetition: Option<i32>,
    pub(crate) alloc: A,
    pub(crate) name: cap::String,
    pub num_children: Option<i32>,
    pub converted: Option<i32>,
    pub scale: Option<i32>,
    pub precision: Option<i32>,
    pub field_id: Option<i32>,
    pub logical: Option<Logical>,
}

impl<A: Allocator> Drop for SchemaElement<A> {
    fn drop(&mut self) {
        let storage = Erased::new(&self.alloc);
        replace_linear(&mut self.name, cap::String::new()).drop_with(storage.handle());
    }
}

impl<A: Allocator> PartialEq for SchemaElement<A> {
    fn eq(&self, other: &SchemaElement<A>) -> bool {
        self.ty == other.ty
            && self.type_length == other.type_length
            && self.repetition == other.repetition
            && self.name.as_str() == other.name.as_str()
            && self.num_children == other.num_children
            && self.converted == other.converted
            && self.scale == other.scale
            && self.precision == other.precision
            && self.field_id == other.field_id
            && self.logical == other.logical
    }
}

/// `Statistics`.
pub struct Statistics<A: Allocator> {
    pub(crate) alloc: A,
    pub(crate) max: Option<cap::Vec<u8>>,
    pub(crate) min: Option<cap::Vec<u8>>,
    pub null_count: Option<i64>,
    pub distinct_count: Option<i64>,
    pub(crate) max_value: Option<cap::Vec<u8>>,
    pub(crate) min_value: Option<cap::Vec<u8>>,
}

impl<A: Allocator> Drop for Statistics<A> {
    fn drop(&mut self) {
        let storage = Erased::new(&self.alloc);
        replace_linear(&mut self.max, None).drop_with(storage.handle());
        replace_linear(&mut self.min, None).drop_with(storage.handle());
        replace_linear(&mut self.max_value, None).drop_with(storage.handle());
        replace_linear(&mut self.min_value, None).drop_with(storage.handle());
    }
}

/// `ColumnMetaData`.
pub struct ColumnMeta<A: Allocator> {
    pub ty: i32,
    pub(crate) alloc: A,
    pub(crate) encodings: cap::Vec<i32>,
    pub path: Vec<String<A>, A>,
    pub codec: i32,
    pub num_values: i64,
    pub total_uncompressed_size: i64,
    pub total_compressed_size: i64,
    pub data_page_offset: i64,
    pub index_page_offset: Option<i64>,
    pub dictionary_page_offset: Option<i64>,
    pub statistics: Option<Statistics<A>>,
}

impl<A: Allocator> Drop for ColumnMeta<A> {
    fn drop(&mut self) {
        let storage = Erased::new(&self.alloc);
        replace_linear(&mut self.encodings, cap::Vec::new()).drop_with(storage.handle());
    }
}

impl<A: Allocator> ColumnMeta<A> {
    /// Where the chunk's bytes begin: its dictionary page, when it has one, else its first data
    /// page.
    pub fn start(&self) -> i64 {
        match self.dictionary_page_offset {
            Some(it) if it > 0 && it < self.data_page_offset => it,
            Some(_) | None => self.data_page_offset,
        }
    }
}

/// `ColumnChunk`.
pub struct ColumnChunk<A: Allocator> {
    pub file_path: Option<String<A>>,
    pub file_offset: i64,
    pub meta: Option<ColumnMeta<A>>,
}

impl<A: Allocator> ColumnChunk<A> {
    /// Only local chunks have page offsets relative to this file.
    pub(crate) fn local_meta(&self) -> Option<&ColumnMeta<A>> {
        match &self.file_path {
            Some(path) if !path.as_str().is_empty() => None,
            Some(_) | None => self.meta.as_ref(),
        }
    }
}

/// `RowGroup`.
pub struct RowGroup<A: Allocator> {
    pub columns: Vec<ColumnChunk<A>, A>,
    pub total_byte_size: i64,
    pub num_rows: i64,
    pub file_offset: Option<i64>,
    pub total_compressed_size: Option<i64>,
    pub ordinal: Option<i16>,
}

/// `KeyValue`.
pub struct KeyValue<A: Allocator> {
    pub key: String<A>,
    pub value: Option<String<A>>,
}

/// `FileMetaData`: the footer.
pub struct FileMeta<A: Allocator> {
    pub(crate) alloc: A,
    pub version: i32,
    pub(crate) schema: cap::Vec<SchemaElement<A>>,
    pub num_rows: i64,
    pub row_groups: Vec<RowGroup<A>, A>,
    pub key_value: Vec<KeyValue<A>, A>,
    pub(crate) created_by: Option<cap::String>,
    /// How many `TypeDefinedOrder` column orders it gives (one a leaf when written): min and
    /// max are by the logical type's order.
    pub column_orders: usize,
}

impl<A: Allocator> Drop for FileMeta<A> {
    fn drop(&mut self) {
        let storage = Erased::new(&self.alloc);
        replace_linear(&mut self.schema, cap::Vec::new()).drop_with(storage.handle());
        replace_linear(&mut self.created_by, None).drop_with(storage.handle());
    }
}

impl<A: Allocator> FileMeta<A> {
    /// The value of key `key`, when it has one.
    pub fn value(&self, key: &str) -> Option<&str> {
        self.key_value.iter().find(|it| it.key.as_str() == key)?.value.as_ref().map(|it| it.as_str())
    }
}

impl<A: Allocator + Copy> Statistics<A> {
    pub(crate) fn new(alloc: A) -> Self {
        Self {
            alloc, max: None, min: None, null_count: None, distinct_count: None, max_value: None, min_value: None,
        }
    }

    fn try_clone_in(&self, alloc: A) -> Result<Self, ParquetError> {
        let mut out = Self::new(alloc);
        out.null_count = self.null_count;
        out.distinct_count = self.distinct_count;
        for (src, dest) in [
            (&self.max, &mut out.max),
            (&self.min, &mut out.min),
            (&self.max_value, &mut out.max_value),
            (&self.min_value, &mut out.min_value),
        ] {
            if let Some(bytes) = src {
                copy_statistic(bytes, dest, alloc)?;
            }
        }
        Ok(out)
    }
}

impl<A: Allocator + Copy> ColumnMeta<A> {
    pub(crate) fn try_clone_in(&self, alloc: A) -> Result<Self, ParquetError> {
        let path = self.path.try_clone_in(alloc).map_err(|_| ParquetError::TooLarge {
            column: crate::column_name(""), what: "column path copy allocation refused",
        })?;
        let statistics = self.statistics.as_ref().map(|s| s.try_clone_in(alloc)).transpose()?;
        let storage = Erased::new(&alloc);
        let encodings = with alloc = storage.handle() { self.encodings.try_clone_in() };
        let Ok(encodings) = encodings else {
            return Err(ParquetError::TooLarge {
                column: crate::column_name(""), what: "column encoding copy allocation refused",
            });
        };
        Ok(ColumnMeta {
            alloc,
            ty: self.ty,
            encodings,
            path,
            codec: self.codec,
            num_values: self.num_values,
            total_uncompressed_size: self.total_uncompressed_size,
            total_compressed_size: self.total_compressed_size,
            data_page_offset: self.data_page_offset,
            index_page_offset: self.index_page_offset,
            dictionary_page_offset: self.dictionary_page_offset,
            statistics,
        })
    }
}

impl<A: Allocator + Copy> KeyValue<A> {
    pub(crate) fn try_clone_in(&self, alloc: A) -> Result<Self, ParquetError> {
        Ok(KeyValue {
            key: owned(self.key.as_str(), alloc)?,
            value: self.value.as_ref().map(|v| owned(v.as_str(), alloc)).transpose()?,
        })
    }
}

impl<A: Allocator + Copy> SchemaElement<A> {
    pub(crate) fn try_clone_in(&self, alloc: A) -> Result<Self, ParquetError> {
        let storage = Erased::new(&alloc);
        let name = with alloc = storage.handle() { cap::String::try_from_str(self.name.as_str()) };
        let Ok(name) = name else {
            return Err(ParquetError::TooLarge {
                column: crate::column_name(""), what: "schema name copy allocation refused",
            });
        };
        Ok(SchemaElement {
            alloc,
            ty: self.ty,
            type_length: self.type_length,
            repetition: self.repetition,
            name,
            num_children: self.num_children,
            converted: self.converted,
            scale: self.scale,
            precision: self.precision,
            field_id: self.field_id,
            logical: self.logical,
        })
    }
}

/// `DataPageHeader` and `DataPageHeaderV2`, as one: what a reader needs of either.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DataHeader {
    pub num_values: i32,
    pub encoding: i32,
    pub definition_level_encoding: i32,
    pub repetition_level_encoding: i32,
    /// v2 only: the levels' lengths, before the values.
    pub definition_levels_byte_length: i32,
    pub repetition_levels_byte_length: i32,
    /// v2 only: whether the values (not the levels) are compressed; true when unsaid.
    pub is_compressed: bool,
}

/// `PageHeader`, what a reader needs of it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PageHeader {
    pub ty: i32,
    pub uncompressed_page_size: i32,
    pub compressed_page_size: i32,
    pub data: Option<DataHeader>,
    /// A dictionary page's value count and encoding.
    pub dictionary: Option<(i32, i32)>,
}

// --- writing ---

fn write_logical<S: ByteSink>(s: &mut Struct<'_, S>, logical: Logical) {
    let unit = |s: &mut Struct<'_, S>, unit: TimeUnit| {
        let id = match unit {
            TimeUnit::Millis => 1,
            TimeUnit::Micros => 2,
            TimeUnit::Nanos => 3,
        };
        s.empty(id);
    };
    match logical {
        Logical::String => s.empty(1),
        Logical::Map => s.empty(2),
        Logical::List => s.empty(3),
        Logical::Enum => s.empty(4),
        Logical::Decimal { scale, precision } => s.strukt(5, |s| {
            s.i32(1, scale);
            s.i32(2, precision);
        }),
        Logical::Date => s.empty(6),
        Logical::Time { utc, unit: u } => s.strukt(7, |s| {
            s.bool(1, utc);
            s.strukt(2, |s| unit(s, u));
        }),
        Logical::Timestamp { utc, unit: u } => s.strukt(8, |s| {
            s.bool(1, utc);
            s.strukt(2, |s| unit(s, u));
        }),
        Logical::Integer { bits, signed } => s.strukt(10, |s| {
            s.i8(1, bits);
            s.bool(2, signed);
        }),
        Logical::Unknown => s.empty(11),
        Logical::Json => s.empty(12),
        Logical::Bson => s.empty(13),
        Logical::Uuid => s.empty(14),
        Logical::Float16 => s.empty(15),
        Logical::Other(id) => s.empty(id),
    }
}

fn write_schema_element<S: ByteSink, A: Allocator>(s: &mut Struct<'_, S>, it: &SchemaElement<A>) {
    if let Some(v) = it.ty {
        s.i32(1, v);
    }
    if let Some(v) = it.type_length {
        s.i32(2, v);
    }
    if let Some(v) = it.repetition {
        s.i32(3, v);
    }
    s.binary(4, it.name.as_bytes());
    if let Some(v) = it.num_children {
        s.i32(5, v);
    }
    if let Some(v) = it.converted {
        s.i32(6, v);
    }
    if let Some(v) = it.scale {
        s.i32(7, v);
    }
    if let Some(v) = it.precision {
        s.i32(8, v);
    }
    if let Some(v) = it.field_id {
        s.i32(9, v);
    }
    if let Some(logical) = it.logical {
        s.strukt(10, |s| write_logical(s, logical));
    }
}

fn write_statistics<S: ByteSink, A: Allocator>(s: &mut Struct<'_, S>, it: &Statistics<A>) {
    if let Some(v) = &it.max {
        s.binary(1, v);
    }
    if let Some(v) = &it.min {
        s.binary(2, v);
    }
    if let Some(v) = it.null_count {
        s.i64(3, v);
    }
    if let Some(v) = it.distinct_count {
        s.i64(4, v);
    }
    if let Some(v) = &it.max_value {
        s.binary(5, v);
    }
    if let Some(v) = &it.min_value {
        s.binary(6, v);
    }
}

fn write_column_meta<S: ByteSink, A: Allocator>(s: &mut Struct<'_, S>, it: &ColumnMeta<A>) {
    s.i32(1, it.ty);
    s.i32s(2, it.encodings.iter().copied());
    s.binaries(3, it.path.iter().map(|it| it.as_bytes()));
    s.i32(4, it.codec);
    s.i64(5, it.num_values);
    s.i64(6, it.total_uncompressed_size);
    s.i64(7, it.total_compressed_size);
    s.i64(9, it.data_page_offset);
    if let Some(v) = it.index_page_offset {
        s.i64(10, v);
    }
    if let Some(v) = it.dictionary_page_offset {
        s.i64(11, v);
    }
    if let Some(stats) = &it.statistics {
        s.strukt(12, |s| write_statistics(s, stats));
    }
}

pub(crate) fn write_file_meta<S: ByteSink, A: Allocator>(out: &mut S, it: &FileMeta<A>) -> Result<(), ParquetError> {
    let mut s = Struct::new(out);
    s.i32(1, it.version);
    s.structs(2, it.schema.as_slice(), write_schema_element);
    s.i64(3, it.num_rows);
    s.structs(4, it.row_groups.as_slice(), |s, group| {
        s.structs(1, group.columns.as_slice(), |s, chunk| {
            if let Some(path) = &chunk.file_path {
                s.binary(1, path.as_bytes());
            }
            s.i64(2, chunk.file_offset);
            if let Some(meta) = &chunk.meta {
                s.strukt(3, |s| write_column_meta(s, meta));
            }
        });
        s.i64(2, group.total_byte_size);
        s.i64(3, group.num_rows);
        if let Some(v) = group.file_offset {
            s.i64(5, v);
        }
        if let Some(v) = group.total_compressed_size {
            s.i64(6, v);
        }
        if let Some(v) = group.ordinal {
            s.i16(7, v);
        }
    });
    if !it.key_value.is_empty() {
        s.structs(5, it.key_value.as_slice(), |s, kv| {
            s.binary(1, kv.key.as_bytes());
            if let Some(v) = &kv.value {
                s.binary(2, v.as_bytes());
            }
        });
    }
    if let Some(v) = &it.created_by {
        s.binary(6, v.as_bytes());
    }
    if it.column_orders > 0 {
        // Each leaf's order is the union's one arm, `TYPE_ORDER` (an empty `TypeDefinedOrder`).
        s.repeated(7, it.column_orders, |s| s.empty(1));
    }
    s.end()
}

/// The page header `header` describes, encoded.
pub(crate) fn write_page_header<S: ByteSink>(out: &mut S, header: &PageHeader) -> Result<(), ParquetError> {
    let mut s = Struct::new(out);
    s.i32(1, header.ty);
    s.i32(2, header.uncompressed_page_size);
    s.i32(3, header.compressed_page_size);
    if let Some(data) = &header.data {
        s.strukt(5, |s| {
            s.i32(1, data.num_values);
            s.i32(2, data.encoding);
            s.i32(3, data.definition_level_encoding);
            s.i32(4, data.repetition_level_encoding);
        });
    }
    if let Some((num_values, encoding)) = header.dictionary {
        s.strukt(7, |s| {
            s.i32(1, num_values);
            s.i32(2, encoding);
        });
    }
    s.end()
}

// --- reading ---

fn owned<A: Allocator>(text: &str, alloc: A) -> Result<String<A>, ParquetError> {
    String::try_from_str_in(text, alloc).map_err(|_| ParquetError::TooLarge {
        column: crate::column_name(""), what: "metadata string allocation refused",
    })
}

fn read_unit(input: &mut In<'_>) -> Result<TimeUnit, ParquetError> {
    let mut unit = None;
    input.strukt(|input, id, ty| {
        if unit.is_some() {
            return Err(ParquetError::Thrift { what: "multiple time unit arms", at: input.read() });
        }
        input.require_type(ty, STRUCT, "a time unit's arm is not a struct")?;
        unit = Some(match id {
            1 => TimeUnit::Millis,
            2 => TimeUnit::Micros,
            3 => TimeUnit::Nanos,
            _ => return Ok(false),
        });
        input.skip(ty)?;
        Ok(true)
    })?;
    unit.ok_or(ParquetError::Thrift { what: "a time unit of no known arm", at: input.read() })
}

fn read_logical(input: &mut In<'_>) -> Result<Option<Logical>, ParquetError> {
    let mut out = None;
    input.strukt(|input, id, ty| {
        if out.is_some() {
            return Err(ParquetError::Thrift { what: "multiple logical type arms", at: input.read() });
        }
        input.require_type(ty, STRUCT, "a logical type's arm is not a struct")?;
        let logical = match id {
            5 => {
                let (mut scale, mut precision) = (0, 0);
                input.strukt(|input, field, ty| {
                    match field {
                        1 => scale = i32_field(input, ty, "a decimal's scale is not an i32")?,
                        2 => precision = i32_field(input, ty, "a decimal's precision is not an i32")?,
                        _ => return Ok(false),
                    }
                    Ok(true)
                })?;
                Logical::Decimal { scale, precision }
            }
            7 | 8 => {
                let (mut utc, mut unit) = (false, TimeUnit::Millis);
                input.strukt(|input, field, ty| {
                    match field {
                        1 => utc = input.bool_of(ty)?,
                        2 => {
                            input.require_type(ty, STRUCT, "a time's unit is not a struct")?;
                            unit = read_unit(input)?;
                        }
                        _ => return Ok(false),
                    }
                    Ok(true)
                })?;
                if id == 7 { Logical::Time { utc, unit } } else { Logical::Timestamp { utc, unit } }
            }
            10 => {
                let (mut bits, mut signed) = (0, true);
                input.strukt(|input, field, ty| {
                    match field {
                        1 => {
                            input.require_type(ty, BYTE, "an integer's width is not a byte")?;
                            bits = input.i8()?;
                        }
                        2 => signed = input.bool_of(ty)?,
                        _ => return Ok(false),
                    }
                    Ok(true)
                })?;
                Logical::Integer { bits, signed }
            }
            other => {
                // An arm of no value: an empty struct.
                input.skip(ty)?;
                match other {
                    1 => Logical::String,
                    2 => Logical::Map,
                    3 => Logical::List,
                    4 => Logical::Enum,
                    6 => Logical::Date,
                    11 => Logical::Unknown,
                    12 => Logical::Json,
                    13 => Logical::Bson,
                    14 => Logical::Uuid,
                    15 => Logical::Float16,
                    other => Logical::Other(other),
                }
            }
        };
        out = Some(logical);
        Ok(true)
    })?;
    Ok(out)
}

/// Reads an optional i32 field of a known id: refused when of another type.
fn i32_field(input: &mut In<'_>, ty: u8, what: &'static str) -> Result<i32, ParquetError> {
    input.require_type(ty, I32, what)?;
    input.i32()
}

fn i64_field(input: &mut In<'_>, ty: u8, what: &'static str) -> Result<i64, ParquetError> {
    input.require_type(ty, I64, what)?;
    input.i64()
}

fn read_schema_element<A: Allocator + Copy>(input: &mut In<'_>, alloc: A) -> Result<SchemaElement<A>, ParquetError> {
    let storage = Erased::new(&alloc);
    let mut it = SchemaElement {
        alloc,
        ty: None,
        type_length: None,
        repetition: None,
        name: cap::String::new(),
        num_children: None,
        converted: None,
        scale: None,
        precision: None,
        field_id: None,
        logical: None,
    };
    let mut named = false;
    input.strukt(|input, id, ty| {
        match id {
            1 => it.ty = Some(i32_field(input, ty, "a schema element's type is not an i32")?),
            2 => it.type_length = Some(i32_field(input, ty, "a schema element's length is not an i32")?),
            3 => it.repetition = Some(i32_field(input, ty, "a schema element's repetition is not an i32")?),
            4 => {
                input.require_type(ty, BINARY, "a schema element's name is not a string")?;
                let text = input.string()?;
                let name = with alloc = storage.handle() { cap::String::try_from_str(text) };
                let Ok(name) = name else {
                    return Err(ParquetError::TooLarge {
                        column: crate::column_name(""), what: "schema name allocation refused",
                    });
                };
                replace_linear(&mut it.name, name).drop_with(storage.handle());
                named = true;
            }
            5 => it.num_children = Some(i32_field(input, ty, "a schema element's children is not an i32")?),
            6 => it.converted = Some(i32_field(input, ty, "a schema element's converted type is not an i32")?),
            7 => it.scale = Some(i32_field(input, ty, "a schema element's scale is not an i32")?),
            8 => it.precision = Some(i32_field(input, ty, "a schema element's precision is not an i32")?),
            9 => it.field_id = Some(i32_field(input, ty, "a schema element's field id is not an i32")?),
            10 => {
                input.require_type(ty, STRUCT, "a schema element's logical type is not a struct")?;
                it.logical = read_logical(input)?;
            }
            _ => return Ok(false),
        }
        Ok(true)
    })?;
    if it.type_length.is_some_and(|n| n < 0) || it.num_children.is_some_and(|n| n < 0) {
        return Err(ParquetError::Thrift { what: "a negative schema length or child count", at: input.read() });
    }
    if !named {
        return Err(ParquetError::Thrift { what: "a schema element with no name", at: input.read() });
    }
    Ok(it)
}

fn read_bytes<A: Allocator>(
    input: &mut In<'_>, ty: u8, slot: &mut Option<cap::Vec<u8>>, alloc: A,
) -> Result<(), ParquetError> {
    input.require_type(ty, BINARY, "a statistic is not binary")?;
    copy_statistic(input.binary()?, slot, alloc)
}

pub(crate) fn copy_statistic<A: Allocator>(
    bytes: &[u8], slot: &mut Option<cap::Vec<u8>>, alloc: A,
) -> Result<(), ParquetError> {
    let storage = Erased::new(&alloc);
    let value = with alloc = storage.handle() { cap::Vec::try_from_slice(bytes) };
    let Ok(value) = value else {
        return Err(ParquetError::TooLarge {
            column: crate::column_name(""), what: "statistic allocation refused",
        });
    };
    replace_linear(slot, Some(value)).drop_with(storage.handle());
    Ok(())
}

fn read_statistics<A: Allocator + Copy>(input: &mut In<'_>, alloc: A) -> Result<Statistics<A>, ParquetError> {
    let mut it = Statistics::new(alloc);
    input.strukt(|input, id, ty| {
        match id {
            1 => read_bytes(input, ty, &mut it.max, alloc)?,
            2 => read_bytes(input, ty, &mut it.min, alloc)?,
            3 => it.null_count = Some(i64_field(input, ty, "a null count is not an i64")?),
            4 => it.distinct_count = Some(i64_field(input, ty, "a distinct count is not an i64")?),
            5 => read_bytes(input, ty, &mut it.max_value, alloc)?,
            6 => read_bytes(input, ty, &mut it.min_value, alloc)?,
            _ => return Ok(false),
        }
        Ok(true)
    })?;
    Ok(it)
}

fn read_column_meta<A: Allocator + Copy>(input: &mut In<'_>, alloc: A) -> Result<ColumnMeta<A>, ParquetError> {
    let storage = Erased::new(&alloc);
    let mut has_encodings = false;
    let mut it = ColumnMeta {
        alloc,
        ty: -1,
        encodings: cap::Vec::new(),
        path: Vec::new_in(alloc),
        codec: -1,
        num_values: -1,
        total_uncompressed_size: -1,
        total_compressed_size: -1,
        data_page_offset: -1,
        index_page_offset: None,
        dictionary_page_offset: None,
        statistics: None,
    };
    input.strukt(|input, id, ty| {
        match id {
            1 => it.ty = i32_field(input, ty, "a column's type is not an i32")?,
            2 => {
                input.require_type(ty, LIST, "a column's encodings are not a list")?;
                has_encodings = true;
                input.list(I32, "a column's encodings are not i32s", |input| {
                    input.charge(size_of::<i32>())?;
                    let encoding = input.i32()?;
                    let pushed = with alloc = storage.handle() { it.encodings.try_push(encoding) };
                    pushed.map_err(|_| ParquetError::TooLarge {
                        column: crate::column_name(""), what: "column encoding allocation refused",
                    })
                })?;
            }
            3 => {
                input.require_type(ty, LIST, "a column's path is not a list")?;
                input.list(BINARY, "a column's path is not strings", |input| {
                    input.charge(size_of::<String<A>>())?;
                    it.path.try_push(owned(input.string()?, alloc)?).map_err(|_| ParquetError::TooLarge {
                        column: crate::column_name(""), what: "column path allocation refused",
                    })
                })?;
            }
            4 => it.codec = i32_field(input, ty, "a column's codec is not an i32")?,
            5 => it.num_values = i64_field(input, ty, "a column's value count is not an i64")?,
            6 => it.total_uncompressed_size = i64_field(input, ty, "a column's size is not an i64")?,
            7 => it.total_compressed_size = i64_field(input, ty, "a column's size is not an i64")?,
            9 => it.data_page_offset = i64_field(input, ty, "a column's data page offset is not an i64")?,
            10 => it.index_page_offset = Some(i64_field(input, ty, "a column's index page offset is not an i64")?),
            11 => {
                it.dictionary_page_offset =
                    Some(i64_field(input, ty, "a column's dictionary page offset is not an i64")?);
            }
            12 => {
                input.require_type(ty, STRUCT, "a column's statistics are not a struct")?;
                it.statistics = Some(read_statistics(input, alloc)?);
            }
            _ => return Ok(false),
        }
        Ok(true)
    })?;
    if !has_encodings || it.ty < 0 || it.codec < 0 || it.num_values < 0 || it.total_compressed_size < 0 || it.path.is_empty()
        || it.total_uncompressed_size < 0 || it.data_page_offset < 0
        || it.index_page_offset.is_some_and(|n| n < 0) || it.dictionary_page_offset.is_some_and(|n| n < 0)
    {
        return Err(ParquetError::Thrift { what: "a missing or negative column field", at: input.read() });
    }
    if it.start().checked_add(it.total_compressed_size).is_none()
        || it.dictionary_page_offset.is_some_and(|n| n >= it.data_page_offset || (n == 0 && it.num_values > 0))
    {
        return Err(ParquetError::Thrift { what: "invalid column page offsets", at: input.read() });
    }
    if let Some(stats) = &it.statistics {
        let valid = 0..=it.num_values;
        if stats.null_count.is_some_and(|n| !valid.contains(&n))
            || stats.distinct_count.is_some_and(|n| !valid.contains(&n))
        {
            return Err(ParquetError::Thrift { what: "column statistics outside value count", at: input.read() });
        }
    }
    Ok(it)
}

fn read_row_group<A: Allocator + Copy>(input: &mut In<'_>, alloc: A) -> Result<RowGroup<A>, ParquetError> {
    let mut has_columns = false;
    let mut it = RowGroup {
        columns: Vec::new_in(alloc),
        total_byte_size: -1,
        num_rows: -1,
        file_offset: None,
        total_compressed_size: None,
        ordinal: None,
    };
    input.strukt(|input, id, ty| {
        match id {
            1 => {
                input.require_type(ty, LIST, "a row group's columns are not a list")?;
                has_columns = true;
                input.list(STRUCT, "a row group's columns are not structs", |input| {
                    input.charge(size_of::<ColumnChunk<A>>())?;
                    let mut chunk = ColumnChunk { file_path: None, file_offset: -1, meta: None };
                    input.strukt(|input, id, ty| {
                        match id {
                            1 => {
                                input.require_type(ty, BINARY, "a column chunk's path is not a string")?;
                                chunk.file_path = Some(owned(input.string()?, alloc)?);
                            }
                            2 => chunk.file_offset = i64_field(input, ty, "a column chunk's offset is not an i64")?,
                            3 => {
                                input.require_type(ty, STRUCT, "a column chunk's metadata is not a struct")?;
                                chunk.meta = Some(read_column_meta(input, alloc)?);
                            }
                            _ => return Ok(false),
                        }
                        Ok(true)
                    })?;
                    if chunk.file_offset < 0 {
                        return Err(ParquetError::Thrift { what: "a missing or negative chunk offset", at: input.read() });
                    }
                    it.columns.try_push(chunk).map_err(|_| ParquetError::TooLarge {
                        column: crate::column_name(""), what: "column chunk allocation refused",
                    })
                })?;
            }
            2 => it.total_byte_size = i64_field(input, ty, "a row group's size is not an i64")?,
            3 => it.num_rows = i64_field(input, ty, "a row group's rows are not an i64")?,
            5 => it.file_offset = Some(i64_field(input, ty, "a row group's offset is not an i64")?),
            6 => it.total_compressed_size = Some(i64_field(input, ty, "a row group's size is not an i64")?),
            7 => {
                input.require_type(ty, I16, "a row group's ordinal is not an i16")?;
                it.ordinal = Some(input.i16()?);
            }
            _ => return Ok(false),
        }
        Ok(true)
    })?;
    if !has_columns || it.num_rows < 0 || it.total_byte_size < 0 || it.file_offset.is_some_and(|n| n < 0)
        || it.ordinal.is_some_and(|n| n < 0)
        || it.total_compressed_size.is_some_and(|n| n < 0)
    {
        return Err(ParquetError::Thrift { what: "a missing or negative row group field", at: input.read() });
    }
    let mut stored = 0i64;
    let mut decoded = 0i64;
    let mut complete = true;
    let overflow = || ParquetError::Thrift { what: "row group size overflow", at: input.read() };
    for chunk in it.columns.iter() {
        if let Some(meta) = &chunk.meta {
            stored = stored.checked_add(meta.total_compressed_size).ok_or_else(overflow)?;
            decoded = decoded.checked_add(meta.total_uncompressed_size).ok_or_else(overflow)?;
        } else {
            // Metadata may be stored outside the footer.
            complete = false;
        }
    }
    if it.file_offset.zip(it.total_compressed_size).is_some_and(|(start, size)| start.checked_add(size).is_none()) {
        return Err(overflow());
    }
    if decoded > it.total_byte_size || (complete && decoded != it.total_byte_size)
        || it.total_compressed_size.is_some_and(|size| stored > size || (complete && stored != size))
    {
        return Err(ParquetError::Thrift { what: "column sizes disagree with row group", at: input.read() });
    }
    Ok(it)
}

/// The footer of `bytes` (a `FileMetaData`, the bytes between the file's last data and its
/// length word).
pub(crate) fn read_file_meta<A: Allocator + Copy>(bytes: &[u8], alloc: A) -> Result<FileMeta<A>, ParquetError> {
    let storage = Erased::new(&alloc);
    let mut input = In::new(bytes);
    let mut has_groups = false;
    let mut it = FileMeta {
        alloc,
        version: 0,
        schema: cap::Vec::new(),
        num_rows: -1,
        row_groups: Vec::new_in(alloc),
        key_value: Vec::new_in(alloc),
        created_by: None,
        column_orders: 0,
    };
    input.strukt(|input, id, ty| {
        match id {
            1 => it.version = i32_field(input, ty, "the footer's version is not an i32")?,
            2 => {
                input.require_type(ty, LIST, "the footer's schema is not a list")?;
                input.list(STRUCT, "the footer's schema is not structs", |input| {
                    input.charge(size_of::<SchemaElement<A>>())?;
                    let element = read_schema_element(input, alloc)?;
                    let pushed = with alloc = storage.handle() { it.schema.try_push(element) };
                    pushed.map_err(|_| ParquetError::TooLarge {
                        column: crate::column_name(""), what: "schema allocation refused",
                    })
                })?;
            }
            3 => it.num_rows = i64_field(input, ty, "the footer's rows are not an i64")?,
            4 => {
                input.require_type(ty, LIST, "the footer's row groups are not a list")?;
                has_groups = true;
                input.list(STRUCT, "the footer's row groups are not structs", |input| {
                    input.charge(size_of::<RowGroup<A>>())?;
                    let group = read_row_group(input, alloc)?;
                    it.row_groups.try_push(group).map_err(|_| ParquetError::TooLarge {
                        column: crate::column_name(""), what: "row group allocation refused",
                    })
                })?;
            }
            5 => {
                input.require_type(ty, LIST, "the footer's key-value metadata is not a list")?;
                input.list(STRUCT, "the footer's key-value metadata is not structs", |input| {
                    input.charge(size_of::<KeyValue<A>>())?;
                    let mut has_key = false;
                    let mut kv = KeyValue { key: String::new_in(alloc), value: None };
                    input.strukt(|input, id, ty| {
                        match id {
                            1 => {
                                input.require_type(ty, BINARY, "a key is not a string")?;
                                kv.key = owned(input.string()?, alloc)?;
                                has_key = true;
                            }
                            2 => {
                                input.require_type(ty, BINARY, "a value is not a string")?;
                                kv.value = Some(owned(input.string()?, alloc)?);
                            }
                            _ => return Ok(false),
                        }
                        Ok(true)
                    })?;
                    if !has_key {
                        return Err(ParquetError::Thrift { what: "metadata without a key", at: input.read() });
                    }
                    it.key_value.try_push(kv).map_err(|_| ParquetError::TooLarge {
                        column: crate::column_name(""), what: "key-value metadata allocation refused",
                    })
                })?;
            }
            6 => {
                input.require_type(ty, BINARY, "the footer's writer is not a string")?;
                let text = input.string()?;
                let writer = with alloc = storage.handle() { cap::String::try_from_str(text) };
                let Ok(writer) = writer else {
                    return Err(ParquetError::TooLarge {
                        column: crate::column_name(""), what: "writer name allocation refused",
                    });
                };
                replace_linear(&mut it.created_by, Some(writer)).drop_with(storage.handle());
            }
            7 => {
                input.require_type(ty, LIST, "the footer's column orders are not a list")?;
                input.list(STRUCT, "the footer's column orders are not structs", |input| {
                    input.skip(STRUCT)?;
                    it.column_orders += 1;
                    Ok(())
                })?;
            }
            _ => return Ok(false),
        }
        Ok(true)
    })?;
    if input.read() != bytes.len() {
        return Err(ParquetError::Thrift { what: "trailing footer bytes", at: input.read() });
    }
    if it.version <= 0 || !has_groups || it.num_rows < 0 || it.schema.is_empty() {
        return Err(ParquetError::Thrift { what: "missing or invalid required footer field", at: input.read() });
    }
    let rows = it.row_groups.iter().try_fold(0i64, |sum, group| sum.checked_add(group.num_rows));
    if rows != Some(it.num_rows) {
        return Err(ParquetError::Thrift { what: "row group counts disagree with the footer", at: input.read() });
    }
    Ok(it)
}

/// IEEE CRC-32 over the stored page body, including any uncompressed V2 levels.
fn page_crc32(body: &[u8]) -> Option<u32> {
    const TABLE: [u32; 256] = {
        let mut table = [0; 256];
        let mut i = 0u32;
        let mut rest: &mut [u32] = &mut table;
        while let Some((slot, next)) = rest.split_first_mut() {
            let mut crc = i;
            let mut bit = 0;
            while bit < 8 {
                crc = (crc >> 1) ^ if crc & 1 != 0 { 0xedb8_8320 } else { 0 };
                bit += 1;
            }
            *slot = crc;
            rest = next;
            i += 1;
        }
        table
    };
    let mut crc = u32::MAX;
    for &byte in body {
        let [low, ..] = crc.to_le_bytes();
        crc = (crc >> 8) ^ *TABLE.get(usize::from(low ^ byte))?;
    }
    Some(!crc)
}

/// A page header, its encoded length and V2 row and null counts, if present.
/// Validate the optional checksum before either decoding or recompressing the page.
pub(crate) fn read_page_header(bytes: &[u8], column: &str) -> Result<(PageHeader, usize, Option<(usize, usize)>), ParquetError> {
    let mut input = In::new(bytes);
    let mut counts = None;
    let mut checksum = None;
    let mut it = PageHeader {
        ty: -1,
        uncompressed_page_size: -1,
        compressed_page_size: -1,
        data: None,
        dictionary: None,
    };
    let mut kind = None;
    input.strukt(|input, id, ty| {
        match id {
            1 => it.ty = i32_field(input, ty, "a page's type is not an i32")?,
            2 => it.uncompressed_page_size = i32_field(input, ty, "a page's size is not an i32")?,
            3 => it.compressed_page_size = i32_field(input, ty, "a page's size is not an i32")?,
            4 => {
                let signed = i32_field(input, ty, "a page's checksum is not an i32")?;
                checksum = Some(u32::from_ne_bytes(signed.to_ne_bytes()));
            }
            5 | 8 => {
                input.require_type(ty, STRUCT, "a data page header is not a struct")?;
                let v2 = id == 8;
                if kind.is_some() {
                    return Err(ParquetError::Thrift { what: "multiple page subheaders", at: input.read() });
                }
                kind = Some(if v2 { page::DATA_PAGE_V2 } else { page::DATA_PAGE });
                let mut data = DataHeader {
                    num_values: -1,
                    encoding: -1,
                    definition_level_encoding: if v2 { encoding::RLE } else { -1 },
                    repetition_level_encoding: if v2 { encoding::RLE } else { -1 },
                    definition_levels_byte_length: if v2 { -1 } else { 0 },
                    repetition_levels_byte_length: if v2 { -1 } else { 0 },
                    is_compressed: true,
                };
                let (mut nulls, mut rows) = (-1, -1);
                input.strukt(|input, field, ty| {
                    match (v2, field) {
                        (true, 1) | (false, 1) => data.num_values = i32_field(input, ty, "a page's value count is not an i32")?,
                        (true, 2) => nulls = i32_field(input, ty, "a page's null count is not an i32")?,
                        (true, 3) => rows = i32_field(input, ty, "a page's row count is not an i32")?,
                        (false, 2) | (true, 4) => data.encoding = i32_field(input, ty, "a page's encoding is not an i32")?,
                        (false, 3) => {
                            data.definition_level_encoding = i32_field(input, ty, "a page's level encoding is not an i32")?;
                        }
                        (false, 4) => {
                            data.repetition_level_encoding = i32_field(input, ty, "a page's level encoding is not an i32")?;
                        }
                        (true, 5) => {
                            data.definition_levels_byte_length = i32_field(input, ty, "a page's level length is not an i32")?;
                        }
                        (true, 6) => {
                            data.repetition_levels_byte_length = i32_field(input, ty, "a page's level length is not an i32")?;
                        }
                        (true, 7) => data.is_compressed = input.bool_of(ty)?,
                        (true, _) | (false, _) => return Ok(false),
                    }
                    Ok(true)
                })?;
                if data.num_values < 0 || data.encoding < 0 || data.definition_level_encoding < 0
                    || data.repetition_level_encoding < 0 || data.definition_levels_byte_length < 0
                    || data.repetition_levels_byte_length < 0
                    || (v2 && (nulls < 0 || nulls > data.num_values || rows < 0 || rows > data.num_values))
                {
                    return Err(ParquetError::Thrift { what: "invalid or missing data page field", at: input.read() });
                }
                if v2 {
                    counts = Some((
                        u32::from_ne_bytes(rows.to_ne_bytes()).widen_to::<usize>(),
                        u32::from_ne_bytes(nulls.to_ne_bytes()).widen_to::<usize>(),
                    ));
                }
                it.data = Some(data);
            }
            6 => {
                input.require_type(ty, STRUCT, "an index page header is not a struct")?;
                if kind.is_some() {
                    return Err(ParquetError::Thrift { what: "multiple page subheaders", at: input.read() });
                }
                kind = Some(page::INDEX_PAGE);
                input.skip(STRUCT)?;
            }
            7 => {
                input.require_type(ty, STRUCT, "a dictionary page header is not a struct")?;
                if kind.is_some() {
                    return Err(ParquetError::Thrift { what: "multiple page subheaders", at: input.read() });
                }
                kind = Some(page::DICTIONARY_PAGE);
                let (mut values, mut encoding) = (-1, -1);
                input.strukt(|input, field, ty| {
                    match field {
                        1 => values = i32_field(input, ty, "a dictionary's value count is not an i32")?,
                        2 => encoding = i32_field(input, ty, "a dictionary's encoding is not an i32")?,
                        _ => return Ok(false),
                    }
                    Ok(true)
                })?;
                if values < 0 || encoding < 0 {
                    return Err(ParquetError::Thrift { what: "invalid or missing dictionary page field", at: input.read() });
                }
                it.dictionary = Some((values, encoding));
            }
            _ => return Ok(false),
        }
        Ok(true)
    })?;
    if it.ty < 0 || it.uncompressed_page_size < 0 || it.compressed_page_size < 0 {
        return Err(ParquetError::Thrift { what: "invalid or missing page type or size", at: input.read() });
    }
    if kind != Some(it.ty) {
        return Err(ParquetError::Thrift { what: "page subheader disagrees with page type", at: input.read() });
    }
    if !usize::try_from(it.uncompressed_page_size).is_ok_and(|n| n <= crate::compress::MOST_PAGE) {
        return Err(ParquetError::TooLarge { column: crate::column_name(column), what: "page exceeds 1 GiB" });
    }
    if let Some(data) = it.data {
        let levels = data.definition_levels_byte_length.checked_add(data.repetition_levels_byte_length);
        if !levels.is_some_and(|n| n <= it.compressed_page_size && n <= it.uncompressed_page_size)
            || (!data.is_compressed && it.compressed_page_size != it.uncompressed_page_size)
        {
            return Err(ParquetError::Thrift { what: "inconsistent data page lengths", at: input.read() });
        }
    }
    if let Some(expected) = checksum {
        let size = u32::from_ne_bytes(it.compressed_page_size.to_ne_bytes()).widen_to::<usize>();
        let stored = bytes.get(input.read()..).and_then(|tail| tail.get(..size))
            .ok_or(ParquetError::Truncated { what: "a checksummed page", at: input.read() })?;
        if page_crc32(stored) != Some(expected) {
            return Err(ParquetError::Corrupt { column: crate::column_name(column), what: "page CRC32 mismatch" });
        }
    }
    Ok((it, input.read(), counts))
}

#[cfg(test)]
mod tests {
    use blaze_own::{Vec, testing::TestHeap};

    use super::{encoding, page, read_page_header, read_row_group};
    use crate::{ParquetError, thrift::{In, Struct}};

    #[test]
    fn row_group_sizes_cover_exactly_the_chunks() -> Result<(), ParquetError> {
        for (size, total, stored, encodings) in [
            (2, 4, 2, true), (2, 5, 2, true), (2, 4, 1, true), (i64::MAX, i64::MAX, 2, true), (2, 4, 2, false),
        ] {
            let mut bytes = Vec::new_in(TestHeap);
            let mut group = Struct::new(&mut bytes);
            group.repeated(1, 2, |chunk| {
                chunk.i64(2, 0);
                chunk.strukt(3, |column| {
                    column.i32(1, 0);
                    if encodings {
                        column.i32s(2, [0].into_iter());
                    }
                    column.binaries(3, [b"x".as_slice()].into_iter());
                    column.i32(4, 0);
                    column.i64(5, 1);
                    column.i64(6, size);
                    column.i64(7, 1);
                    column.i64(9, 4);
                });
            });
            group.i64(2, total);
            group.i64(3, 1);
            group.i64(6, stored);
            group.end()?;
            let result = read_row_group(&mut In::new(&bytes), TestHeap);
            assert_eq!(result.is_ok(), encodings && total == 4 && stored == 2);
        }
        Ok(())
    }

    #[test]
    fn v2_levels_fit_both_page_sizes_without_overflow() -> Result<(), ParquetError> {
        for (rep, def, stored, raw) in [(1, 1, 2, 2), (2, 1, 2, 3), (1, 2, 3, 2), (i32::MAX, 1, 2, 2)] {
            let mut bytes = Vec::new_in(TestHeap);
            let mut header = Struct::new(&mut bytes);
            header.i32(1, page::DATA_PAGE_V2);
            header.i32(2, raw);
            header.i32(3, stored);
            header.strukt(8, |data| {
                data.i32(1, 1);
                data.i32(2, 1);
                data.i32(3, 1);
                data.i32(4, encoding::PLAIN);
                data.i32(5, def);
                data.i32(6, rep);
            });
            header.end()?;
            assert_eq!(read_page_header(&bytes, "x").is_ok(), rep == 1 && def == 1);
        }
        Ok(())
    }
}

