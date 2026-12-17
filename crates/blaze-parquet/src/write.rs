//! The writer: batches of one set of fields in, a Parquet file's bytes out.
//!
//! # Encodings
//!
//! Each column chunk's values are encoded the way its first page with values says is smallest
//! ([`Encoding::Auto`]): the page's values are sized as PLAIN, as a dictionary (a PLAIN
//! dictionary page and RLE_DICTIONARY indices in the hybrid), as DELTA_BINARY_PACKED (integers)
//! and as DELTA_BYTE_ARRAY or DELTA_LENGTH_BYTE_ARRAY (text), and the least is the chunk's. A
//! dictionary that grows past [`Options::dictionary_bytes`] stops: the pages after it take the
//! best encoding that is not one. BOOLEAN values are RLE (the hybrid at width 1); DOUBLE values
//! are PLAIN or a dictionary. Levels are the hybrid. Every encoding is one DuckDB reads, and
//! [`crate::File`] reads every one written here.

use core::{alloc::Allocator, ops::Range};

use blaze_columns::{Batch, Column, Field, Scalar, Type, Values};
use blaze_int::Int;
use blaze_kit::Dict;
use blaze_own::{Alloc, AllocFailure, DropWith, Erased, LinearGuard, String, Vec, cap, replace_linear};

use crate::{
    Compression, MAGIC, ParquetError, column_name, delta,
    levels::{self, Refused},
    thrift::ByteSink,
    meta::{
        self, ColumnChunk, ColumnMeta, FileMeta, KeyValue, Logical, PageHeader, RowGroup, SchemaElement,
        Statistics, converted, encoding, page, physical, repetition,
    },
};

/// The most bytes a text column's min or max is written with: past it the chunk says neither
/// (a min or max cut short would need care no query here needs).
pub const STAT_BYTES: usize = 64;

/// How a column's values are encoded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Encoding {
    /// Each chunk's by its first page with values (see the module).
    Auto,
    /// PLAIN (BOOLEAN too).
    Plain,
    /// A dictionary page and RLE_DICTIONARY indices (BOOLEAN: RLE).
    Dictionary,
    /// DELTA_BINARY_PACKED integers and DELTA_BYTE_ARRAY text (BOOLEAN: RLE; DOUBLE: PLAIN).
    Delta,
    /// DELTA_BINARY_PACKED integers and DELTA_LENGTH_BYTE_ARRAY text (BOOLEAN: RLE; DOUBLE:
    /// PLAIN).
    DeltaLength,
}

/// How a file is cut.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options {
    /// The most rows of a row group (DuckDB's own default is 122 880).
    pub row_group_rows: usize,
    /// About the most bytes of values a page holds: a page ends at the first row that reaches
    /// it.
    pub page_bytes: usize,
    /// The most rows of a page.
    pub page_rows: usize,
    /// The footer's `created_by`.
    pub created_by: &'static str,
    /// How values are encoded.
    pub encoding: Encoding,
    /// The most bytes a chunk's dictionary page holds (parquet-mr's default, 1 MiB).
    pub dictionary_bytes: usize,
    /// How pages are compressed: none on the hot path.
    pub compression: Compression,
}

impl Options {
    pub const DEFAULT: Options = Options {
        row_group_rows: 122_880,
        page_bytes: 1 << 20,
        page_rows: 20_000,
        created_by: "blaze-parquet",
        encoding: Encoding::Auto,
        dictionary_bytes: 1 << 20,
        compression: Compression::HOT,
    };
}

/// How a field is stored: its leaf's physical type and annotations, and its levels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Leaf {
    pub(crate) scalar: Scalar,
    pub(crate) list: bool,
    pub(crate) nullable: bool,
    pub(crate) max_def: u8,
    pub(crate) max_rep: u8,
}

impl Leaf {
    pub(crate) fn of(ty: Type, nullable: bool) -> Leaf {
        let (scalar, list) = match ty {
            Type::One(it) => (it, false),
            Type::List(it) => (it, true),
        };
        let max_def = u8::from(nullable) + u8::from(list);
        Leaf { scalar, list, nullable, max_def, max_rep: u8::from(list) }
    }

    pub(crate) fn physical(self) -> i32 {
        match self.scalar {
            Scalar::Bool => physical::BOOLEAN,
            Scalar::I32 | Scalar::U16 | Scalar::U32 => physical::INT32,
            Scalar::I64 | Scalar::U64 => physical::INT64,
            Scalar::F64 => physical::DOUBLE,
            Scalar::Text | Scalar::Dict => physical::BYTE_ARRAY,
        }
    }

    fn kind(self) -> Kind {
        match self.scalar {
            Scalar::Bool => Kind::Bool,
            Scalar::I32 | Scalar::U16 | Scalar::U32 | Scalar::I64 | Scalar::U64 => Kind::Int,
            Scalar::F64 => Kind::Float,
            Scalar::Text | Scalar::Dict => Kind::Text,
        }
    }

    /// The bytes of one PLAIN integer or double.
    fn width(self) -> usize {
        if self.physical() == physical::INT32 { 4 } else { 8 }
    }

    /// The leaf's converted type and logical type.
    fn annotations(self) -> (Option<i32>, Option<Logical>) {
        match self.scalar {
            Scalar::U16 => (Some(converted::UINT_16), Some(Logical::Integer { bits: 16, signed: false })),
            Scalar::U32 => (Some(converted::UINT_32), Some(Logical::Integer { bits: 32, signed: false })),
            Scalar::U64 => (Some(converted::UINT_64), Some(Logical::Integer { bits: 64, signed: false })),
            Scalar::Text | Scalar::Dict => (Some(converted::UTF8), Some(Logical::String)),
            Scalar::Bool | Scalar::I32 | Scalar::I64 | Scalar::F64 => (None, None),
        }
    }
}

/// What a leaf's values are held as while a page fills.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Bool,
    /// Integers, as `i64` (an unsigned one's bits).
    Int,
    /// Doubles, as their bits.
    Float,
    Text,
}

/// How a page's values are encoded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Plan {
    Plain,
    Rle,
    Dict,
    Delta,
    DeltaLength,
}

impl Plan {
    fn code(self, kind: Kind) -> i32 {
        match self {
            Plan::Plain => encoding::PLAIN,
            Plan::Rle => encoding::RLE,
            Plan::Dict => encoding::RLE_DICTIONARY,
            Plan::Delta if kind == Kind::Text => encoding::DELTA_BYTE_ARRAY,
            Plan::Delta => encoding::DELTA_BINARY_PACKED,
            Plan::DeltaLength => encoding::DELTA_LENGTH_BYTE_ARRAY,
        }
    }

    /// The plan `encoding` asks of a `kind` column, unless it is [`Encoding::Auto`].
    fn forced(encoding: Encoding, kind: Kind) -> Option<Plan> {
        Some(match (encoding, kind) {
            (Encoding::Auto, Kind::Bool | Kind::Float | Kind::Int | Kind::Text) => return None,
            (Encoding::Plain, Kind::Bool | Kind::Float | Kind::Int | Kind::Text) => Plan::Plain,
            (Encoding::Dictionary | Encoding::Delta | Encoding::DeltaLength, Kind::Bool) => Plan::Rle,
            (Encoding::Dictionary, Kind::Float | Kind::Int | Kind::Text) => Plan::Dict,
            (Encoding::Delta | Encoding::DeltaLength, Kind::Float) => Plan::Plain,
            (Encoding::Delta, Kind::Text | Kind::Int) | (Encoding::DeltaLength, Kind::Int) => Plan::Delta,
            (Encoding::DeltaLength, Kind::Text) => Plan::DeltaLength,
        })
    }
}

/// The schema elements of `fields`, depth first under the root `schema`.
fn schema<A: Allocator + Copy>(fields: &[Field<A>], alloc: A) -> Result<cap::Vec<SchemaElement<A>>, ParquetError> {
    let storage = Erased::new(&alloc);
    let element = |name: &str| -> Result<SchemaElement<A>, ParquetError> {
        let name = with alloc = storage.handle() {
            match cap::String::try_from_str(name) {
                Ok(name) => name,
                Err(error) => return Err(refused_alloc(error)),
            }
        };
        Ok(SchemaElement {
            ty: None,
            type_length: None,
            repetition: None,
            alloc,
            name,
            num_children: None,
            converted: None,
            scale: None,
            precision: None,
            field_id: None,
            logical: None,
        })
    };
    let mut out = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(storage.handle()));
    let mut root = element("schema")?;
    root.num_children = Some(checked_size(fields.len(), "too many schema fields")?);
    with alloc = storage.handle() { out.try_push(root).map_err(|r| refused_alloc(r.why))?; }
    for field in fields {
        let leaf = Leaf::of(field.ty, field.nullable);
        let rep = if field.nullable { repetition::OPTIONAL } else { repetition::REQUIRED };
        let (converted, logical) = leaf.annotations();
        let mut value = element(if leaf.list { "element" } else { field.name() })?;
        value.ty = Some(leaf.physical());
        value.converted = converted;
        value.logical = logical;
        if leaf.list {
            let mut list = element(field.name())?;
            list.repetition = Some(rep);
            list.num_children = Some(1);
            list.converted = Some(converted::LIST);
            list.logical = Some(Logical::List);
            with alloc = storage.handle() { out.try_push(list).map_err(|r| refused_alloc(r.why))?; }
            let mut repeated = element("list")?;
            repeated.repetition = Some(repetition::REPEATED);
            repeated.num_children = Some(1);
            with alloc = storage.handle() { out.try_push(repeated).map_err(|r| refused_alloc(r.why))?; }
            value.repetition = Some(repetition::REQUIRED);
        } else {
            value.repetition = Some(rep);
        }
        with alloc = storage.handle() { out.try_push(value).map_err(|r| refused_alloc(r.why))?; }
    }
    Ok(LinearGuard::dismiss(out))
}

/// A column chunk's statistics as they are gathered.
struct Stats {
    nulls: i64,
    int: Option<(i128, i128)>,
    float: Option<(f64, f64)>,
    boolean: Option<(bool, bool)>,
    text: Option<(cap::Vec<u8>, cap::Vec<u8>)>,
}

impl Stats {
    fn new() -> Stats {
        Stats { nulls: 0, int: None, float: None, boolean: None, text: None }
    }

    fn int(&mut self, value: i128) {
        self.int = Some(match self.int {
            Some((low, high)) => (low.min(value), high.max(value)),
            None => (value, value),
        });
    }

    fn float(&mut self, value: f64) {
        if value.is_nan() {
            return;
        }
        self.float = Some(match self.float {
            Some((low, high)) => (if value < low { value } else { low }, if value > high { value } else { high }),
            None => (value, value),
        });
    }

    fn boolean(&mut self, value: bool) {
        self.boolean = Some(match self.boolean {
            Some((low, high)) => (low & value, high | value),
            None => (value, value),
        });
    }

    fn text(&mut self, value: &[u8]) -> Result<(), ParquetError> using alloc: Alloc<'_> {
        match &mut self.text {
            Some((low, high)) => {
                if value < low.as_slice() {
                    low.clear();
                    low.try_extend_from_slice(value).map_err(refused_alloc)?;
                }
                if value > high.as_slice() {
                    high.clear();
                    high.try_extend_from_slice(value).map_err(refused_alloc)?;
                }
            }
            None => {
                let low = match cap::Vec::try_from_slice(value) {
                    Ok(low) => low,
                    Err(error) => return Err(refused_alloc(error)),
                };
                let high = match cap::Vec::try_from_slice(value) {
                    Ok(high) => high,
                    Err(error) => {
                        low.drop_with(alloc);
                        return Err(refused_alloc(error));
                    }
                };
                replace_linear(&mut self.text, Some((low, high))).drop_with(alloc);
            }
        }
        Ok(())
    }

    fn clear_text(&mut self, storage: Alloc<'_>) {
        replace_linear(&mut self.text, None).drop_with(storage);
    }

    /// The chunk's statistics in the leaf's plain encoding.
    fn finish<A: Allocator + Copy>(&mut self, leaf: Leaf, alloc: A) -> Result<Statistics<A>, ParquetError> {
        let storage = Erased::new(&alloc);
        let mut out = Statistics::new(alloc);
        out.null_count = Some(self.nulls);
        let mut bounds = |low: &[u8], high: &[u8]| -> Result<(), ParquetError> {
            meta::copy_statistic(low, &mut out.min_value, alloc)?;
            meta::copy_statistic(high, &mut out.max_value, alloc)
        };
        match leaf.scalar {
            Scalar::I32 | Scalar::U16 | Scalar::U32 => {
                if let Some((low, high)) = self.int {
                    bounds(&low.truncate_to::<i32>().to_le_bytes(), &high.truncate_to::<i32>().to_le_bytes())?;
                }
            }
            Scalar::I64 | Scalar::U64 => {
                if let Some((low, high)) = self.int {
                    bounds(&low.truncate_to::<i64>().to_le_bytes(), &high.truncate_to::<i64>().to_le_bytes())?;
                }
            }
            Scalar::F64 => {
                if let Some((low, high)) = self.float {
                    let low = if low == 0.0 { -0.0f64 } else { low };
                    let high = if high == 0.0 { 0.0f64 } else { high };
                    bounds(&low.to_le_bytes(), &high.to_le_bytes())?;
                }
            }
            Scalar::Bool => {
                if let Some((low, high)) = self.boolean {
                    bounds(&[u8::from(low)], &[u8::from(high)])?;
                }
            }
            Scalar::Text | Scalar::Dict => {
                if let Some((low, high)) = replace_linear(&mut self.text, None) {
                    if low.len() <= STAT_BYTES && high.len() <= STAT_BYTES {
                        replace_linear(&mut out.min_value, Some(low)).drop_with(storage.handle());
                        replace_linear(&mut out.max_value, Some(high)).drop_with(storage.handle());
                    } else {
                        low.drop_with(storage.handle());
                        high.drop_with(storage.handle());
                    }
                }
            }
        }
        self.clear_text(storage.handle());
        self.nulls = 0;
        self.int = None;
        self.float = None;
        self.boolean = None;
        Ok(out)
    }
}

fn too_large(what: &'static str) -> ParquetError {
    ParquetError::TooLarge { column: column_name(""), what }
}

#[test]
fn text_limit_counts_earlier_pages_before_appending() -> Result<(), ParquetError> {
    use blaze_own::testing::TestHeap;

    let storage = Erased::new(&TestHeap);
    let mut chunk = Chunk::new(Leaf::of(Type::One(Scalar::Text), false), TestHeap);
    chunk.chunk_text_bytes = crate::compress::MOST_PAGE - 1;
    with alloc = storage.handle() {
        chunk.text("a", false)?;
        assert!(matches!(chunk.text("b", false), Err(ParquetError::TooLarge { .. })));
    }
    assert_eq!(chunk.text.as_slice(), b"a");
    assert_eq!(chunk.ends.len(), 1);
    Ok(())
}

fn checked_size<T: TryFrom<usize>>(count: usize, what: &'static str) -> Result<T, ParquetError> {
    let Ok(size) = T::try_from(count) else { return Err(too_large(what)) };
    Ok(size)
}

pub(crate) fn page_entry_count(count: usize) -> Result<i32, ParquetError> {
    checked_size(count, "page count exceeds i32")
}

fn refused(_: Refused) -> ParquetError {
    ParquetError::TooLarge { column: column_name("a page"), what: "a page's room the allocator refused" }
}

fn refused_alloc(_: AllocFailure) -> ParquetError {
    refused(Refused)
}

/// One column's chunk of the row group being written: its finished pages, the page being
/// filled and the chunk's dictionary.
struct Chunk<A: Allocator + Copy> {
    leaf: Leaf,
    /// The chunk's finished data pages, each a header and its body.
    pages: cap::Vec<u8>,
    /// The page's values: integers and doubles' bits, booleans a byte each, texts end to end
    /// with where each ends.
    ints: cap::Vec<i64>,
    bools: cap::Vec<u8>,
    text: cap::Vec<u8>,
    ends: cap::Vec<u32>,
    defs: cap::Vec<u8>,
    reps: cap::Vec<u8>,
    /// The page's level entries (its `num_values`: a value, a null or an empty list each).
    page_values: usize,
    page_rows: usize,
    /// The chunk's level entries, and its pages' bytes before compression.
    chunk_values: i64,
    chunk_text_bytes: usize,
    uncompressed: usize,
    stats: Stats,
    /// How the chunk's pages are encoded, once its first page with values has said; and what
    /// takes over from a dictionary grown past its bound.
    plan: Option<Plan>,
    fallback: Plan,
    /// The chunk's dictionary (of integers' or doubles' bits, or of texts), its PLAIN bytes, and
    /// whether a page used it.
    ints_dict: Dict<u32, i64, A>,
    text_dict: Dict<u32, Vec<u8, A>, A>,
    dict_bytes: usize,
    dict_used: bool,
    /// The encodings the chunk's pages use.
    encodings: cap::Vec<i32>,
    /// A page's body, and its values sized or compressed.
    body: Vec<u8, A>,
    scratch: Vec<u8, A>,
    alloc: A,
}

impl<A: Allocator + Copy> Drop for Chunk<A> {
    fn drop(&mut self) {
        let storage = Erased::new(&self.alloc);
        self.stats.clear_text(storage.handle());
        replace_linear(&mut self.pages, cap::Vec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.ints, cap::Vec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.bools, cap::Vec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.text, cap::Vec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.ends, cap::Vec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.defs, cap::Vec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.reps, cap::Vec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.encodings, cap::Vec::new()).drop_with_fn(&self.alloc, drop);
    }
}

impl<A: Allocator + Copy> Chunk<A> {
    fn new(leaf: Leaf, alloc: A) -> Chunk<A> {
        Chunk {
            leaf,
            pages: cap::Vec::new(),
            ints: cap::Vec::new(),
            bools: cap::Vec::new(),
            text: cap::Vec::new(),
            ends: cap::Vec::new(),
            defs: cap::Vec::new(),
            reps: cap::Vec::new(),
            page_values: 0,
            page_rows: 0,
            chunk_values: 0,
            chunk_text_bytes: 0,
            uncompressed: 0,
            stats: Stats::new(),
            plan: None,
            fallback: Plan::Plain,
            ints_dict: Dict::new_in(alloc),
            text_dict: Dict::new_in(alloc),
            dict_bytes: 0,
            dict_used: false,
            encodings: cap::Vec::new(),
            body: Vec::new_in(alloc),
            scratch: Vec::new_in(alloc),
            alloc,
        }
    }

    /// Value `at` of `values` appended to the page, and to the statistics unless a list's.
    fn put(&mut self, values: &Values<A>, at: usize) -> Result<(), ParquetError> using alloc: Alloc<'_> {
        let stats = !self.leaf.list;
        let missing = || ParquetError::Field { column: column_name(""), why: "value beyond the column" };
        match values {
            Values::Bool(it) => {
                let value = it.get(at).copied().ok_or_else(missing)?;
                self.bools.try_push(u8::from(value)).map_err(|r| refused_alloc(r.why))?;
                if stats {
                    self.stats.boolean(value);
                }
            }
            Values::I32(it) => self.int(it.get(at).copied().ok_or_else(missing)?.into(), stats)?,
            Values::U16(it) => self.int(it.get(at).copied().ok_or_else(missing)?.into(), stats)?,
            Values::U32(it) => {
                let value = it.get(at).copied().ok_or_else(missing)?;
                // DELTA_BINARY_PACKED uses signed INT32 even for a UINT_32 annotation.
                self.ints.try_push(i64::from(i32::from_ne_bytes(value.to_ne_bytes()))).map_err(|r| refused_alloc(r.why))?;
                if stats {
                    self.stats.int(value.into());
                }
            }
            Values::I64(it) => self.int(it.get(at).copied().ok_or_else(missing)?.into(), stats)?,
            Values::U64(it) => {
                let value = it.get(at).copied().ok_or_else(missing)?;
                self.ints.try_push(i64::from_ne_bytes(value.to_ne_bytes())).map_err(|r| refused_alloc(r.why))?;
                if stats {
                    self.stats.int(value.into());
                }
            }
            Values::F64(it) => {
                let value = it.get(at).copied().ok_or_else(missing)?;
                self.ints.try_push(i64::from_ne_bytes(value.to_bits().to_ne_bytes())).map_err(|r| refused_alloc(r.why))?;
                if stats {
                    self.stats.float(value);
                }
            }
            Values::Text(texts) => {
                if at >= texts.len() {
                    return Err(missing());
                }
                self.text(texts.get(at), stats)?;
            }
            Values::Dict { keys, values } => {
                let key = keys.get(at).copied().ok_or_else(missing)?.widen_to::<usize>();
                if key >= values.len() {
                    return Err(ParquetError::Field { column: column_name(""), why: "key beyond the dictionary" });
                }
                self.text(values.get(key), stats)?;
            }
        }
        Ok(())
    }

    fn int(&mut self, value: i64, stats: bool) -> Result<(), ParquetError> using alloc: Alloc<'_> {
        self.ints.try_push(value).map_err(|r| refused_alloc(r.why))?;
        if stats {
            self.stats.int(value.into());
        }
        Ok(())
    }

    fn text(&mut self, text: &str, stats: bool) -> Result<(), ParquetError> using alloc: Alloc<'_> {
        let end = self.text.len().checked_add(text.len()).ok_or_else(|| too_large("text offset overflow"))?;
        if self.chunk_text_bytes.checked_add(end).is_none_or(|n| n > crate::compress::MOST_PAGE) {
            return Err(too_large("expanded chunk text past 1 GiB"));
        }
        let end: i32 = checked_size(end, "page text past 2 GiB")?;
        self.text.try_extend_from_slice(text.as_bytes()).map_err(refused_alloc)?;
        self.ends.try_push(u32::from_ne_bytes(end.to_ne_bytes())).map_err(|r| refused_alloc(r.why))?;
        if stats {
            self.stats.text(text.as_bytes())?;
        }
        Ok(())
    }

    /// Rows `rows` of `column` appended, a page ending at each row that fills one.
    fn push(&mut self, column: &Column<A>, rows: Range<usize>, options: &Options) -> Result<(), ParquetError> using alloc: Alloc<'_> {
        let values = column.buffer();
        let valid = column.validity();
        let present_at = |row: usize| match valid {
            Some(bits) => bits.get(row).copied().ok_or_else(|| ParquetError::Field {
                column: column_name(""), why: "row beyond the validity buffer",
            }),
            None => Ok(true),
        };
        let max_def = self.leaf.max_def;
        match column.list_offsets() {
            None => {
                for row in rows {
                    let present = present_at(row)?;
                    if self.leaf.nullable {
                        self.defs.try_push(u8::from(present)).map_err(|r| refused_alloc(r.why))?;
                    }
                    if present {
                        self.put(values, row)?;
                    } else {
                        self.stats.nulls = self.stats.nulls.checked_add(1).ok_or_else(|| too_large("null count overflow"))?;
                    }
                    self.page_values += 1;
                    self.end_row(options)?;
                }
            }
            Some(offsets) => {
                for row in rows {
                    if !present_at(row)? {
                        self.defs.try_push(0).map_err(|r| refused_alloc(r.why))?;
                        self.reps.try_push(0).map_err(|r| refused_alloc(r.why))?;
                        self.page_values += 1;
                        self.stats.nulls = self.stats.nulls.checked_add(1).ok_or_else(|| too_large("null count overflow"))?;
                    } else {
                        let Some(&[start, end, ..]) = offsets.get(row..) else {
                            return Err(ParquetError::Field { column: column_name(""), why: "missing list offsets" });
                        };
                        if end < start {
                            return Err(ParquetError::Field { column: column_name(""), why: "decreasing list offsets" });
                        }
                        let elements = start.widen_to::<usize>()..end.widen_to::<usize>();
                        let room = crate::read::MOST_EXPANDED_VALUES.checked_sub(elements.len())
                            .ok_or_else(|| too_large("a single list exceeds the page level limit"))?;
                        if self.page_values > room {
                            self.end_page(options)?;
                        }
                        if elements.is_empty() {
                            self.defs.try_push(max_def - 1).map_err(|r| refused_alloc(r.why))?;
                            self.reps.try_push(0).map_err(|r| refused_alloc(r.why))?;
                            self.page_values += 1;
                        }
                        for at in elements.start..elements.end {
                            self.defs.try_push(max_def).map_err(|r| refused_alloc(r.why))?;
                            self.reps.try_push(u8::from(at != elements.start)).map_err(|r| refused_alloc(r.why))?;
                            self.put(values, at)?;
                            self.page_values += 1;
                        }
                    }
                    self.end_row(options)?;
                }
            }
        }
        Ok(())
    }

    fn end_row(&mut self, options: &Options) -> Result<(), ParquetError> {
        self.page_rows += 1;
        let bytes = (self.ints.len() * 8).saturating_add(self.text.len())
            .saturating_add(self.ends.len() * 4).saturating_add(self.bools.len() / 8);
        if self.page_values >= crate::read::MOST_EXPANDED_VALUES
            || self.page_rows >= options.page_rows || bytes >= options.page_bytes
        {
            self.end_page(options)?;
        }
        Ok(())
    }

    /// The values the page holds (not its nulls or empty lists).
    fn present(&self) -> usize {
        match self.leaf.kind() {
            Kind::Bool => self.bools.len(),
            Kind::Int | Kind::Float => self.ints.len(),
            Kind::Text => self.ends.len(),
        }
    }

    /// Text `i` of the page.
    fn text_at<'t>(text: &'t [u8], ends: &[u32], i: usize) -> Option<&'t [u8]> {
        let (end, before) = ends.get(..=i)?.split_last()?;
        let start = before.last().copied().unwrap_or(0);
        text.get(start.widen_to::<usize>()..end.widen_to::<usize>())
    }

    /// The page's values pushed into the chunk's dictionary: the codes from `before` on are
    /// theirs.
    fn push_dict(&mut self) -> Result<usize, ParquetError> {
        let width = self.leaf.width();
        let alloc = self.alloc;
        match self.leaf.kind() {
            Kind::Text => {
                let before = self.text_dict.len();
                for i in 0..self.ends.len() {
                    let bytes = Chunk::<A>::text_at(&self.text, &self.ends, i).ok_or_else(|| too_large("invalid page text offsets"))?;
                    let known = self.text_dict.distinct();
                    self.text_dict
                        .try_push_by(bytes, |it| {
                            let mut own = Vec::try_with_capacity_in(it.len(), alloc)?;
                            own.try_extend_from_slice(it)?;
                            Ok(own)
                        })
                        .map_err(refused_alloc)?;
                    if self.text_dict.distinct() > known {
                        self.dict_bytes = self.dict_bytes.checked_add(4).and_then(|n| n.checked_add(bytes.len()))
                            .ok_or_else(|| too_large("dictionary overflow"))?;
                    }
                }
                Ok(before)
            }
            Kind::Bool | Kind::Int | Kind::Float => {
                let before = self.ints_dict.len();
                for &value in self.ints.iter() {
                    let known = self.ints_dict.distinct();
                    self.ints_dict.try_push(value).map_err(|it| refused_alloc(it.why))?;
                    if self.ints_dict.distinct() > known {
                        self.dict_bytes = self.dict_bytes.checked_add(width).ok_or_else(|| too_large("dictionary overflow"))?;
                    }
                }
                Ok(before)
            }
        }
    }

    fn dict_codes(&self) -> &[u32] {
        if self.leaf.kind() == Kind::Text { self.text_dict.codes() } else { self.ints_dict.codes() }
    }

    fn dict_distinct(&self) -> usize {
        if self.leaf.kind() == Kind::Text { self.text_dict.distinct() } else { self.ints_dict.distinct() }
    }

    fn clear_dict(&mut self) {
        self.ints_dict.clear();
        self.text_dict.clear();
        self.dict_bytes = 0;
    }

    /// The chunk's plan, from its first page with `n` values: the smallest of the encodings the
    /// page's values could take (the dictionary's only within its bound).
    fn decide(&mut self, n: usize, options: &Options) -> Result<Plan, ParquetError> {
        let kind = self.leaf.kind();
        if let Some(plan) = Plan::forced(options.encoding, kind) {
            self.fallback = if plan == Plan::Dict { Plan::Plain } else { plan };
            return Ok(plan);
        }
        if kind == Kind::Bool {
            self.fallback = Plan::Rle;
            return Ok(Plan::Rle);
        }
        let plain = match kind {
            Kind::Text => self.text.len().saturating_add(4 * n),
            Kind::Bool | Kind::Int | Kind::Float => self.leaf.width().saturating_mul(n),
        };
        // The dictionary: its page and the indices at their width.
        self.push_dict()?;
        let distinct = self.dict_distinct();
        let last = checked_size(distinct.saturating_sub(1), "too many dictionary entries")?;
        let bits = n.saturating_mul(usize::from(levels::bit_width(last)));
        let dict = self.dict_bytes.saturating_add(1).saturating_add(levels::groups_of_eight(bits));
        let dict = if self.dict_bytes <= options.dictionary_bytes { dict } else { usize::MAX };
        self.clear_dict();
        let (delta, lengths) = match kind {
            Kind::Int => {
                self.scratch.clear();
                let narrow = self.leaf.width() == 4;
                let ints = &self.ints;
                delta::encode(&mut self.scratch, n, narrow, |i| ints.get(i).copied()).map_err(refused)?;
                (self.scratch.len(), usize::MAX)
            }
            Kind::Text => {
                let (text, ends) = (&self.text, &self.ends);
                let at = |i: usize| Chunk::<A>::text_at(text, ends, i);
                (delta::prefixed_size(n, at).map_err(refused)?, text.len().saturating_add(n))
            }
            Kind::Float | Kind::Bool => (usize::MAX, usize::MAX),
        };
        let sizes = [(Plan::Plain, plain), (Plan::Dict, dict), (Plan::Delta, delta), (Plan::DeltaLength, lengths)];
        // The least, PLAIN on a tie; what is not a dictionary takes over from one.
        let best = |dict: bool| {
            sizes.iter().filter(|it| dict || it.0 != Plan::Dict).min_by_key(|it| it.1).map_or(Plan::Plain, |it| it.0)
        };
        self.fallback = best(false);
        Ok(best(true))
    }

    /// The page's values in `plan`, appended to `body`.
    fn values(&mut self, plan: Plan, n: usize) -> Result<(), ParquetError> {
        let mut body = core::mem::replace(&mut self.body, Vec::new_in(self.alloc));
        let written = self.values_into(plan, n, &mut body);
        self.body = body;
        written
    }

    fn values_into(&mut self, plan: Plan, n: usize, body: &mut Vec<u8, A>) -> Result<(), ParquetError> {
        let kind = self.leaf.kind();
        let width = self.leaf.width();
        match (plan, kind) {
            (Plan::Plain, Kind::Bool) => {
                for group in self.bools.chunks(8) {
                    let byte = group.iter().enumerate().fold(0u8, |byte, (bit, value)| byte | (value << bit));
                    body.try_push(byte).map_err(|r| refused_alloc(r.why))?;
                }
            }
            (Plan::Plain, Kind::Text) => {
                for i in 0..n {
                    let bytes = Chunk::<A>::text_at(&self.text, &self.ends, i).ok_or_else(|| too_large("invalid page text offsets"))?;
                    let len: i32 = checked_size(bytes.len(), "text past 2 GiB")?;
                    body.try_extend_from_slice(&len.to_le_bytes()).map_err(refused_alloc)?;
                    body.try_extend_from_slice(bytes).map_err(refused_alloc)?;
                }
            }
            (Plan::Plain, Kind::Int | Kind::Float) => {
                for value in self.ints.iter() {
                    body.try_extend_from_slice(value.to_le_bytes().get(..width).ok_or_else(|| too_large("invalid physical width"))?).map_err(refused_alloc)?;
                }
            }
            (Plan::Rle, Kind::Bool) => {
                let at = body.len();
                body.try_extend_from_slice(&[0; 4]).map_err(refused_alloc)?;
                let bools = &self.bools;
                levels::try_encode(body, n, 1, |i| bools.get(i).copied().map(u32::from)).map_err(refused)?;
                let len: i32 = checked_size(body.len() - at - 4, "RLE body past 2 GiB")?;
                body.get_mut(at..at + 4).ok_or_else(|| too_large("invalid length offset"))?.copy_from_slice(&len.to_le_bytes());
            }
            (Plan::Dict, Kind::Int | Kind::Float | Kind::Text) => {
                let before = self.push_dict()?;
                page_entry_count(self.dict_distinct())?;
                self.dict_used = true;
                let last = checked_size(self.dict_distinct().saturating_sub(1), "too many dictionary entries")?;
                let width = levels::bit_width(last);
                body.try_push(width).map_err(|r| refused_alloc(r.why))?;
                let codes = self.dict_codes().get(before..).filter(|it| it.len() == n)
                    .ok_or_else(|| ParquetError::Field { column: column_name(""), why: "wrong number of dictionary codes" })?;
                levels::try_encode(body, n, width, |i| codes.get(i).copied()).map_err(refused)?;
            }
            (Plan::Delta | Plan::DeltaLength, Kind::Int) => {
                let ints = &self.ints;
                delta::encode(body, n, width == 4, |i| ints.get(i).copied()).map_err(refused)?;
            }
            (Plan::Delta, Kind::Text) => {
                let (text, ends) = (&self.text, &self.ends);
                delta::encode_prefixed(body, n, |i| Chunk::<A>::text_at(text, ends, i)).map_err(refused)?;
            }
            (Plan::DeltaLength, Kind::Text) => {
                let (text, ends) = (&self.text, &self.ends);
                delta::encode_lengths(body, n, |i| Chunk::<A>::text_at(text, ends, i)).map_err(refused)?;
            }
            (Plan::Delta | Plan::DeltaLength, Kind::Bool | Kind::Float)
            | (Plan::Dict, Kind::Bool) | (Plan::Rle, Kind::Int | Kind::Float | Kind::Text) => {
                return Err(ParquetError::Field { column: column_name(""), why: "incompatible page encoding" });
            }
        }
        Ok(())
    }

    /// A data page, its `header` filled in with its body's sizes, appended to the chunk's pages,
    /// the body compressed as `options` says.
    fn page(&mut self, mut header: PageHeader, options: &Options) -> Result<(), ParquetError> {
        if self.body.len() > crate::compress::MOST_PAGE {
            return Err(too_large("a page past 1 GiB uncompressed"));
        }
        let Ok(size) = self.body.len().narrow::<i32>() else {
            return Err(ParquetError::TooLarge { column: column_name("a page"), what: "a page past 2 GiB" });
        };
        self.scratch.clear();
        let compressed = options.compression.compress(&self.body, &mut self.scratch)?;
        // Reuse the buffer whose bytes won't be stored for the Thrift header.
        let body_len = self.body.len();
        let (stored, head) = if compressed { (&self.scratch, &mut self.body) } else { (&self.body, &mut self.scratch) };
        header.uncompressed_page_size = size;
        header.compressed_page_size = checked_size(stored.len(), "compressed page past 2 GiB")?;
        head.clear();
        meta::write_page_header(head, &header)?;
        self.uncompressed = self.uncompressed.checked_add(head.len())
            .and_then(|size| size.checked_add(body_len)).ok_or_else(|| too_large("chunk size overflow"))?;
        let storage = Erased::new(&self.alloc);
        with alloc = storage.handle() {
            self.pages.try_extend_from_slice(head).map_err(refused_alloc)?;
            self.pages.try_extend_from_slice(stored).map_err(refused_alloc)?;
        }
        Ok(())
    }

    /// The page being filled, ended: its header and body appended to the chunk's pages.
    fn end_page(&mut self, options: &Options) -> Result<(), ParquetError> {
        if self.page_values == 0 {
            return Ok(());
        }
        let num_values = page_entry_count(self.page_values)?;
        let n = self.present();
        let plan = match self.plan {
            Some(plan) => plan,
            // A page of only nulls says nothing of the values: PLAIN (none), still undecided.
            None if n == 0 => Plan::Plain,
            None => {
                let plan = self.decide(n, options)?;
                self.plan = Some(plan);
                plan
            }
        };
        self.body.clear();
        if self.leaf.max_rep > 0 {
            prefixed(&mut self.body, &self.reps, levels::bit_width(self.leaf.max_rep.into()))?;
        }
        if self.leaf.max_def > 0 {
            prefixed(&mut self.body, &self.defs, levels::bit_width(self.leaf.max_def.into()))?;
        }
        self.values(plan, n)?;
        if plan == Plan::Dict && self.dict_bytes > options.dictionary_bytes {
            // Grown past its bound: this page keeps it, the rest take the fallback.
            self.plan = Some(self.fallback);
        }
        let code = plan.code(self.leaf.kind());
        if !self.encodings.contains(&code) {
            let storage = Erased::new(&self.alloc);
            with alloc = storage.handle() { self.encodings.try_push(code).map_err(|r| refused_alloc(r.why))?; }
        }
        let header = PageHeader {
            ty: page::DATA_PAGE,
            uncompressed_page_size: 0,
            compressed_page_size: 0,
            data: Some(meta::DataHeader {
                num_values,
                encoding: code,
                definition_level_encoding: encoding::RLE,
                repetition_level_encoding: encoding::RLE,
                definition_levels_byte_length: 0,
                repetition_levels_byte_length: 0,
                is_compressed: false,
            }),
            dictionary: None,
        };
        self.page(header, options)?;
        self.chunk_values = self.chunk_values.checked_add(i64::from(num_values)).ok_or_else(|| too_large("chunk value count overflow"))?;
        self.chunk_text_bytes = self.chunk_text_bytes.checked_add(self.text.len()).ok_or_else(|| too_large("chunk text overflow"))?;
        self.ints.clear();
        self.bools.clear();
        self.text.clear();
        self.ends.clear();
        self.defs.clear();
        self.reps.clear();
        self.page_values = 0;
        self.page_rows = 0;
        Ok(())
    }

    /// The chunk's dictionary page (PLAIN values), when a page used the dictionary, appended to
    /// `out`; and its bytes before compression.
    fn dictionary_page(&mut self, options: &Options, out: &mut impl ByteSink) -> Result<usize, ParquetError> {
        if !self.dict_used {
            return Ok(0);
        }
        self.body.clear();
        let count = page_entry_count(self.dict_distinct())?;
        if self.dict_bytes > crate::compress::MOST_PAGE {
            return Err(too_large("dictionary past 1 GiB"));
        }
        if self.leaf.kind() == Kind::Text {
            for value in self.text_dict.values() {
                let len: i32 = checked_size(value.len(), "text past 2 GiB")?;
                self.body.try_extend_from_slice(&len.to_le_bytes()).map_err(refused_alloc)?;
                self.body.try_extend_from_slice(value).map_err(refused_alloc)?;
            }
        } else {
            let width = self.leaf.width();
            for value in self.ints_dict.values() {
                self.body.try_extend_from_slice(value.to_le_bytes().get(..width).ok_or_else(|| too_large("invalid physical width"))?).map_err(refused_alloc)?;
            }
        }
        let Ok(size) = self.body.len().narrow::<i32>() else {
            return Err(ParquetError::TooLarge { column: column_name("a dictionary page"), what: "a dictionary page past 2 GiB" });
        };
        self.scratch.clear();
        let compressed = options.compression.compress(&self.body, &mut self.scratch)?;
        let stored = if compressed { &self.scratch } else { &self.body };
        let header = PageHeader {
            ty: page::DICTIONARY_PAGE,
            uncompressed_page_size: size,
            compressed_page_size: checked_size(stored.len(), "compressed dictionary past 2 GiB")?,
            data: None,
            dictionary: Some((count, encoding::PLAIN)),
        };
        let at = out.byte_len();
        meta::write_page_header(out, &header)?;
        let head = out.byte_len() - at;
        out.append_bytes(stored).map_err(refused_alloc)?;
        head.checked_add(self.body.len()).ok_or_else(|| too_large("dictionary size overflow"))
    }

    /// Ready for the next row group's chunk.
    fn reset(&mut self) {
        self.chunk_values = 0;
        self.chunk_text_bytes = 0;
        self.uncompressed = 0;
        self.plan = None;
        self.fallback = Plan::Plain;
        self.clear_dict();
        self.dict_used = false;
        self.encodings.clear();
    }
}

/// `levels` in the hybrid after their length as four little-endian bytes, as data page v1
/// has them.
fn prefixed<A: Allocator>(out: &mut Vec<u8, A>, values: &[u8], width: u8) -> Result<(), ParquetError> {
    let at = out.len();
    out.try_extend_from_slice(&[0; 4]).map_err(refused_alloc)?;
    levels::try_encode(out, values.len(), width, |i| values.get(i).copied().map(u32::from)).map_err(refused)?;
    let Ok(len) = (out.len() - at - 4).narrow::<u32>() else {
        return Err(ParquetError::TooLarge { column: column_name("a page's levels"), what: "levels past 4 GiB" });
    };
    out.get_mut(at..at + 4).ok_or_else(|| too_large("invalid length offset"))?.copy_from_slice(&len.to_le_bytes());
    Ok(())
}

/// A Parquet file being written: batches in, row groups cut at [`Options::row_group_rows`].
pub struct Writer<A: Allocator + Copy> {
    state: WriteState<A>,
    out: cap::Vec<u8>,
    failure: Option<ParquetError>,
}

impl<A: Allocator + Copy> Drop for Writer<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.out, cap::Vec::new()).drop_with_fn(&self.state.alloc, drop);
    }
}

impl<A: Allocator + Copy> Writer<A> {
    pub fn new(fields: &[Field<A>], options: Options, alloc: A) -> Result<Self, ParquetError> {
        let state = WriteState::new(fields, options, alloc)?;
        let storage = Erased::new(&alloc);
        with alloc = storage.handle() {
            match cap::Vec::try_from_slice(&MAGIC) {
                Ok(out) => Ok(Self { state, out, failure: None }),
                Err(error) => Err(refused_alloc(error)),
            }
        }
    }

    /// A failed append may leave a partially written group. Subsequent calls
    /// and finish report the original error instead of publishing that group.
    pub fn write(&mut self, batch: &Batch<A>) -> Result<(), ParquetError> {
        if let Some(error) = &self.failure {
            return Err(error.clone());
        }
        let alloc = self.state.alloc;
        let storage = Erased::new(&alloc);
        let result = self.state.write(batch, &mut (&mut self.out, storage.handle()));
        if let Err(error) = &result {
            self.failure = Some(error.clone());
        }
        result
    }

    /// Finish the file and transfer its bytes with their teardown obligation.
    pub fn finish(mut self, metadata: &[(&str, &str)]) -> Result<LinearGuard<cap::Vec<u8>, impl FnOnce(cap::Vec<u8>)>, ParquetError> {
        if let Some(error) = self.failure.take() {
            return Err(error);
        }
        let alloc = self.state.alloc;
        let storage = Erased::new(&alloc);
        self.state.finish(metadata, &mut (&mut self.out, storage.handle()))?;
        let out = replace_linear(&mut self.out, cap::Vec::new());
        Ok(LinearGuard::new(out, move |bytes| bytes.drop_with_fn(&alloc, drop)))
    }
}

// Both entry points emit directly into the final output buffer.
struct WriteState<A: Allocator + Copy> {
    alloc: A,
    options: Options,
    fields: cap::Vec<Field<A>>,
    chunks: cap::Vec<Chunk<A>>,
    groups: Vec<RowGroup<A>, A>,
    group_rows: usize,
    rows: i64,
}

impl<A: Allocator + Copy> Drop for WriteState<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.fields, cap::Vec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.chunks, cap::Vec::new()).drop_with_fn(&self.alloc, drop);
    }
}

impl<A: Allocator + Copy> WriteState<A> {
    /// A file of `fields`.
    fn new(fields: &[Field<A>], options: Options, alloc: A) -> Result<Self, ParquetError> {
        let mut writer = WriteState {
            fields: cap::Vec::new(),
            chunks: cap::Vec::new(),
            groups: Vec::new_in(alloc),
            group_rows: 0,
            rows: 0,
            options,
            alloc,
        };
        let storage = Erased::new(&writer.alloc);
        with alloc = storage.handle() {
            writer.chunks.try_reserve(fields.len().min(1024)).map_err(refused_alloc)?;
            writer.fields.try_reserve(fields.len().min(1024)).map_err(refused_alloc)?;
            for field in fields {
                writer.fields.try_push(crate::read::copy_field(field, writer.alloc)?)
                    .map_err(|r| refused_alloc(r.why))?;
                writer.chunks.try_push(Chunk::new(Leaf::of(field.ty, field.nullable), writer.alloc))
                    .map_err(|r| refused_alloc(r.why))?;
            }
        }
        Ok(writer)
    }

    /// `batch`'s rows appended: refused unless its fields are the file's.
    fn write(&mut self, batch: &Batch<A>, out: &mut impl ByteSink) -> Result<(), ParquetError> {
        if batch.fields().len() != self.fields.len() {
            return Err(ParquetError::Field { column: column_name(""), why: "a batch of another number of columns" });
        }
        for (have, want) in batch.fields().iter().zip(self.fields.iter()) {
            if have.name() != want.name() || have.ty != want.ty || (have.nullable && !want.nullable) {
                return Err(ParquetError::Field {
                    column: column_name(have.name()),
                    why: "a batch's column of another name, type or nullability than the file's",
                });
            }
        }
        let rows = batch.num_rows();
        let mut start = 0;
        while start < rows {
            let take = (rows - start).min(self.options.row_group_rows.max(1) - self.group_rows);
            let storage = Erased::new(&self.alloc);
            with alloc = storage.handle() {
                for (chunk, column) in self.chunks.iter_mut().zip(batch.columns()) {
                    chunk.push(column, start..start + take, &self.options)?;
                }
            }
            self.group_rows += take;
            start += take;
            if self.group_rows >= self.options.row_group_rows.max(1) {
                self.end_group(out)?;
            }
        }
        Ok(())
    }

    fn end_group(&mut self, out: &mut impl ByteSink) -> Result<(), ParquetError> {
        if self.group_rows == 0 {
            return Ok(());
        }
        let mut columns = Vec::try_with_capacity_in(self.chunks.len().min(1024), self.alloc).map_err(refused_alloc)?;
        let group_start = out.byte_len();
        let mut group_uncompressed = 0i64;
        for (chunk, field) in self.chunks.iter_mut().zip(self.fields.iter()) {
            chunk.end_page(&self.options)?;
            let Ok(entries) = usize::try_from(chunk.chunk_values) else {
                return Err(too_large("chunk value count overflow"));
            };
            let room = crate::read::decoded_room(field.name(), chunk.leaf.scalar, entries, self.group_rows, chunk.leaf.list)?;
            crate::read::text_room(room, chunk.chunk_text_bytes, field.name())?;
            let offset = out.byte_len();
            let dictionary = chunk.dictionary_page(&self.options, out)?;
            let data_page_offset = checked_size(out.byte_len(), "data page offset overflow")?;
            out.append_bytes(&chunk.pages).map_err(refused_alloc)?;
            chunk.pages.clear();
            let size = checked_size(out.byte_len() - offset, "compressed chunk size overflow")?;
            let offset = checked_size(offset, "chunk offset overflow")?;
            let uncompressed = checked_size::<i64>(chunk.uncompressed, "chunk size overflow")?
                .checked_add(checked_size(dictionary, "dictionary size overflow")?).ok_or_else(|| too_large("chunk size overflow"))?;
            group_uncompressed = group_uncompressed.checked_add(uncompressed).ok_or_else(|| too_large("group size overflow"))?;
            let leaf = chunk.leaf;
            let statistics = chunk.stats.finish(leaf, self.alloc)?;
            let mut path = Vec::new_in(self.alloc);
            path.try_push(String::try_from_str_in(field.name(), self.alloc).map_err(refused_alloc)?).map_err(|r| refused_alloc(r.why))?;
            if leaf.list {
                path.try_push(String::try_from_str_in("list", self.alloc).map_err(refused_alloc)?).map_err(|r| refused_alloc(r.why))?;
                path.try_push(String::try_from_str_in("element", self.alloc).map_err(refused_alloc)?).map_err(|r| refused_alloc(r.why))?;
            }
            let storage = Erased::new(&self.alloc);
            let encodings = with alloc = storage.handle() {
                let mut encodings = match cap::Vec::try_with_capacity(chunk.encodings.len().saturating_add(2)) {
                    Ok(encodings) => encodings,
                    Err(error) => return Err(refused_alloc(error)),
                };
                encodings.push(encoding::RLE);
                if chunk.dict_used {
                    encodings.push(encoding::PLAIN);
                }
                // end_page already deduplicated the data encodings. Only the
                // level and dictionary encodings above can overlap them.
                for &code in chunk.encodings.iter() {
                    if code != encoding::RLE && !(chunk.dict_used && code == encoding::PLAIN) {
                        encodings.push(code);
                    }
                }
                encodings
            };
            columns.try_push(ColumnChunk {
                file_path: None,
                file_offset: offset,
                meta: Some(ColumnMeta {
                    alloc: self.alloc,
                    ty: leaf.physical(),
                    encodings,
                    path,
                    codec: self.options.compression.codec(),
                    num_values: chunk.chunk_values,
                    total_uncompressed_size: uncompressed,
                    total_compressed_size: size,
                    data_page_offset,
                    index_page_offset: None,
                    dictionary_page_offset: chunk.dict_used.then_some(offset),
                    statistics: (!leaf.list).then_some(statistics),
                }),
            }).map_err(|r| refused_alloc(r.why))?;
            chunk.reset();
        }
        let size = checked_size(out.byte_len() - group_start, "compressed group size overflow")?;
        // The optional ordinal is omitted for groups beyond the signed i16 range.
        let ordinal = (self.groups.len() <= 32767).then(|| self.groups.len().truncate_to::<i16>());
        let rows = checked_size(self.group_rows, "row count overflow")?;
        self.rows = self.rows.checked_add(rows).ok_or_else(|| too_large("row count overflow"))?;
        self.groups.try_push(RowGroup {
            columns,
            total_byte_size: group_uncompressed,
            num_rows: rows,
            file_offset: Some(checked_size(group_start, "group offset overflow")?),
            total_compressed_size: Some(size),
            ordinal,
        }).map_err(|r| refused_alloc(r.why))?;
        self.group_rows = 0;
        Ok(())
    }

    /// The file's bytes: its last row group, the footer with `metadata` as its key-value
    /// metadata, the footer's length and `PAR1`.
    fn finish(&mut self, metadata: &[(&str, &str)], out: &mut impl ByteSink) -> Result<(), ParquetError> {
        self.end_group(out)?;
        let alloc = self.alloc;
        let mut key_value = Vec::try_with_capacity_in(metadata.len().min(1024), alloc).map_err(refused_alloc)?;
        for (key, value) in metadata {
            key_value.try_push(KeyValue {
                key: String::try_from_str_in(key, alloc).map_err(refused_alloc)?,
                value: Some(String::try_from_str_in(value, alloc).map_err(refused_alloc)?),
            }).map_err(|r| refused_alloc(r.why))?;
        }
        let storage = Erased::new(&alloc);
        let mut footer = FileMeta {
            alloc,
            version: 1,
            schema: schema(&self.fields, alloc)?,
            num_rows: self.rows,
            row_groups: core::mem::replace(&mut self.groups, Vec::new_in(alloc)),
            key_value,
            created_by: None,
            column_orders: self.fields.len(),
        };
        with alloc = storage.handle() {
            let creator = match cap::String::try_from_str(self.options.created_by) {
                Ok(creator) => creator,
                Err(error) => return Err(refused_alloc(error)),
            };
            replace_linear(&mut footer.created_by, Some(creator)).drop_with(storage.handle());
        }
        let start = out.byte_len();
        meta::write_file_meta(out, &footer)?;
        let len: u32 = checked_size(out.byte_len() - start, "a footer past 4 GiB")?;
        out.append_bytes(&len.to_le_bytes()).map_err(refused_alloc)?;
        out.append_bytes(&MAGIC).map_err(refused_alloc)?;
        Ok(())
    }
}

/// A file of `fields` holding `batches`, with `metadata` as its key-value metadata.
pub fn write<A: Allocator + Copy>(
    fields: &[Field<A>],
    batches: &[Batch<A>],
    metadata: &[(&str, &str)],
    options: Options,
    alloc: A,
) -> Result<Vec<u8, A>, ParquetError> {
    let mut writer = WriteState::new(fields, options, alloc)?;
    let mut out = Vec::new_in(alloc);
    out.append_bytes(&MAGIC).map_err(refused_alloc)?;
    for batch in batches {
        writer.write(batch, &mut out)?;
    }
    writer.finish(metadata, &mut out)?;
    Ok(out)
}
