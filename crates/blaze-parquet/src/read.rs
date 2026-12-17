//! The reader: a Parquet file's bytes in place, its columns read into batches.
//!
//! It reads what blaze reads back: its own files (every encoding and codec the writer writes)
//! and DuckDB's answers. Every
//! offset and length the file gives is held to the bytes it points into, and every count to
//! what those bytes can hold, so a hostile file is a typed refusal, never a large allocation.

use core::alloc::Allocator;

use blaze_columns::{Batch, Column, Field, Name, Scalar, Texts, Type, Values};
use blaze_int::Int;
use blaze_kit::Dict;
use blaze_own::{Alloc, AllocFailure, DropWith, Erased, LinearGuard, String, Vec, cap, replace_linear};

use crate::{
    MAGIC, ParquetError, column_name, delta, levels,
    meta::{
        self, ColumnMeta, FileMeta, Logical, SchemaElement, codec, converted, encoding, page, physical,
        repetition,
    },
};

// Header counts are claims, even when both the chunk and the page agree.
const INITIAL_CAPACITY: usize = 4096;

// A few bytes can repeat a value billions of times, even without levels or indices.
pub(crate) const MOST_EXPANDED_VALUES: usize = 16 * 1024 * 1024;

// Charge the whole chunk before the first run. Each entry contributes at most one
// value. A text contributes an offset here and its expanded bytes as it is read.
pub(crate) fn decoded_room(name: &str, scalar: Scalar, entries: usize, rows: usize, list: bool) -> Result<usize, ParquetError> {
    let width = match scalar {
        Scalar::Bool => 1,
        Scalar::U16 => 2,
        Scalar::I32 | Scalar::U32 | Scalar::Dict | Scalar::Text => 4,
        Scalar::I64 | Scalar::U64 | Scalar::F64 => 8,
    };
    let offsets = if list { rows.saturating_add(1).saturating_mul(4) } else { 0 };
    let first = if matches!(scalar, Scalar::Dict | Scalar::Text) { 4 } else { 0 };
    let used = entries.saturating_mul(width).saturating_add(rows).saturating_add(offsets).saturating_add(first);
    crate::compress::MOST_PAGE.checked_sub(used)
        .ok_or_else(|| ParquetError::TooLarge { column: column_name(name), what: "decoded column buffers past 1 GiB" })
}

fn allocation(name: &str, why: AllocFailure) -> ParquetError {
    let what = match why {
        AllocFailure::CapacityOverflow { .. } => "reader buffer capacity overflow",
        AllocFailure::Refused { .. } => "reader buffer allocation refused",
    };
    ParquetError::TooLarge { column: column_name(name), what }
}

fn scratch<'a, T: 'a>(storage: Alloc<'a>) -> LinearGuard<cap::Vec<T>, impl FnOnce(cap::Vec<T>) + 'a> {
    LinearGuard::new(cap::Vec::new(), move |v| v.drop_with(storage))
}

// Grow only after a run has been decoded. A short page can claim the full expansion limit.
fn decode_hybrid<T>(
    out: &mut cap::Vec<T>, bytes: &[u8], width: u8, count: usize, name: &str,
    what: &'static str, mut convert: impl FnMut(u32) -> Result<T, ParquetError>,
) -> Result<usize, ParquetError> using alloc: Alloc<'_> {
    let mut result = Ok(());
    let used = levels::decode(bytes, width, count, |value| {
        if result.is_ok() {
            result = convert(value).and_then(|it| out.try_push(it).map_err(|r| allocation(name, r.why)));
        }
    });
    result?;
    let Ok(used) = used else { return Err(corrupt(name, what)) };
    Ok(used)
}

/// How a top-level column is read: its leaf, its levels and the type it is read as.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Leaf {
    physical: i32,
    scalar: Scalar,
    /// A DECIMAL's scale: its values are read as `F64`s, divided by ten to it.
    scale: Option<i32>,
    list: bool,
    /// Whether the column (the list, for a list) may be null.
    nullable: bool,
    /// A list's elements may be null by the schema (DuckDB's lists say so): one that is, is
    /// refused.
    element_optional: bool,
    max_def: u8,
    max_rep: u8,
}

impl Leaf {
    // Fixed-width values consume the whole section. A BYTE_ARRAY needs at
    // least its length prefix, with the remaining payload checked by Plain.
    fn plain_size(self, name: &str, count: usize, size: usize) -> Result<(), ParquetError> {
        let required = match self.physical {
            physical::BOOLEAN => Some(count.div_ceil(8)),
            physical::INT32 | physical::FLOAT | physical::BYTE_ARRAY => count.checked_mul(4),
            physical::INT64 | physical::DOUBLE => count.checked_mul(8),
            other => return Err(unsupported(name, "unknown PLAIN physical type", other.into())),
        }.ok_or_else(|| corrupt(name, "plain values past memory"))?;
        if size < required || (count == 0 && size != 0) {
            return Err(corrupt(name, "plain value count disagrees with page size"));
        }
        if self.physical != physical::BYTE_ARRAY && size > required {
            return Err(corrupt(name, "trailing bytes in plain values"));
        }
        Ok(())
    }

    /// The definition level of an empty list (and one below it, a null list).
    fn list_def(self) -> u8 {
        u8::from(self.nullable)
    }
}

fn unsupported(name: &str, what: &'static str, code: i64) -> ParquetError {
    ParquetError::Unsupported { column: column_name(name), what, code }
}

fn corrupt(name: &str, what: &'static str) -> ParquetError {
    ParquetError::Corrupt { column: column_name(name), what }
}

/// What a leaf of `element` is read as.
fn scalar_of<A: Allocator>(element: &SchemaElement<A>) -> Result<(i32, Scalar, Option<i32>), ParquetError> {
    let name = element.name.as_str();
    let ty = element.ty.ok_or_else(|| corrupt(name, "a leaf of no physical type"))?;
    let decimal = matches!(element.logical, Some(Logical::Decimal { .. })) || element.converted == Some(converted::DECIMAL);
    let (scale, precision) = if let Some(Logical::Decimal { scale, precision }) = element.logical {
        (scale, precision)
    } else {
        (element.scale.unwrap_or(0), element.precision.unwrap_or(0))
    };
    if decimal && matches!(ty, physical::INT32 | physical::INT64) {
        let max_precision = if ty == physical::INT32 { 9 } else { 18 };
        if !(1..=max_precision).contains(&precision) || !(0..=precision).contains(&scale) {
            return Err(corrupt(name, "invalid DECIMAL precision or scale"));
        }
    }
    let unsigned = if let Some(Logical::Integer { signed, bits }) = element.logical {
        (!signed).then_some(bits)
    } else {
        match element.converted {
            Some(converted::UINT_8) => Some(8),
            Some(converted::UINT_16) => Some(16),
            Some(converted::UINT_32) => Some(32),
            Some(converted::UINT_64) => Some(64),
            Some(_) | None => None,
        }
    };
    let scalar = match ty {
        physical::BOOLEAN => Scalar::Bool,
        physical::INT32 if decimal => return Ok((ty, Scalar::F64, Some(scale))),
        physical::INT32 => match unsigned {
            Some(8 | 16) => Scalar::U16,
            Some(_) => Scalar::U32,
            None => Scalar::I32,
        },
        physical::INT64 if decimal => return Ok((ty, Scalar::F64, Some(scale))),
        physical::INT64 => match unsigned {
            Some(_) => Scalar::U64,
            None => Scalar::I64,
        },
        physical::FLOAT | physical::DOUBLE => Scalar::F64,
        physical::BYTE_ARRAY if decimal => return Err(unsupported(name, "a DECIMAL in bytes", ty.into())),
        physical::BYTE_ARRAY => Scalar::Text,
        physical::INT96 => return Err(unsupported(name, "an INT96 column", ty.into())),
        physical::FIXED_LEN_BYTE_ARRAY => {
            return Err(unsupported(name, "a FIXED_LEN_BYTE_ARRAY column (a DECIMAL past 18 digits, a UUID)", ty.into()));
        }
        other => return Err(unsupported(name, "a column of an unknown physical type", other.into())),
    };
    Ok((ty, scalar, None))
}

pub(crate) fn copy_field<A: Allocator>(field: &Field<A>, alloc: A) -> Result<Field<A>, ParquetError> {
    let name = match &field.name {
        Name::Static(s) => Name::Static(*s),
        Name::Owned(s) => Name::Owned(s.try_clone_in(alloc).map_err(|why| allocation(field.name(), why))?),
    };
    Ok(Field { name, ty: field.ty, nullable: field.nullable })
}

/// The top-level columns of `schema` (its root first), each a leaf or a 3-level list.
fn leaves<A: Allocator + Copy>(
    schema: &[SchemaElement<A>],
    storage: A,
    out: &mut cap::Vec<Leaf>,
    fields: &mut cap::Vec<Field<A>>,
) -> Result<(), ParquetError> using alloc: Alloc<'_> {
    let root = schema.first().ok_or_else(|| corrupt("", "a schema without a root"))?;
    let Ok(children) = root.num_children.unwrap_or(0).narrow::<usize>() else {
        return Err(corrupt("", "a root of negative children"));
    };
    let capacity = children.min(schema.len()).min(INITIAL_CAPACITY);
    out.try_reserve_exact(capacity).map_err(|why| allocation("", why))?;
    fields.try_reserve_exact(capacity).map_err(|why| allocation("", why))?;
    let mut at = 1;
    for _ in 0..children {
        let element = schema.get(at).ok_or_else(|| corrupt("", "a schema of fewer elements than its root's children"))?;
        let name = element.name.as_str();
        let optional = match element.repetition {
            Some(repetition::REQUIRED) => false,
            Some(repetition::OPTIONAL) => true,
            Some(_) | None => return Err(unsupported(name, "a repeated top-level column", 2)),
        };
        let leaf = match element.num_children {
            None | Some(0) if element.ty.is_some() => {
                at += 1;
                let (physical, scalar, scale) = scalar_of(element)?;
                Leaf {
                    physical,
                    scalar,
                    scale,
                    list: false,
                    nullable: optional,
                    element_optional: false,
                    max_def: u8::from(optional),
                    max_rep: 0,
                }
            }
            Some(1) if element.converted == Some(converted::LIST) || element.logical == Some(Logical::List) => {
                let repeated = schema.get(at + 1).ok_or_else(|| corrupt(name, "a list of no repeated group"))?;
                let value = schema.get(at + 2).ok_or_else(|| corrupt(name, "a list of no element"))?;
                if repeated.repetition != Some(repetition::REPEATED)
                    || repeated.num_children != Some(1)
                    || value.ty.is_none()
                    || value.num_children.is_some_and(|it| it > 0)
                {
                    return Err(unsupported(name, "a list not of three levels over a leaf", 0));
                }
                let element_optional = match value.repetition {
                    Some(repetition::REQUIRED) => false,
                    Some(repetition::OPTIONAL) => true,
                    Some(_) | None => return Err(unsupported(name, "a list of repeated elements", 2)),
                };
                at += 3;
                let (physical, scalar, scale) = scalar_of(value)?;
                Leaf {
                    physical,
                    scalar,
                    scale,
                    list: true,
                    nullable: optional,
                    element_optional,
                    max_def: u8::from(optional) + 1 + u8::from(element_optional),
                    max_rep: 1,
                }
            }
            Some(_) | None => return Err(unsupported(name, "a nested column (a struct or a map)", 0)),
        };
        let ty = if leaf.list { Type::List(leaf.scalar) } else { Type::One(leaf.scalar) };
        let owned = String::try_from_str_in(name, storage).map_err(|why| allocation(name, why))?;
        fields.try_push(Field { name: Name::Owned(owned), ty, nullable: leaf.nullable })
            .map_err(|r| allocation(name, r.why))?;
        out.try_push(leaf).map_err(|r| allocation(name, r.why))?;
    }
    if at != schema.len() {
        return Err(corrupt("", "a schema of more elements than its root's children hold"));
    }
    Ok(())
}

/// The integer statistics of a column chunk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntStats {
    pub nulls: Option<i64>,
    /// The least and greatest value, in the column's own order (unsigned for an unsigned one).
    pub range: Option<(i128, i128)>,
}

/// A Parquet file, its footer read.
pub struct File<'a, A: Allocator + Copy> {
    bytes: &'a [u8],
    /// Where the footer begins: no column chunk reaches past it.
    data_end: usize,
    meta: FileMeta<A>,
    schema: Schema<A>,
}

// Only the decoded schema needs teardown. Keep the file's borrowed bytes out of Drop.
struct Schema<A: Allocator + Copy> {
    leaves: cap::Vec<Leaf>,
    fields: cap::Vec<Field<A>>,
    alloc: A,
}

impl<A: Allocator + Copy> Drop for Schema<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.leaves, cap::Vec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.fields, cap::Vec::new()).drop_with_fn(&self.alloc, drop);
    }
}

impl<'a, A: Allocator + Copy> File<'a, A> {
    /// `bytes` as a Parquet file: its framing checked and its footer read.
    pub fn open(bytes: &'a [u8], alloc: A) -> Result<File<'a, A>, ParquetError> {
        let (meta, data_end) = footer(bytes, alloc)?;
        let mut schema = Schema { leaves: cap::Vec::new(), fields: cap::Vec::new(), alloc };
        let storage = Erased::new(alloc);
        with alloc = storage.handle() {
            leaves(&meta.schema, schema.alloc, &mut schema.leaves, &mut schema.fields)?;
        }
        for group in meta.row_groups.iter() {
            if group.columns.len() != schema.leaves.len() {
                return Err(corrupt("", "a row group of another number of columns than the schema's leaves"));
            }
        }
        Ok(File { bytes, data_end, meta, schema })
    }

    pub fn meta(&self) -> &FileMeta<A> {
        &self.meta
    }

    /// The file's columns.
    pub fn fields(&self) -> &[Field<A>] {
        &self.schema.fields
    }

    pub fn num_rows(&self) -> i64 {
        self.meta.num_rows
    }

    pub fn row_groups(&self) -> usize {
        self.meta.row_groups.len()
    }

    /// The rows of row group `group`, or zero for an absent group.
    pub fn group_rows(&self, group: usize) -> i64 {
        self.meta.row_groups.get(group).map_or(0, |it| it.num_rows)
    }

    /// The column named `name`.
    pub fn column(&self, name: &str) -> Option<usize> {
        self.fields().iter().position(|it| it.name() == name)
    }

    /// The value of the footer's key-value metadata `key`.
    pub fn value(&self, key: &str) -> Option<&str> {
        self.meta.value(key)
    }

    /// The statistics of column `column` in row group `group`, for an integer column.
    pub fn int_stats(&self, group: usize, column: usize) -> Option<IntStats> {
        let leaf = self.schema.leaves.get(column)?;
        let meta = self.meta.row_groups.get(group)?.columns.get(column)?.meta.as_ref()?;
        let stats = meta.statistics.as_ref()?;
        let unsigned = matches!(leaf.scalar, Scalar::U16 | Scalar::U32 | Scalar::U64);
        let decode = |raw: &[u8]| -> Option<i128> {
            if leaf.scale.is_some() {
                return None;
            }
            match leaf.physical {
                physical::INT32 => {
                    let Ok(bytes) = raw.try_into() else { return None };
                    let raw = i32::from_le_bytes(bytes);
                    Some(if unsigned { u32::from_ne_bytes(raw.to_ne_bytes()).into() } else { raw.into() })
                }
                physical::INT64 => {
                    let Ok(bytes) = raw.try_into() else { return None };
                    let raw = i64::from_le_bytes(bytes);
                    Some(if unsigned { u64::from_ne_bytes(raw.to_ne_bytes()).into() } else { raw.into() })
                }
                _ => None,
            }
        };
        // The deprecated `min`/`max` are in signed order: read only for a signed column.
        let low = stats.min_value.as_deref().or(if unsigned { None } else { stats.min.as_deref() });
        let high = stats.max_value.as_deref().or(if unsigned { None } else { stats.max.as_deref() });
        let range = low.and_then(decode).zip(high.and_then(decode));
        Some(IntStats { nulls: stats.null_count, range })
    }

    /// Row group `group`'s columns `columns` (by index) as a batch.
    pub fn read_group(&self, group: usize, columns: &[usize]) -> Result<Batch<A>, ParquetError> {
        let group = self.meta.row_groups.get(group).ok_or_else(|| corrupt("", "a row group past the file"))?;
        let Ok(rows) = group.num_rows.narrow::<usize>() else {
            return Err(corrupt("", "a row group of negative rows"));
        };
        let mut fields = Vec::try_with_capacity_in(columns.len().min(INITIAL_CAPACITY), self.schema.alloc)
            .map_err(|why| allocation("", why))?;
        let mut out = Vec::try_with_capacity_in(columns.len().min(INITIAL_CAPACITY), self.schema.alloc)
            .map_err(|why| allocation("", why))?;
        for &column in columns {
            let field = self.fields().get(column).ok_or(ParquetError::Field { column: column_name(""), why: "a column past the file's" })?;
            let meta = group.columns.get(column).ok_or_else(|| corrupt(field.name(), "a missing chunk"))?
                .local_meta()
                .ok_or_else(|| unsupported(field.name(), "a column chunk in another file", 0))?;
            let leaf = self.schema.leaves.get(column).ok_or_else(|| corrupt(field.name(), "a missing leaf"))?;
            let read = self.chunk(field.name(), *leaf, meta, rows)?;
            fields.try_push(copy_field(field, self.schema.alloc)?)
                .map_err(|r| allocation(field.name(), r.why))?;
            out.try_push(read).map_err(|r| allocation(field.name(), r.why))?;
        }
        Batch::try_new(fields, out).map_err(|error| ParquetError::Column { column: column_name(""), error })
    }

    /// Every row group's columns `columns`, a batch each. Release the result with
    /// the same allocation capability. Each batch owns its column buffers.
    pub fn read(&self, columns: &[usize]) -> Result<cap::Vec<Batch<A>>, ParquetError> using alloc: Alloc<'_> {
        let mut out = scratch::<Batch<A>>(alloc);
        out.try_reserve_exact(self.row_groups().min(INITIAL_CAPACITY))
            .map_err(|why| allocation("", why))?;
        for group in 0..self.row_groups() {
            out.try_push(self.read_group(group, columns)?).map_err(|r| allocation("", r.why))?;
        }
        Ok(LinearGuard::dismiss(out))
    }

    /// Every column the file has, a batch a row group.
    pub fn read_all(&self) -> Result<Vec<Batch<A>, A>, ParquetError> {
        let storage = Erased::new(self.schema.alloc);
        let mut all = scratch(storage.handle());
        with alloc = storage.handle() {
            all.try_extend_from_iter(0..self.fields().len()).map_err(|why| allocation("", why))?;
        }
        let mut out = Vec::try_with_capacity_in(self.row_groups().min(INITIAL_CAPACITY), self.schema.alloc)
            .map_err(|why| allocation("", why))?;
        for group in 0..self.row_groups() {
            out.try_push(self.read_group(group, &all)?).map_err(|r| allocation("", r.why))?;
        }
        Ok(out)
    }

    /// The columns named `names`, a batch a row group. A name the file lacks is refused.
    /// Release the result with the same allocation capability as for [`Self::read`].
    pub fn read_named(&self, names: &[&str]) -> Result<cap::Vec<Batch<A>>, ParquetError> using alloc: Alloc<'_> {
        // Index the projection once and keep the first field matching each requested name.
        let mut requested = Dict::<u32, &str, A>::new_in(self.schema.alloc);
        let mut first = scratch(alloc);
        for &name in names {
            let Ok(code) = requested.try_push(name) else {
                return Err(ParquetError::TooLarge { column: column_name(name), what: "cannot index requested columns" });
            };
            if code.widen_to::<usize>() == first.len() {
                first.try_push(None).map_err(|r| allocation(name, r.why))?;
            }
        }
        for (index, field) in self.fields().iter().enumerate() {
            if let Some(code) = requested.code_of(&field.name()) {
                first.get_mut(code.widen_to::<usize>())
                    .ok_or_else(|| corrupt(field.name(), "invalid projection code"))?
                    .get_or_insert(index);
            }
        }
        let mut columns = scratch(alloc);
        columns.try_reserve_exact(names.len().min(INITIAL_CAPACITY)).map_err(|why| allocation("", why))?;
        for (&name, &code) in names.iter().zip(requested.codes()) {
            let index = first.get(code.widen_to::<usize>()).copied().flatten()
                .ok_or_else(|| ParquetError::Field { column: column_name(name), why: "a column the file does not have" })?;
            columns.try_push(index).map_err(|r| allocation(name, r.why))?;
        }
        self.read(&columns)
    }

    /// One column chunk, read.
    fn chunk(&self, name: &str, leaf: Leaf, meta: &ColumnMeta<A>, rows: usize) -> Result<Column<A>, ParquetError> {
        if meta.ty != leaf.physical {
            return Err(corrupt(name, "a column chunk of another type than its schema's"));
        }
        let Ok(start) = meta.start().narrow::<usize>() else { return Err(corrupt(name, "a chunk at a negative offset")) };
        let Ok(len) = meta.total_compressed_size.narrow::<usize>() else { return Err(corrupt(name, "a chunk of negative size")) };
        let end = start.checked_add(len).filter(|&it| it <= self.data_end && start >= MAGIC.len());
        let end = end.ok_or_else(|| corrupt(name, "a chunk past the file's data"))?;
        let bytes = self.bytes.get(start..end).ok_or_else(|| corrupt(name, "a chunk past the file's data"))?;
        let Ok(entries) = meta.num_values.narrow::<usize>() else { return Err(corrupt(name, "a chunk of negative values")) };
        if entries < rows || (!leaf.list && entries != rows) {
            return Err(corrupt(name, "a chunk count inconsistent with the row group"));
        }
        let Ok(data_start) = usize::try_from(meta.data_page_offset) else { return Err(corrupt(name, "an invalid data page offset")) };
        if !(start..end).contains(&data_start) && !(entries == 0 && data_start == end) {
            return Err(corrupt(name, "a data page outside its chunk"));
        }
        let mut index_start = meta.index_page_offset.map(usize::try_from).transpose()
            .map_err(|_| corrupt(name, "an invalid index page offset"))?;
        if index_start.is_some_and(|offset| !(start..end).contains(&offset)) {
            return Err(corrupt(name, "an index page outside its chunk"));
        }
        let mut remaining = meta.total_uncompressed_size;
        let room = decoded_room(name, leaf.scalar, entries, rows, leaf.list)?;
        let mut state = State::new(name, leaf, rows, room, self.schema.alloc)?;
        let storage = Erased::new(self.schema.alloc);
        let mut defs = scratch(storage.handle());
        let mut reps = scratch(storage.handle());
        let mut at = 0usize;
        let mut saw_data = false;
        let mut dict: Option<Sink<A>> = None;
        let mut inflated = Vec::new_in(self.schema.alloc);
        // The chunk's byte range includes any index pages after the last value.
        while at < bytes.len() {
            let page = bytes.get(at..).ok_or_else(|| corrupt(name, "a page past its chunk"))?;
            let (header, header_len, counts) = meta::read_page_header(page, name)?;
            let Ok(body_len) = header.compressed_page_size.narrow::<usize>() else { return Err(corrupt(name, "a page of negative size")) };
            let page_start = start.checked_add(at).ok_or_else(|| corrupt(name, "page offset overflow"))?;
            let size = usize::try_from(header.uncompressed_page_size).map_err(|_| corrupt(name, "a page of negative size"))?;
            if size > crate::compress::MOST_PAGE {
                return Err(ParquetError::TooLarge { column: column_name(name), what: "a page past 1 GiB uncompressed" });
            }
            // The chunk's uncompressed total includes each serialized header,
            // including those of dictionary and index pages.
            let head = i64::try_from(header_len).map_err(|_| corrupt(name, "header length overflow"))?;
            remaining = remaining.checked_sub(head)
                .and_then(|n| n.checked_sub(i64::from(header.uncompressed_page_size)))
                .filter(|&n| n >= 0)
                .ok_or_else(|| corrupt(name, "pages exceed the uncompressed chunk size"))?;
            let body_start = at.checked_add(header_len).ok_or_else(|| corrupt(name, "a header past memory"))?;
            let body_end = body_start.checked_add(body_len).ok_or_else(|| corrupt(name, "a page past memory"))?;
            let body_offset = start.checked_add(body_start).ok_or_else(|| corrupt(name, "page body offset overflow"))?;
            let stored = bytes
                .get(body_start..body_end)
                .ok_or(ParquetError::Truncated { what: "a page", at: body_offset })?;
            at = body_end;
            match header.ty {
                page::DICTIONARY_PAGE => {
                    if dict.is_some() || saw_data || page_start != start || meta.dictionary_page_offset.is_none() {
                        return Err(corrupt(name, "a duplicate or misplaced dictionary page"));
                    }
                    let (count, how) = header.dictionary.ok_or_else(|| corrupt(name, "a dictionary page of no header"))?;
                    if how != encoding::PLAIN && how != encoding::PLAIN_DICTIONARY {
                        return Err(unsupported(name, "a dictionary of another encoding than PLAIN", how.into()));
                    }
                    let Ok(count) = count.narrow::<usize>() else { return Err(corrupt(name, "a dictionary of negative values")) };
                    leaf.plain_size(name, count, size)?;
                    let dict_room = decoded_room(name, leaf.scalar, count, 0, false)?;
                    let body = self.inflate(name, meta.codec, &header, size, stored, &mut inflated)?;
                    let mut sink = Sink::new(name, leaf.scalar, count, dict_room, self.schema.alloc)?;
                    let mut cursor = Plain { bytes: body, at: 0, bit: 0 };
                    for _ in 0..count {
                        cursor.next(&mut sink, leaf, name)?;
                    }
                    cursor.finish(name)?;
                    dict = Some(sink);
                }
                page::DATA_PAGE | page::DATA_PAGE_V2 => {
                    if saw_data && state.entries == entries {
                        return Err(corrupt(name, "a data page after the chunk's last value"));
                    }
                    let data = header.data.ok_or_else(|| corrupt(name, "a data page of no header"))?;
                    if !saw_data && (page_start != data_start || dict.is_some() != meta.dictionary_page_offset.is_some()) {
                        return Err(corrupt(name, "page offsets disagree with the chunk"));
                    }
                    saw_data = true;
                    let Ok(count) = usize::try_from(data.num_values) else { return Err(corrupt(name, "a negative page count")) };
                    if state.entries.checked_add(count).is_none_or(|next| next > entries) {
                        return Err(corrupt(name, "more page entries than the chunk declares"));
                    }
                    if count > MOST_EXPANDED_VALUES && (leaf.max_def > 0 || leaf.max_rep > 0 || data.encoding != encoding::PLAIN) {
                        return Err(ParquetError::TooLarge { column: column_name(name), what: "too many expanded values in one page" });
                    }
                    if data.encoding == encoding::PLAIN && leaf.max_def == 0 {
                        leaf.plain_size(name, count, size)?;
                    }
                    let body = self.inflate(name, meta.codec, &header, size, stored, &mut inflated)?;
                    with alloc = storage.handle() {
                        state.page(body, &data, counts, dict.as_ref(), &mut defs, &mut reps)?;
                    }
                }
                page::INDEX_PAGE => {
                    if index_start == Some(page_start) {
                        index_start = None;
                    }
                }
                other => return Err(unsupported(name, "a page of an unknown type", other.into())),
            }
        }
        if remaining != 0 || index_start.is_some() || dict.is_some() != meta.dictionary_page_offset.is_some() {
            return Err(corrupt(name, "chunk size or page offsets disagree with its pages"));
        }
        if state.entries != entries {
            return Err(corrupt(name, "a chunk whose pages hold fewer values than it says"));
        }
        state.finish()
    }

    /// A page's body as it was before `codec` compressed it: `stored` itself when it was not,
    /// else decompressed into `inflated` (a v2 page's levels stay as they are, before its
    /// values).
    fn inflate<'p>(
        &self,
        name: &str,
        codec: i32,
        header: &meta::PageHeader,
        size: usize,
        stored: &'p [u8],
        inflated: &'p mut Vec<u8, A>,
    ) -> Result<&'p [u8], ParquetError> {
        let v2 = header.data.as_ref().filter(|_| header.ty == page::DATA_PAGE_V2);
        let codec = if v2.is_some_and(|data| !data.is_compressed) { codec::UNCOMPRESSED } else { codec };
        let levels = if let Some(data) = v2 {
            let Ok(rep) = usize::try_from(data.repetition_levels_byte_length) else { return Err(corrupt(name, "negative repetition length")) };
            let Ok(def) = usize::try_from(data.definition_levels_byte_length) else { return Err(corrupt(name, "negative definition length")) };
            rep.checked_add(def).ok_or_else(|| corrupt(name, "levels past memory"))?
        } else {
            0
        };
        if levels > stored.len() {
            return Err(corrupt(name, "a page's levels past its bytes"));
        }
        let (level_bytes, values) = stored.split_at(levels);
        let value_size = size.checked_sub(levels).ok_or_else(|| corrupt(name, "a page's levels past its bytes"))?;
        inflated.clear();
        if codec == codec::UNCOMPRESSED || (v2.is_some() && levels == size && levels == stored.len()
            && matches!(codec, codec::LZ4_RAW | codec::ZSTD))
        {
            crate::compress::decompress(name, codec::UNCOMPRESSED, stored, size, inflated)?;
            return Ok(stored);
        }
        if inflated.try_reserve_exact(levels).is_err() {
            return Err(ParquetError::TooLarge { column: column_name(name), what: "cannot allocate a page's levels" });
        }
        inflated.try_extend_from_slice(level_bytes).map_err(|why| allocation(name, why))?;
        crate::compress::decompress(name, codec, values, value_size, inflated)?;
        Ok(inflated)
    }
}

/// The footer of `bytes`, and where it begins.
pub(crate) fn footer<A: Allocator + Copy>(bytes: &[u8], alloc: A) -> Result<(FileMeta<A>, usize), ParquetError> {
    if bytes.len() < 12 {
        return Err(ParquetError::NotParquet { why: "fewer than 12 bytes" });
    }
    let no_magic = ParquetError::NotParquet { why: "no PAR1 at its start and end (an encrypted footer is PARE)" };
    if !bytes.starts_with(&MAGIC) {
        return Err(no_magic);
    }
    let rest = bytes.strip_suffix(&MAGIC).ok_or(no_magic)?;
    let short = || ParquetError::NotParquet { why: "fewer than 12 bytes" };
    let at = rest.len().checked_sub(4).ok_or_else(short)?;
    let (data, len) = rest.split_at(at);
    let Ok(len) = len.try_into() else { return Err(short()) };
    let len = u32::from_le_bytes(len).widen_to::<usize>();
    let start = data.len().checked_sub(len).filter(|&at| at >= MAGIC.len())
        .ok_or(ParquetError::NotParquet { why: "a footer longer than the file" })?;
    let metadata = data.get(start..).ok_or(ParquetError::NotParquet { why: "a footer longer than the file" })?;
    let meta = meta::read_file_meta(metadata, alloc)?;
    // Bound total work for both reading and merging, regardless of physical chunk order.
    // Out-of-file chunks are rejected lazily by the reader before it touches any bytes.
    let mut remaining = start - MAGIC.len();
    for group in meta.row_groups.iter() {
        for column in group.columns.iter().filter_map(|chunk| chunk.local_meta()) {
            if let (Ok(offset), Ok(size)) = (usize::try_from(column.start()), usize::try_from(column.total_compressed_size)) {
                if offset >= MAGIC.len() && offset.checked_add(size).is_some_and(|end| end <= start) {
                    remaining = remaining.checked_sub(size).ok_or_else(|| corrupt("", "column chunks exceed the file's data"))?;
                }
            }
        }
    }
    Ok((meta, start))
}

/// A column's values as they are read: one buffer of the type the column is read as.
enum Sink<A: Allocator> {
    Bool(Vec<bool, A>),
    I32(Vec<i32, A>),
    U16(Vec<u16, A>),
    U32(Vec<u32, A>),
    I64(Vec<i64, A>),
    U64(Vec<u64, A>),
    F64(Vec<f64, A>),
    Text(Texts<A>, usize),
}

impl<A: Allocator + Copy> Sink<A> {
    fn new(name: &str, scalar: Scalar, capacity: usize, room: usize, alloc: A) -> Result<Sink<A>, ParquetError> {
        let capacity = capacity.min(INITIAL_CAPACITY);
        let refused = |why| allocation(name, why);
        Ok(match scalar {
            Scalar::Bool => Sink::Bool(Vec::try_with_capacity_in(capacity, alloc).map_err(refused)?),
            Scalar::I32 => Sink::I32(Vec::try_with_capacity_in(capacity, alloc).map_err(refused)?),
            Scalar::U16 => Sink::U16(Vec::try_with_capacity_in(capacity, alloc).map_err(refused)?),
            Scalar::U32 => Sink::U32(Vec::try_with_capacity_in(capacity, alloc).map_err(refused)?),
            Scalar::I64 => Sink::I64(Vec::try_with_capacity_in(capacity, alloc).map_err(refused)?),
            Scalar::U64 => Sink::U64(Vec::try_with_capacity_in(capacity, alloc).map_err(refused)?),
            Scalar::F64 => Sink::F64(Vec::try_with_capacity_in(capacity, alloc).map_err(refused)?),
            Scalar::Text | Scalar::Dict => {
                let mut offsets = Vec::try_with_capacity_in(capacity + 1, alloc).map_err(refused)?;
                offsets.try_push(0).map_err(|r| refused(r.why))?;
                let texts = Texts::from_parts(offsets, String::new_in(alloc))
                    .map_err(|error| ParquetError::Column { column: column_name(name), error })?;
                Sink::Text(texts, room)
            }
        })
    }

    fn len(&self) -> usize {
        match self {
            Sink::Bool(it) => it.len(),
            Sink::I32(it) => it.len(),
            Sink::U16(it) => it.len(),
            Sink::U32(it) => it.len(),
            Sink::I64(it) => it.len(),
            Sink::U64(it) => it.len(),
            Sink::F64(it) => it.len(),
            Sink::Text(it, _) => it.len(),
        }
    }

    /// A null row's place.
    fn zero(&mut self, name: &str) -> Result<(), ParquetError> {
        match self {
            Sink::Bool(it) => it.try_push(false).map_err(|r| allocation(name, r.why))?,
            Sink::I32(it) => it.try_push(0).map_err(|r| allocation(name, r.why))?,
            Sink::U16(it) => it.try_push(0).map_err(|r| allocation(name, r.why))?,
            Sink::U32(it) => it.try_push(0).map_err(|r| allocation(name, r.why))?,
            Sink::I64(it) => it.try_push(0).map_err(|r| allocation(name, r.why))?,
            Sink::U64(it) => it.try_push(0).map_err(|r| allocation(name, r.why))?,
            Sink::F64(it) => it.try_push(0.0).map_err(|r| allocation(name, r.why))?,
            Sink::Text(it, _) => it.try_push("").map_err(|error| ParquetError::Column { column: column_name(name), error })?,
        }
        Ok(())
    }

    /// Value `at` of the dictionary `from` (of the same type).
    fn copy(&mut self, from: &Sink<A>, at: usize, name: &str) -> Result<(), ParquetError> {
        let invalid = || corrupt(name, "a dictionary index past its dictionary");
        match (self, from) {
            (Sink::Bool(it), Sink::Bool(from)) => it.try_push(*from.get(at).ok_or_else(invalid)?).map_err(|r| allocation(name, r.why))?,
            (Sink::I32(it), Sink::I32(from)) => it.try_push(*from.get(at).ok_or_else(invalid)?).map_err(|r| allocation(name, r.why))?,
            (Sink::U16(it), Sink::U16(from)) => it.try_push(*from.get(at).ok_or_else(invalid)?).map_err(|r| allocation(name, r.why))?,
            (Sink::U32(it), Sink::U32(from)) => it.try_push(*from.get(at).ok_or_else(invalid)?).map_err(|r| allocation(name, r.why))?,
            (Sink::I64(it), Sink::I64(from)) => it.try_push(*from.get(at).ok_or_else(invalid)?).map_err(|r| allocation(name, r.why))?,
            (Sink::U64(it), Sink::U64(from)) => it.try_push(*from.get(at).ok_or_else(invalid)?).map_err(|r| allocation(name, r.why))?,
            (Sink::F64(it), Sink::F64(from)) => it.try_push(*from.get(at).ok_or_else(invalid)?).map_err(|r| allocation(name, r.why))?,
            (Sink::Text(it, room), Sink::Text(from, _)) => {
                if at >= from.len() {
                    return Err(invalid());
                }
                append_text(it, room, from.get(at), name)?;
            }
            (
                Sink::Bool(_) | Sink::I32(_) | Sink::U16(_) | Sink::U32(_)
                | Sink::I64(_) | Sink::U64(_) | Sink::F64(_) | Sink::Text(_, _),
                Sink::Bool(_) | Sink::I32(_) | Sink::U16(_) | Sink::U32(_)
                | Sink::I64(_) | Sink::U64(_) | Sink::F64(_) | Sink::Text(_, _),
            ) => {
                return Err(corrupt(name, "a dictionary of another type than its column"));
            }
        }
        Ok(())
    }

    fn into_values(self) -> Values<A> {
        match self {
            Sink::Bool(it) => Values::Bool(it),
            Sink::I32(it) => Values::I32(it),
            Sink::U16(it) => Values::U16(it),
            Sink::U32(it) => Values::U32(it),
            Sink::I64(it) => Values::I64(it),
            Sink::U64(it) => Values::U64(it),
            Sink::F64(it) => Values::F64(it),
            Sink::Text(it, _) => Values::Text(it),
        }
    }
}

/// Ten to `scale`, a DECIMAL's divisor (by multiplying: `no_std` has no `powi`).
fn ten_to(scale: i32) -> f64 {
    let mut out = 1.0f64;
    for _ in 0..scale {
        out *= 10.0;
    }
    out
}

fn decimal(raw: i64, scale: i32) -> f64 {
    let [a, b, c, d, e, f, g, h] = raw.to_le_bytes();
    // Both limbs convert exactly. Only their sum rounds before scaling.
    let high = f64::from(i32::from_le_bytes([e, f, g, h]));
    let low = f64::from(u32::from_le_bytes([a, b, c, d]));
    (high * 4_294_967_296.0 + low) / ten_to(scale)
}

/// An INT32 value read into `sink` as the leaf says.
fn int32<A: Allocator>(sink: &mut Sink<A>, raw: i32, leaf: Leaf, name: &str) -> Result<(), ParquetError> {
    match sink {
        Sink::I32(it) => it.try_push(raw).map_err(|r| allocation(name, r.why))?,
        Sink::U16(it) => {
            let Ok(value) = u16::try_from(raw) else { return Err(corrupt(name, "a 16-bit value past 16 bits")) };
            it.try_push(value).map_err(|r| allocation(name, r.why))?;
        }
        Sink::U32(it) => it.try_push(u32::from_ne_bytes(raw.to_ne_bytes())).map_err(|r| allocation(name, r.why))?,
        Sink::F64(it) => it.try_push(decimal(raw.into(), leaf.scale.unwrap_or(0))).map_err(|r| allocation(name, r.why))?,
        Sink::Bool(_) | Sink::I64(_) | Sink::U64(_) | Sink::Text(_, _) => return Err(corrupt(name, "an INT32 read as another type")),
    }
    Ok(())
}

/// An INT64 value read into `sink` as the leaf says.
fn int64<A: Allocator>(sink: &mut Sink<A>, raw: i64, leaf: Leaf, name: &str) -> Result<(), ParquetError> {
    match sink {
        Sink::I64(it) => it.try_push(raw).map_err(|r| allocation(name, r.why))?,
        Sink::U64(it) => it.try_push(u64::from_ne_bytes(raw.to_ne_bytes())).map_err(|r| allocation(name, r.why))?,
        Sink::F64(it) => it.try_push(decimal(raw, leaf.scale.unwrap_or(0))).map_err(|r| allocation(name, r.why))?,
        Sink::Bool(_) | Sink::I32(_) | Sink::U16(_) | Sink::U32(_) | Sink::Text(_, _) => return Err(corrupt(name, "an INT64 read as another type")),
    }
    Ok(())
}

pub(crate) fn text_room(room: usize, bytes: usize, name: &str) -> Result<usize, ParquetError> {
    room.checked_sub(bytes)
        .ok_or_else(|| ParquetError::TooLarge { column: column_name(name), what: "expanded text past the column limit" })
}

fn append_text<A: Allocator>(it: &mut Texts<A>, room: &mut usize, value: &str, name: &str) -> Result<(), ParquetError> {
    *room = text_room(*room, value.len(), name)?;
    it.try_push(value).map_err(|error| ParquetError::Column { column: column_name(name), error })
}

/// A text read into `sink`.
fn text<A: Allocator>(sink: &mut Sink<A>, raw: &[u8], name: &str) -> Result<(), ParquetError> {
    let Sink::Text(it, room) = sink else {
        return Err(corrupt(name, "a text in a column of another type"));
    };
    let Ok(text) = core::str::from_utf8(raw) else { return Err(corrupt(name, "a text not UTF-8")) };
    append_text(it, room, text, name)
}

/// A nonnegative length of DELTA_LENGTH_BYTE_ARRAY or DELTA_BYTE_ARRAY.
fn length(raw: i64, name: &str) -> Result<usize, ParquetError> {
    let Ok(len) = usize::try_from(raw) else { return Err(corrupt(name, "a negative delta-encoded length")) };
    Ok(len)
}

/// `present` values of a page in a delta encoding or RLE, decoded into `sink`.
fn decode<A: Allocator + Copy>(
    sink: &mut Sink<A>,
    how: i32,
    values: &[u8],
    present: usize,
    leaf: Leaf,
    name: &str,
) -> Result<(), ParquetError> using alloc: Alloc<'_> {
    let bad = |error| match error {
        delta::DeltaError::Truncated => corrupt(name, "truncated delta-encoded values"),
        delta::DeltaError::Corrupt(what) => corrupt(name, what),
    };
    let decode_lengths = |input: &[u8], out: &mut cap::Vec<i64>| -> Result<(usize, usize), ParquetError> {
        out.try_reserve_exact(present.min(INITIAL_CAPACITY)).map_err(|why| allocation(name, why))?;
        let mut result = Ok(());
        let decoded = delta::decode_i32(input, present, |it| {
            if result.is_ok() {
                result = out.try_push(it).map_err(|r| allocation(name, r.why));
            }
        });
        result?;
        decoded.map_err(bad)
    };
    let mut failed = None;
    match (how, leaf.physical) {
        (encoding::RLE, physical::BOOLEAN)
        | (encoding::DELTA_BINARY_PACKED, physical::INT32 | physical::INT64)
        | (encoding::DELTA_LENGTH_BYTE_ARRAY | encoding::DELTA_BYTE_ARRAY, physical::BYTE_ARRAY)
            if present == 0 && values.is_empty() => {}
        (encoding::RLE, physical::BOOLEAN) => {
            let short = || corrupt(name, "a page ends inside its booleans' length");
            let Ok(raw) = values.get(..4).ok_or_else(short)?.try_into() else { return Err(short()) };
            let len = u32::from_le_bytes(raw).widen_to::<usize>();
            let bytes = values.get(4..).ok_or_else(short)?;
            if bytes.len() != len {
                return Err(corrupt(name, "a boolean length inconsistent with the page"));
            }
            let Sink::Bool(out) = sink else {
                return Err(corrupt(name, "booleans in a column of another type"));
            };
            let before = out.len();
            let Ok(used) = levels::decode(bytes, 1, present, |it| {
                if failed.is_none() {
                    failed = out.try_push(it == 1).err().map(|r| allocation(name, r.why));
                }
            }) else {
                return Err(corrupt(name, "invalid boolean runs"));
            };
            if let Some(error) = failed {
                return Err(error);
            }
            if used != bytes.len() {
                return Err(corrupt(name, "trailing bytes in boolean runs"));
            }
            if out.len() - before != present {
                return Err(corrupt(name, "fewer booleans than the page's values"));
            }
        }
        (encoding::DELTA_BINARY_PACKED, physical::INT32 | physical::INT64) => {
            let push = |raw: i64| {
                if failed.is_none() {
                    let pushed = if leaf.physical == physical::INT32 {
                        int32(sink, raw.truncate_to::<i32>(), leaf, name)
                    } else {
                        int64(sink, raw, leaf, name)
                    };
                    failed = pushed.err();
                }
            };
            let (total, used) = if leaf.physical == physical::INT32 {
                delta::decode_i32(values, present, push)
            } else {
                delta::decode(values, present, push)
            }
            .map_err(bad)?;
            if used != values.len() {
                return Err(corrupt(name, "trailing bytes in delta-encoded integers"));
            }
            if total != present {
                return Err(corrupt(name, "delta-encoded values of another number than the page's"));
            }
        }
        (encoding::DELTA_LENGTH_BYTE_ARRAY, physical::BYTE_ARRAY) => {
            let mut lengths = scratch(alloc);
            let (total, used) = decode_lengths(values, &mut lengths)?;
            if total != present {
                return Err(corrupt(name, "delta-encoded lengths of another number than the page's values"));
            }
            let mut remaining = values.get(used..).ok_or_else(|| corrupt(name, "lengths past the page"))?;
            if let Sink::Text(_, room) = &*sink {
                text_room(*room, remaining.len(), name)?;
            }
            for &raw in lengths.iter() {
                let len = length(raw, name)?;
                if len > remaining.len() {
                    return Err(corrupt(name, "a delta-encoded length past its page"));
                }
                let (value, rest) = remaining.split_at(len);
                text(sink, value, name)?;
                remaining = rest;
            }
            if !remaining.is_empty() {
                return Err(corrupt(name, "trailing bytes in delta-length text"));
            }
        }
        (encoding::DELTA_BYTE_ARRAY, physical::BYTE_ARRAY) => {
            let mut prefixes = scratch(alloc);
            let (total, used) = decode_lengths(values, &mut prefixes)?;
            let mut suffixes = scratch(alloc);
            let tail = values.get(used..).ok_or_else(|| corrupt(name, "prefix lengths past the page"))?;
            let (rest, more) = decode_lengths(tail, &mut suffixes)?;
            if total != present || rest != present {
                return Err(corrupt(name, "delta-encoded lengths of another number than the page's values"));
            }
            let mut payload = tail.get(more..).ok_or_else(|| corrupt(name, "suffix lengths past the page"))?;
            // Every suffix byte is stored once. Prefixes can repeat it arbitrarily
            // often. Account for both before growing the reconstruction buffer.
            if let Sink::Text(_, room) = &*sink {
                let mut left = text_room(*room, payload.len(), name)?;
                let mut previous = 0;
                let mut remaining = payload.len();
                for (&prefix, &suffix) in prefixes.iter().zip(suffixes.iter()) {
                    let prefix = length(prefix, name)?;
                    if prefix > previous {
                        return Err(corrupt(name, "a delta-encoded length past its page"));
                    }
                    let suffix = length(suffix, name)?;
                    remaining = remaining.checked_sub(suffix).ok_or_else(|| corrupt(name, "a delta-encoded length past its page"))?;
                    left = text_room(left, prefix, name)?;
                    previous = prefix.checked_add(suffix).ok_or_else(|| corrupt(name, "a text past memory"))?;
                }
                if remaining != 0 {
                    return Err(corrupt(name, "trailing bytes in delta-prefixed text"));
                }
            }
            let mut last = scratch::<u8>(alloc);
            for (&prefix, &suffix) in prefixes.iter().zip(suffixes.iter()) {
                let prefix = length(prefix, name)?;
                if prefix > last.len() {
                    return Err(corrupt(name, "a delta-encoded length past its page"));
                }
                let len = length(suffix, name)?;
                if len > payload.len() {
                    return Err(corrupt(name, "a delta-encoded length past its page"));
                }
                let (bytes, rest) = payload.split_at(len);
                last.truncate(prefix);
                last.try_extend_from_slice(bytes).map_err(|why| allocation(name, why))?;
                payload = rest;
                text(sink, &last, name)?;
            }
            if !payload.is_empty() {
                return Err(corrupt(name, "trailing bytes in delta-prefixed text"));
            }
        }
        (other, _) => return Err(unsupported(name, "values of an encoding this reader does not read for their type", other.into())),
    }
    match failed {
        Some(error) => Err(error),
        None => Ok(()),
    }
}

/// PLAIN values being read from a page.
struct Plain<'b> {
    bytes: &'b [u8],
    at: usize,
    /// The next bit of a boolean's byte.
    bit: u8,
}

impl<'b> Plain<'b> {
    fn finish(self, name: &str) -> Result<(), ParquetError> {
        if self.at + usize::from(self.bit != 0) != self.bytes.len() {
            return Err(corrupt(name, "trailing bytes in plain values"));
        }
        Ok(())
    }

    fn take<const N: usize>(&mut self, name: &str) -> Result<[u8; N], ParquetError> {
        let end = self.at.checked_add(N).ok_or_else(|| corrupt(name, "a value past memory"))?;
        let short = || corrupt(name, "a page ends inside a value");
        let Ok(raw) = self.bytes.get(self.at..end).ok_or_else(short)?.try_into() else { return Err(short()) };
        self.at = end;
        Ok(raw)
    }

    /// The next value, read into `sink` as the leaf says.
    fn next<A: Allocator>(&mut self, sink: &mut Sink<A>, leaf: Leaf, name: &str) -> Result<(), ParquetError> {
        match (leaf.physical, sink) {
            (physical::BOOLEAN, Sink::Bool(it)) => {
                let byte = *self.bytes.get(self.at).ok_or_else(|| corrupt(name, "a page ends inside a value"))?;
                it.try_push(byte >> self.bit & 1 == 1).map_err(|r| allocation(name, r.why))?;
                self.bit += 1;
                if self.bit == 8 {
                    self.bit = 0;
                    self.at += 1;
                }
            }
            (physical::INT32, sink) => int32(sink, i32::from_le_bytes(self.take::<4>(name)?), leaf, name)?,
            (physical::INT64, sink) => int64(sink, i64::from_le_bytes(self.take::<8>(name)?), leaf, name)?,
            (physical::FLOAT, Sink::F64(it)) => it.try_push(f64::from(f32::from_le_bytes(self.take::<4>(name)?))).map_err(|r| allocation(name, r.why))?,
            (physical::DOUBLE, Sink::F64(it)) => it.try_push(f64::from_le_bytes(self.take::<8>(name)?)).map_err(|r| allocation(name, r.why))?,
            (physical::BYTE_ARRAY, sink @ Sink::Text(_, _)) => {
                let Ok(len) = usize::try_from(i32::from_le_bytes(self.take::<4>(name)?)) else {
                    return Err(corrupt(name, "a negative text length"));
                };
                let end = self.at.checked_add(len).ok_or_else(|| corrupt(name, "a page ends inside a text"))?;
                let raw = self.bytes.get(self.at..end).ok_or_else(|| corrupt(name, "a page ends inside a text"))?;
                self.at = end;
                text(sink, raw, name)?;
            }
            (_, Sink::Bool(_) | Sink::I32(_) | Sink::U16(_) | Sink::U32(_) | Sink::I64(_) | Sink::U64(_) | Sink::F64(_) | Sink::Text(_, _)) => return Err(corrupt(name, "a value of another type than its column")),
        }
        Ok(())
    }
}

/// How a data page's values are encoded.
enum Cursor<'b, 'd, A: Allocator> {
    Plain(Plain<'b>),
    Dict { indices: &'d [u32], at: usize, dict: &'d Sink<A> },
    /// Values decoded whole (a delta encoding, RLE booleans), taken in order.
    Decoded { values: Sink<A>, at: usize },
}

/// A column chunk being read, page by page.
struct State<'n, A: Allocator + Copy> {
    name: &'n str,
    leaf: Leaf,
    rows: usize,
    alloc: A,
    values: Sink<A>,
    valid: Vec<bool, A>,
    offsets: Vec<u32, A>,
    /// The rows begun (a list's), and the level entries read.
    begun: usize,
    entries: usize,
}

impl<'n, A: Allocator + Copy> State<'n, A> {
    fn new(name: &'n str, leaf: Leaf, rows: usize, room: usize, alloc: A) -> Result<State<'n, A>, ParquetError> {
        let mut offsets = Vec::new_in(alloc);
        if leaf.list {
            offsets.try_push(0).map_err(|r| allocation(name, r.why))?;
        }
        Ok(State {
            name,
            leaf,
            rows,
            alloc,
            values: Sink::new(name, leaf.scalar, if leaf.list { 0 } else { rows }, room, alloc)?,
            valid: Vec::try_with_capacity_in(rows.min(INITIAL_CAPACITY), alloc).map_err(|why| allocation(name, why))?,
            offsets,
            begun: 0,
            entries: 0,
        })
    }

    /// `count` levels of at most `max` into `out`, from the hybrid in `bytes`.
    fn levels(&self, bytes: &[u8], max: u8, count: usize, out: &mut cap::Vec<u8>) -> Result<(), ParquetError> using alloc: Alloc<'_> {
        out.clear();
        let used = decode_hybrid(out, bytes, levels::bit_width(max.into()), count, self.name,
            "levels that end early or say too much", |level| {
                if level > u32::from(max) {
                    return Err(corrupt(self.name, "a level past its maximum"));
                }
                Ok(level.truncate_to::<u8>())
            })?;
        if used != bytes.len() {
            return Err(corrupt(self.name, "trailing bytes in levels"));
        }
        if out.len() != count {
            return Err(corrupt(self.name, "fewer levels than the page's values"));
        }
        Ok(())
    }

    /// One data page.
    fn page(
        &mut self,
        body: &[u8],
        data: &meta::DataHeader,
        counts: Option<(usize, usize)>,
        dict: Option<&Sink<A>>,
        defs: &mut cap::Vec<u8>,
        reps: &mut cap::Vec<u8>,
    ) -> Result<(), ParquetError> using alloc: Alloc<'_> {
        let name = self.name;
        let leaf = self.leaf;
        let v2 = counts.is_some();
        let Ok(count) = data.num_values.narrow::<usize>() else { return Err(corrupt(name, "a page of negative values")) };
        let mut at = 0usize;
        let mut section = |len: Option<usize>, max: u8, out: &mut cap::Vec<u8>| -> Result<(), ParquetError> {
            let len = match len {
                Some(it) => it,
                None => {
                    let short = || corrupt(name, "a page ends inside its levels' length");
                    let end = at.checked_add(4).ok_or_else(|| corrupt(name, "levels past memory"))?;
                    let Ok(raw) = body.get(at..end).ok_or_else(short)?.try_into() else { return Err(short()) };
                    at = end;
                    u32::from_le_bytes(raw).widen_to::<usize>()
                }
            };
            let end = at.checked_add(len).ok_or_else(|| corrupt(name, "levels past memory"))?;
            let bytes = body.get(at..end).ok_or_else(|| corrupt(name, "a page ends inside its levels"))?;
            at = end;
            self.levels(bytes, max, count, out)
        };
        if !v2 {
            for level in [data.repetition_level_encoding, data.definition_level_encoding] {
                if level != encoding::RLE {
                    return Err(unsupported(name, "levels not in the RLE hybrid", level.into()));
                }
            }
        }
        let lens = |len: i32| -> Result<Option<usize>, ParquetError> {
            if !v2 {
                return Ok(None);
            }
            let Ok(len) = len.narrow::<usize>() else { return Err(corrupt(name, "levels of negative length")) };
            Ok(Some(len))
        };
        if leaf.max_rep > 0 {
            section(lens(data.repetition_levels_byte_length)?, leaf.max_rep, reps)?;
        } else if v2 && data.repetition_levels_byte_length > 0 {
            return Err(corrupt(name, "repetition levels in a column that has none"));
        }
        if leaf.max_def > 0 {
            section(lens(data.definition_levels_byte_length)?, leaf.max_def, defs)?;
        } else if v2 && data.definition_levels_byte_length > 0 {
            return Err(corrupt(name, "definition levels in a column that has none"));
        }
        let values = body.get(at..).ok_or_else(|| corrupt(name, "levels past the page"))?;
        let present = if leaf.max_def == 0 { count } else { defs.iter().filter(|&&it| it == leaf.max_def).count() };
        if let Some((rows, nulls)) = counts {
            let starts = if leaf.max_rep == 0 { count } else { reps.iter().filter(|&&rep| rep == 0).count() };
            if rows != starts || nulls != count - present || reps.first().is_some_and(|&rep| rep != 0) {
                return Err(corrupt(name, "V2 row or null counts disagree with levels"));
            }
        }
        let mut indices = scratch::<u32>(alloc);
        let mut cursor = match data.encoding {
            encoding::RLE_DICTIONARY | encoding::PLAIN_DICTIONARY
                if dict.is_some() && present == 0 && values.is_empty() => Cursor::Plain(Plain { bytes: values, at: 0, bit: 0 }),
            encoding::PLAIN => Cursor::Plain(Plain { bytes: values, at: 0, bit: 0 }),
            encoding::RLE_DICTIONARY | encoding::PLAIN_DICTIONARY => {
                let dict = dict.ok_or_else(|| corrupt(name, "dictionary indices before a dictionary page"))?;
                let (&width, packed) = values.split_first().ok_or_else(|| corrupt(name, "a page of no indices' width"))?;
                let limit = dict.len();
                let used = decode_hybrid(&mut indices, packed, width, present, name,
                    "dictionary indices that end early or say too much", |it| {
                        if it.widen_to::<usize>() >= limit {
                            return Err(corrupt(name, "a dictionary index past its dictionary"));
                        }
                        Ok(it)
                    })?;
                if used != packed.len() {
                    return Err(corrupt(name, "trailing bytes in dictionary indices"));
                }
                if indices.len() != present {
                    return Err(corrupt(name, "fewer dictionary indices than the page's values"));
                }
                // Refuse an oversized run before copying even the first text.
                if let (Sink::Text(_, room), Sink::Text(strings, _)) = (&self.values, dict) {
                    let mut left = *room;
                    for &index in indices.iter() {
                        let index = index.widen_to::<usize>();
                        if index >= strings.len() {
                            return Err(corrupt(name, "a dictionary index past its dictionary"));
                        }
                        left = text_room(left, strings.get(index).len(), name)?;
                    }
                }
                Cursor::Dict { indices: indices.as_slice(), at: 0, dict }
            }
            how => {
                let room = if let Sink::Text(_, room) = &self.values { *room } else { 0 };
                let mut decoded = Sink::new(name, leaf.scalar, present, room, self.alloc)?;
                decode(&mut decoded, how, values, present, leaf, name)?;
                Cursor::Decoded { values: decoded, at: 0 }
            }
        };
        let mut next = |sink: &mut Sink<A>| -> Result<(), ParquetError> {
            match &mut cursor {
                Cursor::Plain(plain) => plain.next(sink, leaf, name),
                Cursor::Dict { indices, at, dict } => {
                    let index = indices.get(*at).ok_or_else(|| corrupt(name, "fewer dictionary indices than values"))?.widen_to::<usize>();
                    *at += 1;
                    sink.copy(*dict, index, name)
                }
                Cursor::Decoded { values, at } => {
                    *at += 1;
                    sink.copy(values, *at - 1, name)
                }
            }
        };
        for entry in 0..count {
            let def = if leaf.max_def > 0 { *defs.get(entry).ok_or_else(|| corrupt(name, "missing definition level"))? } else { 0 };
            if !leaf.list {
                if def == leaf.max_def {
                    next(&mut self.values)?;
                    self.valid.try_push(true).map_err(|r| allocation(name, r.why))?;
                } else {
                    self.values.zero(name)?;
                    self.valid.try_push(false).map_err(|r| allocation(name, r.why))?;
                }
                self.begun += 1;
                continue;
            }
            let rep = *reps.get(entry).ok_or_else(|| corrupt(name, "missing repetition level"))?;
            if rep != 0 {
                let start = self.offsets.last().ok_or_else(|| corrupt(name, "a missing list offset"))?;
                if self.begun == 0 || start.widen_to::<usize>() == self.values.len() {
                    return Err(corrupt(name, "a continuation without a preceding list element"));
                }
            }
            if rep == 0 {
                if self.begun > 0 {
                    let Ok(end) = self.values.len().narrow::<u32>() else {
                        return Err(corrupt(name, "a list column past 2^32 elements"));
                    };
                    self.offsets.try_push(end).map_err(|r| allocation(name, r.why))?;
                }
                self.begun += 1;
                if self.begun > self.rows {
                    return Err(corrupt(name, "a list column of more rows than its row group"));
                }
                self.valid.try_push(def >= leaf.list_def()).map_err(|r| allocation(name, r.why))?;
            }
            if def <= leaf.list_def() {
                // A null or an empty list: nothing more of the row.
                if rep != 0 {
                    return Err(corrupt(name, "a list's later entry that is not an element"));
                }
            } else if def == leaf.max_def {
                next(&mut self.values)?;
            } else {
                return Err(ParquetError::Unsupported { column: column_name(name), what: "a list with a null element", code: 0 });
            }
        }
        if let Cursor::Plain(plain) = cursor {
            plain.finish(name)?;
        }
        self.entries = self.entries.checked_add(count).ok_or_else(|| corrupt(name, "a chunk past memory"))?;
        if !leaf.list && self.begun > self.rows {
            return Err(corrupt(name, "a column of more rows than its row group"));
        }
        Ok(())
    }

    fn finish(mut self) -> Result<Column<A>, ParquetError> {
        let name = self.name;
        if self.begun != self.rows {
            return Err(corrupt(name, "a column of another number of rows than its row group"));
        }
        let wrap = |error| ParquetError::Column { column: column_name(name), error };
        let valid = (self.leaf.nullable && self.valid.contains(&false)).then_some(self.valid);
        if self.leaf.list {
            let Ok(end) = self.values.len().narrow::<u32>() else {
                return Err(corrupt(name, "a list column past 2^32 elements"));
            };
            if self.begun > 0 {
                self.offsets.try_push(end).map_err(|r| allocation(name, r.why))?;
            }
            Column::list(self.offsets, valid, self.values.into_values()).map_err(wrap)
        } else {
            Column::try_new(self.values.into_values(), valid).map_err(wrap)
        }
    }
}
