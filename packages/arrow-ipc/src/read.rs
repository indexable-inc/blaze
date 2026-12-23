//! Arrow IPC messages as batches: a stream across calls ([`StreamReader`]), one whole stream
//! ([`read_stream`]), a file ([`read_file`]).

use core::alloc::Allocator;

use blaze_columns::{Batch, Column, Field, Name, Scalar, Texts, Type, Values};
use blaze_hash::HashMap;
use blaze_int::Int;
use blaze_own::{Erased, LinearGuard, String, Vec, cap, replace_linear, swap_linear};

use crate::{
    IpcError, MAGIC,
    fb::{Tab, i32_of, i64_of},
    write::{header, ty},
};

/// How a leaf's values lie in its buffers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phys {
    Bool,
    Int { bytes: usize, signed: bool },
    F32,
    F64,
    Utf8,
    /// Keys of dictionary `id`, each an integer of `bytes`.
    Dict { id: i64, bytes: usize, signed: bool },
}

#[derive(Clone, Copy, Debug)]
struct Leaf {
    phys: Phys,
    list: bool,
}

/// A stream's schema.
struct Schema<A: Allocator> {
    // These buffers move directly into the public Read without copying.
    fields: Vec<Field<A>, A>,
    metadata: Vec<(String<A>, String<A>), A>,
    layout: Layout<A>,
}

struct Layout<A: Allocator> {
    leaves: cap::Vec<Leaf>,
    storage: A,
    // Shared IDs use the first declaring field for diagnostics.
    dicts: HashMap<i64, (usize, Option<Texts<A>>), A>,
}

impl<A: Allocator> Drop for Layout<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.leaves, cap::Vec::new()).drop_with_fn(&self.storage, drop);
    }
}

fn extent(value: impl TryInto<usize>, error: IpcError) -> Result<usize, IpcError> {
    let Ok(size) = value.try_into() else { return Err(error) };
    Ok(size)
}

fn int_of(table: Tab<'_>, field: usize) -> Result<(usize, bool), IpcError> {
    let bits = table.i32(0, 0)?;
    let signed = table.bool(1)?;
    match bits {
        8 => Ok((1, signed)),
        16 => Ok((2, signed)),
        32 => Ok((4, signed)),
        64 => Ok((8, signed)),
        _ => Err(IpcError::Unsupported { field: Some(field), what: "an integer of a width", code: i64::from(bits) }),
    }
}

/// The scalar and buffers of a field of type `tag`, dictionary-encoded by `dictionary`.
fn leaf_of(field: usize, tag: u8, table: Option<Tab<'_>>, dictionary: Option<Tab<'_>>) -> Result<(Scalar, Phys), IpcError> {
    let unsupported = |what, code| IpcError::Unsupported { field: Some(field), what, code };
    let table = table.ok_or(IpcError::Corrupt { field: Some(field), what: "a type with no table" })?;
    if let Some(dictionary) = dictionary {
        if tag != ty::UTF8 {
            return Err(unsupported("a dictionary of values other than Utf8", i64::from(tag)));
        }
        let (bytes, signed) = match dictionary.table(1)? {
            Some(index) => int_of(index, field)?,
            None => (4, true),
        };
        return Ok((Scalar::Dict, Phys::Dict { id: dictionary.i64(0, 0)?, bytes, signed }));
    }
    Ok(match tag {
        ty::BOOL => (Scalar::Bool, Phys::Bool),
        ty::UTF8 => (Scalar::Text, Phys::Utf8),
        ty::INT => {
            let (bytes, signed) = int_of(table, field)?;
            let scalar = match (bytes, signed) {
                (1 | 2 | 4, true) => Scalar::I32,
                (8, true) => Scalar::I64,
                (1 | 2, false) => Scalar::U16,
                (4, false) => Scalar::U32,
                (8, false) => Scalar::U64,
                _ => return Err(unsupported("an integer width", 0)),
            };
            (scalar, Phys::Int { bytes, signed })
        }
        ty::FLOAT => match table.i16(0, 0)? {
            1 => (Scalar::F64, Phys::F32),
            2 => (Scalar::F64, Phys::F64),
            other => return Err(unsupported("a float of a precision", i64::from(other))),
        },
        other => return Err(unsupported("a type", i64::from(other))),
    })
}

fn read_schema<A: Allocator + Clone>(schema: Tab<'_>, alloc: &A) -> Result<Schema<A>, IpcError> {
    if schema.i16(0, 0)? != 0 {
        return Err(IpcError::Unsupported { field: None, what: "a big-endian schema", code: 1 });
    }
    // FlatBuffers can share strings. Allow sharing but bound total UTF-8 work and owned copies.
    let mut remaining = schema.byte_len().saturating_mul(8);
    let tables = schema.tables(1)?;
    let mut fields = Vec::try_with_capacity_in(tables.len().min(256), alloc.clone())?;
    let mut layout = Layout {
        dicts: HashMap::new_in(alloc.clone()),
        storage: alloc.clone(),
        leaves: cap::Vec::new(),
    };
    let storage = Erased::new(&layout.storage);
    with alloc = storage.handle() { layout.leaves.try_reserve_exact(tables.len().min(256))?; }
    for at in 0..tables.len() {
        let field = tables.nth(at)?;
        let name = Name::Owned(String::try_from_str_in(field.bounded_string(0, &mut remaining)?.unwrap_or(""), alloc.clone())?);
        let nullable = field.bool(1)?;
        let tag = field.u8(2, 0)?;
        let table = field.table(3)?.ok_or(IpcError::Corrupt { field: Some(at), what: "a missing field type" })?;
        let children = field.tables(5)?;
        let (ty, leaf) = if tag == ty::LIST {
            if field.table(4)?.is_some() {
                return Err(IpcError::Unsupported { field: Some(at), what: "a dictionary of lists", code: i64::from(tag) });
            }
            if children.len() != 1 {
                return Err(IpcError::Corrupt { field: Some(at), what: "a list of other than one child" });
            }
            let item = children.nth(0)?;
            // The item name is not retained, but it is still a schema string.
            let _ = item.bounded_string(0, &mut remaining)?;
            let item_tag = item.u8(2, 0)?;
            if item_tag == ty::LIST {
                return Err(IpcError::Unsupported { field: Some(at), what: "a list of lists", code: i64::from(ty::LIST) });
            }
            if item.tables(5)?.len() != 0 {
                return Err(IpcError::Corrupt { field: Some(at), what: "a scalar item with children" });
            }
            let (scalar, phys) = leaf_of(at, item_tag, item.table(3)?, item.table(4)?)?;
            (Type::List(scalar), Leaf { phys, list: true })
        } else {
            if children.len() != 0 {
                return Err(IpcError::Corrupt { field: Some(at), what: "a scalar field with children" });
            }
            let (scalar, phys) = leaf_of(at, tag, Some(table), field.table(4)?)?;
            (Type::One(scalar), Leaf { phys, list: false })
        };
        fields.try_push(Field { name, ty, nullable }).map_err(|r| r.why)?;
        if let Phys::Dict { id, .. } = leaf.phys {
            layout.dicts.try_reserve(1)?;
            layout.dicts.entry(id).or_insert((at, None));
        }
        with alloc = storage.handle() { layout.leaves.try_push(leaf).map_err(|r| r.why)?; }
    }
    let pairs = schema.tables(2)?;
    let mut metadata = Vec::try_with_capacity_in(pairs.len().min(256), alloc.clone())?;
    for at in 0..pairs.len() {
        let pair = pairs.nth(at)?;
        let key = String::try_from_str_in(pair.bounded_string(0, &mut remaining)?.unwrap_or(""), alloc.clone())?;
        let value = String::try_from_str_in(pair.bounded_string(1, &mut remaining)?.unwrap_or(""), alloc.clone())?;
        metadata.try_push((key, value)).map_err(|r| r.why)?;
    }
    Ok(Schema { fields, layout, metadata })
}

/// A record batch's field nodes and buffers, taken in order.
struct Parts<'a> {
    rows: usize,
    remaining: usize,
    nodes: &'a [u8],
    buffers: &'a [u8],
    body: &'a [u8],
}

/// Arrow bitmaps are least significant bit first, with padding after the last row.
fn bitmap(bytes: &[u8], rows: usize) -> impl Iterator<Item = bool> + '_ {
    // Even when the bit count saturates, row / 8 is strictly below bytes.len().
    let end = rows.min(bytes.len().saturating_mul(8));
    (0..end).map(move |row| bytes[row >> 3] >> (row & 7) & 1 != 0)
}

#[test]
fn bitmap_stops_at_rows_or_available_bits() {
    assert_eq!(bitmap(&[], usize::MAX).next(), None);
    for byte in 0..=u8::MAX {
        let data = [byte, !byte];
        for rows in [0, 1, 7, 8, 9, 15, 16, 17, usize::MAX] {
            let expected = data.iter().flat_map(|&b| (0..8).map(move |shift| b >> shift & 1 == 1));
            assert!(bitmap(&data, rows).eq(expected.take(rows)));
        }
    }
}

impl<'a> Parts<'a> {
    fn of(record: Tab<'a>, body: &'a [u8]) -> Result<Parts<'a>, IpcError> {
        if record.table(3)?.is_some() {
            return Err(IpcError::Unsupported { field: None, what: "a compressed record batch", code: 0 });
        }
        // Neither Utf8View nor BinaryView is in this reader's supported schema.
        if !record.structs(4, 8)?.is_empty() {
            return Err(IpcError::Unsupported { field: None, what: "a batch with variadic buffers", code: 0 });
        }
        let rows = extent(record.i64(0, 0)?, IpcError::Corrupt { field: None, what: "a negative row count" })?;
        Ok(Parts { rows, remaining: body.len(), nodes: record.structs(1, 16)?, buffers: record.structs(2, 16)?, body })
    }

    fn finish(self) -> Result<(), IpcError> {
        if !self.nodes.is_empty() || !self.buffers.is_empty() {
            return Err(IpcError::Corrupt { field: None, what: "unused field nodes or buffers" });
        }
        Ok(())
    }

    /// The next field node: its rows and nulls.
    fn node(&mut self, field: usize) -> Result<(usize, usize), IpcError> {
        if self.nodes.len() < 16 {
            return Err(IpcError::Corrupt { field: Some(field), what: "fewer field nodes than fields" });
        }
        let (node, rest) = self.nodes.split_at(16);
        self.nodes = rest;
        let corrupt = IpcError::Corrupt { field: Some(field), what: "a negative length or null count" };
        let rows = extent(i64_of(node, 0)?, corrupt)?;
        let nulls = extent(i64_of(node, 8)?, corrupt)?;
        if nulls > rows {
            return Err(IpcError::Corrupt { field: Some(field), what: "more nulls than rows" });
        }
        Ok((rows, nulls))
    }

    /// The next buffer's bytes.
    fn buffer(&mut self, field: usize) -> Result<&'a [u8], IpcError> {
        if self.buffers.len() < 16 {
            return Err(IpcError::Corrupt { field: Some(field), what: "fewer buffers than its fields have" });
        }
        let (buffer, rest) = self.buffers.split_at(16);
        self.buffers = rest;
        let corrupt = IpcError::Corrupt { field: Some(field), what: "a buffer past its message's body" };
        let offset = extent(i64_of(buffer, 0)?, corrupt)?;
        let len = extent(i64_of(buffer, 8)?, corrupt)?;
        if offset % 8 != 0 {
            return Err(IpcError::Corrupt { field: Some(field), what: "an unaligned buffer" });
        }
        let end = offset.checked_add(len).ok_or(corrupt)?;
        // Charge even aliased ranges before reading or allocating for their values.
        self.remaining = self.remaining.checked_sub(len)
            .ok_or(IpcError::Corrupt { field: Some(field), what: "combined buffer lengths exceed the body" })?;
        self.body.get(offset..end).ok_or(corrupt)
    }

    /// `rows` bits of a bitmap buffer.
    fn bits<A: Allocator + Clone>(&mut self, rows: usize, field: usize, alloc: &A) -> Result<Vec<bool, A>, IpcError> {
        let bytes = self.buffer(field)?;
        if bytes.len() < rows / 8 + usize::from(rows % 8 != 0) {
            return Err(IpcError::Corrupt { field: Some(field), what: "a bitmap shorter than its rows" });
        }
        let mut out = Vec::try_with_capacity_in(rows.min(4096), alloc.clone())?;
        for bit in bitmap(bytes, rows) {
            out.try_push(bit).map_err(|r| r.why)?;
        }
        Ok(out)
    }

    /// A validity buffer: `None` when no row is null (its bytes may be absent then).
    fn validity<A: Allocator + Clone>(&mut self, rows: usize, nulls: usize, field: usize, alloc: &A) -> Result<Option<Vec<bool, A>>, IpcError> {
        if nulls == 0 {
            let bytes = self.buffer(field)?;
            if !bytes.is_empty() {
                if bytes.len() < rows / 8 + usize::from(rows % 8 != 0) || bitmap(bytes, rows).any(|bit| !bit) {
                    return Err(IpcError::Corrupt { field: Some(field), what: "invalid bitmap for an all-valid field" });
                }
            }
            return Ok(None);
        }
        let bits = self.bits(rows, field, alloc)?;
        if bits.iter().filter(|bit| !**bit).count() != nulls {
            return Err(IpcError::Corrupt { field: Some(field), what: "a null count inconsistent with validity bits" });
        }
        Ok(Some(bits))
    }

    fn fixed_bytes(&mut self, count: usize, width: usize, field: usize) -> Result<&'a [u8], IpcError> {
        let bytes = self.buffer(field)?;
        count.checked_mul(width).and_then(|len| bytes.get(..len))
            .ok_or(IpcError::Corrupt { field: Some(field), what: "a buffer shorter than its values" })
    }

    /// The next buffer as `count` values of `N` bytes.
    fn fixed<const N: usize>(&mut self, count: usize, field: usize) -> Result<impl Iterator<Item = [u8; N]> + 'a, IpcError> {
        let values = self.fixed_bytes(count, N, field)?;
        Ok(values.chunks_exact(N).map(|it| {
            let mut out = [0; N];
            out.copy_from_slice(it);
            out
        }))
    }

    /// `count + 1` offsets, rebased onto their first: the offsets and where they began.
    fn offsets<A: Allocator + Clone>(&mut self, count: usize, field: usize, alloc: &A) -> Result<(Vec<u32, A>, usize), IpcError> {
        let corrupt = IpcError::Corrupt { field: Some(field), what: "offsets that are negative or go down" };
        let len = count.checked_add(1).ok_or(corrupt)?;
        let offsets = self.fixed::<4>(len, field)?;
        let mut out = Vec::try_with_capacity_in(len.min(4096), alloc.clone())?;
        let mut first = None;
        for raw in offsets {
            let offset = extent(i32::from_le_bytes(raw), corrupt)?;
            let base = *first.get_or_insert(offset);
            let Ok(rebased) = u32::try_from(offset.checked_sub(base).ok_or(corrupt)?) else { return Err(corrupt) };
            if out.last().is_some_and(|last| *last > rebased) {
                return Err(corrupt);
            }
            out.try_push(rebased).map_err(|r| r.why)?;
        }
        Ok((out, first.unwrap_or(0)))
    }

    /// `count` texts: their offsets and data buffers.
    fn texts<A: Allocator + Clone>(&mut self, count: usize, field: usize, valid: Option<&[bool]>, alloc: &A) -> Result<Texts<A>, IpcError> {
        let (mut offsets, first) = self.offsets(count, field, alloc)?;
        let data = self.buffer(field)?;
        let len = offsets.last().map_or(0, |it| it.widen_to::<usize>());
        let text = data.get(first..).and_then(|bytes| bytes.get(..len))
            .ok_or(IpcError::Corrupt { field: Some(field), what: "offsets past their text" })?;
        let invalid = IpcError::Corrupt { field: Some(field), what: "text that is not UTF-8" };
        // A null slot may span arbitrary bytes. Discard them before constructing UTF-8.
        let compact = valid.filter(|bits| {
            offsets.windows(2).zip(bits.iter()).any(|(pair, &live)| !live && pair.first() != pair.last())
        });
        if let Some(bits) = compact {
            let mut out = String::new_in(alloc.clone());
            let mut start = 0;
            for (end, &present) in offsets.iter_mut().skip(1).zip(bits) {
                let next = end.widen_to::<usize>();
                if present {
                    let bytes = text.get(start..next).ok_or(invalid)?;
                    let Ok(piece) = core::str::from_utf8(bytes) else { return Err(invalid) };
                    out.try_push_str(piece)?;
                }
                let Ok(new_end) = u32::try_from(out.len()) else {
                    return Err(IpcError::TooLarge { field, what: "text exceeds the offset limit" });
                };
                *end = new_end;
                start = next;
            }
            return Texts::from_parts(offsets, out).map_err(|error| IpcError::Column { field, error });
        }
        let Ok(text) = core::str::from_utf8(text) else { return Err(invalid) };
        Texts::from_parts(offsets, String::try_from_str_in(text, alloc.clone())?).map_err(|error| IpcError::Column { field, error })
    }

    /// Decode into the final column buffer, skipping unspecified null dictionary keys.
    fn integers<T: TryFrom<i128>, A: Allocator + Clone>(
        &mut self,
        width: usize,
        signed: bool,
        count: usize,
        field: usize,
        key_validity: Option<&[bool]>,
        alloc: &A,
    ) -> Result<Vec<T, A>, IpcError> {
        let corrupt = IpcError::Corrupt { field: Some(field), what: "an integer past its column's type" };
        if !matches!(width, 1 | 2 | 4 | 8) {
            return Err(corrupt);
        }
        let values = self.fixed_bytes(count, width, field)?;
        let mut out = Vec::try_with_capacity_in(count.min(4096), alloc.clone())?;
        for (row, raw) in values.chunks_exact(width).enumerate() {
            let present = match key_validity {
                Some(bits) => *bits.get(row).ok_or(IpcError::Corrupt { field: Some(field), what: "missing dictionary validity bit" })?,
                None => true,
            };
            let value = if present {
                let negative = signed && raw.last().is_some_and(|it| it & 0x80 != 0);
                let mut bytes = [if negative { 0xFF } else { 0 }; 16];
                bytes.get_mut(..width).ok_or(corrupt)?.copy_from_slice(raw);
                i128::from_le_bytes(bytes)
            } else {
                0
            };
            let Ok(value) = T::try_from(value) else { return Err(corrupt) };
            out.try_push(value).map_err(|r| r.why)?;
        }
        Ok(out)
    }

    fn floats<A: Allocator + Clone, const N: usize>(
        &mut self,
        count: usize,
        field: usize,
        alloc: &A,
        decode: impl Fn([u8; N]) -> f64,
    ) -> Result<Values<A>, IpcError> {
        let bytes = self.fixed::<N>(count, field)?;
        let mut values = Vec::try_with_capacity_in(count.min(4096), alloc.clone())?;
        for raw in bytes {
            values.try_push(decode(raw)).map_err(|r| r.why)?;
        }
        Ok(Values::F64(values))
    }

    /// `count` values of `phys`, as `scalar`'s.
    fn values<A: Allocator + Clone>(
        &mut self,
        phys: Phys,
        scalar: Scalar,
        count: usize,
        field: usize,
        valid: Option<&[bool]>,
        dicts: &HashMap<i64, (usize, Option<Texts<A>>), A>,
        alloc: &A,
    ) -> Result<Values<A>, IpcError> {
        let corrupt = IpcError::Corrupt { field: Some(field), what: "an integer past its column's type" };
        Ok(match phys {
            Phys::Bool => Values::Bool(self.bits(count, field, alloc)?),
            Phys::Int { bytes, signed } => match scalar {
                Scalar::I32 => Values::I32(self.integers(bytes, signed, count, field, None, alloc)?),
                Scalar::I64 => Values::I64(self.integers(bytes, signed, count, field, None, alloc)?),
                Scalar::U16 => Values::U16(self.integers(bytes, signed, count, field, None, alloc)?),
                Scalar::U32 => Values::U32(self.integers(bytes, signed, count, field, None, alloc)?),
                Scalar::U64 => Values::U64(self.integers(bytes, signed, count, field, None, alloc)?),
                Scalar::Bool | Scalar::F64 | Scalar::Text | Scalar::Dict => return Err(corrupt),
            },
            Phys::F32 => self.floats::<A, 4>(count, field, alloc, |it| f64::from(f32::from_le_bytes(it)))?,
            Phys::F64 => self.floats::<A, 8>(count, field, alloc, f64::from_le_bytes)?,
            Phys::Utf8 => Values::Text(self.texts(count, field, valid, alloc)?),
            Phys::Dict { id, bytes, signed } => {
                let keys = self.integers(bytes, signed, count, field, valid, alloc)?;
                let values = dicts.get(&id).and_then(|it| it.1.as_ref()).ok_or(IpcError::NoDictionary { id })?;
                // A dictionary can be much larger than the batch naming it.
                let mut offsets = Vec::try_with_capacity_in(values.offsets().len(), alloc.clone())?;
                offsets.try_extend_from_slice(values.offsets())?;
                let text = String::try_from_str_in(values.text(), alloc.clone())?;
                let values = Texts::from_parts(offsets, text).map_err(|error| IpcError::Column { field, error })?;
                Values::Dict { keys, values }
            }
        })
    }
}

fn record<A: Allocator + Clone>(
    schema: &Schema<A>,
    record: Tab<'_>,
    body: &[u8],
    alloc: &A,
) -> Result<Batch<A>, IpcError> {
    let mut parts = Parts::of(record, body)?;
    // Batch derives its row count from its first column.
    if schema.fields.is_empty() && parts.rows != 0 {
        return Err(IpcError::Unsupported { field: None, what: "a nonempty batch with no columns", code: 0 });
    }
    let mut columns = Vec::try_with_capacity_in(schema.fields.len().min(256), alloc.clone())?;
    for (at, (field, leaf)) in schema.fields.iter().zip(schema.layout.leaves.iter()).enumerate() {
        let (rows, nulls) = parts.node(at)?;
        if rows != parts.rows {
            return Err(IpcError::Corrupt { field: Some(at), what: "a column of other rows than its batch" });
        }
        let valid = parts.validity(rows, nulls, at, alloc)?;
        let scalar = field.ty.scalar();
        let column = if leaf.list {
            let (offsets, first) = parts.offsets(rows, at, alloc)?;
            if first != 0 {
                return Err(IpcError::Unsupported { field: Some(at), what: "a list whose offsets do not start at 0", code: 0 });
            }
            let (elements, element_nulls) = parts.node(at)?;
            if element_nulls != 0 {
                return Err(IpcError::Unsupported { field: Some(at), what: "a list with null elements", code: 0 });
            }
            parts.validity(elements, 0, at, alloc)?;
            let values = parts.values(leaf.phys, scalar, elements, at, None, &schema.layout.dicts, alloc)?;
            Column::list(offsets, valid, values)
        } else {
            let values = parts.values(leaf.phys, scalar, rows, at, valid.as_deref(), &schema.layout.dicts, alloc)?;
            Column::try_new(values, valid)
        };
        columns.try_push(column.map_err(|error| IpcError::Column { field: at, error })?).map_err(|r| r.why)?;
    }
    parts.finish()?;
    let mut fields = Vec::try_with_capacity_in(schema.fields.len(), alloc.clone())?;
    for field in schema.fields.iter() {
        let name = Name::Owned(String::try_from_str_in(field.name(), alloc.clone())?);
        fields.try_push(Field { name, ty: field.ty, nullable: field.nullable }).map_err(|r| r.why)?;
    }
    Batch::try_new(fields, columns).map_err(|error| IpcError::Column { field: 0, error })
}

/// A dictionary batch into the schema: its values replace or (a delta) extend dictionary `id`'s.
fn dictionary<A: Allocator + Clone>(
    schema: &mut Schema<A>,
    batch: Tab<'_>,
    body: &[u8],
    alloc: &A,
) -> Result<(), IpcError> {
    let id = batch.i64(0, 0)?;
    let delta = batch.bool(2)?;
    let (field, slot) = schema.layout.dicts.get_mut(&id).ok_or(IpcError::NoDictionary { id })?;
    let field = *field;
    let data = batch.table(1)?.ok_or(IpcError::Corrupt { field: Some(field), what: "a dictionary batch with no data" })?;
    let mut parts = Parts::of(data, body)?;
    let (rows, nulls) = parts.node(field)?;
    if rows != parts.rows {
        return Err(IpcError::Corrupt { field: Some(field), what: "a dictionary length different from its batch" });
    }
    if nulls != 0 {
        return Err(IpcError::Unsupported { field: Some(field), what: "a dictionary with null values", code: 0 });
    }
    parts.validity(rows, 0, field, alloc)?;
    let values = parts.texts(rows, field, None, alloc)?;
    parts.finish()?;
    match slot {
        Some(old) if delta => {
            // Refuse the entire delta before changing the stream's dictionary.
            if old.text().len().checked_add(values.text().len())
                .map_or(true, |n| u32::try_from(n).is_err() || core::alloc::Layout::array::<u8>(n).is_err())
            {
                return Err(IpcError::TooLarge { field, what: "dictionary text exceeds the offset or allocation limit" });
            }
            if old.offsets().len().checked_add(values.len()).map_or(true, |n| core::alloc::Layout::array::<u32>(n).is_err()) {
                return Err(IpcError::TooLarge { field, what: "dictionary offsets exceed the allocation limit" });
            }
            for value in values.iter() {
                old.try_push(value).map_err(|error| IpcError::Column { field, error })?;
            }
        }
        Some(old) => *old = values,
        None if delta => return Err(IpcError::NoDictionary { id }),
        None => *slot = Some(values),
    }
    Ok(())
}

/// One message: what it is, its flatbuffer's header and its body, and where the next begins.
enum Raw<'a> {
    End,
    Message { tag: u8, header: Option<Tab<'a>>, body: &'a [u8] },
}

fn raw(bytes: &[u8], at: usize) -> Result<(Raw<'_>, usize), IpcError> {
    let word = |at: usize| -> Result<[u8; 4], IpcError> {
        let missing = IpcError::Truncated { what: "a message's length", at };
        let got = bytes.get(at..).and_then(|rest| rest.get(..4)).ok_or(missing)?;
        let Ok(word) = got.try_into() else { return Err(missing) };
        Ok(word)
    };
    let (len, meta) = match word(at)? {
        [0xFF, 0xFF, 0xFF, 0xFF] => (i32::from_le_bytes(word(at + 4)?), at + 8),
        // A stream before the continuation (Arrow before 0.15): the length alone.
        other => (i32::from_le_bytes(other), at + 4),
    };
    let len = extent(len, IpcError::Corrupt { field: None, what: "a negative message length" })?;
    if len == 0 {
        return Ok((Raw::End, meta));
    }
    let truncated = IpcError::Truncated { what: "a message's metadata", at: meta };
    let start = meta.checked_add(len).ok_or(truncated)?;
    let flat = bytes.get(meta..start).ok_or(truncated)?;
    if meta - at == 8 && len % 8 != 0 {
        return Err(IpcError::Corrupt { field: None, what: "unaligned metadata after a continuation marker" });
    }
    let message = Tab::root(flat)?;
    let version = message.i16(0, 0)?;
    if version < 3 {
        return Err(IpcError::Unsupported { field: None, what: "a message of a metadata version before V4", code: i64::from(version) });
    }
    let tag = message.u8(1, 0)?;
    let header = message.table(2)?;
    let body_len = extent(message.i64(3, 0)?, IpcError::Corrupt { field: None, what: "a negative body length" })?;
    let end = start.checked_add(body_len).ok_or(IpcError::Truncated { what: "a message's body", at: start })?;
    let body = bytes.get(start..end).ok_or(IpcError::Truncated { what: "a message's body", at: start })?;
    if body_len % 8 != 0 {
        return Err(IpcError::Corrupt { field: None, what: "an unaligned message body" });
    }
    if tag == header::SCHEMA && !body.is_empty() {
        return Err(IpcError::Corrupt { field: None, what: "a schema with a body" });
    }
    Ok((Raw::Message { tag, header, body }, end))
}

/// What a message is, as [`messages`] lists them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Message {
    Schema,
    Dictionary { id: i64, delta: bool, rows: usize },
    Batch { rows: usize },
    End,
}

/// The messages `bytes` hold, in order.
pub fn messages<A: Allocator + Clone>(bytes: &[u8], alloc: A) -> Result<Vec<Message, A>, IpcError> {
    let mut out = Vec::new_in(alloc);
    let mut at = 0;
    while at < bytes.len() {
        let (message, next) = raw(bytes, at)?;
        fn header(header: Option<Tab<'_>>) -> Result<Tab<'_>, IpcError> {
            header.ok_or(IpcError::Corrupt { field: None, what: "a message with no header" })
        }
        let item = match message {
            Raw::End => Message::End,
            Raw::Message { tag: header::SCHEMA, header: it, .. } => {
                header(it)?;
                Message::Schema
            }
            Raw::Message { tag: header::DICTIONARY, header: it, body } => {
                let it = header(it)?;
                let data = it.table(1)?.ok_or(IpcError::Corrupt { field: None, what: "a dictionary batch with no data" })?;
                Message::Dictionary { id: it.i64(0, 0)?, delta: it.bool(2)?, rows: Parts::of(data, body)?.rows }
            }
            Raw::Message { tag: header::RECORD, header: it, body } => Message::Batch { rows: Parts::of(header(it)?, body)?.rows },
            Raw::Message { tag, .. } => return Err(IpcError::Unsupported { field: None, what: "a message", code: i64::from(tag) }),
        };
        out.try_push(item).map_err(|r| r.why)?;
        at = next;
    }
    Ok(out)
}

/// A stream's (or a file's) fields, metadata and batches.
pub struct Read<A: Allocator> {
    pub fields: Vec<Field<A>, A>,
    pub metadata: Vec<(String<A>, String<A>), A>,
    pub batches: Vec<Batch<A>, A>,
}

impl<A: Allocator> Read<A> {
    /// The value of the schema's metadata `key`.
    pub fn value(&self, key: &str) -> Option<&str> {
        self.metadata.iter().find(|it| it.0.as_str() == key).map(|it| it.1.as_str())
    }
}

/// One stream followed across calls, and the next one after its [`crate::END`].
pub struct StreamReader<A: Allocator + Clone> {
    schema: Option<Schema<A>>,
    streams: u64,
    alloc: A,
}

impl<A: Allocator + Clone> StreamReader<A> {
    pub fn new(alloc: A) -> StreamReader<A> {
        StreamReader { schema: None, streams: 0, alloc }
    }

    /// The batches of `bytes`, whole messages, appended to `into`. [`crate::END`] ends the stream;
    /// bytes after it begin a new one, its schema first.
    pub fn read(&mut self, bytes: &[u8], into: &mut Vec<Batch<A>, A>) -> Result<(), IpcError> {
        self.read_messages(bytes, into, false)
    }

    fn read_messages(&mut self, bytes: &[u8], into: &mut Vec<Batch<A>, A>, single: bool) -> Result<(), IpcError> {
        let mut at = 0;
        while at < bytes.len() {
            let (message, next) = raw(bytes, at)?;
            at = next;
            let (tag, header, body) = match message {
                Raw::End => {
                    if single {
                        if at != bytes.len() {
                            return Err(IpcError::Order { what: "bytes after the stream's end" });
                        }
                        break;
                    }
                    if self.schema.take().is_none() {
                        return Err(IpcError::Order { what: "an end of stream before any schema" });
                    }
                    continue;
                }
                Raw::Message { tag, header, body } => (tag, header, body),
            };
            let header = header.ok_or(IpcError::Corrupt { field: None, what: "a message with no header" })?;
            match (tag, &mut self.schema) {
                (header::SCHEMA, None) => {
                    let streams = self.streams.checked_add(1).ok_or(IpcError::Order { what: "too many streams" })?;
                    self.schema = Some(read_schema(header, &self.alloc)?);
                    self.streams = streams;
                }
                (header::SCHEMA, Some(_)) => return Err(IpcError::Order { what: "a second schema before the stream's end" }),
                (_, None) => return Err(IpcError::Order { what: "a batch before the stream's schema" }),
                (header::DICTIONARY, Some(schema)) => dictionary(schema, header, body, &self.alloc)?,
                (header::RECORD, Some(schema)) => into.try_push(record(schema, header, body, &self.alloc)?).map_err(|r| r.why)?,
                (tag, Some(_)) => return Err(IpcError::Unsupported { field: None, what: "a message", code: i64::from(tag) }),
            }
        }
        Ok(())
    }

    /// The fields of the stream under way.
    pub fn fields(&self) -> Option<&[Field<A>]> {
        self.schema.as_ref().map(|it| it.fields.as_slice())
    }

    /// The value of the stream's schema's metadata `key`.
    pub fn value(&self, key: &str) -> Option<&str> {
        let schema = self.schema.as_ref()?;
        schema.metadata.iter().find(|it| it.0.as_str() == key).map(|it| it.1.as_str())
    }

    /// Streams begun so far.
    pub fn streams(&self) -> u64 {
        self.streams
    }
}

/// One whole stream: its schema, batches and [`crate::END`] (which may be absent at the bytes' end).
pub fn read_stream<A: Allocator + Clone>(bytes: &[u8], alloc: A) -> Result<Read<A>, IpcError> {
    let mut reader = StreamReader::new(alloc.clone());
    let mut batches = Vec::new_in(alloc.clone());
    reader.read_messages(bytes, &mut batches, true)?;
    let schema = reader.schema.ok_or(IpcError::Order { what: "a stream with no schema" })?;
    Ok(Read { fields: schema.fields, metadata: schema.metadata, batches })
}

/// An Arrow IPC file: its footer's schema, then its dictionaries and record batches where the
/// footer's blocks say.
pub fn read_file<A: Allocator + Clone>(bytes: &[u8], alloc: A) -> Result<Read<A>, IpcError> {
    if bytes.len() < 8 + 10 || !bytes.starts_with(&MAGIC) || !bytes.ends_with(&MAGIC) {
        return Err(IpcError::NotArrow { why: "it does not begin and end with ARROW1" });
    }
    let len_at = bytes.len() - 10;
    let len = extent(i32_of(bytes, len_at)?, IpcError::NotArrow { why: "a negative footer length" })?;
    let too_long = IpcError::NotArrow { why: "a footer longer than the file" };
    let start = len_at.checked_sub(len).filter(|it| *it >= 8).ok_or(too_long)?;
    let footer = Tab::root(bytes.get(start..len_at).ok_or(too_long)?)?;
    let schema = footer.table(1)?.ok_or(IpcError::NotArrow { why: "a footer with no schema" })?;
    let mut schema = read_schema(schema, &alloc)?;
    let mut batches = Vec::new_in(alloc.clone());
    let bad = IpcError::NotArrow { why: "invalid block lengths or offset" };
    let storage = &alloc;
    let erased = Erased::new(storage);
    let mut blocks_in_order = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with_fn(storage, drop));
    let mut ranges = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with_fn(storage, drop));
    for (slot, want) in [(2, header::DICTIONARY), (3, header::RECORD)] {
        let blocks = footer.structs(slot, 24)?;
        for block in blocks.chunks_exact(24) {
            let offset = extent(i64_of(block, 0)?, IpcError::NotArrow { why: "a block at a negative offset" })?;
            let metadata = extent(i32_of(block, 8)?, bad)?;
            let body_len = extent(i64_of(block, 16)?, bad)?;
            let end = offset.checked_add(metadata).and_then(|at| at.checked_add(body_len)).ok_or(bad)?;
            if offset < 8 || offset % 8 != 0 || end > start {
                return Err(bad);
            }
            with alloc = erased.handle() {
                blocks_in_order.try_push((offset, end, body_len, want)).map_err(|r| r.why)?;
                ranges.try_push((offset, end)).map_err(|r| r.why)?;
            }
        }
    }
    // Validate in physical order without changing footer order for decoding.
    // Stable passes from low to high bytes take at most one pass per offset byte.
    if ranges.windows(2).any(|pair| matches!(pair, [a, b] if a.0 > b.0)) {
        let mut scratch = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with_fn(storage, drop));
        with alloc = erased.handle() { scratch.try_extend_from_slice(ranges.as_slice())?; }
        let mut upper = start;
        for byte in 0..core::mem::size_of::<usize>() {
            let digit = |offset: usize| offset.to_le_bytes().get(byte).copied().map(usize::from).ok_or(bad);
            let mut next = [0usize; 256];
            for &(offset, _) in ranges.iter() {
                *next.get_mut(digit(offset)?).ok_or(bad)? += 1;
            }
            let mut base = 0;
            for count in &mut next {
                let len = *count;
                *count = base;
                base += len;
            }
            for &range in ranges.iter() {
                let index = next.get_mut(digit(range.0)?).ok_or(bad)?;
                *scratch.get_mut(*index).ok_or(bad)? = range;
                *index += 1;
            }
            swap_linear(&mut *ranges, &mut *scratch);
            upper >>= 8;
            if upper == 0 {
                break;
            }
        }
    }
    let mut previous_end = 8;
    for &(offset, end) in ranges.iter() {
        if offset < previous_end {
            return Err(bad);
        }
        previous_end = end;
    }
    for &(offset, end, body_len, want) in blocks_in_order.iter() {
        let (message, next) = raw(bytes.get(..end).ok_or(bad)?, offset)?;
        let Raw::Message { tag, header: Some(header), body } = message else {
            return Err(IpcError::Corrupt { field: None, what: "a block that is no message" });
        };
        if next != end || body.len() != body_len {
            return Err(bad);
        }
        if tag != want {
            return Err(IpcError::Corrupt { field: None, what: "a block of another message than its list's" });
        }
        if tag == header::DICTIONARY {
            dictionary(&mut schema, header, body, &alloc)?;
        } else {
            batches.try_push(record(&schema, header, body, &alloc)?).map_err(|r| r.why)?;
        }
    }
    Ok(Read { fields: schema.fields, metadata: schema.metadata, batches })
}
