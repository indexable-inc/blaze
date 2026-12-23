//! Batches as Arrow IPC messages: a stream ([`StreamWriter`], [`stream`]) or a file ([`file`]).

use core::alloc::Allocator;

use blaze_columns::{Batch, Column, Field, Scalar, Texts, Type, Values};
use blaze_int::Int;
use blaze_own::{Alloc, Erased, LinearGuard, Vec, cap, replace_linear};

use crate::{
    END, IpcError, MAGIC,
    fb::{Builder, TableStart},
};

/// `Message.version`: V5.
pub(crate) const VERSION: i16 = 4;

/// `MessageHeader`'s union tags.
pub(crate) mod header {
    pub(crate) const SCHEMA: u8 = 1;
    pub(crate) const DICTIONARY: u8 = 2;
    pub(crate) const RECORD: u8 = 3;
}

/// `Type`'s union tags.
pub(crate) mod ty {
    pub(crate) const INT: u8 = 2;
    pub(crate) const FLOAT: u8 = 3;
    pub(crate) const UTF8: u8 = 5;
    pub(crate) const BOOL: u8 = 6;
    pub(crate) const LIST: u8 = 12;
}

/// The field whose values a dictionary holds: its place in the schema and the dictionary's id.
fn dictionary_fields<A: Allocator>(fields: &[Field<A>]) -> impl Iterator<Item = (usize, i64)> + '_ {
    fields
        .iter()
        .enumerate()
        .filter(|(_, it)| it.ty.scalar() == Scalar::Dict)
        .zip(0i64..)
        .map(|((at, _), id)| (at, id))
}

/// A field's type's union tag and table.
fn type_table<A: Allocator>(b: &mut Builder<A>, scalar: Scalar) -> (u8, usize) {
    let int = |b: &mut Builder<A>, bits: i32, signed: bool| {
        let mut t = b.start();
        b.i32(&mut t, 0, bits);
        b.bool(&mut t, 1, signed);
        (ty::INT, b.end(t))
    };
    match scalar {
        Scalar::Bool => (ty::BOOL, empty(b)),
        Scalar::I32 => int(b, 32, true),
        Scalar::I64 => int(b, 64, true),
        Scalar::U16 => int(b, 16, false),
        Scalar::U32 => int(b, 32, false),
        Scalar::U64 => int(b, 64, false),
        Scalar::F64 => {
            let mut t = b.start();
            // DOUBLE
            b.i16(&mut t, 0, 2);
            (ty::FLOAT, b.end(t))
        }
        Scalar::Text | Scalar::Dict => (ty::UTF8, empty(b)),
    }
}

fn empty<A: Allocator>(b: &mut Builder<A>) -> usize {
    let t = b.start();
    b.end(t)
}

/// A `Field` table: `name`, of `scalar`s (a list of them when `children` is one field), its
/// dictionary `id` when dictionary-encoded.
fn field_table<A: Allocator>(
    b: &mut Builder<A>,
    name: &str,
    nullable: bool,
    leaf: Option<(Scalar, Option<i64>)>,
    child: Option<usize>,
) -> usize {
    let name = b.string(name);
    let ((tag, ty), dictionary_id) = match leaf {
        Some((scalar, id)) => (type_table(b, scalar), id),
        None => ((ty::LIST, empty(b)), None),
    };
    let dictionary = match dictionary_id {
        Some(id) => {
            let mut index = b.start();
            b.i32(&mut index, 0, 32);
            b.bool(&mut index, 1, false);
            let index = b.end(index);
            let mut t = b.start();
            b.i64(&mut t, 0, id);
            b.offset(&mut t, 1, index);
            b.bool(&mut t, 2, false);
            Some(b.end(t))
        }
        None => None,
    };
    let children = match child {
        Some(it) => b.offsets(&[it]),
        None => b.offsets(&[]),
    };
    let mut t = b.start();
    b.offset(&mut t, 0, name);
    b.bool(&mut t, 1, nullable);
    b.u8(&mut t, 2, tag);
    b.offset(&mut t, 3, ty);
    if let Some(it) = dictionary {
        b.offset(&mut t, 4, it);
    }
    b.offset(&mut t, 5, children);
    b.end(t)
}

/// A `Schema` table of `fields` and `metadata`.
fn schema_table<A: Allocator + Clone>(
    b: &mut Builder<A>,
    fields: &[Field<A>],
    metadata: &[(blaze_own::String<A>, blaze_own::String<A>)],
    storage: &A,
) -> usize {
    let erased = Erased::new(storage);
    let mut ids = dictionary_fields(fields).peekable();
    let mut tables = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with_fn(storage, drop));
    with alloc = erased.handle() { tables.reserve(fields.len().min(256)); }
    for (at, field) in fields.iter().enumerate() {
        let id = ids.next_if(|it| it.0 == at).map(|it| it.1);
        let table = match field.ty {
            Type::One(scalar) => field_table(b, field.name(), field.nullable, Some((scalar, id)), None),
            Type::List(scalar) => {
                let item = field_table(b, "item", false, Some((scalar, id)), None);
                field_table(b, field.name(), field.nullable, None, Some(item))
            }
        };
        with alloc = erased.handle() { tables.push(table); }
    }
    let fields = b.offsets(&tables);
    tables.clear();
    for (key, value) in metadata {
        let (key, value) = (b.string(key.as_str()), b.string(value.as_str()));
        let mut t = b.start();
        b.offset(&mut t, 0, key);
        b.offset(&mut t, 1, value);
        with alloc = erased.handle() { tables.push(b.end(t)); }
    }
    let metadata = b.offsets(&tables);
    let mut t = b.start();
    // Little-endian.
    b.i16(&mut t, 0, 0);
    b.offset(&mut t, 1, fields);
    b.offset(&mut t, 2, metadata);
    b.end(t)
}

/// A message's body: its buffers, each 8-aligned, and the field nodes and buffers that say
/// where they are.
struct Body<A: Allocator> {
    storage: A,
    bytes: cap::Vec<u8>,
    nodes: cap::Vec<u8>,
    buffers: cap::Vec<u8>,
    node_count: usize,
    buffer_count: usize,
}

impl<A: Allocator> Drop for Body<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let storage = &self.storage;
        let _buffers = LinearGuard::new(replace_linear(&mut self.buffers, cap::Vec::new()), |v| v.drop_with_fn(storage, drop));
        let _nodes = LinearGuard::new(replace_linear(&mut self.nodes, cap::Vec::new()), |v| v.drop_with_fn(storage, drop));
        replace_linear(&mut self.bytes, cap::Vec::new()).drop_with_fn(storage, drop);
    }
}

impl<A: Allocator + Clone> Body<A> {
    fn new(alloc: &A) -> Body<A> {
        Body {
            storage: alloc.clone(),
            bytes: cap::Vec::new(),
            nodes: cap::Vec::new(),
            buffers: cap::Vec::new(),
            node_count: 0,
            buffer_count: 0,
        }
    }

    fn node(&mut self, rows: usize, nulls: usize) {
        let erased = Erased::new(&self.storage);
        with alloc = erased.handle() {
            self.nodes.extend_from_slice(&rows.widen_to::<u64>().to_le_bytes());
            self.nodes.extend_from_slice(&nulls.widen_to::<u64>().to_le_bytes());
        }
        self.node_count += 1;
    }

    /// Append a buffer and record its unpadded byte length.
    fn buffer(&mut self, fill: impl FnOnce(&mut cap::Vec<u8>, Alloc<'_>)) {
        let start = self.bytes.len();
        let erased = Erased::new(&self.storage);
        fill(&mut self.bytes, erased.handle());
        with alloc = erased.handle() {
            let len = self.bytes.len() - start;
            self.buffers.extend_from_slice(&start.widen_to::<u64>().to_le_bytes());
            self.buffers.extend_from_slice(&len.widen_to::<u64>().to_le_bytes());
            self.buffer_count += 1;
            while self.bytes.len() % 8 != 0 {
                self.bytes.push(0);
            }
        }
    }

    fn bitmap(&mut self, bits: &[bool]) {
        self.buffer(|out, storage| {
            with alloc = storage {
                for chunk in bits.chunks(8) {
                    let byte = chunk.iter().enumerate().fold(0u8, |byte, (i, bit)| byte | (u8::from(*bit) << i));
                    out.push(byte);
                }
            }
        });
    }

    fn little_endian<T: Copy, const N: usize>(&mut self, values: &[T], encode: impl Fn(T) -> [u8; N]) {
        self.buffer(|out, storage| {
            with alloc = storage {
                for &value in values {
                    out.extend_from_slice(&encode(value));
                }
            }
        });
    }

    /// `offsets` as Arrow's 32-bit signed ones, less the first.
    fn offsets(&mut self, offsets: &[u32], field: usize) -> Result<(), IpcError> {
        let first = offsets.first().copied().unwrap_or(0);
        if offsets.last().is_some_and(|last| i32::try_from(last - first).is_err()) {
            return Err(IpcError::TooLarge { field, what: "offsets past i32::MAX, the most Arrow's Utf8 and List hold" });
        }
        self.little_endian(offsets, |offset| (offset - first).to_le_bytes());
        Ok(())
    }

    /// Texts `from..` of `texts` as a Utf8 array's two buffers.
    fn texts(&mut self, texts: &Texts<A>, from: usize, field: usize) -> Result<(), IpcError> {
        let bad = IpcError::Corrupt { field: Some(field), what: "a dictionary offset outside its text" };
        let offsets = texts.offsets().get(from..).ok_or(bad)?;
        self.offsets(offsets, field)?;
        let start = offsets.first().map_or(0, |it| it.widen_to::<usize>());
        let bytes = texts.text().as_bytes().get(start..).ok_or(bad)?;
        self.buffer(|out, storage| {
            with alloc = storage { out.extend_from_slice(bytes); }
        });
        Ok(())
    }

    /// The buffers of `values` (a column's, or a list's elements), `keys` in place of a
    /// dictionary's own.
    fn values(&mut self, values: &Values<A>, keys: Option<&[u32]>, field: usize) -> Result<(), IpcError> {
        match values {
            Values::Bool(it) => self.bitmap(it.as_slice()),
            Values::I32(it) => self.little_endian(it.as_slice(), i32::to_le_bytes),
            Values::I64(it) => self.little_endian(it.as_slice(), i64::to_le_bytes),
            Values::U16(it) => self.little_endian(it.as_slice(), u16::to_le_bytes),
            Values::U32(it) => self.little_endian(it.as_slice(), u32::to_le_bytes),
            Values::U64(it) => self.little_endian(it.as_slice(), u64::to_le_bytes),
            Values::F64(it) => self.little_endian(it.as_slice(), f64::to_le_bytes),
            Values::Text(it) => self.texts(it, 0, field)?,
            Values::Dict { keys: own, .. } => self.little_endian(keys.unwrap_or(own.as_slice()), u32::to_le_bytes),
        }
        Ok(())
    }

    /// Column `field` of a batch, `keys` in place of its dictionary's own.
    fn column(&mut self, column: &Column<A>, keys: Option<&[u32]>, field: usize) -> Result<(), IpcError> {
        self.node(column.len(), column.null_count());
        match column.validity() {
            Some(valid) => self.bitmap(valid),
            None => self.buffer(|_, _| {}),
        }
        if let Some(offsets) = column.list_offsets() {
            self.offsets(offsets, field)?;
            self.node(column.buffer().len(), 0);
            self.buffer(|_, _| {});
        }
        self.values(column.buffer(), keys, field)
    }
}

/// A `RecordBatch` table of `rows` and `body`'s nodes and buffers.
fn record_table<A: Allocator>(b: &mut Builder<A>, rows: usize, body: &Body<A>) -> usize {
    let buffers = b.structs(&body.buffers, body.buffer_count);
    let nodes = b.structs(&body.nodes, body.node_count);
    let mut t = b.start();
    b.i64(&mut t, 0, i64::try_from(rows).unwrap_or(i64::MAX));
    b.offset(&mut t, 1, nodes);
    b.offset(&mut t, 2, buffers);
    b.end(t)
}

/// Where a message lies in a file: `Block`'s fields.
#[derive(Clone, Copy)]
struct Block {
    offset: usize,
    metadata: i32,
    body: usize,
}

/// The message length excludes the prefix. A file block includes it in the same signed width.
pub(crate) fn metadata_lengths(bytes: usize) -> Result<(i32, i32), IpcError> {
    let large = IpcError::TooLarge { field: 0, what: "message metadata with its prefix past i32::MAX" };
    let Ok(payload) = i32::try_from(bytes) else { return Err(large) };
    let framed = payload.checked_add(8).ok_or(large)?;
    Ok((payload, framed))
}

/// One message, `header` (made by `make`) and `body`, appended to `out`: where it lies.
fn message<A: Allocator + Clone>(
    out: &mut Vec<u8, A>,
    tag: u8,
    body: &[u8],
    alloc: &A,
    make: impl FnOnce(&mut Builder<A>) -> usize,
) -> Result<Block, IpcError> {
    let mut b = Builder::new_in(alloc.clone());
    let header = make(&mut b);
    let mut t: TableStart = b.start();
    b.i16(&mut t, 0, VERSION);
    b.u8(&mut t, 1, tag);
    b.offset(&mut t, 2, header);
    let Ok(body_len) = i64::try_from(body.len()) else {
        return Err(IpcError::TooLarge { field: 0, what: "body past i64::MAX" });
    };
    b.i64(&mut t, 3, body_len);
    let root = b.end(t);
    let meta = b.try_finish(root)?;
    let (payload, metadata) = metadata_lengths(meta.len())?;
    let offset = out.len();
    out.try_extend_from_slice(&u32::MAX.to_le_bytes())?;
    out.try_extend_from_slice(&payload.to_le_bytes())?;
    out.try_extend_from_slice(meta)?;
    out.try_extend_from_slice(body)?;
    Ok(Block { offset, metadata, body: body.len() })
}

/// A dictionary batch of `values` from `from` on.
fn dictionary_message<A: Allocator + Clone>(
    out: &mut Vec<u8, A>,
    id: i64,
    delta: bool,
    values: &Texts<A>,
    from: usize,
    field: usize,
    alloc: &A,
) -> Result<Block, IpcError> {
    let mut body = Body::new(alloc);
    let rows = values.len().checked_sub(from)
        .ok_or(IpcError::Corrupt { field: Some(field), what: "a dictionary delta past its values" })?;
    body.node(rows, 0);
    body.buffer(|_, _| {});
    body.texts(values, from, field)?;
    message(out, header::DICTIONARY, &body.bytes, alloc, |b| {
        let data = record_table(b, rows, &body);
        let mut t = b.start();
        b.i64(&mut t, 0, id);
        b.offset(&mut t, 1, data);
        b.bool(&mut t, 2, delta);
        b.end(t)
    })
}

/// Consume this batch's prefix of the remapped keys, in dictionary field order.
fn record_message<A: Allocator + Clone>(
    out: &mut Vec<u8, A>,
    batch: &Batch<A>,
    keys: &mut &[u32],
    alloc: &A,
) -> Result<Block, IpcError> {
    let mut body = Body::new(alloc);
    for (at, column) in batch.columns().iter().enumerate() {
        let own = if let Values::Dict { keys: original, .. } = column.buffer() {
            let remaining = *keys;
            let mapped = remaining.get(..original.len()).ok_or(IpcError::FieldsDiffer)?;
            *keys = remaining.get(original.len()..).ok_or(IpcError::FieldsDiffer)?;
            Some(mapped)
        } else {
            None
        };
        body.column(column, own, at)?;
    }
    message(out, header::RECORD, &body.bytes, alloc, |b| record_table(b, batch.num_rows(), &body))
}

/// One dictionary of a stream: its values in the order first named, a table of them by text,
/// and how many were sent.
struct Dict<A: Allocator> {
    field: usize,
    id: i64,
    values: Texts<A>,
    /// Open addressing over `values`' places; [`EMPTY`] where none.
    slots: cap::Vec<u32>,
    storage: A,
    sent: Option<usize>,
}

impl<A: Allocator> Drop for Dict<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.slots, cap::Vec::new()).drop_with_fn(&self.storage, drop);
    }
}

const EMPTY: u32 = u32::MAX;

impl<A: Allocator + Clone> Dict<A> {
    fn new(field: usize, id: i64, alloc: &A) -> Dict<A> {
        let mut dict = Dict {
            field, id, values: Texts::new_in(alloc.clone()), slots: cap::Vec::new(), storage: alloc.clone(), sent: None,
        };
        let erased = Erased::new(&dict.storage);
        with alloc = erased.handle() { dict.slots.resize(16, EMPTY); }
        dict
    }

    fn place<'a>(slots: &'a mut [u32], values: &Texts<A>, text: &str) -> Result<&'a mut u32, IpcError> {
        let bad = IpcError::Corrupt { field: None, what: "invalid dictionary probe table" };
        let mask = slots.len().checked_sub(1).ok_or(bad)?;
        // FNV-1a: deterministic and seedless (keys are a stream's own text).
        let hash = blaze_hash::fnv1a_64(text.as_bytes()) & mask.widen_to::<u64>();
        let Ok(mut at) = usize::try_from(hash) else { return Err(bad) };
        for _ in 0..slots.len() {
            let key = *slots.get(at).ok_or(bad)?;
            if key == EMPTY || values.get(key.widen_to::<usize>()) == text {
                return slots.get_mut(at).ok_or(bad);
            }
            at = (at + 1) & mask;
        }
        Err(bad)
    }

    /// `text`'s key, added when new.
    fn key(&mut self, text: &str, field: usize) -> Result<u32, IpcError> {
        let slot = Dict::place(&mut self.slots, &self.values, text)?;
        if *slot != EMPTY {
            return Ok(*slot);
        }
        let full = IpcError::TooLarge { field, what: "a dictionary past u32::MAX values" };
        let Ok(key) = u32::try_from(self.values.len()) else { return Err(full) };
        if key == EMPTY {
            return Err(full);
        }
        self.values.try_push(text).map_err(|error| IpcError::Column { field, error })?;
        *slot = key;
        if self.values.len() > self.slots.len() / 2 {
            let capacity = self.slots.len().checked_mul(2)
                .filter(|len| core::alloc::Layout::array::<u32>(*len).is_ok())
                .ok_or(IpcError::TooLarge { field, what: "dictionary table capacity overflow" })?;
            let storage = &self.storage;
            let erased = Erased::new(storage);
            let mut slots = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with_fn(storage, drop));
            with alloc = erased.handle() { slots.try_resize(capacity, EMPTY)?; }
            for key in 0..self.values.len() {
                let slot = Dict::place(&mut slots, &self.values, self.values.get(key))?;
                let Ok(key) = u32::try_from(key) else { return Err(full) };
                *slot = key;
            }
            replace_linear(&mut self.slots, LinearGuard::dismiss(slots)).drop_with_fn(storage, drop);
        }
        Ok(key)
    }

    /// `column`'s keys onto this dictionary, its null rows' 0.
    fn rekey(&mut self, column: &Column<A>, out: &mut cap::Vec<u32>, storage: &A) -> Result<(), IpcError> {
        let field = self.field;
        let Values::Dict { keys, values } = column.buffer() else {
            return Err(IpcError::FieldsDiffer);
        };
        let valid = column.list_offsets().is_none().then(|| column.validity()).flatten();
        let erased = Erased::new(storage);
        let mut ours = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with_fn(storage, drop));
        with alloc = erased.handle() {
            ours.try_resize(values.len(), EMPTY)?;
            out.try_reserve(keys.len().min(4096))?;
        }
        for (row, key) in keys.iter().enumerate() {
            if let Some(bits) = valid {
                if !*bits.get(row).ok_or(IpcError::FieldsDiffer)? {
                    with alloc = erased.handle() { out.try_push(0).map_err(|r| r.why)?; }
                    continue;
                }
            }
            let key = key.widen_to::<usize>();
            let mapped = ours.get_mut(key).ok_or(IpcError::Corrupt { field: Some(field), what: "a key outside its dictionary" })?;
            if *mapped == EMPTY {
                *mapped = self.key(values.get(key), field)?;
            }
            with alloc = erased.handle() { out.try_push(*mapped).map_err(|r| r.why)?; }
        }
        Ok(())
    }
}

/// One long-lived stream: its fields, and each dictionary column's values so far.
pub struct StreamWriter<A: Allocator + Clone> {
    fields: cap::Vec<Field<A>>,
    metadata: cap::Vec<(blaze_own::String<A>, blaze_own::String<A>)>,
    dicts: cap::Vec<Dict<A>>,
    begun: bool,
    failed: bool,
    alloc: A,
}

impl<A: Allocator + Clone> Drop for StreamWriter<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        // A field or metadata string can run a user allocator's destructor.
        // Keep the remaining buffers guarded even if that destructor unwinds.
        let storage = &self.alloc;
        let _dicts = LinearGuard::new(replace_linear(&mut self.dicts, cap::Vec::new()), |v| v.drop_with_fn(storage, drop));
        let _metadata = LinearGuard::new(replace_linear(&mut self.metadata, cap::Vec::new()), |v| v.drop_with_fn(storage, drop));
        replace_linear(&mut self.fields, cap::Vec::new()).drop_with_fn(storage, drop);
    }
}

impl<A: Allocator + Clone> StreamWriter<A> {
    pub fn new(fields: &[Field<A>], metadata: &[(&str, &str)], alloc: A) -> StreamWriter<A> {
        let mut writer = StreamWriter {
            fields: cap::Vec::new(), metadata: cap::Vec::new(), dicts: cap::Vec::new(),
            begun: false, failed: false, alloc,
        };
        let storage = &writer.alloc;
        let erased = Erased::new(storage);
        let pairs = metadata.iter().map(|(key, value)| {
            (blaze_own::String::from_str_in(key, storage.clone()), blaze_own::String::from_str_in(value, storage.clone()))
        });
        let dicts = dictionary_fields(fields).map(|(at, id)| Dict::new(at, id, storage));
        with alloc = erased.handle() {
            writer.fields.extend_from_iter(fields.iter().cloned());
            writer.metadata.extend_from_iter(pairs);
            writer.dicts.extend_from_iter(dicts);
        }
        writer
    }

    /// The schema, when the stream has not begun.
    fn begin(&mut self, out: &mut Vec<u8, A>) -> Result<(), IpcError> {
        if self.begun {
            return Ok(());
        }
        message(out, header::SCHEMA, &[], &self.alloc, |b| {
            schema_table(b, &self.fields, &self.metadata, &self.alloc)
        })?;
        self.begun = true;
        Ok(())
    }

    /// Appends to `out` the schema (at the stream's start), a dictionary batch for each
    /// dictionary column of the values it names first (a delta after the stream's first), then
    /// the record batch. On an error `out` is as it was and the writer refuses every later batch
    /// ([`IpcError::Failed`]): its stream must end.
    pub fn write(&mut self, batch: &Batch<A>, out: &mut Vec<u8, A>) -> Result<(), IpcError> {
        if self.failed {
            return Err(IpcError::Failed);
        }
        if batch.fields() != self.fields.as_slice() {
            self.failed = true;
            return Err(IpcError::FieldsDiffer);
        }
        let before = out.len();
        let begun = self.begun;
        let written = self.messages(batch, out);
        if written.is_err() {
            self.failed = true;
            self.begun = begun;
            out.truncate(before);
        }
        written
    }

    fn messages(&mut self, batch: &Batch<A>, out: &mut Vec<u8, A>) -> Result<(), IpcError> {
        self.begin(out)?;
        let storage = &self.alloc;
        let mut keys = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with_fn(storage, drop));
        for dict in self.dicts.iter_mut() {
            dict.rekey(batch.columns().get(dict.field).ok_or(IpcError::FieldsDiffer)?, &mut keys, storage)?;
            let from = dict.sent.unwrap_or(0);
            if dict.sent.is_none() || dict.values.len() > from {
                dictionary_message(out, dict.id, dict.sent.is_some(), &dict.values, from, dict.field, storage)?;
                dict.sent = Some(dict.values.len());
            }
        }
        record_message(out, batch, &mut keys.as_slice(), storage)?;
        Ok(())
    }

    /// The distinct values and the bytes of their text the stream's dictionaries hold.
    pub fn dictionary_size(&self) -> (usize, usize) {
        self.dicts.iter().fold((0usize, 0usize), |(values, bytes), it| {
            (values.saturating_add(it.values.len()), bytes.saturating_add(it.values.text().len()))
        })
    }

    fn try_finish(&mut self, out: &mut Vec<u8, A>) -> Result<(), IpcError> {
        self.begin(out)?;
        out.try_extend_from_slice(&END)?;
        Ok(())
    }

    /// Appends the schema if no batch was written, then [`END`].
    /// If the schema or end marker cannot fit, this leaves `out` unchanged.
    /// Use [`stream`] to receive [`IpcError::TooLarge`] in that case.
    pub fn finish(mut self, out: &mut Vec<u8, A>) {
        let before = out.len();
        if self.try_finish(out).is_err() {
            out.truncate(before);
        }
    }
}

/// `batches` as one whole stream, [`END`] last.
pub fn stream<A: Allocator + Clone>(
    fields: &[Field<A>],
    metadata: &[(&str, &str)],
    batches: &[Batch<A>],
    alloc: A,
) -> Result<Vec<u8, A>, IpcError> {
    let mut out = Vec::new_in(alloc.clone());
    let mut writer = StreamWriter::new(fields, metadata, alloc);
    for batch in batches {
        writer.write(batch, &mut out)?;
    }
    writer.try_finish(&mut out)?;
    Ok(out)
}

fn block_bytes(block: Block, out: &mut cap::Vec<u8>) -> Result<(), IpcError> using alloc: Alloc<'_> {
    out.try_extend_from_slice(&block.offset.widen_to::<u64>().to_le_bytes())?;
    out.try_extend_from_slice(&block.metadata.to_le_bytes())?;
    out.try_extend_from_slice(&[0; 4])?;
    out.try_extend_from_slice(&block.body.widen_to::<u64>().to_le_bytes())?;
    Ok(())
}

/// `batches` as one Arrow IPC file: each dictionary whole, once, before the record batches.
pub fn file<A: Allocator + Clone>(
    fields: &[Field<A>],
    metadata: &[(&str, &str)],
    batches: &[Batch<A>],
    alloc: A,
) -> Result<Vec<u8, A>, IpcError> {
    let mut writer = StreamWriter::new(fields, metadata, alloc.clone());
    let storage = &alloc;
    let erased = Erased::new(storage);
    let mut keyed = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with_fn(storage, drop));
    for batch in batches {
        if batch.fields() != writer.fields.as_slice() {
            return Err(IpcError::FieldsDiffer);
        }
        for dict in writer.dicts.iter_mut() {
            dict.rekey(batch.columns().get(dict.field).ok_or(IpcError::FieldsDiffer)?, &mut keyed, storage)?;
        }
    }
    let mut out = Vec::new_in(alloc.clone());
    out.try_extend_from_slice(&MAGIC)?;
    out.try_extend_from_slice(&[0; 2])?;
    writer.begin(&mut out)?;
    let mut bytes = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with_fn(storage, drop));
    for dict in writer.dicts.iter() {
        let block = dictionary_message(&mut out, dict.id, false, &dict.values, 0, dict.field, storage)?;
        with alloc = erased.handle() { block_bytes(block, &mut bytes)?; }
    }
    let records_start = bytes.len();
    let mut keys = keyed.as_slice();
    for batch in batches {
        let block = record_message(&mut out, batch, &mut keys, storage)?;
        with alloc = erased.handle() { block_bytes(block, &mut bytes)?; }
    }
    out.try_extend_from_slice(&END)?;
    let mut b = Builder::new_in(alloc.clone());
    let (dictionaries, records) = bytes.as_slice().split_at(records_start);
    let records = b.structs(records, batches.len());
    let dictionaries = b.structs(dictionaries, writer.dicts.len());
    let schema = schema_table(&mut b, &writer.fields, &writer.metadata, storage);
    let mut t = b.start();
    b.i16(&mut t, 0, VERSION);
    b.offset(&mut t, 1, schema);
    b.offset(&mut t, 2, dictionaries);
    b.offset(&mut t, 3, records);
    let root = b.end(t);
    let footer = b.try_finish(root)?;
    let Ok(len) = i32::try_from(footer.len()) else {
        return Err(IpcError::TooLarge { field: 0, what: "file footer past i32::MAX" });
    };
    out.try_extend_from_slice(footer)?;
    out.try_extend_from_slice(&len.to_le_bytes())?;
    out.try_extend_from_slice(&MAGIC)?;
    Ok(out)
}
