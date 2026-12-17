//! A merge: Parquet files of one schema as one file, each row group's column chunks copied as
//! their bytes are (whatever their pages' encoding) with only the offsets moved in the new
//! footer, or, where a chunk is of another codec than the merge's, its pages recompressed.
//! Page indexes and bloom filters are not carried (this crate writes neither).

use core::{alloc::Allocator, fmt::Write};

use blaze_int::Int;
use blaze_own::{Alloc, Erased, LinearGuard, String, Vec, cap, replace_linear};

use crate::{
    Compression, MAGIC, ParquetError, compress,
    meta::{self, ColumnChunk, FileMeta, KeyValue, RowGroup},
    read,
};

/// One input of a merge: its bytes and its footer.
pub struct Input<B: AsRef<[u8]>, A: Allocator + Copy> {
    bytes: B,
    meta: FileMeta<A>,
    /// Where its footer begins.
    data_end: usize,
}

impl<B: AsRef<[u8]>, A: Allocator + Copy> Input<B, A> {
    /// The input of `bytes`, a whole Parquet file: its footer read.
    pub fn open(bytes: B, alloc: &A) -> Result<Input<B, A>, ParquetError> {
        let (meta, data_end) = read::footer(bytes.as_ref(), *alloc)?;
        Ok(Input { bytes, meta, data_end })
    }

    pub fn meta(&self) -> &FileMeta<A> {
        &self.meta
    }
}

/// Where a merge failed: the input at `input` (its place in the merge's inputs), or the
/// output when `None`, and the step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Failed {
    pub input: Option<usize>,
    pub doing: &'static str,
    pub error: ParquetError,
}

/// A merge under way.
pub struct Concat<'i, B: AsRef<[u8]>, A: Allocator + Copy> {
    inputs: &'i [Input<B, A>],
    alloc: A,
    /// The key of the merged rows' count: dropped from the first input's metadata and written
    /// with the merge's.
    rows_key: &'static str,
    /// How many bytes [`Concat::next`] gathers before handing them out.
    piece: usize,
    /// The output not yet handed out, and how many bytes were.
    out: cap::Vec<u8>,
    handed: usize,
    groups: Vec<RowGroup<A>, A>,
    /// The input and its row group copied next.
    at: (usize, usize),
    /// The rows the inputs' footers said, so far.
    rows: i64,
    progress: Progress,
    /// The output's pages' codec, and a page's bytes as they are recompressed into it.
    compression: Compression,
    plain: Vec<u8, A>,
    packed: Vec<u8, A>,
}

enum Progress {
    Reading,
    Done,
    Failed(Failed),
}

/// The pages of the column chunk `raw` (of codec `codec`) appended to `out` in `to`, each page
/// decompressed and compressed again with its header's sizes rewritten (its encoding as it
/// was); the new data and dictionary offsets and uncompressed size including headers.
fn recode<A: Allocator + Copy>(
    name: &str,
    raw: &[u8],
    source: &meta::ColumnMeta<A>,
    to: Compression,
    out: &mut cap::Vec<u8>,
    storage: Alloc<'_>,
    (plain, packed): (&mut Vec<u8, A>, &mut Vec<u8, A>),
) -> Result<(usize, Option<usize>, i64), ParquetError> {
    let corrupt = |what| ParquetError::Corrupt { column: crate::column_name(name), what };
    let mut at = 0;
    let (mut data, mut dictionary) = (None, None);
    let mut uncompressed = 0i64;
    let mut bytes_left = source.total_uncompressed_size;
    let mut values_left = source.num_values;
    let data_at = source.data_page_offset.checked_sub(source.start())
        .ok_or_else(|| corrupt("data page offset overflow"))?;
    while at < raw.len() {
        let (mut header, header_len, _) = meta::read_page_header(raw.get(at..).ok_or_else(|| corrupt("invalid page offset"))?, name)?;
        if !matches!(header.ty, meta::page::DATA_PAGE | meta::page::DICTIONARY_PAGE) {
            return Err(ParquetError::Unsupported {
                column: crate::column_name(name),
                what: "a merge that recompresses a page other than v1 data or dictionary",
                code: header.ty.into(),
            });
        }
        let Ok(len) = header.compressed_page_size.narrow::<usize>() else {
            return Err(corrupt("a page of negative size"));
        };
        let start = at.checked_add(header_len).ok_or_else(|| corrupt("page header offset overflow"))?;
        let end = start.checked_add(len).ok_or_else(|| corrupt("page body offset overflow"))?;
        let stored = raw.get(start..end).ok_or_else(|| corrupt("a page past its chunk"))?;
        let Ok(size) = header.uncompressed_page_size.narrow::<usize>() else {
            return Err(corrupt("a page of negative size"));
        };
        let Ok(head) = i64::try_from(header_len) else {
            return Err(corrupt("page header size overflow"));
        };
        bytes_left = bytes_left.checked_sub(head)
            .and_then(|n| n.checked_sub(i64::from(header.uncompressed_page_size)))
            .filter(|&n| n >= 0)
            .ok_or_else(|| corrupt("pages exceed declared uncompressed chunk size"))?;
        if header.ty == meta::page::DICTIONARY_PAGE {
            if at != 0 || source.dictionary_page_offset != Some(source.start()) {
                return Err(corrupt("a duplicate or misplaced dictionary page"));
            }
            dictionary = Some(out.len());
        } else {
            if data.is_none() {
                if usize::try_from(data_at) != Ok(at) || dictionary.is_some() != source.dictionary_page_offset.is_some() {
                    return Err(corrupt("page offsets disagree with the chunk"));
                }
                data = Some(out.len());
            } else if values_left == 0 {
                return Err(corrupt("a data page after the chunk's last value"));
            }
            let count = header.data.ok_or_else(|| corrupt("missing data page header"))?.num_values;
            values_left = values_left.checked_sub(i64::from(count)).filter(|&n| n >= 0)
                .ok_or_else(|| corrupt("pages exceed declared chunk value count"))?;
        }
        at = end;
        plain.clear();
        let body: &[u8] = if compress::decompress(name, source.codec, stored, size, plain)? { plain } else { stored };
        packed.clear();
        let body: &[u8] = if to.compress(body, packed)? { packed } else { body };
        let Ok(compressed) = body.len().narrow::<i32>() else {
            return Err(ParquetError::TooLarge { column: crate::column_name(name), what: "a page past 2 GiB" });
        };
        header.compressed_page_size = compressed;
        let header_start = out.len();
        meta::write_page_header(&mut (&mut *out, storage), &header)?;
        // The compressed size varint can change width, and page statistics are omitted.
        let Ok(written) = i64::try_from(out.len() - header_start) else {
            return Err(corrupt("rewritten page header size overflow"));
        };
        uncompressed = uncompressed.checked_add(written)
            .and_then(|n| n.checked_add(i64::from(header.uncompressed_page_size)))
            .ok_or_else(|| corrupt("uncompressed chunk size overflow"))?;
        let copied = with alloc = storage { out.try_extend_from_slice(body) };
        if copied.is_err() {
            return Err(ParquetError::TooLarge { column: crate::column_name(name), what: "recompressed page allocation refused" });
        }
    }
    // A real index page would have taken the unsupported-page branch above.
    if source.index_page_offset.is_some() {
        return Err(corrupt("an index page offset without an index page"));
    }
    if bytes_left != 0 || values_left != 0 {
        return Err(corrupt("pages fall short of declared chunk totals"));
    }
    Ok((data.ok_or_else(|| corrupt("a column chunk of no data page"))?, dictionary, uncompressed))
}

impl<B: AsRef<[u8]>, A: Allocator + Copy> Drop for Concat<'_, B, A> {
    fn drop(&mut self) {
        replace_linear(&mut self.out, cap::Vec::new()).drop_with_fn(&self.alloc, drop);
    }
}

impl<'i, B: AsRef<[u8]>, A: Allocator + Copy> Concat<'i, B, A> {
    /// The merge of `inputs` (at least one, all of the first one's schema). Its metadata is the
    /// first input's, but for `rows_key`, which says the rows the inputs' footers held. The
    /// output is handed out in pieces of at least `piece` bytes. Its pages are compressed as
    /// `compression` says: a chunk already so is copied as its bytes are, another has each page
    /// decompressed and compressed again (a merge of a build's uncompressed files into a cold
    /// one under zstd).
    pub fn new(
        inputs: &'i [Input<B, A>],
        rows_key: &'static str,
        piece: usize,
        compression: Compression,
        alloc: A,
    ) -> Result<Concat<'i, B, A>, Failed> {
        if inputs.is_empty() {
            return Err(Failed { input: None, doing: "starting a merge of no input", error: ParquetError::SchemaDiffers });
        }
        let storage = Erased::new(&alloc);
        let out = with alloc = storage.handle() { cap::Vec::try_from_slice(&MAGIC) };
        let Ok(out) = out else {
            return Err(Failed { input: None, doing: "starting a merge", error: ParquetError::TooLarge {
                column: crate::column_name(""), what: "merge output allocation refused",
            } });
        };
        Ok(Concat {
            inputs,
            compression,
            plain: Vec::new_in(alloc),
            packed: Vec::new_in(alloc),
            groups: Vec::new_in(alloc),
            alloc,
            rows_key,
            piece,
            out,
            handed: 0,
            at: (0, 0),
            rows: 0,
            progress: Progress::Reading,
        })
    }

    /// The next piece of the output's bytes, `None` once it was all handed out: at least the
    /// piece's bytes of row groups when there are that many left, and the footer with the last.
    /// The returned slice remains valid until the next mutable borrow.
    pub fn next(&mut self) -> Result<Option<&[u8]>, Failed> {
        match &self.progress {
            Progress::Done => return Ok(None),
            Progress::Failed(error) => return Err(error.clone()),
            Progress::Reading => {}
        }
        // A failed append can already have advanced the input cursor, counted
        // rows or moved groups into the footer. Never retry from that state.
        if let Err(error) = self.advance() {
            self.progress = Progress::Failed(error.clone());
            return Err(error);
        }
        Ok(Some(self.out.as_slice()))
    }

    fn advance(&mut self) -> Result<(), Failed> {
        if self.handed != 0 {
            self.out.clear();
        }
        let allocator = self.alloc;
        let storage = Erased::new(&allocator);
        while self.at.0 < self.inputs.len() {
            let (input_at, group_at) = self.at;
            let failed = |doing, error| Failed { input: Some(input_at), doing, error };
            let too_large = |what| failed("merging", ParquetError::TooLarge { column: crate::column_name(""), what });
            let handed = self.handed;
            let offset = |at: usize| {
                let absolute = handed.checked_add(at).ok_or_else(|| too_large("output offset overflow"))?;
                let Ok(offset) = i64::try_from(absolute) else {
                    return Err(too_large("output past i64::MAX"));
                };
                Ok(offset)
            };
            let input = self.inputs.get(input_at).ok_or_else(|| failed("reading an input", ParquetError::SchemaDiffers))?;
            if group_at == 0 {
                let first = self.inputs.first().ok_or_else(|| failed("reading the first input", ParquetError::SchemaDiffers))?;
                if input.meta.schema.as_slice() != first.meta.schema.as_slice() {
                    return Err(failed("checking the schema of the input", ParquetError::SchemaDiffers));
                }
                self.rows = self.rows.checked_add(input.meta.num_rows).ok_or_else(|| too_large("row count overflow"))?;
            }
            if group_at == input.meta.row_groups.len() {
                self.at = (input_at + 1, 0);
                continue;
            }
            let group = input.meta.row_groups.get(group_at)
                .ok_or_else(|| failed("reading a row group", ParquetError::SchemaDiffers))?;
            let bytes = input.bytes.as_ref().get(..input.data_end).ok_or_else(|| {
                failed("reading an input", ParquetError::Corrupt { column: crate::column_name(""), what: "input shortened after open" })
            })?;
            let mut columns = Vec::try_with_capacity_in(group.columns.len().min(1024), self.alloc)
                .map_err(|why| too_large(why.what()))?;
            let group_start = offset(self.out.len())?;
            let mut compressed = 0i64;
            let mut uncompressed = 0i64;
            for chunk in group.columns.iter() {
                let corrupt = |what| {
                    failed("copying a column chunk of the input", ParquetError::Corrupt { column: crate::column_name(""), what })
                };
                let Some(column) = chunk.local_meta() else {
                    return Err(corrupt("a column chunk in another file"));
                };
                let Ok(start) = column.start().narrow::<usize>() else {
                    return Err(corrupt("a chunk at a negative offset"));
                };
                let Ok(len) = column.total_compressed_size.narrow::<usize>() else {
                    return Err(corrupt("a chunk of negative size"));
                };
                let raw = start
                    .checked_add(len)
                    .and_then(|end| bytes.get(start..end))
                    .filter(|_| start >= MAGIC.len())
                    .ok_or_else(|| corrupt("a chunk past the input's data"))?;
                let new_start = offset(self.out.len())?;
                let source = column;
                let mut column = source.try_clone_in(self.alloc)
                    .map_err(|error| failed("copying column metadata", error))?;
                let base = column.start();
                let chunk_size = column.total_compressed_size;
                let relocate = |at: i64| {
                    let relative = at.checked_sub(base)
                        .filter(|it| *it >= 0 && *it < chunk_size)
                        .ok_or_else(|| corrupt("a page offset outside its column chunk"))?;
                    new_start.checked_add(relative).ok_or_else(|| too_large("page offset overflow"))
                };
                column.data_page_offset = relocate(column.data_page_offset)?;
                column.dictionary_page_offset = column.dictionary_page_offset.map(relocate).transpose()?;
                column.index_page_offset = column.index_page_offset.map(relocate).transpose()?;
                if column.codec == self.compression.codec() {
                    let copied = with alloc = storage.handle() { self.out.try_extend_from_slice(raw) };
                    if copied.is_err() {
                        return Err(too_large("merge output allocation refused"));
                    }
                } else {
                    let name = column.path.last().map_or("", |it| it.as_str());
                    let (data, dictionary, size) = recode(
                        name,
                        raw,
                        source,
                        self.compression,
                        &mut self.out,
                        storage.handle(),
                        (&mut self.plain, &mut self.packed),
                    )
                    .map_err(|error| failed("compressing a column chunk of the input", error))?;
                    column.data_page_offset = offset(data)?;
                    column.dictionary_page_offset = dictionary.map(offset).transpose()?;
                    column.index_page_offset = None;
                    column.codec = self.compression.codec();
                    column.total_uncompressed_size = size;
                    column.total_compressed_size = offset(self.out.len())? - new_start;
                }
                compressed = compressed.checked_add(column.total_compressed_size).ok_or_else(|| too_large("group size overflow"))?;
                uncompressed = uncompressed.checked_add(column.total_uncompressed_size).ok_or_else(|| too_large("group size overflow"))?;
                columns.try_push(ColumnChunk {
                    file_path: None,
                    file_offset: new_start,
                    meta: Some(column),
                }).map_err(|r| too_large(r.why.what()))?;
            }
            // The optional ordinal is omitted for groups beyond the signed i16 range.
            let ordinal = (self.groups.len() <= 32767).then(|| self.groups.len().truncate_to::<i16>());
            self.groups.try_push(RowGroup {
                columns,
                total_byte_size: uncompressed,
                num_rows: group.num_rows,
                file_offset: Some(group_start),
                total_compressed_size: group.total_compressed_size.map(|_| compressed),
                ordinal,
            }).map_err(|r| too_large(r.why.what()))?;
            self.at = (input_at, group_at + 1);
            if self.out.len() >= self.piece {
                return self.hand_out();
            }
        }
        self.footer()?;
        self.progress = Progress::Done;
        self.hand_out()
    }

    fn hand_out(&mut self) -> Result<(), Failed> {
        self.handed = self.handed.checked_add(self.out.len()).filter(|&n| i64::try_from(n).is_ok()).ok_or_else(|| Failed {
            input: None, doing: "ending an output piece",
            error: ParquetError::TooLarge { column: crate::column_name(""), what: "output offset overflow" },
        })?;
        Ok(())
    }

    fn footer(&mut self) -> Result<(), Failed> {
        let failed = |doing, error| Failed { input: None, doing, error };
        let first = &self.inputs.first().ok_or_else(|| failed("reading the first input", ParquetError::SchemaDiffers))?.meta;
        let alloc = self.alloc;
        let refused = |what| failed("copying the footer", ParquetError::TooLarge { column: crate::column_name(""), what });
        let mut key_value = Vec::try_with_capacity_in(first.key_value.len().min(1024) + 1, alloc)
            .map_err(|why| refused(why.what()))?;
        for kv in first.key_value.iter().filter(|it| it.key.as_str() != self.rows_key) {
            let copy = kv.try_clone_in(alloc).map_err(|error| failed("copying footer metadata", error))?;
            key_value.try_push(copy).map_err(|r| refused(r.why.what()))?;
        }
        let mut rows = String::try_with_capacity_in(20, alloc).map_err(|why| refused(why.what()))?;
        if write!(rows, "{}", self.rows).is_err() {
            return Err(failed("writing the merged rows' count", ParquetError::TooLarge { column: crate::column_name(""), what: "a count" }));
        }
        let key = String::try_from_str_in(self.rows_key, alloc).map_err(|why| refused(why.what()))?;
        key_value.try_push(KeyValue { key, value: Some(rows) }).map_err(|r| refused(r.why.what()))?;
        let storage = Erased::new(&alloc);
        let created_by = match &first.created_by {
            Some(creator) => {
                let copy = with alloc = storage.handle() { cap::String::try_from_str(creator.as_str()) };
                match copy {
                    Ok(name) => Some(name),
                    Err(why) => return Err(refused(why.what())),
                }
            }
            None => None,
        };
        let mut footer = FileMeta {
            alloc,
            version: first.version,
            schema: cap::Vec::new(),
            num_rows: self.rows,
            row_groups: core::mem::replace(&mut self.groups, Vec::new_in(alloc)),
            key_value,
            created_by,
            column_orders: first.column_orders,
        };
        with alloc = storage.handle() {
            for element in first.schema.iter() {
                let copy = element.try_clone_in(footer.alloc).map_err(|error| failed("copying a schema element", error))?;
                footer.schema.try_push(copy).map_err(|r| refused(r.why.what()))?;
            }
        }
        let start = self.out.len();
        meta::write_file_meta(&mut (&mut self.out, storage.handle()), &footer)
            .map_err(|error| failed("writing the merged footer", error))?;
        let Ok(len) = (self.out.len() - start).narrow::<u32>() else {
            return Err(failed("ending", ParquetError::TooLarge { column: crate::column_name(""), what: "a footer past 4 GiB" }));
        };
        with alloc = storage.handle() {
            if self.out.try_extend_from_slice(&len.to_le_bytes()).is_err()
                || self.out.try_extend_from_slice(&MAGIC).is_err()
            {
                return Err(failed("ending", ParquetError::TooLarge { column: crate::column_name(""), what: "merge trailer allocation refused" }));
            }
        }
        Ok(())
    }

    /// All remaining bytes, excluding pieces already handed out by `next`.
    pub fn all(mut self) -> Result<LinearGuard<cap::Vec<u8>, impl FnOnce(cap::Vec<u8>)>, Failed> {
        self.piece = usize::MAX;
        if self.next()?.is_none() {
            self.out.clear();
        }
        let alloc = self.alloc;
        let out = replace_linear(&mut self.out, cap::Vec::new());
        Ok(LinearGuard::new(out, move |bytes| bytes.drop_with_fn(&alloc, drop)))
    }
}

#[test]
fn recoding_rejects_inconsistent_source_totals_and_page_offsets() -> Result<(), ParquetError> {
    use blaze_columns::{Batch, Column, Field, Scalar, Type};
    use blaze_own::testing::TestHeap;

    let field = Field::new("x", Type::One(Scalar::I32), false);
    let column = Column::values([1i32, 2], TestHeap);
    let batch = Batch::try_new(Vec::from_iter_in([field], TestHeap), Vec::from_iter_in([column], TestHeap))
        .map_err(|error| ParquetError::Column { column: crate::column_name("x"), error })?;
    let options = crate::Options { encoding: crate::Encoding::Dictionary, page_rows: 1, ..crate::Options::DEFAULT };
    let bytes = crate::write(batch.fields(), core::slice::from_ref(&batch), &[], options, TestHeap)?;
    for (count, size, offset) in [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, 0)] {
        let mut input = Input::open(bytes.as_slice(), &TestHeap)?;
        let meta = input.meta.row_groups.first_mut()
            .and_then(|group| group.columns.first_mut())
            .and_then(|chunk| chunk.meta.as_mut())
            .ok_or(ParquetError::SchemaDiffers)?;
        meta.num_values += count;
        meta.total_uncompressed_size += size;
        meta.data_page_offset += offset;
        if (count, size, offset) == (0, 0, 0) {
            meta.index_page_offset = Some(meta.data_page_offset);
        }
        let inputs = [input];
        let merge = Concat::new(&inputs, "rows", 1, Compression::Lz4, TestHeap).map_err(|failure| failure.error)?;
        let result = merge.all();
        assert!(matches!(result, Err(Failed { error: ParquetError::Corrupt { .. }, .. })));
    }
    Ok(())
}
