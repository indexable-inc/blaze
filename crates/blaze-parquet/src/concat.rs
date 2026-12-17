//! A merge: Parquet files of one schema as one file, each row group's column chunks copied as
//! their bytes are (whatever their pages' encoding) with only the offsets moved in the new
//! footer, or, where a chunk is of another codec than the merge's, its pages recompressed.
//! Page indexes and bloom filters are not carried (this crate writes neither).

use core::{alloc::Allocator, fmt::Write};

use blaze_int::Int;
use blaze_own::{String, Vec};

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
pub struct Concat<B: AsRef<[u8]>, A: Allocator + Copy> {
    inputs: Vec<Input<B, A>, A>,
    alloc: A,
    /// The key of the merged rows' count: dropped from the first input's metadata and written
    /// with the merge's.
    rows_key: &'static str,
    /// How many bytes [`Concat::next`] gathers before handing them out.
    piece: usize,
    /// The output not yet handed out, and how many bytes were.
    out: Vec<u8, A>,
    handed: usize,
    groups: Vec<RowGroup<A>, A>,
    /// The input and its row group copied next.
    at: (usize, usize),
    /// The rows the inputs' footers said, so far.
    rows: i64,
    done: bool,
    /// The output's pages' codec, and a page's bytes as they are recompressed into it.
    compression: Compression,
    plain: Vec<u8, A>,
    packed: Vec<u8, A>,
}

/// The pages of the column chunk `raw` (of codec `codec`) appended to `out` in `to`, each page
/// decompressed and compressed again with its header's sizes rewritten (its encoding as it
/// was); the new data and dictionary offsets and uncompressed size including headers.
fn recode<A: Allocator + Copy>(
    name: &str,
    raw: &[u8],
    codec: i32,
    to: Compression,
    out: &mut Vec<u8, A>,
    (plain, packed): (&mut Vec<u8, A>, &mut Vec<u8, A>),
) -> Result<(usize, Option<usize>, i64), ParquetError> {
    let corrupt = |what| ParquetError::Corrupt { column: crate::column_name(name), what };
    let mut at = 0;
    let (mut data, mut dictionary) = (None, None);
    let mut uncompressed = 0i64;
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
        at = end;
        let Ok(size) = header.uncompressed_page_size.narrow::<usize>() else {
            return Err(corrupt("a page of negative size"));
        };
        plain.clear();
        let body: &[u8] = if compress::decompress(name, codec, stored, size, plain)? { plain } else { stored };
        packed.clear();
        let body: &[u8] = if to.compress(body, packed)? { packed } else { body };
        let Ok(compressed) = body.len().narrow::<i32>() else {
            return Err(ParquetError::TooLarge { column: crate::column_name(name), what: "a page past 2 GiB" });
        };
        header.compressed_page_size = compressed;
        if header.ty == meta::page::DICTIONARY_PAGE {
            if dictionary.is_some() || data.is_some() {
                return Err(corrupt("a duplicate or misplaced dictionary page"));
            }
            dictionary = Some(out.len());
        } else {
            data.get_or_insert(out.len());
        }
        let header_start = out.len();
        meta::write_page_header(out, &header, None);
        // The compressed size varint can change width, and page statistics are omitted.
        uncompressed = uncompressed.checked_add(i64::from_ne_bytes((out.len() - header_start).widen_to::<u64>().to_ne_bytes()))
            .and_then(|n| n.checked_add(i64::from(header.uncompressed_page_size)))
            .ok_or_else(|| corrupt("uncompressed chunk size overflow"))?;
        out.extend_from_slice(body);
    }
    Ok((data.ok_or_else(|| corrupt("a column chunk of no data page"))?, dictionary, uncompressed))
}

impl<B: AsRef<[u8]>, A: Allocator + Copy> Concat<B, A> {
    /// The merge of `inputs` (at least one, all of the first one's schema). Its metadata is the
    /// first input's, but for `rows_key`, which says the rows the inputs' footers held. The
    /// output is handed out in pieces of at least `piece` bytes. Its pages are compressed as
    /// `compression` says: a chunk already so is copied as its bytes are, another has each page
    /// decompressed and compressed again (a merge of a build's uncompressed files into a cold
    /// one under zstd).
    pub fn new(
        inputs: Vec<Input<B, A>, A>,
        rows_key: &'static str,
        piece: usize,
        compression: Compression,
        alloc: A,
    ) -> Result<Concat<B, A>, Failed> {
        if inputs.is_empty() {
            return Err(Failed { input: None, doing: "starting a merge of no input", error: ParquetError::SchemaDiffers });
        }
        let mut out = Vec::with_capacity_in(piece.clamp(4, 1 << 20), alloc);
        out.extend_from_slice(&MAGIC);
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
            done: false,
        })
    }

    /// The next piece of the output's bytes, `None` once it was all handed out: at least the
    /// piece's bytes of row groups when there are that many left, and the footer with the last.
    pub fn next(&mut self) -> Result<Option<Vec<u8, A>>, Failed> {
        if self.done {
            return Ok(None);
        }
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
            let mut columns = Vec::with_capacity_in(group.columns.len().min(1024), self.alloc);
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
                let mut column = column.clone_in(self.alloc);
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
                    self.out.extend_from_slice(raw);
                } else {
                    let name = column.path.last().map_or("", |it| it.as_str());
                    let (data, dictionary, size) = recode(
                        name,
                        raw,
                        column.codec,
                        self.compression,
                        &mut self.out,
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
                columns.push(ColumnChunk {
                    file_path: None,
                    file_offset: new_start,
                    meta: Some(column),
                });
            }
            // The optional ordinal is omitted for groups beyond the signed i16 range.
            let ordinal = (self.groups.len() <= 32767).then(|| self.groups.len().truncate_to::<i16>());
            self.groups.push(RowGroup {
                columns,
                total_byte_size: uncompressed,
                num_rows: group.num_rows,
                file_offset: Some(group_start),
                total_compressed_size: group.total_compressed_size.map(|_| compressed),
                ordinal,
            });
            self.at = (input_at, group_at + 1);
            if self.out.len() >= self.piece {
                return self.hand_out().map(Some);
            }
        }
        self.footer()?;
        self.done = true;
        self.hand_out().map(Some)
    }

    fn hand_out(&mut self) -> Result<Vec<u8, A>, Failed> {
        self.handed = self.handed.checked_add(self.out.len()).ok_or_else(|| Failed {
            input: None, doing: "ending an output piece",
            error: ParquetError::TooLarge { column: crate::column_name(""), what: "output offset overflow" },
        })?;
        Ok(core::mem::replace(&mut self.out, Vec::new_in(self.alloc)))
    }

    fn footer(&mut self) -> Result<(), Failed> {
        let failed = |doing, error| Failed { input: None, doing, error };
        let first = &self.inputs.first().ok_or_else(|| failed("reading the first input", ParquetError::SchemaDiffers))?.meta;
        let alloc = self.alloc;
        let mut key_value = Vec::with_capacity_in(first.key_value.len().min(1024) + 1, alloc);
        for kv in first.key_value.iter().filter(|it| it.key.as_str() != self.rows_key) {
            key_value.push(kv.clone_in(alloc));
        }
        let mut rows = String::new_in(alloc);
        if write!(rows, "{}", self.rows).is_err() {
            return Err(failed("writing the merged rows' count", ParquetError::TooLarge { column: crate::column_name(""), what: "a count" }));
        }
        key_value.push(KeyValue { key: String::from_str_in(self.rows_key, alloc), value: Some(rows) });
        let footer = FileMeta {
            version: first.version,
            schema: Vec::from_iter_in(first.schema.iter().cloned(), alloc),
            num_rows: self.rows,
            row_groups: core::mem::replace(&mut self.groups, Vec::new_in(alloc)),
            key_value,
            created_by: first.created_by.as_ref().map(|s| s.clone_in(alloc)),
            column_orders: first.column_orders,
        };
        let start = self.out.len();
        meta::write_file_meta(&mut self.out, &footer);
        let Ok(len) = (self.out.len() - start).narrow::<u32>() else {
            return Err(failed("ending", ParquetError::TooLarge { column: crate::column_name(""), what: "a footer past 4 GiB" }));
        };
        self.out.extend_from_slice(&len.to_le_bytes());
        self.out.extend_from_slice(&MAGIC);
        Ok(())
    }

    /// The whole output at once: for a caller that writes it in one write.
    pub fn all(mut self) -> Result<Vec<u8, A>, Failed> {
        let mut out = Vec::new_in(self.alloc);
        while let Some(piece) = self.next()? {
            out.extend_from_slice(&piece);
        }
        Ok(out)
    }
}
