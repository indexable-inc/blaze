//! Macro expansions as their own records, keyed by content (runtime.md, plan row B3; "The end
//! state" 4: "expansions as their own records by content").
//!
//! A crate's `CrateScope` record held every text its macro calls made, with their origins, in
//! one section: 48 MB of the core library's 83 MB. Resolving names does not read that text once
//! the expansion is outlined and its items declared; only a body a macro wrote, or a read of
//! such an item's text, does, and for a dependency whose bodies are never checked almost none
//! is. So the text leaves the crate's record:
//!
//! - An EXPANSION RECORD ([`ExpansionRecord`]) holds one expansion's text and the COLUMN of its
//!   origins (each rendered token's place in the text and where it came from, input tokens by
//!   index: blaze-expand origin_column.rs), under the digest of its own bytes ([`record_key`]).
//!   Both are functions of the expansion alone (the macro's definition, the call's input tokens,
//!   their marks and edition), never of where the call stands (rules 21, 25, 71), so two calls of
//!   equal input (`impl_int!` for one type in two places, `debug_assert!` with equal tokens)
//!   make one record. The key is the record's content, not its inputs: the record is never
//!   looked up before the expansion is made (the names task expands, then files it), and the
//!   cell a reader of the text records is `NameCell::Expansion`, whose digest covers the items
//!   row's text id and the directory row's record key (names_cells.rs `expansion_digest`): the
//!   text and the column the record holds, so a reader is entered when either moves.
//! - The crate's DIRECTORY ([`Directory`]), the section the texts were in, holds a row a call:
//!   its key, its record's key, the text's length, the column's length and the CALL PART of its
//!   origins (the calling text, the entry, where the input starts, the macro's path: blaze-scope
//!   expansion_origins.rs, everything before the column). The items the expansion declared are
//!   the items record's rows already; the directory adds none.
//!
//! Form of a record ([`RECORD_FORM`]), little-endian: the form u32, the text's length u32, the
//! column's length u32, flags u32, then the payload. The raw payload holds the text, zeros to a
//! multiple of 4, then the column. Positions in the column are relative to the text (rule 71).
//!
//! Form of the directory ([`DIRECTORY_FORM`] 5: blaze-cli
//! names/expansion_texts.rs), little-endian, 16-aligned as a section: the count u32, the form
//! u32, the count of distinct records u32, a zero u32; then sorted 32-byte record keys and
//! `count` rows of [`DIRECTORY_ROW`] bytes sorted by call key (call key 32, record key index
//! u32, text length u32, column length u32, the
//! call part's start u32 from the blob's start and its length u32: 0 when the text keeps no
//! origins); then the blob, the call parts in row order. A function of the crate's expansions
//! only. Sans-IO: the caller puts the records and reads them back.
#![blaze::sans_io]

use blaze_id::{ContentId, ItemKey};
use blaze_ids::{Domain, Hasher};
use blaze_own::blaze_int::idx;
use blaze_own::{Alloc, Arena};
use blaze_own::cap::Vec;
use crate::guarded::{GuardedVec, guard};

use crate::expansion_origins::{OriginsError, OriginsView};
use crate::names_record::{find_row, key_at, unordered_key};
use crate::resolve::CrateNames;

/// The domain an expansion record's key is the digest of its bytes in. Its number moves with
/// [`RECORD_FORM`].
pub const RECORD_DOMAIN: &str = "blaze-scope expansion record 3";
static RECORDS: Domain = Domain::new(RECORD_DOMAIN);
static DEDUP: Domain = Domain::new("blaze-scope expansion dedup 3");

/// An expansion record's form (form 2 adds optional RFC 8878 zstd compression of the payload;
/// form 3 widens `OriginColumn` `TextMark` rows from 76 to 84 bytes with `hygiene: u64`).
pub const RECORD_FORM: u32 = 3;
/// An expansion record's head: form, text length, column length, flags (`0` raw, `1` zstd, `2` delta-columnar + zstd).
pub const RECORD_HEAD: usize = 16;
const FLAG_RAW: u32 = 0;
const FLAG_ZSTD: u32 = 1;
const FLAG_ZSTD_COL: u32 = 2;
/// Payloads shorter than this stay raw (below zstd's frame header break-even).
const COMPRESS_MIN: usize = 128;

const COL_HEAD: usize = 8;
const COL_MARK: usize = blaze_expand::origin_column::MARK;
const COL_ROW: usize = blaze_expand::origin_column::ROW;

fn zigzag_enc(v: u32) -> u32 {
    (v << 1) ^ 0u32.wrapping_sub(v >> 31)
}

fn zigzag_dec(v: u32) -> u32 {
    (v >> 1) ^ (0u32.wrapping_sub(v & 1))
}

// Match blaze_leb128's one-byte and wide-store paths for the capability buffer.
#[inline]
fn append_delta(out: &mut Vec<u8>, value: u32) -> Result<(), blaze_own::AllocFailure> using alloc: Alloc<'_> {
    if value < 128 {
        return out.try_push(value.to_le_bytes()[0]).map_err(|err| err.why);
    }
    let (bytes, len) = blaze_leb128::encode_u64(u64::from(value));
    let start = out.len();
    if out.capacity() - start >= 8 {
        out.extend_from_slice(&bytes[..8]);
        out.truncate(start + len);
    } else {
        out.try_extend_from_slice(&bytes[..len])?;
    }
    Ok(())
}

/// Losslessly transforms an `OriginColumn` (`[head | marks | 20 B rows]`) into `[head | marks |
/// 5 transposed delta+zigzag+varint streams]` (`d_start`, `len`, `tag`, `d_value`, `d_mark`) so
/// monotonic token positions and constant mark runs crush 10–15× under zstd. Returns `Ok(false)` if
/// `column` is empty or does not have standard `OriginColumn` geometry (falls back to `FLAG_ZSTD`).
fn try_encode_col_delta(column: &[u8], out: &mut Vec<u8>) -> Result<bool, blaze_own::AllocFailure> using alloc: Alloc<'_> {
    if column.len() < COL_HEAD {
        return Ok(false);
    }
    let row_count = usize::try_from(u32_at(column, 0)).unwrap_or(usize::MAX);
    let mark_count = usize::try_from(u32_at(column, 4)).unwrap_or(usize::MAX);
    if row_count == 0 {
        return Ok(false);
    }
    let Some(marks_end) = mark_count.checked_mul(COL_MARK).and_then(|n| n.checked_add(COL_HEAD)) else {
        return Ok(false);
    };
    let Some(want) = row_count.checked_mul(COL_ROW).and_then(|n| n.checked_add(marks_end)) else {
        return Ok(false);
    };
    if want != column.len() {
        return Ok(false);
    }
    // Four varints (five bytes each) and a tag per row. Keep the raw
    // encoding when the transformed buffer could exceed a slice.
    let limit = row_count.checked_mul(21).and_then(|bytes| bytes.checked_add(marks_end))
        .and_then(|bytes| bytes.checked_add(out.len()));
    if limit.map_or(true, |bytes| isize::try_from(bytes).is_err()) {
        return Ok(false);
    }
    let (Some(head), Some(rows)) = (column.get(..marks_end), column.get(marks_end..)) else {
        return Ok(false);
    };
    // Verify all tags fit in u8 before committing to the transform.
    for chunk in rows.chunks_exact(COL_ROW) {
        if u32_at(chunk, 8) > u32::from(u8::MAX) {
            return Ok(false);
        }
    }
    out.try_extend_from_slice(head)?;
    // Stream 1: d_start = start - prev_end (zigzag varint).
    let mut prev_end = 0u32;
    for chunk in rows.chunks_exact(COL_ROW) {
        let start = u32_at(chunk, 0);
        let end = u32_at(chunk, 4);
        append_delta(out, zigzag_enc(start.wrapping_sub(prev_end)))?;
        prev_end = end;
    }
    // Stream 2: len = end - start (zigzag varint).
    for chunk in rows.chunks_exact(COL_ROW) {
        let start = u32_at(chunk, 0);
        let end = u32_at(chunk, 4);
        append_delta(out, zigzag_enc(end.wrapping_sub(start)))?;
    }
    // Stream 3: tag (1 byte per token).
    for chunk in rows.chunks_exact(COL_ROW) {
        out.try_push(u32_at(chunk, 8).to_le_bytes()[0]).map_err(|err| err.why)?;
    }
    // Stream 4: d_value = value - prev_value (zigzag varint).
    let mut prev_val = 0u32;
    for chunk in rows.chunks_exact(COL_ROW) {
        let val = u32_at(chunk, 12);
        append_delta(out, zigzag_enc(val.wrapping_sub(prev_val)))?;
        prev_val = val;
    }
    // Stream 5: d_mark = mark - prev_mark (zigzag varint).
    let mut prev_mark = blaze_expand::origin_column::NO_MARK;
    for chunk in rows.chunks_exact(COL_ROW) {
        let mark = u32_at(chunk, 16);
        append_delta(out, zigzag_enc(mark.wrapping_sub(prev_mark)))?;
        prev_mark = mark;
    }
    Ok(true)
}

/// Exact inverse of [`try_encode_col_delta`]: reconstructs canonical `OriginColumn` bytes.
fn decode_col_delta<'s>(src: &[u8], want_col_len: usize, scratch: ScratchBump<'s>) -> Result<&'s [u8], ExpansionRecordsError> {
    let short = || ExpansionRecordsError::Short { what: "an expansion record", len: src.len(), want: want_col_len };
    if src.len() < COL_HEAD {
        return Err(short());
    }
    let row_count = usize::try_from(u32_at(src, 0)).unwrap_or(usize::MAX);
    let mark_count = usize::try_from(u32_at(src, 4)).unwrap_or(usize::MAX);
    let marks_end = mark_count.checked_mul(COL_MARK).and_then(|n| n.checked_add(COL_HEAD)).ok_or_else(short)?;
    let expected = row_count.checked_mul(COL_ROW).and_then(|n| n.checked_add(marks_end)).ok_or_else(short)?;
    // Each row needs at least four varints and one tag. Check before allocating from the header.
    if expected != want_col_len || src.len() < marks_end || row_count > (src.len() - marks_end) / 5 {
        return Err(short());
    }
    let arena = Arena::of(scratch.0);
    let dst = arena.try_put_iter((0..want_col_len).map(|_| 0u8))
        .map_err(|err| ExpansionRecordsError::Zstd(blaze_zstd::ZstdError::Alloc(err)))?;
    if let (Some(head_src), Some(head_dst)) = (src.get(..marks_end), dst.get_mut(..marks_end)) {
        head_dst.copy_from_slice(head_src);
    } else {
        return Err(short());
    }
    let mut at = marks_end;
    let read_delta = |cursor: &mut usize| {
        let start = *cursor;
        blaze_leb128::read_u32(src, cursor)
            .map(zigzag_dec)
            .map_err(|error| ExpansionRecordsError::Delta { at: start, error })
    };
    let Some(rows_dst) = dst.get_mut(marks_end..) else {
        return Err(short());
    };
    // Stream 1: d_start (store raw delta temporarily in word 0, finish after reading len in stream 2).
    for chunk in rows_dst.chunks_exact_mut(COL_ROW) {
        let d_start = read_delta(&mut at)?;
        if let Some(slot) = chunk.get_mut(0..4) {
            slot.copy_from_slice(&d_start.to_le_bytes());
        }
    }
    // Stream 2: len -> reconstruct absolute start & end.
    let mut prev_end = 0u32;
    for chunk in rows_dst.chunks_exact_mut(COL_ROW) {
        let d_start = u32_at(chunk, 0);
        let len = read_delta(&mut at)?;
        let start = prev_end.wrapping_add(d_start);
        let end = start.wrapping_add(len);
        if let Some(slot) = chunk.get_mut(0..4) {
            slot.copy_from_slice(&start.to_le_bytes());
        }
        if let Some(slot) = chunk.get_mut(4..8) {
            slot.copy_from_slice(&end.to_le_bytes());
        }
        prev_end = end;
    }
    // Stream 3: tag.
    for chunk in rows_dst.chunks_exact_mut(COL_ROW) {
        let tag = u32::from(*src.get(at).ok_or_else(short)?);
        at += 1;
        if let Some(slot) = chunk.get_mut(8..12) {
            slot.copy_from_slice(&tag.to_le_bytes());
        }
    }
    // Stream 4: d_value.
    let mut prev_val = 0u32;
    for chunk in rows_dst.chunks_exact_mut(COL_ROW) {
        let dv = read_delta(&mut at)?;
        let val = prev_val.wrapping_add(dv);
        if let Some(slot) = chunk.get_mut(12..16) {
            slot.copy_from_slice(&val.to_le_bytes());
        }
        prev_val = val;
    }
    // Stream 5: d_mark.
    let mut prev_mark = blaze_expand::origin_column::NO_MARK;
    for chunk in rows_dst.chunks_exact_mut(COL_ROW) {
        let dm = read_delta(&mut at)?;
        let mark = prev_mark.wrapping_add(dm);
        if let Some(slot) = chunk.get_mut(16..20) {
            slot.copy_from_slice(&mark.to_le_bytes());
        }
        prev_mark = mark;
    }
    if at != src.len() {
        return Err(short());
    }
    Ok(dst)
}

/// The directory's form: 5 deduplicates `record_keys` into a table right after the header and
/// stores a `u32` index per row (`DIRECTORY_ROW` 80 → 52 B), refusing older forms cleanly (rule 26).
pub const DIRECTORY_FORM: u32 = 5;
pub(crate) const DIRECTORY_HEAD: usize = 16;
/// One directory row: call key (32), record key index (4), text length (4), column length (4),
/// call part's start (4) and length (4).
pub const DIRECTORY_ROW: usize = 32 + 4 + 4 * 4;

/// Why expansion records or a directory could not be written or read (rule: blaze-scope
/// expansion_records.rs).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExpansionRecordsError {
    /// More than a u32 can count or place (`what`: the calls, a text, a column, the blob).
    TooBig { what: &'static str, bytes: usize },
    /// A call's origins do not cut into a call part and a column: a writer's bug.
    Origins { call: ItemKey, error: OriginsError },
    /// Two expansions of one record key with other bytes (rule 21: the fix is the key).
    TwoValues { key: ContentId, first: ItemKey, second: ItemKey },
    /// A length or count disagrees with the required size.
    Short { what: &'static str, len: usize, want: usize },
    /// Another form than this reader's: the record is rebuilt (rule 26), never migrated.
    OldForm { what: &'static str, found: u32 },
    /// A directory key repeats or precedes the previous key.
    OutOfOrder { what: &'static str, row: usize },
    /// A row names no record in the key table.
    RecordIndex { call: ItemKey, index: u32, records: u32 },
    /// A row's call part is not packed in row order inside the blob.
    Range { call: ItemKey, start: u32, len: u32 },
    /// A record's text is not UTF-8 (a writer's bug or a damaged record).
    Utf8(core::str::Utf8Error),
    /// An invalid variable-length integer in the delta-encoded origin column.
    Delta { at: usize, error: blaze_leb128::LebError },
    /// A record whose text or column is not as long as the directory's row says: the record
    /// served for `call` is not the one its row names.
    NotItsRecord { call: ItemKey, key: ContentId },
    /// No record for the call's row: what a reader names instead of expanding again (rule 3).
    Missing { call: ItemKey, key: ContentId },
    /// An unknown payload flag in the expansion record head.
    BadFlags { found: u32 },
    /// Zstandard compression or decompression failed on an expansion record payload.
    Zstd(blaze_zstd::ZstdError),
}

impl core::fmt::Display for ExpansionRecordsError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        const RULE: &str = "(rule: blaze-scope expansion_records.rs)";
        match self {
            ExpansionRecordsError::TooBig { what, bytes } => write!(f, "{what} of {bytes} do not fit a u32 {RULE}"),
            ExpansionRecordsError::Origins { call, error } => write!(f, "the origins of macro call {call:?} do not cut into a call part and a column: {error} {RULE}"),
            ExpansionRecordsError::TwoValues { key, first, second } => {
                write!(f, "macro calls {first:?} and {second:?} made other expansions under one record key {key:?} {RULE}")
            }
            ExpansionRecordsError::Short { what, len, want } => write!(f, "{what} has length {len}, expected {want} {RULE}"),
            ExpansionRecordsError::OldForm { what, found } => write!(f, "{what} of form {found}: the crate's record is rebuilt (rule 26) {RULE}"),
            ExpansionRecordsError::OutOfOrder { what, row } => write!(f, "{what} are not strictly increasing at row {row} {RULE}"),
            ExpansionRecordsError::RecordIndex { call, index, records } => write!(f, "macro call {call:?} names record index {index} outside {records} records {RULE}"),
            ExpansionRecordsError::Range { call, start, len } => write!(f, "the call part of macro call {call:?} at {start}+{len} is not packed in its directory {RULE}"),
            ExpansionRecordsError::Utf8(error) => write!(f, "an expansion record's text is not UTF-8: {error} {RULE}"),
            ExpansionRecordsError::Delta { at, error } => write!(f, "expansion origin delta at byte {at}: {error} {RULE}"),
            ExpansionRecordsError::NotItsRecord { call, key } => write!(f, "the expansion record {key:?} served for macro call {call:?} is not the one its directory row names {RULE}"),
            ExpansionRecordsError::Missing { call, key } => write!(f, "the store holds no expansion record {key:?} for macro call {call:?} {RULE}"),
            ExpansionRecordsError::BadFlags { found } => write!(f, "an expansion record has unknown flags {found} {RULE}"),
            ExpansionRecordsError::Zstd(error) => write!(f, "an expansion record's zstd codec failed: {error} {RULE}"),
        }
    }
}

fn u32_at(bytes: &[u8], at: usize) -> u32 {
    let mut word = [0u8; 4];
    word.copy_from_slice(&bytes[at..at + 4]);
    u32::from_le_bytes(word)
}

fn padding(n: usize) -> &'static [u8] {
    match n % 4 {
        0 => &[],
        1 => &[0, 0, 0],
        2 => &[0, 0],
        _ => &[0],
    }
}

fn pad4(n: usize) -> usize {
    n.saturating_add(padding(n).len())
}

fn fits(n: usize, what: &'static str) -> Result<u32, ExpansionRecordsError> {
    u32::try_from(n).map_err(|_| ExpansionRecordsError::TooBig { what, bytes: n })
}

/// The head of the record of `text` with `column` and `flags`.
fn head_with_flags(text: &str, column: &[u8], flags: u32) -> Result<[u8; RECORD_HEAD], ExpansionRecordsError> {
    let mut head = [0u8; RECORD_HEAD];
    head[..4].copy_from_slice(&RECORD_FORM.to_le_bytes());
    head[4..8].copy_from_slice(&fits(text.len(), "an expansion's text")?.to_le_bytes());
    head[8..12].copy_from_slice(&fits(column.len(), "an expansion's column")?.to_le_bytes());
    head[12..16].copy_from_slice(&flags.to_le_bytes());
    Ok(head)
}

/// The canonical uncompressed dedup key of `(text, column)` in [`DEDUP`], hashed from its parts,
/// never joined; equal to `ContentId::of_domain(&DEDUP, raw_bytes)`.
pub fn key_of(text: &str, column: &[u8]) -> Result<ContentId, ExpansionRecordsError> {
    let head = head_with_flags(text, column, FLAG_RAW)?;
    let mut h = Hasher::of(&DEDUP);
    h.update(&head).update(text.as_bytes()).update(padding(text.len())).update(column);
    Ok(h.finish())
}

/// The key of the record `bytes`: the digest of its exact stored bytes.
pub fn record_key(bytes: &[u8]) -> ContentId {
    ContentId::of_domain(&RECORDS, bytes)
}

/// A scoped frame for decoder work, reclaimed when the read finishes.
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct ScratchBump<'s>(blaze_own::Bump<'s>);

impl<'s> ScratchBump<'s> {
    pub fn from_scoped(bump: blaze_own::Bump<'s>) -> Self {
        Self(bump)
    }

    pub fn alloc(&self) -> Alloc<'s> {
        self.0.alloc()
    }

    /// Called only after `open_raw` has validated the compressed record header.
    fn decode(self, bytes: &[u8]) -> Result<ExpansionRecord<'s>, ExpansionRecordsError> {
        let payload = bytes.get(RECORD_HEAD..).ok_or(ExpansionRecordsError::Short {
            what: "an expansion record", len: bytes.len(), want: RECORD_HEAD,
        })?;
        let text_len = usize::try_from(u32_at(bytes, 4)).unwrap_or(usize::MAX);
        let column_len = usize::try_from(u32_at(bytes, 8)).unwrap_or(usize::MAX);
        let delta = u32_at(bytes, 12) == FLAG_ZSTD_COL;
        let want = pad4(text_len).saturating_add(column_len);
        // Delta-varints take at most ~1.25x the raw column even on pathological inputs.
        let limits = blaze_zstd::ZstdLimits {
            most_output_bytes: if delta { want.saturating_add(column_len / 2).saturating_add(64) } else { want },
            most_window_bytes: 8 << 20,
            most_frames: 4,
        };
        let decoded = blaze_zstd::decompress_in(payload, limits, self.0).map_err(ExpansionRecordsError::Zstd)?;
        if !delta && decoded.len() != want {
            return Err(ExpansionRecordsError::Short { what: "an expansion record", len: decoded.len(), want });
        }
        let mut record = ExpansionRecord::from_payload(decoded.into_bump_slice(), text_len)?;
        if delta {
            // Borrow the text directly from the decoded stream. Only the column needs rebuilding.
            record.column = decode_col_delta(record.column, column_len, self)?;
        }
        Ok(record)
    }
}

/// Storage for data shared across all reads in a heads or bodies stretch.
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct StretchBump<'n>(blaze_own::Bump<'n>);

impl<'n> StretchBump<'n> {
    pub fn from_stretch(bump: blaze_own::Bump<'n>) -> Self {
        Self(bump)
    }

    pub fn alloc(&self) -> Alloc<'n> {
        self.0.alloc()
    }

    pub fn copy_str(&self, s: &str) -> &'n str {
        self.0.alloc_str(s)
    }

    pub fn copy_bytes(&self, bytes: &[u8]) -> &'n [u8] {
        self.0.alloc_slice_copy(bytes)
    }

    pub fn retain_expansion(&self, rec: ExpansionRecord<'_>) -> ExpansionRecord<'n> {
        ExpansionRecord { text: self.copy_str(rec.text), column: self.copy_bytes(rec.column) }
    }

    /// Only for retained AST, item and table allocations. Never use for decoder scratch.
    pub fn retained_bump(self) -> blaze_own::Bump<'n> {
        self.0
    }
}

/// Result of opening a record without a decoder or allocator.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OpenedExpansion<'s> {
    Raw(ExpansionRecord<'s>),
    NeedsDecode,
}

/// One expansion record, read where it lies (raw) or decompressed into the reader's frame.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ExpansionRecord<'s> {
    pub text: &'s str,
    /// The origin column (blaze-expand `OriginsRef::open`'s form); empty when the text keeps no
    /// origins.
    pub column: &'s [u8],
}

impl<'s> ExpansionRecord<'s> {
    /// Whether opening this payload needs decoder storage. Raw records borrow the snapshot
    /// directly. In either case `open_in` validates the complete header and payload.
    pub fn needs_decode(bytes: &[u8]) -> bool {
        bytes.len() >= RECORD_HEAD && matches!(u32_at(bytes, 12), FLAG_ZSTD | FLAG_ZSTD_COL)
    }

    /// Writes the raw (uncompressed, `FLAG_RAW`) record of `text` with `column` to `out`.
    pub fn write_raw(text: &str, column: &[u8], out: &mut Vec<u8>) -> Result<(), ExpansionRecordsError> using alloc: Alloc<'_> {
        let head = head_with_flags(text, column, FLAG_RAW)?;
        let padded = pad4(text.len());
        let additional = RECORD_HEAD.checked_add(padded).and_then(|n| n.checked_add(column.len()))
            .ok_or(ExpansionRecordsError::TooBig { what: "an expansion record", bytes: usize::MAX })?;
        out.try_reserve(additional).map_err(|err| ExpansionRecordsError::Zstd(blaze_zstd::ZstdError::Alloc(err)))?;
        out.extend_from_slice(&head);
        out.extend_from_slice(text.as_bytes());
        out.extend_from_slice(padding(text.len()));
        out.extend_from_slice(column);
        Ok(())
    }

    /// Writes the record of `text` with `column` to `out`, compressing `[text | pad4 | column]`
    /// with `encoder` when it saves bytes (deterministic function of `text` and `column`, rule 25).
    fn write_with_encoder<'a>(
        text: &str,
        column: &[u8],
        encoder: &mut blaze_zstd::ZstdEncoder<Alloc<'a>>,
        raw_buf: &mut Vec<u8>,
        comp_buf: &mut Vec<u8>,
        out: &mut Vec<u8>,
    ) -> Result<(), ExpansionRecordsError> using alloc: Alloc<'_> {
        fits(text.len(), "an expansion's text")?;
        fits(column.len(), "an expansion's column")?;
        let padded = pad4(text.len());
        let raw_len = padded.checked_add(column.len())
            .ok_or(ExpansionRecordsError::TooBig { what: "an expansion payload", bytes: usize::MAX })?;
        if raw_len >= COMPRESS_MIN {
            raw_buf.clear();
            raw_buf.try_reserve(raw_len).map_err(|err| ExpansionRecordsError::Zstd(blaze_zstd::ZstdError::Alloc(err)))?;
            raw_buf.extend_from_slice(text.as_bytes());
            raw_buf.extend_from_slice(padding(text.len()));
            let col_transformed = try_encode_col_delta(column, raw_buf)
                .map_err(|err| ExpansionRecordsError::Zstd(blaze_zstd::ZstdError::Alloc(err)))?;
            if !col_transformed {
                raw_buf.extend_from_slice(column);
            }
            comp_buf.clear();
            encoder
                .compress_to(raw_buf.as_slice(), blaze_zstd::CompressOpts::FAST, |bytes| {
                    with alloc = alloc { comp_buf.try_extend_from_slice(bytes) }
                })
                .map_err(ExpansionRecordsError::Zstd)?;
            if comp_buf.len() < raw_len {
                let flag = if col_transformed { FLAG_ZSTD_COL } else { FLAG_ZSTD };
                let head = head_with_flags(text, column, flag)?;
                out.try_reserve(RECORD_HEAD + comp_buf.len())
                    .map_err(|err| ExpansionRecordsError::Zstd(blaze_zstd::ZstdError::Alloc(err)))?;
                out.extend_from_slice(&head);
                out.extend_from_slice(comp_buf.as_slice());
                return Ok(());
            }
        }
        Self::write_raw(text, column, out)
    }

    /// The record of `text` with `column`, appended to `out` (zstd-compressed when smaller).
    pub fn write(text: &str, column: &[u8], out: &mut Vec<u8>) -> Result<(), ExpansionRecordsError> using alloc: Alloc<'_> {
        let mut encoder = blaze_zstd::ZstdEncoder::try_new_in(alloc).map_err(ExpansionRecordsError::Zstd)?;
        let mut raw_buf = guard(Vec::new(), alloc);
        let mut comp_buf = guard(Vec::new(), alloc);
        Self::write_with_encoder(text, column, &mut encoder, &mut raw_buf.0, &mut comp_buf.0, out)
    }

    /// Open a raw payload in place. Compressed records need a scoped decoder.
    pub fn open_raw(bytes: &'s [u8]) -> Result<OpenedExpansion<'s>, ExpansionRecordsError> {
        if bytes.len() < RECORD_HEAD {
            return Err(ExpansionRecordsError::Short { what: "an expansion record", len: bytes.len(), want: RECORD_HEAD });
        }
        let found = u32_at(bytes, 0);
        if found != RECORD_FORM {
            return Err(ExpansionRecordsError::OldForm { what: "an expansion record", found });
        }
        match u32_at(bytes, 12) {
            FLAG_RAW => {
                let text_len = usize::try_from(u32_at(bytes, 4)).unwrap_or(usize::MAX);
                let column_len = usize::try_from(u32_at(bytes, 8)).unwrap_or(usize::MAX);
                let want = RECORD_HEAD.saturating_add(pad4(text_len)).saturating_add(column_len);
                if bytes.len() != want {
                    return Err(ExpansionRecordsError::Short { what: "an expansion record", len: bytes.len(), want });
                }
                let payload = bytes.get(RECORD_HEAD..).ok_or(ExpansionRecordsError::Short {
                    what: "an expansion record", len: bytes.len(), want,
                })?;
                Self::from_payload(payload, text_len).map(OpenedExpansion::Raw)
            }
            FLAG_ZSTD | FLAG_ZSTD_COL => Ok(OpenedExpansion::NeedsDecode),
            found => Err(ExpansionRecordsError::BadFlags { found }),
        }
    }

    fn from_payload(payload: &'s [u8], text_len: usize) -> Result<Self, ExpansionRecordsError> {
        let want = pad4(text_len);
        let column = payload.get(want..).ok_or(ExpansionRecordsError::Short { what: "an expansion record", len: payload.len(), want })?;
        let raw = payload.get(..text_len).ok_or(ExpansionRecordsError::Short { what: "an expansion record", len: payload.len(), want })?;
        let text = core::str::from_utf8(raw).map_err(ExpansionRecordsError::Utf8)?;
        Ok(ExpansionRecord { text, column })
    }

    /// Borrow raw bytes or decode into the caller's scoped frame.
    pub fn open_in_scratch(bytes: &'s [u8], scratch: ScratchBump<'s>) -> Result<Self, ExpansionRecordsError> {
        match Self::open_raw(bytes)? {
            OpenedExpansion::Raw(record) => Ok(record),
            OpenedExpansion::NeedsDecode => scratch.decode(bytes),
        }
    }

    /// Borrow raw bytes or retain only the final text and column after a scoped decode.
    pub fn open_into_stretch<'n>(
        bytes: &'n [u8],
        scratch: ScratchBump<'_>,
        stretch: StretchBump<'n>,
    ) -> Result<ExpansionRecord<'n>, ExpansionRecordsError> {
        match ExpansionRecord::open_raw(bytes)? {
            OpenedExpansion::Raw(record) => Ok(record),
            OpenedExpansion::NeedsDecode => Ok(stretch.retain_expansion(scratch.decode(bytes)?)),
        }
    }

    /// Compatibility entrypoint for callers with a scoped bump. Prefer [`Self::open_raw`],
    /// [`Self::open_in_scratch`] or [`Self::open_into_stretch`] to keep decoder allocations
    /// out of the stretch by construction.
    pub fn open_in(bytes: &'s [u8], bump: blaze_own::Bump<'s>) -> Result<ExpansionRecord<'s>, ExpansionRecordsError> {
        Self::open_in_scratch(bytes, ScratchBump::from_scoped(bump))
    }
}

/// One record a crate's calls name, to put under its key.
#[derive(Debug)]
pub struct Record<'a> {
    pub key: ContentId,
    pub bytes: GuardedVec<'a, u8>,
}

/// A crate's expansions split: its directory (the section of its record) and each distinct
/// record its calls name, sorted by key, each once.
#[derive(Debug)]
pub struct Split<'a> {
    pub directory: GuardedVec<'a, u8>,
    pub records: GuardedVec<'a, Record<'a>>,
}

/// One call that made a text, as the writer takes it.
struct Call<'n> {
    call: ItemKey,
    text: &'n str,
    call_part: &'n [u8],
    column: &'n [u8],
    key: ContentId,
}

/// Deduplicated expansion payloads ready for parallel or sequential compression: `unique()` is
/// a pure `Sync` slice of `(text, column)` pairs so callers may fan out zstd+BLAKE3 compression
/// across worker threads without touching `CrateNames` or any non-`Sync` allocator.
pub struct Prepared<'n, 'a> {
    calls: GuardedVec<'a, Call<'n>>,
    unique: GuardedVec<'a, (&'n str, &'n [u8])>,
    call_to_unique: GuardedVec<'a, u32>,
}

impl<'n, 'a> Prepared<'n, 'a> {
    /// Distinct `(text, column)` payloads to compress once each, in canonical dedup-key order.
    pub fn unique(&self) -> &[(&'n str, &'n [u8])] {
        &self.unique
    }

    /// Encodes the directory section (form 5) given `stored_keys` (one [`record_key`] per entry
    /// in [`Prepared::unique`], in the same order). Returns `(directory_bytes, unique_to_sorted_order)`
    /// where `unique_to_sorted_order` is the permutation of `0..unique.len()` sorted by `stored_keys`.
    pub fn finish_directory(self, stored_keys: &[ContentId], alloc: Alloc<'a>) -> Result<(GuardedVec<'a, u8>, GuardedVec<'a, usize>), ExpansionRecordsError> {
        let count = fits(self.calls.len(), "a crate's macro calls")?;
        let n_rec = stored_keys.len();
        if n_rec != self.unique.len() {
            return Err(ExpansionRecordsError::Short { what: "stored expansion keys", len: n_rec, want: self.unique.len() });
        }
        let rec_count = fits(n_rec, "a crate's expansion records")?;
        // Deterministic record-key order (sorted by stored ContentId, rule 25).
        let mut order = GuardedVec::from_iter_in(0..n_rec, alloc);
        order.sort_unstable_by_key(|&u| (stored_keys.get(u), u));
        let mut rank: GuardedVec<'_, u32> = GuardedVec::new_in(alloc);
        rank.resize(n_rec, 0);
        let missing = |slot: usize| ExpansionRecordsError::Short {
            what: "stored expansion keys", len: n_rec, want: slot.saturating_add(1),
        };
        let mut previous = None;
        for (sorted_idx, &u) in (0..rec_count).zip(order.iter()) {
            let key = *stored_keys.get(u).ok_or_else(|| missing(u))?;
            // Equal stored keys would serve one expansion for two different payloads.
            if let Some((prior, first)) = previous {
                if prior == key {
                    let representative = |slot: usize| {
                        self.call_to_unique.iter().zip(self.calls.iter())
                            .find(|&(&index, _)| idx(index) == slot)
                            .map(|(_, call)| call.call)
                            .ok_or(ExpansionRecordsError::Short { what: "expansion representatives", len: slot, want: n_rec })
                    };
                    return Err(ExpansionRecordsError::TwoValues {
                        key, first: representative(first)?, second: representative(u)?,
                    });
                }
            }
            previous = Some((key, u));
            *rank.get_mut(u).ok_or_else(|| missing(u))? = sorted_idx;
        }
        let blob = self.calls.iter().try_fold(0usize, |len, c| len.checked_add(c.call_part.len()))
            .ok_or(ExpansionRecordsError::TooBig { what: "a crate's call parts", bytes: usize::MAX })?;
        fits(blob, "a crate's call parts")?;
        let capacity = n_rec.checked_mul(32)
            .and_then(|keys| keys.checked_add(DIRECTORY_HEAD))
            .and_then(|head| head.checked_add(self.calls.len().checked_mul(DIRECTORY_ROW)?))
            .and_then(|rows| rows.checked_add(blob))
            .filter(|&len| isize::try_from(len).is_ok())
            .ok_or(ExpansionRecordsError::TooBig { what: "an expansions directory", bytes: usize::MAX })?;
        let mut directory = GuardedVec::with_capacity_in(capacity, alloc);
        directory.extend_from_slice(&count.to_le_bytes());
        directory.extend_from_slice(&DIRECTORY_FORM.to_le_bytes());
        directory.extend_from_slice(&rec_count.to_le_bytes());
        directory.resize(DIRECTORY_HEAD, 0);
        for &u in order.iter() {
            directory.extend_from_slice(&stored_keys.get(u).ok_or_else(|| missing(u))?.0);
        }
        let mut at = 0u32;
        for (c, &u) in self.calls.iter().zip(self.call_to_unique.iter()) {
            directory.extend_from_slice(&c.call.0.0);
            let r = *rank.get(idx(u)).ok_or(ExpansionRecordsError::RecordIndex {
                call: c.call, index: u, records: rec_count,
            })?;
            directory.extend_from_slice(&r.to_le_bytes());
            let text_len = fits(c.text.len(), "an expansion's text")?;
            let col_len = fits(c.column.len(), "an expansion's column")?;
            let part_len = fits(c.call_part.len(), "an expansion's call part")?;
            for word in [text_len, col_len, at, part_len] {
                directory.extend_from_slice(&word.to_le_bytes());
            }
            at += part_len; // the entire blob fits a u32
        }
        for c in self.calls.iter() {
            directory.extend_from_slice(c.call_part);
        }
        Ok((directory, order))
    }
}

/// Compresses one `(text, column)` pair into `out` using a caller-reused `ZstdEncoder` and
/// returns its [`record_key`]. Safe to run concurrently across chunks of [`Prepared::unique`].
fn compress_one<'a>(
    text: &str,
    column: &[u8],
    encoder: &mut blaze_zstd::ZstdEncoder<Alloc<'a>>,
    raw_buf: &mut Vec<u8>,
    comp_buf: &mut Vec<u8>,
    out: &mut Vec<u8>,
) -> Result<ContentId, ExpansionRecordsError> using alloc: Alloc<'_> {
    ExpansionRecord::write_with_encoder(text, column, encoder, raw_buf, comp_buf, out)?;
    Ok(record_key(out))
}

/// Compresses a slice of unique `(text, column)` entries using one reused `ZstdEncoder` in
/// `scratch`, copying each compressed record directly into an exact-sized `out_alloc` buffer.
pub fn compress_chunk<A: core::alloc::Allocator + Copy>(
    chunk: &[(&str, &[u8])],
    scratch: Alloc<'_>,
    out_alloc: A,
) -> Result<blaze_own::Vec<(ContentId, blaze_own::Vec<u8, A>), A>, ExpansionRecordsError> {
    let mut encoder = blaze_zstd::ZstdEncoder::try_new_in(scratch).map_err(ExpansionRecordsError::Zstd)?;
    let mut raw_buf = guard(Vec::new(), scratch);
    let mut comp_buf = guard(Vec::new(), scratch);
    let mut tmp_out = guard(Vec::new(), scratch);
    let mut out = blaze_own::Vec::try_with_capacity_in(chunk.len(), out_alloc)
        .map_err(|err| ExpansionRecordsError::Zstd(blaze_zstd::ZstdError::Alloc(err)))?;
    for &(text, column) in chunk {
        tmp_out.0.clear();
        let key = with alloc = scratch {
            compress_one(text, column, &mut encoder, &mut raw_buf.0, &mut comp_buf.0, &mut tmp_out.0)
        }?;
        let mut owned = blaze_own::Vec::try_with_capacity_in(tmp_out.0.len(), out_alloc)
            .map_err(|err| ExpansionRecordsError::Zstd(blaze_zstd::ZstdError::Alloc(err)))?;
        owned.extend_from_slice(&tmp_out.0);
        out.push((key, owned));
    }
    Ok(out)
}

/// The call part and column call `call`'s directory row and record keep of its `origins`.
pub(crate) fn stored_parts<'s>(call: ItemKey, origins: Result<&'s [u8], OriginsError>) -> Result<(&'s [u8], &'s [u8]), ExpansionRecordsError> {
    crate::expansion_origins::stored_parts(origins).map_err(|error| ExpansionRecordsError::Origins { call, error })
}

/// Collects and deduplicates `names`' expansions on canonical uncompressed content before
/// compression so callers can compress [`Prepared::unique`] sequentially or in parallel.
pub fn prepare<'n, 'a>(names: &'n CrateNames<'n>, alloc: Alloc<'a>) -> Result<Prepared<'n, 'a>, ExpansionRecordsError> {
    let mut calls: GuardedVec<'a, Call<'n>> = GuardedVec::new_in(alloc);
    for (call, expansion) in crate::resolve::by_item_key(&names.expansions, alloc) {
        let Some(made) = expansion.made else { continue };
        let (call_part, column) = stored_parts(*call, made.origins)?;
        calls.push(Call { call: *call, text: made.text, call_part, column, key: ContentId::default() });
    }
    fill_keys(&mut calls, alloc)?;
    fits(calls.len(), "a crate's macro calls")?;

    let mut by_key: GuardedVec<'_, (ContentId, usize)> = GuardedVec::with_capacity_in(calls.len(), alloc);
    by_key.extend(calls.iter().enumerate().map(|(i, c)| (c.key, i)));
    by_key.sort_unstable();

    let mut unique: GuardedVec<'a, (&'n str, &'n [u8])> = GuardedVec::new_in(alloc);
    let mut call_to_unique: GuardedVec<'a, u32> = GuardedVec::new_in(alloc);
    call_to_unique.resize(calls.len(), 0);
    let mut last: Option<(ContentId, usize, u32)> = None;
    for &(dedup_key, i) in by_key.iter() {
        let Some(ci) = calls.get(i) else { continue };
        if let Some((_, first, uid)) = last.filter(|(held, _, _)| *held == dedup_key) {
            if let Some(a) = calls.get(first).filter(|a| a.text != ci.text || a.column != ci.column) {
                return Err(ExpansionRecordsError::TwoValues { key: dedup_key, first: a.call, second: ci.call });
            }
            if let Some(slot) = call_to_unique.get_mut(i) {
                *slot = uid;
            }
            continue;
        }
        let uid = fits(unique.len(), "a crate's expansion records")?;
        unique.push((ci.text, ci.column));
        if let Some(slot) = call_to_unique.get_mut(i) {
            *slot = uid;
        }
        last = Some((dedup_key, i, uid));
    }
    Ok(Prepared { calls, unique, call_to_unique })
}

/// The directory and the records of `names`' expansions, in `alloc`: every call whose expansion
/// made a text (the items record's expansion rows are the same set, in the same order). A text
/// that keeps no origins by its kind ([`OriginsError::Rewritten`], [`OriginsError::Unplaced`]:
/// a call's statements read as items, a block's module text) keeps none: its row's call part
/// and its record's column are empty, and its reader answers "no origins kept". Any other
/// origins error (a column that could not be made) refuses the write
/// ([`ExpansionRecordsError::Origins`], from [`prepare`]).
pub fn write<'a>(names: &CrateNames<'_>, alloc: Alloc<'a>) -> Result<Split<'a>, ExpansionRecordsError> {
    let prepared = prepare(names, alloc)?;
    let n_rec = prepared.unique.len();
    let mut stored_keys: GuardedVec<'_, ContentId> = GuardedVec::with_capacity_in(n_rec, alloc);
    let mut raw_records = GuardedVec::with_capacity_in(n_rec, alloc);
    let mut encoder = blaze_zstd::ZstdEncoder::try_new_in(alloc).map_err(ExpansionRecordsError::Zstd)?;
    let mut raw_buf = guard(Vec::new(), alloc);
    let mut comp_buf = guard(Vec::new(), alloc);
    for &(text, column) in prepared.unique.iter() {
        let mut bytes = guard(Vec::new(), alloc);
        let key = with alloc = alloc {
            compress_one(text, column, &mut encoder, &mut raw_buf.0, &mut comp_buf.0, &mut bytes.0)
        }?;
        stored_keys.push(key);
        raw_records.push(GuardedVec::from_guard(bytes));
    }
    let (directory, order) = prepared.finish_directory(&stored_keys, alloc)?;
    let mut records = GuardedVec::with_capacity_in(n_rec, alloc);
    for &u in order.iter() {
        if let (Some(slot), Some(&key)) = (raw_records.get_mut(u), stored_keys.get(u)) {
            let bytes = core::mem::replace(slot, GuardedVec::new_in(alloc));
            records.push(Record { key, bytes });
        }
    }
    Ok(Split { directory, records })
}

/// The records [`fill_keys`] hashes side by side at once: blaze-blake3's batch.
const KEY_BATCH: usize = 64;

/// The longest record whose key is hashed beside others' (a BLAKE3 chunk, one SIMD lane); a
/// longer one is hashed alone either way, by [`key_of`] from its parts.
const SHORT_RECORD: usize = blaze_ids::b3::CHUNK_LEN;

/// Each call's key, the [`key_of`] its text and column. A record of at most [`SHORT_RECORD`]
/// bytes is written into one reused buffer as [`ExpansionRecord::write`] writes it, and
/// [`KEY_BATCH`] of them are hashed side by side ([`ContentId::of_each_domain`]); a longer one
/// goes through [`key_of`], streamed from its parts with no copy. Both digest the record's bytes
/// in [`RECORDS`] (`key_of`'s parts are those bytes in order, and BLAKE3 hashes a stream by its
/// bytes, not by its updates), so each key is the one `key_of` gives
/// (`batched_keys_are_key_of`).
fn fill_keys(calls: &mut [Call<'_>], alloc: Alloc<'_>) -> Result<(), ExpansionRecordsError> {
    let mut scratch = guard(Vec::new(), alloc);
    let mut members = [0usize; KEY_BATCH];
    // Where each waiting record ends in `scratch`; the first starts at 0.
    let mut ends = [0usize; KEY_BATCH + 1];
    let mut count = 0;
    for at in 0..calls.len() {
        let (text, column) = (calls[at].text, calls[at].column);
        if RECORD_HEAD.saturating_add(pad4(text.len())).saturating_add(column.len()) > SHORT_RECORD {
            calls[at].key = key_of(text, column)?;
            continue;
        }
        with alloc = alloc { ExpansionRecord::write_raw(text, column, &mut scratch.0) }?;
        members[count] = at;
        count += 1;
        ends[count] = scratch.0.len();
        if count == KEY_BATCH {
            hash_keys(calls, &members[..count], &ends[..=count], &scratch.0)?;
            scratch.0.clear();
            count = 0;
        }
    }
    hash_keys(calls, &members[..count], &ends[..=count], &scratch.0)?;
    Ok(())
}

/// The keys of the records `scratch[ends[i]..ends[i + 1]]`, side by side, into the calls
/// `members[i]`.
fn hash_keys(calls: &mut [Call<'_>], members: &[usize], ends: &[usize], scratch: &[u8]) -> Result<(), ExpansionRecordsError> {
    let count = members.len();
    let batch = || ExpansionRecordsError::Short { what: "expansion digest slots", len: KEY_BATCH, want: count };
    let mut inputs: [&[u8]; KEY_BATCH] = [&[]; KEY_BATCH];
    let inputs = inputs.get_mut(..count).ok_or_else(batch)?;
    if ends.len() != count + 1 {
        return Err(ExpansionRecordsError::Short { what: "expansion boundaries", len: ends.len(), want: count + 1 });
    }
    for (input, pair) in inputs.iter_mut().zip(ends.windows(2)) {
        let &[start, end] = pair else { return Err(batch()) };
        *input = scratch.get(start..end).ok_or(ExpansionRecordsError::Short {
            what: "expansion digest input", len: scratch.len(), want: end,
        })?;
    }
    let mut keys = [ContentId::default(); KEY_BATCH];
    let keys = keys.get_mut(..count).ok_or_else(batch)?;
    ContentId::of_each_domain(&DEDUP, inputs, keys).map_err(|why| ExpansionRecordsError::Short {
        what: "expansion digest slots", len: why.digests, want: why.inputs,
    })?;
    let len = calls.len();
    for (&member, &key) in members.iter().zip(keys.iter()) {
        calls.get_mut(member).ok_or(ExpansionRecordsError::Short {
            what: "expansion calls", len, want: member.saturating_add(1),
        })?.key = key;
    }
    Ok(())
}

/// One call's row of a directory.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Entry<'s> {
    pub call: ItemKey,
    /// The key of the record that holds its text and column.
    pub record: ContentId,
    pub text_len: u32,
    pub column_len: u32,
    /// Its origins' call part ([`split`]); empty when the text keeps no origins.
    pub call_part: &'s [u8],
}

impl<'s> Entry<'s> {
    /// The text of `record`, the record served for this row: refused when it is not the one
    /// the row names by its lengths ([`ExpansionRecordsError::NotItsRecord`]; the items record
    /// checks the text's digest at its first read).
    pub fn text<'r>(&self, record: &ExpansionRecord<'r>) -> Result<&'r str, ExpansionRecordsError> {
        self.check(record)?;
        Ok(record.text)
    }

    /// The origins of this call's text, read where they lie (the call part in the directory,
    /// the column in the record): `None` when the text keeps none.
    pub fn origins<'r>(&self, record: &ExpansionRecord<'r>) -> Result<Option<OriginsView<'r>>, ExpansionRecordsError>
    where
        's: 'r,
    {
        self.check(record)?;
        if self.call_part.is_empty() {
            return Ok(None);
        }
        OriginsView::open_parts(self.call_part, record.column).map(Some).map_err(|error| ExpansionRecordsError::Origins { call: self.call, error })
    }

    fn check(&self, record: &ExpansionRecord<'_>) -> Result<(), ExpansionRecordsError> {
        if record.text.len() != idx(self.text_len) || record.column.len() != idx(self.column_len) {
            return Err(ExpansionRecordsError::NotItsRecord { call: self.call, key: self.record });
        }
        Ok(())
    }
}

/// A crate's directory read in place, with table order and all row ranges checked once.
#[derive(Clone, Copy, Debug)]
pub struct Directory<'s> {
    record_keys: &'s [u8],
    rows: &'s [u8],
    blob: &'s [u8],
    records: u32,
}

impl<'s> Directory<'s> {
    /// The directory `bytes`; an empty section (a crate that made no text) has no rows.
    pub fn open(bytes: &'s [u8]) -> Result<Directory<'s>, ExpansionRecordsError> {
        if bytes.is_empty() {
            return Ok(Directory { record_keys: &[], rows: &[], blob: &[], records: 0 });
        }
        if bytes.len() < DIRECTORY_HEAD {
            return Err(ExpansionRecordsError::Short { what: "an expansions directory", len: bytes.len(), want: DIRECTORY_HEAD });
        }
        let found = u32_at(bytes, 4);
        if found != DIRECTORY_FORM {
            return Err(ExpansionRecordsError::OldForm { what: "an expansions directory", found });
        }
        let count = idx(u32_at(bytes, 0));
        let records = u32_at(bytes, 8);
        let record_count = idx(records);
        if record_count > count {
            return Err(ExpansionRecordsError::Short { what: "calls for distinct expansion records", len: count, want: record_count });
        }
        let keys_end = record_count.checked_mul(32)
            .and_then(|k| k.checked_add(DIRECTORY_HEAD))
            .ok_or(ExpansionRecordsError::Short { what: "an expansions directory", len: bytes.len(), want: usize::MAX })?;
        let want = count
            .checked_mul(DIRECTORY_ROW)
            .and_then(|rows| rows.checked_add(keys_end))
            .ok_or(ExpansionRecordsError::Short { what: "an expansions directory", len: bytes.len(), want: usize::MAX })?;
        let (Some(record_keys), Some(rows), Some(blob)) = (bytes.get(DIRECTORY_HEAD..keys_end), bytes.get(keys_end..want), bytes.get(want..)) else {
            return Err(ExpansionRecordsError::Short { what: "an expansions directory", len: bytes.len(), want });
        };
        if let Some(row) = unordered_key(record_keys, 32) {
            return Err(ExpansionRecordsError::OutOfOrder { what: "expansion record keys", row });
        }
        if let Some(row) = unordered_key(rows, DIRECTORY_ROW) {
            return Err(ExpansionRecordsError::OutOfOrder { what: "expansion call keys", row });
        }
        // This reader borrows bytes without an allocator. Validate the first 65,536
        // slots alongside the ranges. Each further window costs one index scan
        // in exchange for a fixed 8 KiB of stack regardless of the input size.
        const WORDS: usize = 1024;
        let mut first = 0usize;
        let mut end = 0u32;
        loop {
            let slots = (record_count - first).min(WORDS * 64);
            let mut seen = [0u64; WORDS];
            for row in rows.chunks_exact(DIRECTORY_ROW) {
                let index = u32_at(row, 32);
                if first == 0 {
                    let call = || key_at(row, 0);
                    if index >= records {
                        return Err(ExpansionRecordsError::RecordIndex { call: call(), index, records });
                    }
                    let (column_len, start, len) = (u32_at(row, 40), u32_at(row, 44), u32_at(row, 48));
                    if (len == 0) != (column_len == 0) {
                        return Err(ExpansionRecordsError::Origins { call: call(), error: OriginsError::Head { what: "column length inconsistent with call part", word: column_len } });
                    }
                    end = start.checked_add(len).filter(|&next| start == end && idx(next) <= blob.len())
                        .ok_or_else(|| ExpansionRecordsError::Range { call: call(), start, len })?;
                }
                let bit = idx(index).wrapping_sub(first);
                if bit < slots {
                    seen[bit / 64] |= 1u64 << (bit % 64);
                }
            }
            if idx(end) != blob.len() {
                return Err(ExpansionRecordsError::Short { what: "a crate's call parts", len: blob.len(), want: idx(end) });
            }
            let used: usize = seen[..blaze_ids::bits::words_for(slots)].iter().map(|word| idx(word.count_ones())).sum();
            if used != slots {
                return Err(ExpansionRecordsError::Short { what: "referenced expansion record keys in window", len: used, want: slots });
            }
            first += slots;
            if first == record_count {
                break;
            }
        }
        Ok(Directory {
            record_keys,
            rows,
            blob,
            records,
        })
    }

    /// How many calls made a text.
    pub fn len(&self) -> usize {
        self.rows.len() / DIRECTORY_ROW
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// How many distinct records the calls name.
    pub fn records(&self) -> u32 {
        self.records
    }

    /// Row `i`, in call-key order.
    pub fn entry_at(&self, i: usize) -> Result<Entry<'s>, ExpansionRecordsError> {
        if i >= self.len() {
            return Err(ExpansionRecordsError::Short { what: "expansion directory rows", len: self.len(), want: i.saturating_add(1) });
        }
        let r = i * DIRECTORY_ROW;
        let call = key_at(self.rows, r);
        let rec_idx = u32_at(self.rows, r + 32);
        let bad_index = ExpansionRecordsError::RecordIndex { call, index: rec_idx, records: self.records };
        let bytes = self.record_keys.chunks_exact(32).nth(idx(rec_idx)).ok_or(bad_index)?;
        let record = <[u8; 32]>::try_from(bytes).map_err(|_| bad_index)?;
        let (text_len, column_len) = (u32_at(self.rows, r + 36), u32_at(self.rows, r + 40));
        let (start, len) = (u32_at(self.rows, r + 44), u32_at(self.rows, r + 48));
        let call_part = start.checked_add(len).and_then(|end| self.blob.get(idx(start)..idx(end)))
            .ok_or(ExpansionRecordsError::Range { call, start, len })?;
        Ok(Entry { call, record: ContentId(record), text_len, column_len, call_part })
    }

    /// The row of `call`, by binary search over the sorted keys; `None` when the call made no
    /// text.
    pub fn entry(&self, call: ItemKey) -> Result<Option<Entry<'s>>, ExpansionRecordsError> {
        match self.position(call) {
            Some(at) => self.entry_at(at).map(Some),
            None => Ok(None),
        }
    }

    /// The row index of `call`, by binary search over the sorted keys: what a reader that keeps
    /// one served record per row indexes by (blaze-cli names/expansion_texts.rs); `None` when
    /// the call made no text.
    pub fn position(&self, call: ItemKey) -> Option<usize> {
        find_row(self.rows, 0, DIRECTORY_ROW, self.len(), call)
    }
}

#[cfg(test)]
mod tests {
    use blaze_sim::{Config, Tape};

    use super::*;

    #[test]
    fn digest_batch_rejects_invalid_ranges_and_missing_calls() {
        assert!(matches!(hash_keys(&mut [], &[0], &[0], &[]), Err(ExpansionRecordsError::Short { what: "expansion boundaries", .. })));
        assert!(matches!(hash_keys(&mut [], &[0], &[0, 1], &[]), Err(ExpansionRecordsError::Short { what: "expansion digest input", .. })));
        assert!(matches!(hash_keys(&mut [], &[0], &[0, 0], &[]), Err(ExpansionRecordsError::Short { what: "expansion calls", .. })));
    }

    #[test]
    fn directory_requires_one_distinct_stored_key_per_payload() {
        let alloc = blaze_own::testing::heap().alloc();
        let keys = [ContentId([1; 32]), ContentId([2; 32])];
        let finish = |stored: &[ContentId]| {
            let mut calls = GuardedVec::new_in(alloc);
            let mut unique = GuardedVec::new_in(alloc);
            for (text, key) in [("a", keys[0]), ("b", keys[1])] {
                calls.push(Call { call: ItemKey(key), text, call_part: &[], column: &[], key });
                unique.push((text, &[] as &[u8]));
            }
            let call_to_unique = GuardedVec::from_iter_in([0u32, 1], alloc);
            Prepared { calls, unique, call_to_unique }.finish_directory(stored, alloc)
        };
        assert!(matches!(finish(&keys[..1]), Err(ExpansionRecordsError::Short { .. })));
        assert!(matches!(finish(&[keys[0]; 2]), Err(ExpansionRecordsError::TwoValues { .. })));
        let (mut bytes, _) = finish(&keys).expect("two distinct keys");
        let directory = Directory::open(&bytes).expect("valid directory");
        assert_eq!(directory.entry_at(1).expect("second row").record, keys[1]);
        assert!(matches!(directory.entry_at(usize::MAX), Err(ExpansionRecordsError::Short { .. })));
        assert_eq!(directory.position(ItemKey(keys[0])), Some(0));
        assert_eq!(directory.position(ItemKey(keys[1])), Some(1));
        assert_eq!(directory.position(ItemKey(ContentId([3; 32]))), None);

        // Damage the first row while preserving the last blob boundary.
        let first = DIRECTORY_HEAD + 64;
        bytes[first + 44] = 1;
        assert!(matches!(Directory::open(&bytes), Err(ExpansionRecordsError::Range { .. })));
        bytes[first + 44] = 0;
        bytes[first + 32] = 2;
        assert!(matches!(Directory::open(&bytes), Err(ExpansionRecordsError::RecordIndex { .. })));
        bytes[first + 32] = 0;
        for (at, width) in [(first, DIRECTORY_ROW), (DIRECTORY_HEAD, 32)] {
            for bad in [keys[1], ContentId([3; 32])] {
                bytes[at..at + 32].copy_from_slice(&bad.0);
                assert!(matches!(Directory::open(&bytes), Err(ExpansionRecordsError::OutOfOrder { row: 1, .. })));
                bytes[at..at + 32].copy_from_slice(&keys[0].0);
                assert_eq!(&bytes[at + width..at + width + 32], &keys[1].0);
            }
        }
    }

    #[test]
    fn stretch_keeps_only_decoded_text_and_column() {
        use core::mem::size_of;
        use blaze_own::{Bump, Erased};
        use blaze_mem::{Frame, Tag};

        assert_eq!(size_of::<ScratchBump<'_>>(), size_of::<Bump<'_>>());
        assert_eq!(size_of::<StretchBump<'_>>(), size_of::<Bump<'_>>());
        let alloc = blaze_own::testing::heap().alloc();
        let frame = Frame::new(Tag::Infer).expect("stretch");
        let storage = Erased::new(&frame);
        let stretch = StretchBump::from_stretch(storage.bump());
        // Leave a byte of text padding on the wire. It must never reach the stretch.
        let letters = [b'x'; 515];
        let text = core::str::from_utf8(&letters).expect("ASCII");
        let mut rows = [0u8; COL_HEAD + COL_ROW];
        rows[..4].copy_from_slice(&1u32.to_le_bytes());
        rows[COL_HEAD + 4..COL_HEAD + 8].copy_from_slice(&1u32.to_le_bytes());
        rows[COL_HEAD + 16..].copy_from_slice(&blaze_expand::origin_column::NO_MARK.to_le_bytes());
        for flag in [FLAG_RAW, FLAG_ZSTD, FLAG_ZSTD_COL] {
            let column: &[u8] = if flag == FLAG_ZSTD { b"opaque" } else { &rows };
            let expected = ExpansionRecord { text, column };
            let mut encoded = guard(Vec::new(), alloc);
            with alloc = alloc {
                if flag == FLAG_RAW {
                    ExpansionRecord::write_raw(text, column, &mut encoded.0)
                } else {
                    ExpansionRecord::write(text, column, &mut encoded.0)
                }
            }.expect("encode");
            let bytes = encoded.0.as_slice();
            assert_eq!(u32_at(bytes, 12), flag);
            let opened = ExpansionRecord::open_raw(bytes).expect("header");
            let retained = if flag == FLAG_RAW {
                assert_eq!(opened, OpenedExpansion::Raw(expected));
                0
            } else {
                assert_eq!(opened, OpenedExpansion::NeedsDecode);
                text.len() + column.len()
            };
            let before = frame.used();
            let record = blaze_mem::frame::task(Tag::Expand, |tmp| {
                let erased = Erased::new(tmp);
                let scratch = ScratchBump::from_scoped(erased.bump());
                let start = tmp.used();
                assert_eq!(ExpansionRecord::open_in_scratch(bytes, scratch).expect("scratch"), expected);
                assert_eq!(frame.used(), before);
                let record = ExpansionRecord::open_into_stretch(bytes, scratch, stretch).expect("retain");
                if flag == FLAG_RAW {
                    assert_eq!(tmp.used(), start);
                    assert_eq!(record.text.as_ptr(), bytes[RECORD_HEAD..].as_ptr());
                    assert_eq!(record.column.as_ptr(), bytes[RECORD_HEAD + pad4(text.len())..].as_ptr());
                }
                record
            });
            assert_eq!(frame.used() - before, retained);
            assert_eq!(record, expected);
        }
    }

    #[test]
    fn open_raw_rejects_invalid_headers_before_decode() {
        let mut head = head_with_flags("", &[], 3).expect("header");
        assert_eq!(ExpansionRecord::open_raw(&head), Err(ExpansionRecordsError::BadFlags { found: 3 }));
        head[..4].copy_from_slice(&0u32.to_le_bytes());
        assert!(matches!(ExpansionRecord::open_raw(&head), Err(ExpansionRecordsError::OldForm { .. })));
        assert!(matches!(ExpansionRecord::open_raw(&[]), Err(ExpansionRecordsError::Short { .. })));
        let missing = head_with_flags("x", &[], FLAG_RAW).expect("header");
        assert!(matches!(ExpansionRecord::open_raw(&missing), Err(ExpansionRecordsError::Short { .. })));
        let mut huge = missing;
        huge[4..8].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(matches!(ExpansionRecord::open_raw(&huge), Err(ExpansionRecordsError::Short { .. })));
        let mut truncated = [0u8; COL_HEAD];
        truncated[..4].copy_from_slice(&1u32.to_le_bytes());
        let scratch = ScratchBump::from_scoped(blaze_own::testing::bump());
        assert!(matches!(decode_col_delta(&truncated, COL_HEAD + COL_ROW, scratch), Err(ExpansionRecordsError::Short { .. })));
    }

    /// A length near where a record stops being short, or any up to past a chunk.
    fn length(tape: &Tape, label: &'static str) -> usize {
        match tape.coin(label) {
            true => tape.index(1100, label),
            false => SHORT_RECORD - RECORD_HEAD - 8 + tape.index(16, label),
        }
    }

    /// Up to 200 drawn texts (ASCII) and columns.
    fn drawn<'a>(tape: &Tape, alloc: Alloc<'a>) -> GuardedVec<'a, (GuardedVec<'a, u8>, GuardedVec<'a, u8>)> {
        let count = tape.index(if cfg!(miri) { 20 } else { 201 }, "calls");
        let mut data = GuardedVec::with_capacity_in(count, alloc);
        for _ in 0..count {
            let mut text = GuardedVec::new_in(alloc);
            text.resize(length(tape, "text"), 0u8);
            tape.fill(&mut text, "text bytes");
            for b in text.iter_mut() {
                *b = b'a' + *b % 26;
            }
            let mut column = GuardedVec::new_in(alloc);
            column.resize(length(tape, "column") % 600, 0u8);
            tape.fill(&mut column, "column bytes");
            data.push((text, column));
        }
        data
    }

    fn test_calls<'a>(data: &'a [(GuardedVec<'_, u8>, GuardedVec<'_, u8>)], alloc: Alloc<'a>) -> GuardedVec<'a, Call<'a>> {
        let mut calls = GuardedVec::with_capacity_in(data.len(), alloc);
        for (at, (bytes, column)) in data.iter().enumerate() {
            let mut call = [0u8; 32];
            call[..8].copy_from_slice(&u64::try_from(at).expect("a count fits u64").to_le_bytes());
            let text = core::str::from_utf8(bytes).expect("ASCII");
            calls.push(Call { call: ItemKey(ContentId(call)), text, call_part: &[], column, key: ContentId::default() });
        }
        calls
    }

    /// Every key [`fill_keys`] sets, side by side or alone, is [`key_of`] of the call's text and
    /// column and [`record_key`] of the record [`ExpansionRecord::write`] makes of them.
    #[test]
    fn batched_keys_are_key_of() {
        blaze_sim::check(Config::cases(if cfg!(miri) { 4 } else { 128 }), |tape| {
            let alloc = blaze_own::testing::heap().alloc();
            let data = drawn(tape, alloc);
            let mut calls = test_calls(&data, alloc);
            fill_keys(&mut calls, alloc).expect("drawn records fit a u32");
            for (at, call) in calls.iter().enumerate() {
                let alone = key_of(call.text, call.column).expect("drawn records fit a u32");
                let mut raw = guard(Vec::new(), alloc);
                with alloc = alloc { ExpansionRecord::write_raw(call.text, call.column, &mut raw.0) }.expect("drawn records fit a u32");
                assert_eq!(call.key, alone, "call {at}: {} B of text, {} B of column", call.text.len(), call.column.len());
                assert_eq!(call.key, ContentId::of_domain(&DEDUP, &raw.0), "call {at}: the raw record's dedup digest");
                let mut encoded = guard(Vec::new(), alloc);
                with alloc = alloc { ExpansionRecord::write(call.text, call.column, &mut encoded.0) }.expect("drawn records fit a u32");
                let reopened = ExpansionRecord::open_in(&encoded.0, blaze_own::testing::bump()).expect("encoded record round-trips");
                assert_eq!(reopened.text, call.text, "call {at}: round-trip text");
                assert_eq!(reopened.column, call.column, "call {at}: round-trip column");
            }
        });
    }

    /// Records whose bytes end a byte either side of 1, 2, 3, 4, 8 and 16 chunks (and on them),
    /// in a drawn order among short ones, so the batch, the streamed [`key_of`] (four updates
    /// over a lazily merged stack) and the one-shot [`record_key`] each meet every tree shape
    /// up to 16 chunks: all three keys equal.
    #[test]
    fn keys_across_chunk_edges_are_key_of() {
        let mut shapes = GuardedVec::new_in(blaze_own::testing::heap().alloc());
        for chunks in [1usize, 2, 3, 4, 8, 16] {
            for delta in -5i64..=5 {
                for column in [0usize, 1, 3, 70, 600] {
                    let target = usize::try_from(i64::try_from(chunks * 1024).expect("small") + delta).expect("positive");
                    let room = target - RECORD_HEAD - column;
                    // A text of a multiple of four bytes, the column taking the rest, so the
                    // record is `target` bytes exactly.
                    let text = room / 4 * 4;
                    shapes.push((text, column + room - text));
                }
            }
        }
        for short in [0usize, 5, 64, 400] {
            shapes.push((short, short % 9));
        }
        blaze_sim::check(Config::cases(if cfg!(miri) { 2 } else { 16 }), |tape| {
            let alloc = blaze_own::testing::heap().alloc();
            let mut order = GuardedVec::with_capacity_in(shapes.len(), alloc);
            order.extend(shapes.iter().copied().filter(|&(text, column)| !cfg!(miri) || RECORD_HEAD + text + column <= 3 * 1024));
            tape.shuffle(&mut order, "order");
            let mut data = GuardedVec::with_capacity_in(order.len(), alloc);
            for &(text, column) in order.iter() {
                let bytes = GuardedVec::from_iter_in((0..text).map(|at| b'a' + u8::try_from(at % 26).expect("small")), alloc);
                let column = GuardedVec::from_iter_in((0..column).map(|at| u8::try_from(at % 251).expect("small")), alloc);
                data.push((bytes, column));
            }
            let mut calls = test_calls(&data, alloc);
            fill_keys(&mut calls, alloc).expect("records fit a u32");
            for call in &calls {
                let alone = key_of(call.text, call.column).expect("records fit a u32");
                let mut bytes = guard(Vec::new(), alloc);
                with alloc = alloc { ExpansionRecord::write_raw(call.text, call.column, &mut bytes.0) }.expect("records fit a u32");
                let sizes = (bytes.0.len(), call.text.len(), call.column.len());
                assert_eq!(call.key, alone, "record, text, column {sizes:?}: batched against key_of");
                assert_eq!(alone, ContentId::of_domain(&DEDUP, &bytes.0), "record, text, column {sizes:?}: key_of against the raw record's one-shot digest");
            }
        });
    }
}
