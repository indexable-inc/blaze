//! D189 Step 1: a crate's held bodies as a content-addressed, zero-copy record (`BZHB` v1),
//! isolating function-body block scopes from `CrateScope` (`BlockScopes::Bodies`).
//!
//! Under `BlockScopes::Bodies`, `CrateScope` solves only module-level items and records each
//! body whose blocks may declare items or invoke statement-position macros in this table.
//! Editing a function body that does not alter module-level items never invalidates `CrateScope`;
//! its body scope is solved on demand from records via
//! [`crate::resolve::solve_held_body_from_records`].
//!
//! # Zero text / token duplication
//!
//! Every file text, `FileItemsView`, and expansion text/origin column already lives in
//! `ItemsRecord` and `ExpansionTexts`. Each row here stores only the body's coordinates
//! (`key`, `module`, `place`, `loc`, `depth`, `cut`), its source table index (`File` or
//! `Expansion`), its byte sub-slice `(text_start, text_len)` inside that source text, and its
//! `written` / optional `included_dir` strings in the trailing UTF-8 string pool.
//!
//! # Wire layout (little-endian, 16-byte aligned sections, deterministic per Rule 25)
//! - 64-byte header (`HEADER`):
//!   - `[0..4]`: magic `b"BZHB"`
//!   - `[4..8]`: version `1u32`
//!   - `[8..40]`: `crate_key: [u8; 32]`
//!   - `[40..44]`: `row_count: u32`
//!   - `[44..48]`: `rows_off: u32` (`64`)
//!   - `[48..52]`: `strings_len: u32`
//!   - `[52..56]`: `strings_off: u32` (`(rows_off + row_count * ROW_WIDTH).next_multiple_of(16)`)
//!   - `[56..64]`: 8 zero pad bytes
//! - `row_count` fixed-width rows of [`ROW_WIDTH`] (160) bytes, strictly increasing by `key`:
//!   - `[0..32]`: `key: ItemKey`
//!   - `[32..64]`: `module: ItemKey`
//!   - `[64..96]`: `place_owner: ItemKey`
//!   - `[96..100]`: `place_ord: u32`
//!   - `[100..104]`: `loc_file: u32`
//!   - `[104..108]`: `loc_offset: u32`
//!   - `[108..112]`: `depth: u32`
//!   - `[112..116]`: `cut: u32` (`u32::MAX` = `None`)
//!   - `[116]`: `flags: u8` (`bit 0`: `0 = File`, `1 = Expansion`; `bit 1`: `has_included_dir`)
//!   - `[117..120]`: 3 zero pad bytes
//!   - `[120..124]`: `source_idx: u32` (file index in `ItemsRecord::files`, or expansion index in `ItemsRecord::expansions`)
//!   - `[124..128]`: `text_start: u32`
//!   - `[128..132]`: `text_len: u32`
//!   - `[132..136]`: `written_at: u32`
//!   - `[136..140]`: `written_len: u32`
//!   - `[140..144]`: `included_dir_at: u32`
//!   - `[144..148]`: `included_dir_len: u32`
//!   - `[148..160]`: 12 zero pad bytes
//! - `strings`: `strings_len` bytes of UTF-8 strings in row order, checked once by
//!   [`VerifiedHeldBodies::check`].

#![blaze::sans_io]

use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_ids::Hasher;
use blaze_own::{AVec, Alloc};
use blaze_surface::RecordBytes;

use crate::names_record::{find_row, key_at, le32};
use crate::resolve::CrateNames;

/// Magic bytes of a `HeldBodiesRecord`.
pub const MAGIC: [u8; 4] = *b"BZHB";
/// Current format version of `HeldBodiesRecord`.
pub const VERSION: u32 = 1;
/// Required byte alignment of every section and the record buffer itself.
pub const ALIGN: usize = 16;
/// Fixed header size in bytes.
pub const HEADER: usize = 64;
/// Fixed row width in bytes (10 × 16-byte aligned).
pub const ROW_WIDTH: usize = 160;

const NONE: u32 = u32::MAX;
const FLAG_EXPANSION: u8 = 1;
const FLAG_INCLUDED_DIR: u8 = 1 << 1;
const FLAGS_MASK: u8 = FLAG_EXPANSION | FLAG_INCLUDED_DIR;

/// D189 `CrateScope` body-opacity record sections (`Tree` = `BZMT` v5, `HeldBodies` = `BZHB` v1),
/// companion to `names_cells::Section` for engine wiring without breaking exhaustive matches on
/// `names_cells::Section`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum BodySection {
    /// 16-aligned `TreeRecord` (`BZMT` v5) bytes.
    Tree = 4,
    /// 16-aligned `HeldBodiesRecord` (`BZHB` v1) bytes.
    HeldBodies = 5,
}

const BODY_SECTION_DOMAIN: &str = "blaze v2 crate scope body section 1";

/// Content digest of a [`BodySection`] payload.
pub fn body_section_digest(section: BodySection, bytes: &[u8]) -> ContentId {
    let tag = match section {
        BodySection::Tree => 4u8,
        BodySection::HeldBodies => 5u8,
    };
    Hasher::new(BODY_SECTION_DOMAIN).update(&[tag]).part(bytes).finish()
}

/// Which text table holds the source bytes of a [`HeldBodyRow`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HeldBodySource {
    /// Index into `ItemsRecord`'s files table (`CrateNames::files`).
    File(u32),
    /// Index into `ItemsRecord`'s sorted expansions table (sorted by call `ItemKey`).
    Expansion(u32),
}

/// One held body persisted in a [`HeldBodiesRecord`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HeldBodyRow<'a> {
    pub key: ItemKey,
    pub module: ItemKey,
    pub place_owner: ItemKey,
    pub place_ord: u32,
    pub loc_file: u32,
    pub loc_offset: u32,
    pub depth: u32,
    pub cut: Option<u32>,
    pub source: HeldBodySource,
    pub text_start: u32,
    pub text_len: u32,
    pub written: &'a str,
    pub included_dir: Option<&'a str>,
}

impl<'a> HeldBodyRow<'a> {
    /// Extracts the body's UTF-8 text sub-slice from `source_text`, validating byte bounds and
    /// UTF-8 character boundaries.
    pub fn slice_text<'t>(&self, source_text: &'t str) -> Option<&'t str> {
        let start = usize::try_from(self.text_start).ok()?;
        let len = usize::try_from(self.text_len).ok()?;
        let end = start.checked_add(len)?;
        source_text.get(start..end)
    }
}

/// Why a [`HeldBodiesRecord`] could not be written or verified.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HeldBodiesError {
    /// Input bytes are not 16-byte aligned.
    Unaligned,
    /// Magic or version does not match `BZHB` v1.
    NotThisRecord,
    /// A table count, offset, or string length overflows `u32`.
    TooLarge { what: &'static str },
    /// Two held bodies share the same `ItemKey`.
    DuplicateKey { key: ItemKey },
    /// A held body's text slice does not lie within its owning file or expansion text.
    TextNotInSource { key: ItemKey },
    /// A held body's owning file or expansion was not found in the crate's tables.
    SourceMissing { key: ItemKey },
    /// A section or string range extends past the end of the buffer.
    Past { what: &'static str, at: usize },
    /// Section offsets do not match the canonical tightly-packed 16-aligned layout.
    Layout { what: &'static str, at: usize },
    /// A pad byte or flag byte holds an unexpected value.
    BadByte { what: &'static str, at: usize },
    /// Rows are not strictly increasing by `key`.
    OutOfOrder { at: usize },
    /// A string range is not contiguous in row order.
    Misplaced { what: &'static str, at: usize },
    /// A string range is not valid UTF-8.
    Utf8 { what: &'static str, at: usize },
}

fn u32_of(n: usize, what: &'static str) -> Result<u32, HeldBodiesError> {
    u32::try_from(n).map_err(|_| HeldBodiesError::TooLarge { what })
}

fn put_str(strings: &mut RecordBytes<'_>, s: &str, what: &'static str) -> Result<(u32, u32), HeldBodiesError> {
    let at = u32_of(strings.len(), "HeldBodies strings")?;
    let len = u32_of(s.len(), what)?;
    strings.extend_from_slice(s.as_bytes());
    Ok((at, len))
}

fn check_zeros(bytes: &[u8], start: usize, end: usize, what: &'static str) -> Result<(), HeldBodiesError> {
    let Some(slice) = bytes.get(start..end) else {
        return Err(HeldBodiesError::Past { what, at: start });
    };
    if let Some(i) = slice.iter().position(|&b| b != 0) {
        return Err(HeldBodiesError::BadByte { what, at: start + i });
    }
    Ok(())
}

/// Encodes `rows` (in any order — sorted strictly by `key` before emission) into a deterministic
/// 16-aligned `BZHB` v1 record buffer (Rule 25).
pub fn write_rows<'b>(krate: CrateItemKey, rows: &[HeldBodyRow<'_>], alloc: Alloc<'b>) -> Result<RecordBytes<'b>, HeldBodiesError> {
    let mut order: AVec<'b, usize> = AVec::from_iter_in(0..rows.len(), alloc);
    order.sort_unstable_by_key(|&i| rows.get(i).map(|r| r.key));
    for w in order.windows(2) {
        if let [a, b] = *w
            && let (Some(ra), Some(rb)) = (rows.get(a), rows.get(b))
            && ra.key == rb.key
        {
            return Err(HeldBodiesError::DuplicateKey { key: rb.key });
        }
    }

    let mut row_bytes = RecordBytes::with_capacity_in(rows.len().saturating_mul(ROW_WIDTH), alloc);
    let mut strings = RecordBytes::new_in(alloc);

    for &i in order.iter() {
        let Some(r) = rows.get(i) else {
            continue;
        };
        let (written_at, written_len) = put_str(&mut strings, r.written, "written path")?;
        let (has_dir, dir_at, dir_len) = match r.included_dir {
            Some(dir) => {
                let (at, len) = put_str(&mut strings, dir, "included_dir")?;
                (true, at, len)
            }
            None => (false, 0u32, 0u32),
        };
        let (is_exp, source_idx) = match r.source {
            HeldBodySource::File(idx) => (false, idx),
            HeldBodySource::Expansion(idx) => (true, idx),
        };
        let flags = (if is_exp { FLAG_EXPANSION } else { 0 }) | (if has_dir { FLAG_INCLUDED_DIR } else { 0 });
        let cut = r.cut.unwrap_or(NONE);

        row_bytes.extend_from_slice(&r.key.0.0);
        row_bytes.extend_from_slice(&r.module.0.0);
        row_bytes.extend_from_slice(&r.place_owner.0.0);
        for word in [r.place_ord, r.loc_file, r.loc_offset, r.depth, cut] {
            row_bytes.extend_from_slice(&word.to_le_bytes());
        }
        row_bytes.extend_from_slice(&[flags, 0, 0, 0]);
        for word in [source_idx, r.text_start, r.text_len, written_at, written_len, dir_at, dir_len] {
            row_bytes.extend_from_slice(&word.to_le_bytes());
        }
        row_bytes.extend_from_slice(&[0u8; 12]);
    }

    let rows_off = HEADER;
    let strings_off = rows_off.checked_add(row_bytes.len()).ok_or(HeldBodiesError::TooLarge { what: "rows section" })?.next_multiple_of(ALIGN);
    let total = strings_off.checked_add(strings.len()).ok_or(HeldBodiesError::TooLarge { what: "HeldBodies record" })?;

    let row_count_u32 = u32_of(rows.len(), "row count")?;
    let rows_off_u32 = u32_of(rows_off, "rows offset")?;
    let strings_len_u32 = u32_of(strings.len(), "strings length")?;
    let strings_off_u32 = u32_of(strings_off, "strings offset")?;

    let mut out = RecordBytes::with_capacity_in(total, alloc);
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&VERSION.to_le_bytes());
    out.extend_from_slice(&krate.0.0);
    for word in [row_count_u32, rows_off_u32, strings_len_u32, strings_off_u32] {
        out.extend_from_slice(&word.to_le_bytes());
    }
    out.resize(HEADER, 0);
    out.extend_from_slice(&row_bytes);
    out.resize(strings_off, 0);
    out.extend_from_slice(&strings);
    debug_assert_eq!(out.len(), total);
    Ok(out)
}

/// Computes the byte offset of `sub` inside `whole` using pointer arithmetic, verifying that
/// `sub` is a sub-slice of `whole`.
fn subslice_span(whole: &str, sub: &str) -> Option<(u32, u32)> {
    let base = whole.as_ptr().addr();
    let ptr = sub.as_ptr().addr();
    let start = ptr.checked_sub(base)?;
    let end = start.checked_add(sub.len())?;
    if end > whole.len() {
        return None;
    }
    Some((u32::try_from(start).ok()?, u32::try_from(sub.len()).ok()?))
}

/// Encodes all held bodies of a solved crate (`CrateNames::bodies`) into a `BZHB` v1 record.
/// Expansion indices match `ItemsRecord`'s sorted expansion table order (sorted by call `ItemKey`).
pub fn write<'b>(names: &CrateNames<'_>, alloc: Alloc<'b>) -> Result<RecordBytes<'b>, HeldBodiesError> {
    // Build sorted list of expansions that produced text, matching `items_record::encode_with_opts`.
    let mut exp_calls: AVec<'b, (ItemKey, &str)> = AVec::new_in(alloc);
    if names.bodies.iter().any(|b| b.writer.is_some()) {
        exp_calls.reserve(names.expansions.len());
        for (&call, exp) in names.expansions.iter() {
            if let Some(made) = exp.made {
                exp_calls.push((call, made.text));
            }
        }
        exp_calls.sort_unstable_by_key(|e| e.0);
    }

    let mut rows: AVec<'b, HeldBodyRow<'_>> = AVec::with_capacity_in(names.bodies.len(), alloc);
    for body in names.bodies.iter() {
        let src = &body.src;
        let (source, text_start, text_len) = match body.writer {
            None => {
                let file_idx = usize::try_from(src.loc.file).map_err(|_| HeldBodiesError::SourceMissing { key: src.key })?;
                let file = names.files.get(file_idx).ok_or(HeldBodiesError::SourceMissing { key: src.key })?;
                let (start, len) = subslice_span(file.text, src.text).ok_or(HeldBodiesError::TextNotInSource { key: src.key })?;
                (HeldBodySource::File(src.loc.file), start, len)
            }
            Some(writer) => {
                // Find the expansion row whose text buffer contains `writer.text` (matching by pointer).
                let writer_ptr = writer.text.as_ptr().addr();
                let exp_pos = exp_calls
                    .iter()
                    .position(|&(_, text)| text.as_ptr().addr() == writer_ptr && text.len() == writer.text.len())
                    .ok_or(HeldBodiesError::SourceMissing { key: src.key })?;
                let exp_idx = u32_of(exp_pos, "expansion index")?;
                let (start, len) = subslice_span(writer.text, src.text).ok_or(HeldBodiesError::TextNotInSource { key: src.key })?;
                (HeldBodySource::Expansion(exp_idx), start, len)
            }
        };
        rows.push(HeldBodyRow {
            key: src.key,
            module: src.module,
            place_owner: src.place.0,
            place_ord: src.place.1,
            loc_file: src.loc.file,
            loc_offset: src.loc.offset,
            depth: src.depth,
            cut: body.cut,
            source,
            text_start,
            text_len,
            written: src.written,
            included_dir: src.included_dir,
        });
    }
    write_rows(names.key, &rows, alloc)
}

#[derive(Clone, Copy, Debug)]
struct Head {
    crate_key: CrateItemKey,
    row_count: usize,
    rows_off: usize,
    strings_len: usize,
    strings_off: usize,
}

impl Head {
    fn read(bytes: &[u8]) -> Result<Head, HeldBodiesError> {
        if !bytes.as_ptr().addr().is_multiple_of(ALIGN) {
            return Err(HeldBodiesError::Unaligned);
        }
        if bytes.len() < HEADER || bytes.get(..4) != Some(MAGIC.as_slice()) || le32(bytes, 4) != VERSION {
            return Err(HeldBodiesError::NotThisRecord);
        }
        check_zeros(bytes, 56, HEADER, "header pad")?;
        let crate_key = CrateItemKey(key_at(bytes, 8).0);
        let row_count = usize::try_from(le32(bytes, 40)).map_err(|_| HeldBodiesError::TooLarge { what: "row count" })?;
        let rows_off = usize::try_from(le32(bytes, 44)).map_err(|_| HeldBodiesError::TooLarge { what: "rows offset" })?;
        let strings_len = usize::try_from(le32(bytes, 48)).map_err(|_| HeldBodiesError::TooLarge { what: "strings length" })?;
        let strings_off = usize::try_from(le32(bytes, 52)).map_err(|_| HeldBodiesError::TooLarge { what: "strings offset" })?;

        if rows_off != HEADER {
            return Err(HeldBodiesError::Layout { what: "rows_off", at: 44 });
        }
        let rows_bytes = row_count.checked_mul(ROW_WIDTH).ok_or(HeldBodiesError::Past { what: "rows", at: 40 })?;
        let rows_end = rows_off.checked_add(rows_bytes).filter(|&e| e <= bytes.len()).ok_or(HeldBodiesError::Past { what: "rows", at: 40 })?;
        let expected_strings_off = rows_end.next_multiple_of(ALIGN);
        if strings_off != expected_strings_off {
            return Err(HeldBodiesError::Layout { what: "strings_off", at: 52 });
        }
        check_zeros(bytes, rows_end, strings_off, "rows section pad")?;
        let end = strings_off.checked_add(strings_len).ok_or(HeldBodiesError::Past { what: "strings", at: 48 })?;
        if end != bytes.len() {
            return Err(HeldBodiesError::Layout { what: "strings_len", at: 48 });
        }
        Ok(Head { crate_key, row_count, rows_off, strings_len, strings_off })
    }
}

#[derive(Clone, Copy, Debug)]
enum CheckMode {
    Full,
    HeaderOnly,
}

/// Proof that a 16-aligned byte slice is a valid `BZHB` v1 `HeldBodiesRecord` (Rule 74).
#[derive(Clone, Copy, Debug)]
pub struct VerifiedHeldBodies<'a> {
    bytes: &'a [u8],
    head: Head,
    mode: CheckMode,
}

impl<'a> VerifiedHeldBodies<'a> {
    /// Checks every byte of `bytes` in O(N) with zero allocation: header, alignment, section
    /// bounds, zero pads, strictly increasing `key` order, valid flags, and UTF-8 strings.
    pub fn check(bytes: &'a [u8]) -> Result<VerifiedHeldBodies<'a>, HeldBodiesError> {
        let head = Head::read(bytes)?;
        let mut strings_end = 0usize;
        for i in 0..head.row_count {
            let row = head.rows_off + i * ROW_WIDTH;
            if i > 0 {
                let prev = head.rows_off + (i - 1) * ROW_WIDTH;
                let (Some(prev_key), Some(cur_key)) = (bytes.get(prev..prev + 32), bytes.get(row..row + 32)) else {
                    return Err(HeldBodiesError::Past { what: "row key", at: row });
                };
                if prev_key >= cur_key {
                    return Err(HeldBodiesError::OutOfOrder { at: row });
                }
            }
            let Some(&flags) = bytes.get(row + 116) else {
                return Err(HeldBodiesError::Past { what: "row flags", at: row + 116 });
            };
            if flags & !FLAGS_MASK != 0 {
                return Err(HeldBodiesError::BadByte { what: "row flags", at: row + 116 });
            }
            check_zeros(bytes, row + 117, row + 120, "row flags pad")?;
            check_zeros(bytes, row + 148, row + ROW_WIDTH, "row tail pad")?;

            let written_at = usize::try_from(le32(bytes, row + 132)).map_err(|_| HeldBodiesError::TooLarge { what: "written_at" })?;
            let written_len = usize::try_from(le32(bytes, row + 136)).map_err(|_| HeldBodiesError::TooLarge { what: "written_len" })?;
            if written_at != strings_end {
                return Err(HeldBodiesError::Misplaced { what: "written", at: row + 132 });
            }
            let w_end = written_at
                .checked_add(written_len)
                .filter(|&e| e <= head.strings_len)
                .ok_or(HeldBodiesError::Past { what: "written", at: row + 136 })?;
            let Some(w_slice) = bytes.get(head.strings_off + written_at..head.strings_off + w_end) else {
                return Err(HeldBodiesError::Past { what: "written", at: row + 136 });
            };
            core::str::from_utf8(w_slice).map_err(|_| HeldBodiesError::Utf8 { what: "written", at: row + 132 })?;
            strings_end = w_end;

            let dir_at = usize::try_from(le32(bytes, row + 140)).map_err(|_| HeldBodiesError::TooLarge { what: "dir_at" })?;
            let dir_len = usize::try_from(le32(bytes, row + 144)).map_err(|_| HeldBodiesError::TooLarge { what: "dir_len" })?;
            if flags & FLAG_INCLUDED_DIR != 0 {
                if dir_at != strings_end {
                    return Err(HeldBodiesError::Misplaced { what: "included_dir", at: row + 140 });
                }
                let d_end = dir_at
                    .checked_add(dir_len)
                    .filter(|&e| e <= head.strings_len)
                    .ok_or(HeldBodiesError::Past { what: "included_dir", at: row + 144 })?;
                let Some(d_slice) = bytes.get(head.strings_off + dir_at..head.strings_off + d_end) else {
                    return Err(HeldBodiesError::Past { what: "included_dir", at: row + 144 });
                };
                core::str::from_utf8(d_slice).map_err(|_| HeldBodiesError::Utf8 { what: "included_dir", at: row + 140 })?;
                strings_end = d_end;
            } else if dir_at != 0 || dir_len != 0 {
                return Err(HeldBodiesError::BadByte { what: "unused included_dir range", at: row + 140 });
            }
        }
        if strings_end != head.strings_len {
            return Err(HeldBodiesError::Layout { what: "strings coverage", at: 48 });
        }
        Ok(VerifiedHeldBodies { bytes, head, mode: CheckMode::Full })
    }

    /// Checks only the header, alignment, and section bounds in O(1) without faulting row pages
    /// (Rule 74: CAS segments are BLAKE3-verified on open). Individual strings are UTF-8-checked
    /// lazily when read.
    pub fn check_header(bytes: &'a [u8]) -> Result<VerifiedHeldBodies<'a>, HeldBodiesError> {
        let head = Head::read(bytes)?;
        Ok(VerifiedHeldBodies { bytes, head, mode: CheckMode::HeaderOnly })
    }

    pub fn crate_key(self) -> CrateItemKey {
        self.head.crate_key
    }

    pub fn len(self) -> usize {
        self.head.row_count
    }

    pub fn is_empty(self) -> bool {
        self.head.row_count == 0
    }

    pub fn bytes(self) -> &'a [u8] {
        self.bytes
    }
}

/// Zero-copy reader of a verified `BZHB` v1 `HeldBodiesRecord`.
#[derive(Clone, Copy, Debug)]
pub struct HeldBodiesRecord<'a> {
    bytes: &'a [u8],
    head: Head,
    mode: CheckMode,
}

impl<'a> HeldBodiesRecord<'a> {
    /// Opens a verified record in O(1) with zero allocation.
    pub fn open(proof: VerifiedHeldBodies<'a>) -> HeldBodiesRecord<'a> {
        HeldBodiesRecord { bytes: proof.bytes, head: proof.head, mode: proof.mode }
    }

    pub fn crate_key(&self) -> CrateItemKey {
        self.head.crate_key
    }

    pub fn len(&self) -> usize {
        self.head.row_count
    }

    pub fn is_empty(&self) -> bool {
        self.head.row_count == 0
    }

    pub fn byte_len(&self) -> usize {
        self.bytes.len()
    }

    fn read_str(&self, at: u32, len: u32) -> Option<&'a str> {
        let at = usize::try_from(at).ok()?;
        let len = usize::try_from(len).ok()?;
        let end = at.checked_add(len)?;
        if end > self.head.strings_len {
            return None;
        }
        let start = self.head.strings_off.checked_add(at)?;
        let slice = self.bytes.get(start..start.checked_add(len)?)?;
        match self.mode {
            CheckMode::Full => {
                // SAFETY: `VerifiedHeldBodies::check` validated UTF-8 on every string range in
                // these immutable `'a` bytes.
                Some(unsafe { core::str::from_utf8_unchecked(slice) })
            }
            CheckMode::HeaderOnly => core::str::from_utf8(slice).ok(),
        }
    }

    /// Reads row `i` (`0 <= i < self.len()`).
    pub fn at(&self, i: usize) -> Option<HeldBodyRow<'a>> {
        if i >= self.head.row_count {
            return None;
        }
        let b = self.bytes;
        let row = self.head.rows_off + i * ROW_WIDTH;
        let flags = *b.get(row + 116)?;
        if flags & !FLAGS_MASK != 0 {
            return None;
        }
        let source_idx = le32(b, row + 120);
        let source = if flags & FLAG_EXPANSION != 0 {
            HeldBodySource::Expansion(source_idx)
        } else {
            HeldBodySource::File(source_idx)
        };
        let cut_raw = le32(b, row + 112);
        let written = self.read_str(le32(b, row + 132), le32(b, row + 136))?;
        let included_dir = if flags & FLAG_INCLUDED_DIR != 0 {
            Some(self.read_str(le32(b, row + 140), le32(b, row + 144))?)
        } else {
            None
        };
        Some(HeldBodyRow {
            key: key_at(b, row),
            module: key_at(b, row + 32),
            place_owner: key_at(b, row + 64),
            place_ord: le32(b, row + 96),
            loc_file: le32(b, row + 100),
            loc_offset: le32(b, row + 104),
            depth: le32(b, row + 108),
            cut: (cut_raw != NONE).then_some(cut_raw),
            source,
            text_start: le32(b, row + 124),
            text_len: le32(b, row + 128),
            written,
            included_dir,
        })
    }

    /// Binary-searches for the held body with item key `key` in O(log H).
    pub fn get(&self, key: ItemKey) -> Option<HeldBodyRow<'a>> {
        let idx = find_row(self.bytes, self.head.rows_off, ROW_WIDTH, self.head.row_count, key)?;
        self.at(idx)
    }

    /// Iterates every held body row in deterministic key order.
    pub fn iter(&self) -> impl Iterator<Item = HeldBodyRow<'a>> + use<'a> {
        let record = *self;
        (0..record.head.row_count).filter_map(move |i| record.at(i))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(tag: &str) -> ItemKey {
        ItemKey(ContentId::of("bzhb test key", tag.as_bytes()))
    }

    fn aligned_buf<'a>(bytes: &[u8], bump: blaze_own::Bump<'a>) -> &'a [u8] {
        crate::resolve::aligned(bytes, bump)
    }

    #[test]
    fn round_trip_and_determinism_of_bzhb_v1() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let arena = blaze_own::testing::TestArena::new(blaze_own::testing::TestArenaOpts { chunk: 16 << 10 });
        let bump = arena.arena().bump();
        let krate = CrateItemKey(ContentId::of("bzhb test crate", b"demo"));

        let row_a = HeldBodyRow {
            key: key("body_a"),
            module: key("mod_root"),
            place_owner: key("mod_root"),
            place_ord: 3,
            loc_file: 0,
            loc_offset: 42,
            depth: 0,
            cut: Some(2),
            source: HeldBodySource::File(0),
            text_start: 10,
            text_len: 28,
            written: "src/lib.rs",
            included_dir: None,
        };
        let row_b = HeldBodyRow {
            key: key("body_b"),
            module: key("mod_sub"),
            place_owner: key("call_1"),
            place_ord: 0,
            loc_file: 1,
            loc_offset: 120,
            depth: 2,
            cut: None,
            source: HeldBodySource::Expansion(5),
            text_start: 0,
            text_len: 64,
            written: "src/sub.rs",
            included_dir: Some("src/inc"),
        };

        // Determinism: input order does not change a single output byte (Rule 25).
        let bytes_ab = write_rows(krate, &[row_a, row_b], alloc).expect("write ab");
        let bytes_ba = write_rows(krate, &[row_b, row_a], alloc).expect("write ba");
        assert_eq!(bytes_ab.as_slice(), bytes_ba.as_slice());

        let aligned = aligned_buf(&bytes_ab, bump);
        let proof = VerifiedHeldBodies::check(aligned).expect("full check");
        let rec = HeldBodiesRecord::open(proof);
        assert_eq!(rec.crate_key(), krate);
        assert_eq!(rec.len(), 2);
        assert_eq!(rec.get(row_a.key), Some(row_a));
        assert_eq!(rec.get(row_b.key), Some(row_b));
        assert_eq!(rec.get(key("missing")), None);

        // Header-only proof agrees with full check.
        let hdr_proof = VerifiedHeldBodies::check_header(aligned).expect("header check");
        let hdr_rec = HeldBodiesRecord::open(hdr_proof);
        assert_eq!(hdr_rec.get(row_a.key), Some(row_a));
        assert_eq!(hdr_rec.get(row_b.key), Some(row_b));

        // Duplicate key rejected.
        assert_eq!(write_rows(krate, &[row_a, row_a], alloc).err(), Some(HeldBodiesError::DuplicateKey { key: row_a.key }));

        // Corrupt flag byte rejected by full check.
        let mut bad = AVec::from_slice_in(aligned, alloc);
        bad[HEADER + 116] = 0x04;
        let bad_aligned = aligned_buf(&bad, bump);
        assert!(matches!(VerifiedHeldBodies::check(bad_aligned), Err(HeldBodiesError::BadByte { what: "row flags", .. })));

        // Wrong version rejected.
        let mut old_ver = AVec::from_slice_in(aligned, alloc);
        old_ver[4..8].copy_from_slice(&0u32.to_le_bytes());
        let old_aligned = aligned_buf(&old_ver, bump);
        assert_eq!(VerifiedHeldBodies::check(old_aligned).err(), Some(HeldBodiesError::NotThisRecord));
    }

    #[test]
    fn empty_record_round_trips() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let arena = blaze_own::testing::TestArena::new(blaze_own::testing::TestArenaOpts { chunk: 16 << 10 });
        let bump = arena.arena().bump();
        let krate = CrateItemKey(ContentId::of("bzhb empty crate", b"empty"));
        let bytes = write_rows(krate, &[], alloc).expect("empty write");
        assert_eq!(bytes.len(), HEADER);
        let aligned = aligned_buf(&bytes, bump);
        let rec = HeldBodiesRecord::open(VerifiedHeldBodies::check(aligned).expect("check empty"));
        assert!(rec.is_empty());
        assert_eq!(rec.crate_key(), krate);
    }
}
