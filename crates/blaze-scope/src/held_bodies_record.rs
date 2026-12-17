//! D189 Step 1: a crate's held bodies as a content-addressed, zero-copy record (`BZHB` v2),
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
//! (`key`, `module`, `place`, `loc`, `depth`, `cut`), its file index or writing expansion's
//! call key, its byte sub-slice `(text_start, text_len)` inside that source text, and its
//! `written` / optional `included_dir` strings in the trailing UTF-8 string pool.
//!
//! # Wire layout (little-endian, 16-byte aligned sections, deterministic per Rule 25)
//! - 64-byte header (`HEADER`):
//!   - `[0..4]`: magic `b"BZHB"`
//!   - `[4..8]`: version `2u32`
//!   - `[8..40]`: `crate_key: [u8; 32]`
//!   - `[40..44]`: `row_count: u32`
//!   - `[44..48]`: `rows_off: u32` (`64`)
//!   - `[48..52]`: `strings_len: u32`
//!   - `[52..56]`: `strings_off: u32` (end of rows rounded up to 16 bytes)
//!   - `[56..64]`: 8 zero pad bytes
//! - `row_count` fixed-width rows of [`ROW_WIDTH`] (176) bytes, strictly increasing by `key`:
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
//!   - `[120..152]`: `source` (file index `u32` plus 28 zero pad bytes, or call `ItemKey`)
//!   - `[152..156]`: `text_start: u32`
//!   - `[156..160]`: `text_len: u32`
//!   - `[160..164]`: `written_at: u32`
//!   - `[164..168]`: `written_len: u32`
//!   - `[168..172]`: `included_dir_at: u32`
//!   - `[172..176]`: `included_dir_len: u32`
//! - `strings`: `strings_len` bytes of UTF-8 strings in row order, checked once by
//!   [`VerifiedHeldBodies::check`].

#![blaze::sans_io]

use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_ids::Hasher;
use blaze_own::Alloc;
use blaze_own::cap::Vec;
use crate::guarded::{GuardedVec, guard};
use blaze_surface::RecordBytes;

use crate::names_record::{find_row, key_at, le32, record_end};
use crate::resolve::CrateNames;

/// Magic bytes of a `HeldBodiesRecord`.
pub const MAGIC: [u8; 4] = *b"BZHB";
/// Current format version of `HeldBodiesRecord`.
pub const VERSION: u32 = 2;
/// Required byte alignment of every section and the record buffer itself.
pub const ALIGN: usize = blaze_format::ALIGN;
/// Fixed header size in bytes.
pub const HEADER: usize = 64;
/// Fixed row width in bytes (11 × 16-byte aligned).
pub const ROW_WIDTH: usize = 176;

const NONE: u32 = u32::MAX;
const FLAG_EXPANSION: u8 = 1;
const FLAG_INCLUDED_DIR: u8 = 1 << 1;
const FLAGS_MASK: u8 = FLAG_EXPANSION | FLAG_INCLUDED_DIR;

/// D189 `CrateScope` body-opacity record sections (`Tree` = `BZMT` v5, `HeldBodies` = `BZHB` v2),
/// companion to `names_cells::Section` for engine wiring without breaking exhaustive matches on
/// `names_cells::Section`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum BodySection {
    /// 16-aligned `TreeRecord` (`BZMT` v5) bytes.
    Tree = 4,
    /// 16-aligned `HeldBodiesRecord` (`BZHB` v2) bytes.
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
    /// The exact macro call that produced the expansion.
    Expansion(ItemKey),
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
    /// Magic or version does not match `BZHB` v2.
    NotThisRecord,
    /// A table count, offset, or string length overflows `u32`.
    TooLarge { what: &'static str },
    /// Two held bodies share the same `ItemKey`.
    DuplicateKey { key: ItemKey },
    /// A held body's text slice does not lie within its owning file or expansion text.
    TextNotInSource { key: ItemKey },
    /// A held body's owning file was not found in the crate's files.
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
    record_end(strings.len(), s.len(), 1).ok_or(HeldBodiesError::TooLarge { what: "HeldBodies strings" })?;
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
/// 16-aligned `BZHB` v2 record buffer (Rule 25).
pub fn write_rows<'b>(krate: CrateItemKey, rows: &[HeldBodyRow<'_>], alloc: Alloc<'b>) -> Result<RecordBytes<'b>, HeldBodiesError> {
    let rows_off = HEADER;
    // Both the header and each row occupy whole alignment units.
    let strings_off = record_end(rows_off, rows.len(), ROW_WIDTH).ok_or(HeldBodiesError::TooLarge { what: "rows section" })?;
    let mut order = with alloc = alloc {
        let mut order = guard(Vec::with_capacity(rows.len()), alloc);
        order.0.extend_from_iter(0..rows.len());
        order
    };
    let order = order.0.as_mut_slice();
    order.sort_unstable_by_key(|&i| rows.get(i).map(|r| r.key));
    for w in order.windows(2) {
        let [a, b] = *w else { continue };
        let (Some(ra), Some(rb)) = (rows.get(a), rows.get(b)) else { continue };
        if ra.key == rb.key {
            return Err(HeldBodiesError::DuplicateKey { key: rb.key });
        }
    }

    let mut row_bytes = RecordBytes::with_capacity_in(strings_off - rows_off, alloc);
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
        let is_exp = matches!(r.source, HeldBodySource::Expansion(_));
        let flags = (if is_exp { FLAG_EXPANSION } else { 0 }) | (if has_dir { FLAG_INCLUDED_DIR } else { 0 });
        if r.cut == Some(NONE) {
            return Err(HeldBodiesError::TooLarge { what: "HeldBodies textual cut" });
        }
        let cut = r.cut.unwrap_or(NONE);

        row_bytes.extend_from_slice(&r.key.0.0);
        row_bytes.extend_from_slice(&r.module.0.0);
        row_bytes.extend_from_slice(&r.place_owner.0.0);
        for word in [r.place_ord, r.loc_file, r.loc_offset, r.depth, cut] {
            row_bytes.extend_from_slice(&word.to_le_bytes());
        }
        row_bytes.extend_from_slice(&[flags, 0, 0, 0]);
        match r.source {
            HeldBodySource::File(idx) => {
                row_bytes.extend_from_slice(&idx.to_le_bytes());
                row_bytes.extend_from_slice(&[0; 28]);
            }
            HeldBodySource::Expansion(call) => row_bytes.extend_from_slice(&call.0.0),
        }
        for word in [r.text_start, r.text_len, written_at, written_len, dir_at, dir_len] {
            row_bytes.extend_from_slice(&word.to_le_bytes());
        }
    }

    let total = strings_off.checked_add(strings.len()).filter(|&n| isize::try_from(n).is_ok())
        .ok_or(HeldBodiesError::TooLarge { what: "HeldBodies record" })?;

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
    if out.len() != total {
        return Err(HeldBodiesError::Layout { what: "HeldBodies record length", at: out.len() });
    }
    Ok(out)
}

/// Computes the byte offset of `sub` inside `whole` using pointer arithmetic, verifying that
/// `sub` is a sub-slice of `whole`.
fn subslice_span(whole: &str, sub: &str) -> Option<(u32, u32)> {
    let base = whole.as_ptr() as usize;
    let ptr = sub.as_ptr() as usize;
    let start = ptr.checked_sub(base)?;
    let end = start.checked_add(sub.len())?;
    if end > whole.len() {
        return None;
    }
    Some((u32::try_from(start).ok()?, u32::try_from(sub.len()).ok()?))
}

/// Encodes all held bodies of a solved crate (`CrateNames::bodies`) into a `BZHB` v2 record.
pub fn write<'b>(names: &CrateNames<'_>, alloc: Alloc<'b>) -> Result<RecordBytes<'b>, HeldBodiesError> {
    let mut rows: GuardedVec<'b, HeldBodyRow<'_>> = GuardedVec::with_capacity_in(names.bodies.len(), alloc);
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
                let (start, len) = subslice_span(writer.made.text, src.text).ok_or(HeldBodiesError::TextNotInSource { key: src.key })?;
                (HeldBodySource::Expansion(writer.call), start, len)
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
        if bytes.as_ptr().align_offset(ALIGN) != 0 {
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
        if crate::names_record::padded_end(rows_end) != Some(strings_off) {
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

/// Proof that a 16-aligned byte slice is a valid `BZHB` v2 `HeldBodiesRecord` (Rule 74).
#[derive(Clone, Copy, Debug)]
pub struct VerifiedHeldBodies<'a> {
    bytes: &'a [u8],
    head: Head,
    strings: Option<&'a str>,
}

impl<'a> VerifiedHeldBodies<'a> {
    /// Checks every byte of `bytes` in O(N) with zero allocation: header, alignment, section
    /// bounds, zero pads, strictly increasing `key` order, valid flags, and UTF-8 strings.
    pub fn check(bytes: &'a [u8]) -> Result<VerifiedHeldBodies<'a>, HeldBodiesError> {
        let head = Head::read(bytes)?;
        let strings = core::str::from_utf8(&bytes[head.strings_off..])
            .map_err(|error| HeldBodiesError::Utf8 { what: "strings", at: head.strings_off + error.valid_up_to() })?;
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
            if flags & FLAG_EXPANSION == 0 {
                check_zeros(bytes, row + 124, row + 152, "file source pad")?;
            }

            let written_at = usize::try_from(le32(bytes, row + 160)).map_err(|_| HeldBodiesError::TooLarge { what: "written_at" })?;
            let written_len = usize::try_from(le32(bytes, row + 164)).map_err(|_| HeldBodiesError::TooLarge { what: "written_len" })?;
            if written_at != strings_end {
                return Err(HeldBodiesError::Misplaced { what: "written", at: row + 160 });
            }
            let w_end = written_at
                .checked_add(written_len)
                .filter(|&e| e <= head.strings_len)
                .ok_or(HeldBodiesError::Past { what: "written", at: row + 164 })?;
            if !strings.is_char_boundary(w_end) {
                return Err(HeldBodiesError::Utf8 { what: "written", at: row + 160 });
            }
            strings_end = w_end;

            let dir_at = usize::try_from(le32(bytes, row + 168)).map_err(|_| HeldBodiesError::TooLarge { what: "dir_at" })?;
            let dir_len = usize::try_from(le32(bytes, row + 172)).map_err(|_| HeldBodiesError::TooLarge { what: "dir_len" })?;
            if flags & FLAG_INCLUDED_DIR != 0 {
                if dir_at != strings_end {
                    return Err(HeldBodiesError::Misplaced { what: "included_dir", at: row + 168 });
                }
                let d_end = dir_at
                    .checked_add(dir_len)
                    .filter(|&e| e <= head.strings_len)
                    .ok_or(HeldBodiesError::Past { what: "included_dir", at: row + 172 })?;
                if !strings.is_char_boundary(d_end) {
                    return Err(HeldBodiesError::Utf8 { what: "included_dir", at: row + 168 });
                }
                strings_end = d_end;
            } else if dir_at != 0 || dir_len != 0 {
                return Err(HeldBodiesError::BadByte { what: "unused included_dir range", at: row + 168 });
            }
        }
        if strings_end != head.strings_len {
            return Err(HeldBodiesError::Layout { what: "strings coverage", at: 48 });
        }
        Ok(VerifiedHeldBodies { bytes, head, strings: Some(strings) })
    }

    /// Checks only the header, alignment, and section bounds in O(1) without faulting row pages
    /// (Rule 74: CAS segments are BLAKE3-verified on open). Individual strings are UTF-8-checked
    /// lazily when read.
    pub fn check_header(bytes: &'a [u8]) -> Result<VerifiedHeldBodies<'a>, HeldBodiesError> {
        let head = Head::read(bytes)?;
        Ok(VerifiedHeldBodies { bytes, head, strings: None })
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

/// Zero-copy reader of a verified `BZHB` v2 `HeldBodiesRecord`.
#[derive(Clone, Copy, Debug)]
pub struct HeldBodiesRecord<'a> {
    bytes: &'a [u8],
    head: Head,
    strings: Option<&'a str>,
}

impl<'a> HeldBodiesRecord<'a> {
    /// Opens a verified record in O(1) with zero allocation.
    pub fn open(proof: VerifiedHeldBodies<'a>) -> HeldBodiesRecord<'a> {
        HeldBodiesRecord { bytes: proof.bytes, head: proof.head, strings: proof.strings }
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
        if let Some(strings) = self.strings {
            return strings.get(at..end);
        }
        if end > self.head.strings_len {
            return None;
        }
        let start = self.head.strings_off.checked_add(at)?;
        let slice = self.bytes.get(start..start.checked_add(len)?)?;
        core::str::from_utf8(slice).ok()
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
        let source = if flags & FLAG_EXPANSION != 0 {
            HeldBodySource::Expansion(key_at(b, row + 120))
        } else {
            HeldBodySource::File(le32(b, row + 120))
        };
        let cut_raw = le32(b, row + 112);
        let written = self.read_str(le32(b, row + 160), le32(b, row + 164))?;
        let included_dir = if flags & FLAG_INCLUDED_DIR != 0 {
            Some(self.read_str(le32(b, row + 168), le32(b, row + 172))?)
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
            text_start: le32(b, row + 152),
            text_len: le32(b, row + 156),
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
    pub fn iter(&self) -> HeldBodyRows<'a> {
        HeldBodyRows { record: *self, rows: 0..self.head.row_count }
    }
}

/// A copy of the record view keeps iteration independent of the handle's borrow.
pub struct HeldBodyRows<'a> {
    record: HeldBodiesRecord<'a>,
    rows: core::ops::Range<usize>,
}

impl<'a> Iterator for HeldBodyRows<'a> {
    type Item = HeldBodyRow<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        self.rows.find_map(|i| self.record.at(i))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (0, Some(self.rows.len()))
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
    fn round_trip_and_determinism_of_bzhb_v2() {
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
            source: HeldBodySource::Expansion(key("call_1")),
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

        // A valid UTF-8 pool can still have a field boundary inside a code point.
        let unicode = HeldBodyRow { written: "é", included_dir: Some("d"), ..row_b };
        let mut split = write_rows(krate, &[unicode], alloc).expect("write unicode path");
        split[HEADER + 164..HEADER + 168].copy_from_slice(&1u32.to_le_bytes());
        split[HEADER + 168..HEADER + 172].copy_from_slice(&1u32.to_le_bytes());
        split[HEADER + 172..HEADER + 176].copy_from_slice(&2u32.to_le_bytes());
        let split = aligned_buf(&split, bump);
        assert!(matches!(VerifiedHeldBodies::check(split), Err(HeldBodiesError::Utf8 { what: "written", .. })));
        let lazy = VerifiedHeldBodies::check_header(split).expect("valid header");
        assert_eq!(HeldBodiesRecord::open(lazy).at(0), None);

        // Duplicate key rejected.
        assert_eq!(write_rows(krate, &[row_a, row_a], alloc).err(), Some(HeldBodiesError::DuplicateKey { key: row_a.key }));

        // Corrupt flag byte rejected by full check.
        let mut bad = GuardedVec::from_slice_in(aligned, alloc);
        bad[HEADER + 116] = 0x04;
        let bad_aligned = aligned_buf(&bad, bump);
        assert!(matches!(VerifiedHeldBodies::check(bad_aligned), Err(HeldBodiesError::BadByte { what: "row flags", .. })));

        // Wrong version rejected.
        let mut old_ver = GuardedVec::from_slice_in(aligned, alloc);
        old_ver[4..8].copy_from_slice(&1u32.to_le_bytes());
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
