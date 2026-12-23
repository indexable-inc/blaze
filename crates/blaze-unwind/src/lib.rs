//! The platform's own unwind index of an image, from neutral rows (NATIVE.md 3.6): Mach-O's
//! `__TEXT,__unwind_info` and ELF's `.eh_frame_hdr`. The system unwinder finds both for a loaded
//! image by itself (`_dyld_find_unwind_sections`; `dl_iterate_phdr` and `PT_GNU_EH_FRAME`), so
//! nothing registers them. The rows are neutral so the export of Rust unwind tables (UNWIND.md
//! P10) writes its `__unwind_info` with the same writer.
//!
//! `__unwind_info` (`<mach-o/compact_unwind_encoding.h>`): a header
//! (`unwind_info_section_header`: version 1, the common encodings, the personalities, the
//! first-level index), the personality array (image offsets of pointer cells, at most three:
//! `UNWIND_PERSONALITY_MASK` is two bits, index 0 meaning none), the first-level index
//! (`unwind_info_section_header_index_entry`, one per second-level page and a last one whose
//! `functionOffset` is the end of the last function), the LSDA index
//! (`unwind_info_section_header_lsda_index_entry`, sorted by function), then the second-level
//! pages. This writer uses only regular pages (`UNWIND_SECOND_LEVEL_REGULAR`, 2: each entry a
//! function offset and its whole encoding) of at most 511 entries (a 4096-byte page, as ld64
//! sizes them); compressed pages are an optimization of size, not of meaning. A regular entry
//! has no length: the unwinder takes the next entry's start as its end, so a gap between one
//! row's end and the next row's start gets an entry of encoding 0 ("no unwind information"),
//! or the function in the gap would unwind with its neighbour's rule.
//!
//! `.eh_frame_hdr` (LSB 5.0, "The .eh_frame_hdr section"): version 1, `eh_frame_ptr_enc`
//! `DW_EH_PE_pcrel | DW_EH_PE_sdata4`, `fde_count_enc` `DW_EH_PE_udata4`, `table_enc`
//! `DW_EH_PE_datarel | DW_EH_PE_sdata4`, then the binary search table of (initial location, FDE
//! address) pairs, both relative to the header's start, sorted by initial location.
//!
//! The byte writers reserve space fallibly in a caller-owned buffer. Callers with a
//! different sink can measure it with [`unwind_info_len`] and use [`write_unwind_info`].

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use blaze_leb128::{LebError, read_i64, read_u64};
use blaze_own::{Alloc, AllocFailure, Int, blaze_int::idx, cap::Vec};

/// One function's unwind row, at image-relative addresses (base 0 is the image's header).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Row { pub start: u64, pub length: u32, pub encoding: u32, pub personality: Option<u64> /* GOT cell address */, pub lsda: Option<u64> }

/// Why an unwind index could not be written. A start, end, cell or LSDA address at or above 4 GiB (the
/// format's offsets are 32-bit) is refused as `Unsorted { at }` naming it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnwindInfoError { TooManyPersonalities { most: u32 }, Unsorted { at: u64 }, BadFde { at: u64 } }

/// `UNWIND_PERSONALITY_MASK` (`0x30000000`) holds a 1-based index: three personalities at most.
pub const MOST_PERSONALITIES: u32 = 3;
const UNWIND_SECTION_VERSION: u32 = 1;
const UNWIND_SECOND_LEVEL_REGULAR: u32 = 2;
const UNWIND_PERSONALITY_MASK: u32 = 0x3000_0000;
const UNWIND_HAS_LSDA: u32 = 0x4000_0000;
const HEADER_LEN: usize = 7 * 4;
const INDEX_ENTRY_LEN: usize = 3 * 4;
const LSDA_ENTRY_LEN: usize = 2 * 4;
const PAGE_HEADER_LEN: usize = 4 + 2 + 2;
const PAGE_ENTRY_LEN: usize = 2 * 4;
/// Entries of one regular page: (4096 - 8) / 8.
const PAGE_ENTRIES: usize = 511;
const PAGE_LEN: usize = PAGE_HEADER_LEN + PAGE_ENTRIES * PAGE_ENTRY_LEN;

fn off32(at: u64) -> Result<u32, UnwindInfoError> {
    let Ok(offset) = u32::try_from(at) else {
        return Err(UnwindInfoError::Unsorted { at });
    };
    Ok(offset)
}

/// What the rows make: checked once, before anything is written.
struct Shape {
    personalities: [u32; idx(MOST_PERSONALITIES)],
    count: usize,
    entries: usize,
    lsdas: usize,
    end: u32,
}

// Nonempty entries (including gaps) cover disjoint nonempty ranges
// in a 32-bit address space. Even a full page per entry fits in u64.
fn after(base: u64, count: usize, stride: usize) -> u64 {
    base.strict_add(count.widen_to::<u64>().strict_mul(stride.widen_to::<u64>()))
}

impl Shape {
    fn pages(&self) -> usize {
        self.entries.div_ceil(PAGE_ENTRIES)
    }

    fn index_base(&self) -> u64 {
        after(HEADER_LEN.widen_to::<u64>(), self.count, 4)
    }

    fn lsda_base(&self) -> u64 {
        after(self.index_base(), self.pages().strict_add(1), INDEX_ENTRY_LEN)
    }

    fn pages_base(&self) -> u64 {
        after(self.lsda_base(), self.lsdas, LSDA_ENTRY_LEN)
    }

    fn len(&self) -> Result<usize, UnwindInfoError> {
        let headers = after(self.pages_base(), self.pages(), PAGE_HEADER_LEN);
        let bytes = after(headers, self.entries, PAGE_ENTRY_LEN);
        let len = idx(off32(bytes)?);
        if len > isize::MAX.unsigned_abs() {
            return Err(UnwindInfoError::Unsorted { at: bytes });
        }
        Ok(len)
    }

    /// The 1-based index of personality cell `cell`, as the encoding's two bits hold it.
    fn personality(&self, cell: u32) -> u32 {
        for (index, &value) in (1..=MOST_PERSONALITIES).zip(self.personalities.iter().take(self.count)) {
            if value == cell {
                return index;
            }
        }
        0
    }
}

fn shape(rows: &[Row]) -> Result<Shape, UnwindInfoError> {
    let mut s = Shape { personalities: [0; idx(MOST_PERSONALITIES)], count: 0, entries: 0, lsdas: 0, end: 0 };
    let mut prev: Option<u64> = None;
    for row in rows {
        let start = off32(row.start)?;
        if prev.is_some_and(|last| row.start <= last) || start < s.end {
            return Err(UnwindInfoError::Unsorted { at: row.start });
        }
        prev = Some(row.start);
        // A regular page derives each end from the next start. An empty row
        // would duplicate the following gap's start or the final sentinel.
        let personality = row.personality.map(off32).transpose()?;
        if let Some(lsda) = row.lsda {
            off32(lsda)?;
        }
        if row.length == 0 {
            continue;
        }
        if s.entries != 0 && start > s.end {
            s.entries = s.entries.strict_add(1);
        }
        s.end = off32(u64::from(start).strict_add(u64::from(row.length)))?;
        s.entries = s.entries.strict_add(1);
        if let Some(cell) = personality {
            if s.personality(cell) == 0 {
                *s.personalities.get_mut(s.count)
                    .ok_or(UnwindInfoError::TooManyPersonalities { most: MOST_PERSONALITIES })? = cell;
                s.count = s.count.strict_add(1);
            }
        }
        if row.lsda.is_some() {
            s.lsdas = s.lsdas.strict_add(1);
        }
    }
    Ok(s)
}

/// The entries of the second-level pages: every nonempty row, and an entry of encoding 0 at a row's end
/// when the next row starts later. Run only over rows `shape` accepted.
struct Entries<'r> {
    rows: &'r [Row],
    prev_end: Option<u64>,
}

impl Iterator for Entries<'_> {
    type Item = (u64, Option<Row>);

    fn next(&mut self) -> Option<Self::Item> {
        let (row, rest) = loop {
            let (&row, rest) = self.rows.split_first()?;
            if row.length != 0 {
                break (row, rest);
            }
            self.rows = rest;
        };
        if let Some(end) = self.prev_end.filter(|&end| row.start > end) {
            self.prev_end = None;
            return Some((end, None));
        }
        self.rows = rest;
        self.prev_end = Some(row.start.strict_add(u64::from(row.length)));
        Some((row.start, Some(row)))
    }
}

fn entries(rows: &[Row]) -> Entries<'_> {
    Entries { rows, prev_end: None }
}

/// The bytes `unwind_info` appends for `rows`.
pub fn unwind_info_len(rows: &[Row]) -> Result<usize, UnwindInfoError> {
    shape(rows)?.len()
}

/// Failure before committing a Mach-O index to a byte buffer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AppendError {
    Index(UnwindInfoError),
    Allocation(AllocFailure),
}

/// Append Mach-O `__unwind_info` to a buffer owned by `alloc`. On error the
/// caller's original bytes are unchanged.
pub fn unwind_info(rows: &[Row], out: &mut Vec<u8>, alloc: Alloc<'_>) -> Result<(), AppendError> {
    let s = shape(rows).map_err(AppendError::Index)?;
    let len = s.len().map_err(AppendError::Index)?;
    let start = out.len();
    with alloc = alloc {
        out.try_reserve(len).map_err(AppendError::Allocation)?;
        if let Err(error) = emit_index(rows, s, |word| out.extend_from_slice(&word.to_le_bytes())) {
            out.truncate(start);
            return Err(AppendError::Index(error));
        }
    }
    Ok(())
}

/// Emit the same index one word at a time. The caller supplies the sink for
/// each little-endian word.
pub fn write_unwind_info(rows: &[Row], put32: impl FnMut(u32)) -> Result<(), UnwindInfoError> {
    let s = shape(rows)?;
    s.len()?; // All page and LSDA offsets below fit both usize and u32.
    emit_index(rows, s, put32)
}

fn emit_index(rows: &[Row], s: Shape, mut put32: impl FnMut(u32)) -> Result<(), UnwindInfoError> {
    let pages = s.pages();
    let lsda_base = s.lsda_base();
    let pages_base = s.pages_base();
    // unwind_info_section_header
    put32(UNWIND_SECTION_VERSION);
    put32(off32(HEADER_LEN.widen_to::<u64>())?); // commonEncodingsArraySectionOffset
    put32(0); // commonEncodingsArrayCount
    put32(off32(HEADER_LEN.widen_to::<u64>())?); // personalityArraySectionOffset
    put32(off32(s.count.widen_to::<u64>())?);
    put32(off32(s.index_base())?); // indexSectionOffset
    put32(off32(pages.strict_add(1).widen_to::<u64>())?); // indexCount
    for &cell in s.personalities.iter().take(s.count) {
        put32(cell);
    }
    // The first-level index: a page's first function and the LSDA entries before it.
    let mut lsdas_before = 0usize;
    for (k, (start, row)) in entries(rows).enumerate() {
        if k % PAGE_ENTRIES == 0 {
            put32(off32(start)?);
            put32(off32(after(pages_base, k / PAGE_ENTRIES, PAGE_LEN))?);
            put32(off32(after(lsda_base, lsdas_before, LSDA_ENTRY_LEN))?);
        }
        if row.is_some_and(|r| r.lsda.is_some()) {
            lsdas_before = lsdas_before.strict_add(1);
        }
    }
    put32(s.end);
    put32(0);
    put32(off32(pages_base)?);
    // The LSDA index, in function order.
    for row in rows.iter().filter(|row| row.length != 0) {
        if let Some(lsda) = row.lsda {
            put32(off32(row.start)?);
            put32(off32(lsda)?);
        }
    }
    // The regular second-level pages.
    for (k, (start, row)) in entries(rows).enumerate() {
        if k % PAGE_ENTRIES == 0 {
            let here = s.entries.strict_sub(k).min(PAGE_ENTRIES);
            put32(UNWIND_SECOND_LEVEL_REGULAR);
            // Two little-endian u16 fields, entryPageOffset followed by entryCount.
            put32(off32(PAGE_HEADER_LEN.widen_to::<u64>())? | (off32(here.widen_to::<u64>())? << 16));
        }
        let encoding = match row {
            None => 0,
            Some(r) => {
                let personality = match r.personality {
                    Some(cell) => s.personality(off32(cell)?),
                    None => 0,
                };
                let lsda = if r.lsda.is_some() { UNWIND_HAS_LSDA } else { 0 };
                (r.encoding & !(UNWIND_PERSONALITY_MASK | UNWIND_HAS_LSDA)) | (personality << 28) | lsda
            }
        };
        put32(off32(start)?);
        put32(encoding);
    }
    Ok(())
}

// ---- .eh_frame_hdr ----

const DW_EH_PE_ABSPTR: u8 = 0x00;
const DW_EH_PE_ULEB128: u8 = 0x01;
const DW_EH_PE_UDATA2: u8 = 0x02;
const DW_EH_PE_UDATA4: u8 = 0x03;
const DW_EH_PE_UDATA8: u8 = 0x04;
const DW_EH_PE_SLEB128: u8 = 0x09;
const DW_EH_PE_SDATA2: u8 = 0x0a;
const DW_EH_PE_SDATA4: u8 = 0x0b;
const DW_EH_PE_SDATA8: u8 = 0x0c;
const DW_EH_PE_PCREL: u8 = 0x10;
const DW_EH_PE_DATAREL: u8 = 0x30;
const DW_EH_PE_FUNCREL: u8 = 0x40;
const DW_EH_PE_OMIT: u8 = 0xff;
const HDR_LEN: usize = 12;

fn bad(eh_frame_at: u64, at: usize) -> UnwindInfoError {
    UnwindInfoError::BadFde { at: eh_frame_at.saturating_add(at.widen_to::<u64>()) }
}

// The frame index reports the address of the record that cannot be
// decoded, including when its CIE contains a malformed LEB field.
fn frame_leb<T>(field: Result<T, LebError>, error: UnwindInfoError) -> Result<T, UnwindInfoError> {
    match field {
        Ok(value) => Ok(value),
        Err(LebError::Truncated | LebError::Overflow | LebError::NotShortest { .. }
            | LebError::PlaceTooSmall { .. }) => Err(error),
    }
}

fn augmentation_len(b: &[u8], at: &mut usize, error: UnwindInfoError) -> Result<usize, UnwindInfoError> {
    let len = frame_leb(read_u64(b, at), error)?;
    let Ok(len) = usize::try_from(len) else { return Err(error) };
    Ok(len)
}

fn read32(b: &[u8], at: usize) -> Option<u32> {
    let s = b.get(at..at.checked_add(4)?)?;
    let mut w = [0u8; 4];
    w.copy_from_slice(s);
    Some(u32::from_le_bytes(w))
}

fn read64(b: &[u8], at: usize) -> Option<u64> {
    let s = b.get(at..at.checked_add(8)?)?;
    let mut w = [0u8; 8];
    w.copy_from_slice(s);
    Some(u64::from_le_bytes(w))
}


/// The size of a pointer of encoding `enc` (low four bits), or None for one this reader refuses.
fn pointer_size(enc: u8) -> Option<usize> {
    match enc & 0x0f {
        DW_EH_PE_ABSPTR | DW_EH_PE_UDATA8 | DW_EH_PE_SDATA8 => Some(8),
        DW_EH_PE_UDATA4 | DW_EH_PE_SDATA4 => Some(4),
        _ => None,
    }
}

/// Validate the format in the CIE even when no FDE supplies an LSDA.
#[derive(Clone, Copy)]
enum Pointer {
    Fixed(usize),
    UnsignedLeb,
    SignedLeb,
}

fn pointer(enc: u8, error: UnwindInfoError) -> Result<Pointer, UnwindInfoError> {
    if (enc & 0x70) > DW_EH_PE_FUNCREL {
        return Err(error);
    }
    match enc & 0x0f {
        DW_EH_PE_ULEB128 => Ok(Pointer::UnsignedLeb),
        DW_EH_PE_SLEB128 => Ok(Pointer::SignedLeb),
        DW_EH_PE_UDATA2 | DW_EH_PE_SDATA2 => Ok(Pointer::Fixed(2)),
        _ => pointer_size(enc).map(Pointer::Fixed).ok_or(error),
    }
}

fn skip_encoded_pointer(b: &[u8], at: &mut usize, format: Pointer, error: UnwindInfoError) -> Result<(), UnwindInfoError> {
    let width = match format {
        Pointer::UnsignedLeb => return frame_leb(read_u64(b, at), error).map(|_| ()),
        Pointer::SignedLeb => return frame_leb(read_i64(b, at), error).map(|_| ()),
        Pointer::Fixed(width) => width,
    };
    let next = at.checked_add(width).ok_or(error)?;
    b.get(*at..next).ok_or(error)?;
    *at = next;
    Ok(())
}

#[derive(Clone, Copy)]
struct Cie {
    encoding: u8,
    // Outer None means no z augmentation. Inner None means no LSDA.
    augmentation: Option<Option<Pointer>>,
}

/// The FDE pointer encoding (augmentation `R`) of the CIE at `cie` (LSB 5.0, "The Common
/// Information Entry Format"); `DW_EH_PE_absptr` when the augmentation has no `R`.
fn read_cie(b: &[u8], cie: usize, error: UnwindInfoError) -> Result<Cie, UnwindInfoError> {
    let length = read32(b, cie).ok_or(error)?;
    if length < 4 || length == u32::MAX {
        return Err(error);
    }
    let length = idx(length);
    let id_at = cie.checked_add(4).ok_or(error)?;
    let end = id_at.checked_add(length).ok_or(error)?;
    let b = b.get(..end).ok_or(error)?;
    if read32(b, id_at).ok_or(error)? != 0 {
        return Err(error);
    }
    let mut at = id_at.strict_add(4);
    let version = *b.get(at).ok_or(error)?;
    at = at.strict_add(1);
    let aug_start = at;
    // A shared CIE can be read once per FDE. Bound its augmentation to the
    // supported flags, each of which describes at most one field.
    let aug_len = b.get(at..).ok_or(error)?.iter().take(b"zRPLSBGN".len() + 1).position(|&c| c == 0).ok_or(error)?;
    at = at.strict_add(aug_len);
    let aug = b.get(aug_start..at).ok_or(error)?;
    at = at.strict_add(1);
    match version {
        1 | 3 => {}
        4 => {
            if b.get(at..at.strict_add(2)).ok_or(error)? != [8, 0] {
                return Err(error);
            }
            at = at.strict_add(2);
        }
        _ => return Err(error),
    }
    if frame_leb(read_u64(b, &mut at), error)? == 0 {
        return Err(error); // zero code alignment factor
    }
    let _data_alignment = frame_leb(read_i64(b, &mut at), error)?;
    if version == 1 {
        b.get(at).ok_or(error)?;
        at = at.strict_add(1); // return address register, a byte in version 1
    } else {
        let _return_register = frame_leb(read_u64(b, &mut at), error)?;
    }
    let Some((&prefix, flags)) = aug.split_first() else {
        return Ok(Cie { encoding: DW_EH_PE_ABSPTR, augmentation: None });
    };
    if prefix != b'z' {
        return Err(error);
    }
    let len = augmentation_len(b, &mut at, error)?;
    let limit = at.checked_add(len).ok_or(error)?;
    let b = b.get(..limit).ok_or(error)?;
    let mut encoding = DW_EH_PE_ABSPTR;
    let mut lsda = None;
    for (i, &flag) in flags.iter().enumerate() {
        if flags.get(..i).ok_or(error)?.contains(&flag) {
            return Err(error);
        }
        match flag {
            b'R' => {
                encoding = *b.get(at).ok_or(error)?;
                at = at.strict_add(1);
            }
            b'P' => {
                let enc = *b.get(at).ok_or(error)?;
                at = at.strict_add(1);
                skip_encoded_pointer(b, &mut at, pointer(enc, error)?, error)?;
            }
            b'L' => {
                let enc = *b.get(at).ok_or(error)?;
                if enc != DW_EH_PE_OMIT {
                    lsda = Some(pointer(enc, error)?);
                }
                at = at.strict_add(1);
            }
            b'S' | b'B' | b'G' | b'N' => {}
            _ => return Err(error),
        }
    }
    if at != b.len() {
        return Err(error);
    }
    if encoding & 0xf0 != 0 && encoding & 0xf0 != DW_EH_PE_PCREL {
        return Err(error);
    }
    pointer_size(encoding).ok_or(error)?;
    Ok(Cie { encoding, augmentation: Some(lsda) })
}

/// The FDE's initial location, an image-relative address: its `pc_begin` read by `enc`.
fn pc_begin(b: &[u8], at: usize, enc: u8, eh_frame_at: u64) -> Option<u64> {
    let raw = match enc & 0x0f {
        DW_EH_PE_ABSPTR | DW_EH_PE_UDATA8 | DW_EH_PE_SDATA8 => read64(b, at)?,
        DW_EH_PE_UDATA4 => u64::from(read32(b, at)?),
        DW_EH_PE_SDATA4 => {
            let signed = i32::from_le_bytes(read32(b, at)?.to_le_bytes());
            u64::from_le_bytes(i64::from(signed).to_le_bytes())
        }
        _ => return None,
    };
    match enc & 0xf0 {
        0 => Some(raw),
        DW_EH_PE_PCREL => {
            let base = eh_frame_at.checked_add(at.widen_to::<u64>())?;
            match enc & 0x0f {
                DW_EH_PE_SDATA4 | DW_EH_PE_SDATA8 => base.checked_add_signed(i64::from_le_bytes(raw.to_le_bytes())),
                _ => base.checked_add(raw),
            }
        }
        _ => None,
    }
}

/// Walks the records of a relocated `.eh_frame`; calls `fde(at, initial location)` per FDE.
fn each_fde(eh_frame: &[u8], eh_frame_at: u64, mut fde: impl FnMut(usize, u64) -> Result<(), UnwindInfoError>) -> Result<(), UnwindInfoError> {
    eh_frame_at.checked_add(eh_frame.len().widen_to::<u64>()).ok_or(bad(eh_frame_at, 0))?;
    let mut at = 0usize;
    let mut cached = None;
    let mut known_cies: [Option<(usize, Result<Cie, ()>)>; 16] = [None; 16];
    let mut known_count = 0usize;
    let mut all_cies_cached = true;
    let mut last_older: [Option<(usize, Cie)>; 4] = [None; 4];
    let mut last_older_next = 0usize;
    let mut invalid_cie = None;
    while at < eh_frame.len() {
        let length = read32(eh_frame, at).ok_or(bad(eh_frame_at, at))?;
        let id_at = at.strict_add(4); // read32 consumed this word
        if length == 0 {
            let padding = eh_frame.get(id_at..).ok_or(bad(eh_frame_at, at))?;
            if padding.iter().any(|&byte| byte != 0) {
                return Err(bad(eh_frame_at, id_at));
            }
            break; // terminator followed only by padding
        }
        if length == u32::MAX {
            return Err(bad(eh_frame_at, at)); // 64-bit DWARF is not written by any aarch64 compiler
        }
        let length = idx(length);
        let end = id_at.checked_add(length).ok_or(bad(eh_frame_at, at))?;
        if length < 4 {
            return Err(bad(eh_frame_at, at));
        }
        let record = eh_frame.get(..end).ok_or(bad(eh_frame_at, at))?;
        let id = read32(record, id_at).ok_or(bad(eh_frame_at, at))?;
        if id == 0 {
            let cie = read_cie(record, at, bad(eh_frame_at, at));
            // Diagnose a bad reference at the FDE as before, but also
            // reject malformed CIEs that have no referring FDE.
            if cie.is_err() && invalid_cie.is_none() {
                invalid_cie = Some(at);
            }
            if let Some(slot) = known_cies.get_mut(known_count) {
                *slot = Some((at, cie.map_err(|_| ())));
                known_count = known_count.strict_add(1);
            } else {
                all_cies_cached = false;
            }
            cached = Some((at, cie));
        } else {
            let error = bad(eh_frame_at, at);
            let id = idx(id);
            let offset = id_at.checked_sub(id).ok_or(error)?;
            let cie = match cached {
                Some((pos, Ok(info))) if pos == offset => Ok(info),
                Some((pos, Err(_))) if pos == offset => Err(error),
                Some((pos, _)) if offset < pos => {
                    if let Some(&(_, info)) = last_older
                        .iter()
                        .flatten()
                        .find(|&&(old_pos, _)| old_pos == offset)
                    {
                        Ok(info)
                    } else if let Some((_, found)) = known_cies
                        .get(..known_count)
                        .unwrap_or_default()
                        .iter()
                        .flatten()
                        .find(|&&(cie_pos, _)| cie_pos == offset)
                    {
                        found.map_err(|()| error)
                    } else if all_cies_cached {
                        // Every genuine prior CIE record fit in `known_cies`, so `offset`
                        // cannot start a real CIE record.
                        Err(error)
                    } else {
                        // An older CIE must start a record, even if an FDE body
                        // contains bytes that would parse as a CIE.
                        let mut cur = 0usize;
                        while cur < offset {
                            let len = read32(eh_frame, cur).ok_or(error)?;
                            if len < 4 || len == u32::MAX {
                                return Err(error);
                            }
                            let len = idx(len);
                            cur = cur.checked_add(4).ok_or(error)?.checked_add(len).ok_or(error)?;
                        }
                        if cur != offset {
                            return Err(error);
                        }
                        let info = read_cie(eh_frame.get(..pos).ok_or(error)?, offset, error)?;
                        if let Some(slot) = last_older.get_mut(last_older_next) {
                            *slot = Some((offset, info));
                            last_older_next = last_older_next.strict_add(1) % last_older.len();
                        }
                        Ok(info)
                    }
                }
                Some(_) | None => return Err(error),
            }?;
            let enc = cie.encoding;
            let width = pointer_size(enc).ok_or(error)?;
            let pc_at = id_at.strict_add(4);
            let initial = pc_begin(record, pc_at, enc, eh_frame_at).ok_or(error)?;
            let range_at = pc_at.checked_add(width).ok_or(error)?;
            // pc_range uses only the format bits, never the application base.
            let range = pc_begin(record, range_at, enc & 0x0f, 0).ok_or(error)?;
            if initial.checked_add(range).is_none()
                || (enc & 0x08 != 0 && i64::try_from(range).is_err())
            {
                return Err(error);
            }
            if let Some(lsda) = cie.augmentation {
                let mut pos = range_at.checked_add(width).ok_or(error)?;
                let len = augmentation_len(record, &mut pos, error)?;
                let limit = pos.checked_add(len).ok_or(error)?;
                if len > 0 {
                    let data = record.get(..limit).ok_or(error)?;
                    skip_encoded_pointer(data, &mut pos, lsda.ok_or(error)?, error)?;
                }
                if pos != limit {
                    return Err(error);
                }
            }
            fde(at, initial)?;
        }
        at = end;
    }
    if let Some(offset) = invalid_cie {
        return Err(bad(eh_frame_at, offset));
    }
    Ok(())
}

/// ELF header size before relocation, given the retained FDE count.
pub fn header_size(count: u32) -> u64 {
    after(HDR_LEN.widen_to::<u64>(), idx(count), 8)
}

/// The bytes `eh_frame_hdr` appends for `eh_frame`.
pub fn eh_frame_hdr_len(eh_frame: &[u8], eh_frame_at: u64) -> Result<usize, UnwindInfoError> {
    let mut count = 0u32;
    each_fde(eh_frame, eh_frame_at, |at, _| {
        count = count.checked_add(1).ok_or(bad(eh_frame_at, at))?;
        Ok(())
    })?;
    let Ok(len) = isize::try_from(header_size(count)) else { return Err(bad(eh_frame_at, 0)) };
    Ok(len.unsigned_abs())
}

/// Appends `.eh_frame_hdr` for the relocated `eh_frame` placed at `eh_frame_at`, the header to
/// be placed at `hdr_at` (both image-relative).
pub fn eh_frame_hdr(eh_frame: &[u8], eh_frame_at: u64, hdr_at: u64, out: &mut Vec<u8>) -> Result<(), UnwindInfoError> using alloc: Alloc<'_> {
    let rel = |value: u64, field: i128, at: u64| -> Result<i32, UnwindInfoError> {
        let Ok(delta) = i32::try_from(i128::from(value).strict_sub(i128::from(hdr_at)).strict_sub(field)) else {
            return Err(UnwindInfoError::BadFde { at });
        };
        Ok(delta)
    };
    let start = out.len();
    hdr_at.checked_add(HDR_LEN.widen_to::<u64>()).ok_or(bad(hdr_at, 0))?;
    let ptr = rel(eh_frame_at, 4, eh_frame_at)?;
    let limit = isize::MAX.unsigned_abs();
    let available = limit.checked_sub(start).ok_or(bad(hdr_at, 0))?.widen_to::<u64>();
    if available < HDR_LEN.widen_to::<u64>() {
        return Err(bad(hdr_at, 0));
    }
    // The ELF API identifies an unwritable header by its image address.
    let header_error = |cause| match cause {
        AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. } => bad(hdr_at, 0),
    };
    out.try_reserve(HDR_LEN).map_err(header_error)?;
    out.extend_from_slice(&[1, DW_EH_PE_PCREL | DW_EH_PE_SDATA4, DW_EH_PE_UDATA4, DW_EH_PE_DATAREL | DW_EH_PE_SDATA4]);
    out.extend_from_slice(&ptr.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes()); // the count, set below
    let mut count = 0u32;
    if let Err(error) = each_fde(eh_frame, eh_frame_at, |at, initial| {
        let fde_at = eh_frame_at.checked_add(at.widen_to::<u64>()).ok_or(bad(eh_frame_at, at))?;
        count = count.checked_add(1).ok_or(bad(eh_frame_at, at))?;
        if header_size(count) > available {
            return Err(bad(hdr_at, 0));
        }
        hdr_at.checked_add(header_size(count)).ok_or(bad(hdr_at, 0))?;
        out.try_reserve(8).map_err(header_error)?;
        out.extend_from_slice(&rel(initial, 0, fde_at)?.to_le_bytes());
        out.extend_from_slice(&rel(fde_at, 0, fde_at)?.to_le_bytes());
        Ok(())
    }) {
        out.truncate(start);
        return Err(error);
    }
    let bytes = out.as_mut_slice();
    let Some((header, entries)) = bytes.get_mut(start..).and_then(|b| b.split_first_chunk_mut::<HDR_LEN>()) else {
        out.truncate(start);
        return Err(bad(hdr_at, 0));
    };
    let Some(count_bytes) = header.last_chunk_mut::<4>() else {
        out.truncate(start);
        return Err(bad(hdr_at, 0));
    };
    *count_bytes = count.to_le_bytes();
    let (table, _) = entries.as_chunks_mut::<8>();
    table.sort_unstable_by_key(|&[a, b, c, d, e, f, g, h]| {
        (i32::from_le_bytes([a, b, c, d]), i32::from_le_bytes([e, f, g, h]))
    });
    Ok(())
}

#[cfg(test)]
mod tests {
    use blaze_own::Int;

    use super::{Row, UnwindInfoError, Vec, eh_frame_hdr, eh_frame_hdr_len, unwind_info_len, write_unwind_info};

    const ROW: Row = Row { start: 0, length: 2, encoding: 0, personality: None, lsda: None };

    #[test]
    fn empty_index_and_page_crossing_match_measurement() {
        assert_eq!(unwind_info_len(&[]), Ok(40));
        let mut rows = [ROW; 257];
        for (i, row) in rows.iter_mut().enumerate() {
            row.start = i.widen_to::<u64>() * 4;
        }
        // 256 rows with gaps fill exactly one page. The next gap starts page two.
        for (n, len) in [(256, 52 + 4096), (257, 64 + 4096 + 24)] {
            let mut bytes = 0;
            assert_eq!(unwind_info_len(&rows[..n]), Ok(len));
            assert_eq!(write_unwind_info(&rows[..n], |_| bytes += 4), Ok(()));
            assert_eq!(bytes, len);
        }
    }

    #[test]
    fn index_refusal_preserves_the_prefix() {
        let failing = blaze_own::Erased::new(blaze_own::testing::FailAt::at(blaze_own::testing::heap().alloc(), 1));
        let alloc = failing.handle();
        let mut out = blaze_own::LinearGuard::new(Vec::new(), |v| blaze_own::DropWith::drop_with(v, alloc));
        assert_eq!(super::unwind_info(&[], &mut out, alloc), Ok(()));
        let mut prefix = [0u8; 40];
        prefix.copy_from_slice(out.as_slice());
        assert!(matches!(super::unwind_info(&[ROW], &mut out, alloc), Err(super::AppendError::Allocation(_))));
        assert_eq!(out.as_slice(), prefix.as_slice());
        assert!(matches!(super::unwind_info(&[ROW, ROW], &mut out, alloc), Err(super::AppendError::Index(_))));
        assert_eq!(out.as_slice(), prefix.as_slice());
    }

    #[test]
    fn invalid_rows_never_emit_a_prefix() {
        let rows = [ROW, Row { start: 2, length: 0, ..ROW }];
        let mut bytes = 0;
        assert_eq!(write_unwind_info(&rows, |_| bytes += 4), Ok(()));
        assert_eq!(unwind_info_len(&rows), Ok(bytes));
        assert_eq!(unwind_info_len(&[ROW]), Ok(bytes));

        let limit = 1u64 << 32;
        assert!(unwind_info_len(&[Row { start: limit - 3, ..ROW }]).is_ok());
        for row in [
            Row { start: limit, length: 0, ..ROW },
            Row { start: limit - 2, ..ROW },
            Row { start: u64::MAX, ..ROW },
            Row { personality: Some(limit), ..ROW },
            Row { lsda: Some(limit), ..ROW },
        ] {
            let mut words = 0;
            assert!(write_unwind_info(&[row], |_| words += 1).is_err());
            assert_eq!(words, 0);
        }
        for start in [0, 2, 3] {
            assert_eq!(unwind_info_len(&[Row { start: 2, ..ROW }, Row { start, ..ROW }]),
                Err(UnwindInfoError::Unsorted { at: start }));
        }
    }

    #[test]
    fn empty_row_does_not_duplicate_a_gap_or_emit_an_lsda() {
        let empty = Row { start: 3, length: 0, lsda: Some(24), personality: Some(8), ..ROW };
        let last = Row { start: 5, ..ROW };
        let mut words = [0u32; 21];
        let mut at = 0;
        let rows = [ROW, empty, last];
        assert_eq!(write_unwind_info(&rows, |w| { words[at] = w; at += 1; }), Ok(()));
        assert_eq!(at, words.len());
        assert_eq!(&words[15..], &[0, 0, 2, 0, 5, 0]);
        assert_eq!(unwind_info_len(&rows), Ok(words.len() * 4));
    }

    #[test]
    fn personality_limit_counts_distinct_cells() {
        let mut rows = [ROW; 4];
        for (i, row) in rows.iter_mut().enumerate() {
            let index = i.widen_to::<u64>();
            row.start = index * 2;
            row.personality = Some(8 + index * 8);
        }
        assert_eq!(unwind_info_len(&rows), Err(UnwindInfoError::TooManyPersonalities { most: 3 }));
        rows[3].personality = Some(8);
        assert!(unwind_info_len(&rows).is_ok());
    }

    // Version 1 zR CIE with pcrel sdata4, one FDE and a zero terminator.
    const FRAME: [u8; 41] = [
        13, 0, 0, 0, 0, 0, 0, 0, 1, b'z', b'R', 0, 1, 0x78, 16, 1, 0x1b,
        16, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0,
    ];

    #[test]
    fn cie_encoding_stays_inside_augmentation() {
        assert_eq!(eh_frame_hdr_len(&FRAME, 0), Ok(20));
        for len in [0, 2] {
            let mut bytes = FRAME;
            bytes[15] = len;
            assert_eq!(eh_frame_hdr_len(&bytes, 0), Err(UnwindInfoError::BadFde { at: 17 }));
        }
        // Valid AArch64 `zRN` CIE (no extra augmentation byte for `N`).
        let zrn: [u8; 42] = [
            14, 0, 0, 0, 0, 0, 0, 0, 1, b'z', b'R', b'N', 0, 1, 0x78, 16, 1, 0x1b,
            16, 0, 0, 0, 22, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0,
        ];
        assert_eq!(eh_frame_hdr_len(&zrn, 0), Ok(20));
        // Valid `zRP` CIE with 2-byte `DW_EH_PE_pcrel | DW_EH_PE_sdata2` personality encoding (0x1a).
        let zrp: [u8; 45] = [
            17, 0, 0, 0, 0, 0, 0, 0, 1, b'z', b'R', b'P', 0, 1, 0x78, 16, 4, 0x1b, 0x1a, 0, 0,
            16, 0, 0, 0, 25, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0,
        ];
        assert_eq!(eh_frame_hdr_len(&zrp, 0), Ok(20));
    }

    #[test]
    fn older_cie_must_start_a_record() {
        let mut frame = [0u8; 95];
        frame[..37].copy_from_slice(&FRAME[..37]);
        frame[17] += 17; // Extend the first FDE to include a CIE lookalike.
        frame[37..54].copy_from_slice(&FRAME[..17]);
        frame[54..].copy_from_slice(&FRAME); // New CIE at 54, second FDE at 71.
        frame[75] = 75; // Genuine CIE at 0.
        assert_eq!(eh_frame_hdr_len(&frame, 0), Ok(28));
        frame[75] = 75 - 37;
        assert_eq!(eh_frame_hdr_len(&frame, 0), Err(UnwindInfoError::BadFde { at: 71 }));
    }

    #[test]
    fn fde_cannot_borrow_next_records_bytes() {
        for len in [4, 8] {
            let mut bytes = FRAME;
            bytes[17] = len;
            bytes[29] = 0; // the next record is a terminator
            assert_eq!(eh_frame_hdr_len(&bytes, 0x1000), Err(UnwindInfoError::BadFde { at: 0x1011 }));
        }
    }

    #[test]
    fn malformed_records_and_address_wrap_are_rejected() {
        assert_eq!(eh_frame_hdr_len(&[], 0), Ok(12));
        assert!(eh_frame_hdr_len(&FRAME, u64::MAX - 40).is_err());
        assert!(eh_frame_hdr_len(&[0, 0, 0, 0, 1], 0).is_err());
        let mut orphan = FRAME;
        orphan[12] = 0;
        assert!(eh_frame_hdr_len(&orphan[..17], 0).is_err());
        // Native layout retains empty functions in the header count.
        let mut empty = FRAME;
        empty[29] = 0;
        assert_eq!(eh_frame_hdr_len(&empty, 0), Ok(20));

        // A zPLR CIE permits an absent LSDA or one complete sdata4 pointer.
        let mut zplr: [u8; 44] = [
            19, 0, 0, 0, 0, 0, 0, 0, 1, b'z', b'P', b'L', b'R', 0, 1, 0x78, 16,
            5, 0x1a, 0, 0, 0x1b, 0x1b,
            17, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0,
        ];
        assert_eq!(eh_frame_hdr_len(&zplr, 0), Ok(20));
        let mut invalid_lsda = zplr;
        invalid_lsda[21] = 0x17; // Reserved format even with no LSDA payload.
        assert_eq!(eh_frame_hdr_len(&invalid_lsda, 0), Err(UnwindInfoError::BadFde { at: 23 }));
        zplr[39] = 4;
        assert_eq!(eh_frame_hdr_len(&zplr, 0), Ok(20));
        zplr[39] = 3;
        assert_eq!(eh_frame_hdr_len(&zplr, 0), Err(UnwindInfoError::BadFde { at: 23 }));
        for (index, byte) in [
            (21, 22), // pointer before the section
            (32, 128), // negative signed range
            (33, 4),  // augmentation runs into the terminator
            (33, 1),  // zR has no FDE augmentation payload
        ] {
            let mut frame = FRAME;
            frame[index] = byte;
            assert_eq!(eh_frame_hdr_len(&frame, 0), Err(UnwindInfoError::BadFde { at: 17 }));
        }
        let mut frame = FRAME;
        frame[29] = 32;
        assert!(eh_frame_hdr_len(&frame, u64::MAX - 41).is_err());
    }

    #[test]
    fn failed_header_append_preserves_existing_bytes() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut out = Vec::new();
            out.push(42);
            assert!(eh_frame_hdr(&FRAME, 0, u64::MAX, &mut out).is_err());
            assert!(eh_frame_hdr(&FRAME, 0, 1 << 32, &mut out).is_err());
            assert!(eh_frame_hdr(&FRAME[..38], 0, 0, &mut out).is_err());
            assert_eq!(out.as_slice(), &[42]);
            assert_eq!(eh_frame_hdr(&FRAME, 0, 0, &mut out), Ok(()));
            assert_eq!(out.len(), 21);
            assert_eq!(&out[13..], &[25, 0, 0, 0, 17, 0, 0, 0]);
            out.free();
        }
    }

    #[test]
    fn extended_dwarf64_and_repeated_older_cie_references_are_bounded() {
        // 64-bit DWARF extended length marker (0xffff_ffff) is rejected.
        assert_eq!(
            eh_frame_hdr_len(&[0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0], 0),
            Err(UnwindInfoError::BadFde { at: 0 })
        );
        // Multiple FDEs after a later CIE referencing CIE #0 resolve from the CIE table.
        let mut frame = [0u8; 17 + 17 + 20 + 20 + 4];
        frame[..17].copy_from_slice(&FRAME[..17]); // CIE 0 at 0
        frame[17..34].copy_from_slice(&FRAME[..17]); // CIE 1 at 17
        frame[34..54].copy_from_slice(&FRAME[17..37]); // FDE 0 at 34
        frame[38..42].copy_from_slice(&38u32.to_le_bytes()); // pointer -> CIE 0 at 0
        frame[54..74].copy_from_slice(&FRAME[17..37]); // FDE 1 at 54
        frame[58..62].copy_from_slice(&58u32.to_le_bytes()); // pointer -> CIE 0 at 0
        assert_eq!(eh_frame_hdr_len(&frame, 0), Ok(28));
    }
}
