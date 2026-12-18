//! The form of a `CrateScope` record's payload (end-state.md D157, NAMES AND ITEMS
//! FILED): one head, then eight sections, each found by its place in the head.
//!
//! - `exports`: the exports record, what a dependent reads and keys on (the task's out is its
//!   digest alone);
//! - `inner`: the inner record, the crate's own;
//! - `names`: the names record ([`blaze_scope::names_record::encode`]), read through
//!   `RecordNames`: a path in the crate answered without solving it;
//! - `items`: the items record ([`blaze_scope::items_record::encode`]), read through
//!   `RecordItems`: an item's row (kind, module, text place) without its crate's tables;
//! - `tests`: a test unit's tests record ([`blaze_scope::tests_record::encode`], test.md "The
//!   tests record", piece 6), read through `TestsRecord::open`: one row per `#[test]` or
//!   `#[bench]` function, from attributes alone. EMPTY for a unit without `test` in its cfg
//!   (`NotATestUnit`): a plain library or binary has no tests record.
//! - `expansions`: the crate's expansions directory (blaze-scope expansion_records.rs): a row
//!   each macro call that made a text, naming the expansion record (its own record in the
//!   store) that holds the text ([`crate::expansion_texts`]), served to a body's check by
//!   front_load.rs `StoreLoad::expansion`. EMPTY for a crate whose calls made no text.
//! - `links`: the crate's link table (`#[link]` lines, `extern` names, exported C names:
//!   [`blaze_ladder::native_links::scope_table`], run.md "the native image as a task"), made
//!   from the names this job already holds (rule 77). The record lists it as the crate's
//!   `Links` part, located by the table's digest, so the program's native image reads a table,
//!   not the whole scope. EMPTY only in a failed crate's record.
//! - `cells`: the crate's cell table ([`blaze_scope::names_cells::crate_table`], end-state.md
//!   D158): sorted (cell, digest) rows over the names and items
//!   records, what a body or head that read the crate BY CELL is checked against, by
//!   [`cell_of`], the kind's part lookup the drive is given. EMPTY in a failed crate's record
//!   (every cell then reads absent).
//!
//! The head, [`HEAD`] bytes, little-endian: [`MAGIC`] (4), [`FORM`] (u32), the crate's
//! unresolved count (u32), 4 zero bytes, then per section in the order above its place (u64)
//! and its length (u64). Each section starts at the end of the one before (the head for the
//! first) rounded up to 16, so a reader may map it 16-aligned; the padding is zero; the payload
//! ends where the last section ends (an empty one ends at its place). [`sections`] checks all
//! of it and copies nothing.
//!
//! Older forms (the 16-byte head of exports then inner, before 2026-11-16; form 2, four
//! sections without the tests; form 3, five without the expansions; form 4, six without the
//! link table; form 5, seven without the cell table) are records under other
//! names: names.rs's subject and source
//! domains moved with each form, so an old home's records are never found and are made again;
//! one read anyway is [`SectionsError::Form`].

use bstd::int::Int;
use core::alloc::Allocator;

/// The payload's first bytes (imported from `blaze_scope::scope_record::MAGIC`).
pub const MAGIC: [u8; 4] = blaze_scope::scope_record::MAGIC;
/// This form's number. Bump it, and names.rs's domains, at any change of the layout.
/// 7: 32-byte `cells` rows (16-byte key + 16-byte digest prefix) and columnar `ItemsRecord` v14.
pub const FORM: u32 = 7;
/// How many sections a payload of this form holds.
pub const SECTIONS: usize = 8;
/// Where the eight (place, length) pairs start.
const PLACES: usize = 16;
/// The head's length: the fixed words, then eight pairs of u64.
pub const HEAD: usize = PLACES + SECTIONS * 16;
/// What each section's place is rounded up to.
pub const ALIGN: usize = 16;

/// A resident byte slice is bounded by isize::MAX, leaving room for 15 padding bytes.
#[blaze::pure]
pub fn next_section(payload: &[u8]) -> usize {
    (payload.len() + (ALIGN - 1)) & !(ALIGN - 1)
}

/// Plan disjoint, aligned section ranges. A zero cell length gives the exact
/// prefix size before the cell table is encoded. Reject sizes larger than a slice.
pub fn layout(lens: [usize; SECTIONS]) -> Option<[(usize, usize); SECTIONS]> {
    let mut places = [(0, 0); SECTIONS];
    let mut end = HEAD;
    for (place, len) in places.iter_mut().zip(lens) {
        let at = end.checked_add(ALIGN - 1)? & !(ALIGN - 1);
        end = at.checked_add(len)?;
        *place = (at, len);
    }
    (end <= usize::MAX / 2).then_some(places)
}

/// One section of the payload, in its order.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Section {
    Exports,
    Inner,
    Names,
    Items,
    Tests,
    Expansions,
    Links,
    Cells,
}

impl Section {
    pub const ALL: [Section; SECTIONS] =
        [Section::Exports, Section::Inner, Section::Names, Section::Items, Section::Tests, Section::Expansions, Section::Links, Section::Cells];

    fn says(self) -> &'static str {
        match self {
            Section::Exports => "the exports record",
            Section::Inner => "the inner record",
            Section::Names => "the names record",
            Section::Items => "the items record",
            Section::Tests => "the tests record",
            Section::Expansions => "the expansions directory",
            Section::Links => "the link table",
            Section::Cells => "the cell table",
        }
    }

    /// The section's name as the profile's `scope section bytes` rows print it
    /// (phases/byte_rows.rs).
    pub fn name(self) -> &'static str {
        match self {
            Section::Exports => "exports",
            Section::Inner => "inner",
            Section::Names => "names",
            Section::Items => "items",
            Section::Tests => "tests",
            Section::Expansions => "expansions",
            Section::Links => "links",
            Section::Cells => "cells",
        }
    }
}

/// The eight parts of a `CrateScope` payload, slices of the bytes given (no copy).
#[derive(Clone, Copy, Debug)]
pub struct Sections<'p> {
    pub exports: &'p [u8],
    pub inner: &'p [u8],
    pub names: &'p [u8],
    pub items: &'p [u8],
    /// The unit's tests record; empty when the unit is not compiled with `test`.
    pub tests: &'p [u8],
    /// Its expansions directory ([`crate::expansion_texts`]); empty when no call made a text.
    pub expansions: &'p [u8],
    /// The crate's link table ([`blaze_ladder::native_links::open_table`] reads it); empty only
    /// in a failed crate's record.
    pub links: &'p [u8],
    /// The crate's cell table; empty only in a failed crate's record.
    pub cells: &'p [u8],
    /// The crate's unresolved paths, counted when it was made.
    pub unresolved: u32,
}

impl<'p> Sections<'p> {
    /// The bytes of `section`: with [`Section::ALL`], every section by the table, never by a
    /// count written out (the profile's `scope section bytes` rows, phases/byte_rows.rs).
    pub fn part(&self, section: Section) -> &'p [u8] {
        match section {
            Section::Exports => self.exports,
            Section::Inner => self.inner,
            Section::Names => self.names,
            Section::Items => self.items,
            Section::Tests => self.tests,
            Section::Expansions => self.expansions,
            Section::Links => self.links,
            Section::Cells => self.cells,
        }
    }
}

/// Why a payload is not a `CrateScope` payload of this form (rule: names.rs).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SectionsError {
    /// Shorter than the head.
    Head { len: usize },
    /// The head is not this form's: another record, or an older blaze's.
    Form { magic: [u8; 4], form: u32 },
    /// A section does not start where the one before ends, rounded up to 16.
    Misplaced { section: Section, at: u64, want: u64 },
    /// A section runs past the payload's end: the payload was cut short.
    Short { section: Section, end: u64, len: usize },
    /// Bytes after the cell table (the last section).
    Trailing { end: u64, len: usize },
}

impl core::fmt::Display for SectionsError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            SectionsError::Head { len } => write!(f, "a `CrateScope` payload of {len} bytes is shorter than its {HEAD}-byte head (rule: names.rs)"),
            SectionsError::Form { magic, form } => {
                write!(f, "a `CrateScope` payload's head reads {magic:?} form {form}, not {MAGIC:?} form {FORM}: a record of another form (rule: names.rs)")
            }
            SectionsError::Misplaced { section, at, want } => {
                write!(f, "a `CrateScope` payload places {} at byte {at}, not at byte {want} (rule: names.rs)", section.says())
            }
            SectionsError::Short { section, end, len } => {
                write!(f, "a `CrateScope` payload of {len} bytes is cut short: {} ends at byte {end} (rule: names.rs)", section.says())
            }
            SectionsError::Trailing { end, len } => {
                write!(f, "a `CrateScope` payload of {len} bytes goes on past its last section's end at byte {end} (rule: names.rs)")
            }
        }
    }
}

fn word(head: &[u8; HEAD], at: usize) -> u64 {
    let mut bytes = [0u8; 8];
    bytes.copy_from_slice(&head[at..at + 8]);
    u64::from_le_bytes(bytes)
}

/// The payload of a crate's `CrateScope` record: the head, then `parts` (exports, inner, names,
/// items, tests, expansions, links) each at a 16-aligned place. A function of its arguments only: the same crate
/// gives the same bytes on any machine.
pub fn write<A: Allocator + Copy>(unresolved: u32, parts: [&[u8]; SECTIONS], alloc: A) -> blaze_own::Box<[u8], A> {
    let mut payload = blaze_own::Vec::new_in(alloc);
    if let Some(places) = layout(parts.map(|part| part.len())) {
        let (at, len) = places[SECTIONS - 1];
        payload.reserve_exact(at + len);
    }
    payload.extend_from_slice(&MAGIC);
    payload.extend_from_slice(&FORM.to_le_bytes());
    payload.extend_from_slice(&unresolved.to_le_bytes());
    payload.resize(HEAD, 0);
    for (i, part) in parts.iter().enumerate() {
        let at = next_section(&payload);
        let slot = PLACES + 16 * i;
        payload[slot..slot + 8].copy_from_slice(&(at.widen_to::<u64>()).to_le_bytes());
        payload[slot + 8..slot + 16].copy_from_slice(&(part.len().widen_to::<u64>()).to_le_bytes());
        payload.resize(at, 0);
        payload.extend_from_slice(part);
    }
    payload.into_boxed_slice()
}

/// The eight sections of a `CrateScope` payload, every place and length checked against the
/// payload's length; a payload cut short anywhere is refused naming the first section it cuts.
pub fn sections(payload: &[u8]) -> Result<Sections<'_>, SectionsError> {
    let short = SectionsError::Head { len: payload.len() };
    let head: &[u8; HEAD] = payload.get(..HEAD).ok_or(short)?.try_into().map_err(|_| short)?;
    let mut magic = [0u8; 4];
    magic.copy_from_slice(&head[..4]);
    let mut words = [0u8; 4];
    words.copy_from_slice(&head[4..8]);
    let form = u32::from_le_bytes(words);
    if magic != MAGIC || form != FORM {
        return Err(SectionsError::Form { magic, form });
    }
    words.copy_from_slice(&head[8..12]);
    let unresolved = u32::from_le_bytes(words);
    let mut parts: [&[u8]; SECTIONS] = [&[]; SECTIONS];
    let mut end = HEAD.widen_to::<u64>();
    for (i, section) in Section::ALL.into_iter().enumerate() {
        let at = word(head, PLACES + 16 * i);
        let len = word(head, PLACES + 16 * i + 8);
        let overflow = SectionsError::Short { section, end: u64::MAX, len: payload.len() };
        let mask = (ALIGN - 1).widen_to::<u64>();
        let want = end.checked_add(mask).ok_or(overflow)? & !mask;
        if at != want {
            return Err(SectionsError::Misplaced { section, at, want });
        }
        let stop = at.checked_add(len).ok_or(overflow)?;
        let range = usize::try_from(at).ok().zip(usize::try_from(stop).ok());
        let Some(bytes) = range.and_then(|(from, to)| payload.get(from..to)) else {
            return Err(SectionsError::Short { section, end: stop, len: payload.len() });
        };
        parts[i] = bytes;
        end = stop;
    }
    if end != payload.len().widen_to::<u64>() {
        return Err(SectionsError::Trailing { end, len: payload.len() });
    }
    let [exports, inner, names, items, tests, expansions, links, cells] = parts;
    Ok(Sections { exports, inner, names, items, tests, expansions, links, cells, unresolved })
}

/// The `CrateScope` kind's part lookup ([`blaze_drive::CellOf`]): the cell's digest in the
/// payload's cell table, or absent after checking the complete table.
pub fn cell_of(payload: &[u8], cell: blaze_drive::Cell) -> Result<blaze_drive::Seen, blaze_drive::CellRefused> {
    let parts = sections(payload).map_err(|_| blaze_drive::CellRefused { what: "a `CrateScope` payload whose sections do not read (names/sections.rs)" })?;
    cell_of_encoded(CellEncoding::FlatRows(parts.cells), cell)
}

/// The enclosing record determines the encoding. Any four bytes, including
/// the directory magic, can be the first bytes of a flat cell key.
#[derive(Clone, Copy, Debug)]
pub enum CellEncoding<'a> {
    FlatRows(&'a [u8]),
    VerifiedFlat(blaze_scope::names_cells::VerifiedFlatTable<'a>),
    RadixDirectory(&'a [u8]),
    VerifiedDirectory(blaze_scope::names_cells::VerifiedDirectory<'a>),
}

/// Look up a cell in a standalone directory, outside the form-7 payload.
pub fn cell_of_directory(directory: &[u8], cell: blaze_drive::Cell) -> Result<blaze_drive::Seen, blaze_drive::CellRefused> {
    cell_of_encoded(CellEncoding::RadixDirectory(directory), cell)
}

/// Reuse the ordering check at ingestion for a single binary search.
pub fn cell_of_verified_flat(table: blaze_scope::names_cells::VerifiedFlatTable<'_>, cell: blaze_drive::Cell) -> Result<blaze_drive::Seen, blaze_drive::CellRefused> {
    cell_of_encoded(CellEncoding::VerifiedFlat(table), cell)
}

/// Reuse the full validation at ingestion and visit only the requested path.
pub fn cell_of_verified_directory(directory: blaze_scope::names_cells::VerifiedDirectory<'_>, cell: blaze_drive::Cell) -> Result<blaze_drive::Seen, blaze_drive::CellRefused> {
    cell_of_encoded(CellEncoding::VerifiedDirectory(directory), cell)
}

/// Look up a cell in the given section bytes. A refused lookup cannot prove absence.
pub fn cell_of_encoded(cells: CellEncoding<'_>, cell: blaze_drive::Cell) -> Result<blaze_drive::Seen, blaze_drive::CellRefused> {
    use blaze_scope::names_cells::{seen_in, seen_in_directory};
    let malformed_flat = |_| blaze_drive::CellRefused { what: "a malformed scope cell flat table (names/sections.rs)" };
    let malformed = |_| blaze_drive::CellRefused { what: "a malformed scope cell radix directory (names/sections.rs)" };
    let digest = match cells {
        CellEncoding::FlatRows(rows) => seen_in(rows, cell.0).map_err(malformed_flat)?,
        CellEncoding::VerifiedFlat(table) => table.seen(cell.0).map_err(malformed_flat)?,
        CellEncoding::RadixDirectory(directory) => seen_in_directory(directory, cell.0).map_err(malformed)?,
        CellEncoding::VerifiedDirectory(directory) => directory.seen(cell.0).map_err(malformed)?,
    };
    Ok(digest.map_or(blaze_drive::Seen::Absent, blaze_drive::Seen::Is))
}

#[cfg(test)]
mod tests {
    use super::{CellEncoding, HEAD, SECTIONS, cell_of, cell_of_directory, cell_of_encoded, cell_of_verified_directory, cell_of_verified_flat, layout, next_section, write};
    use blaze_drive::{Cell, Seen};
    use blaze_scope::names_cells::{CellDirectory, CellsError, DIRECTORY_MAGIC, TABLE_ROW, VerifiedDirectory, VerifiedFlatTable, expand_digest};

    #[test]
    fn unsorted_or_duplicate_flat_keys_cannot_prove_absence() {
        let key_2 = [2; 16];
        let mut unsorted = [0; 2 * TABLE_ROW];
        unsorted[..16].copy_from_slice(&key_2);
        for second in [[1; 16], key_2] {
            unsorted[TABLE_ROW..TABLE_ROW + 16].copy_from_slice(&second);
            assert!(matches!(VerifiedFlatTable::check(&unsorted), Err(CellsError::NotATable { at: TABLE_ROW })));
            assert!(cell_of_encoded(CellEncoding::FlatRows(&unsorted), Cell(key_2)).is_err());
        }
    }

    #[test]
    fn planned_prefix_matches_streamed_sections() {
        let lens = [1, 0, 16, 17, 0, 31, 15, 0];
        let mut payload = blaze_own::Vec::new_in(blaze_own::testing::heap().alloc());
        payload.resize(HEAD, 0);
        let streamed = lens.map(|len| {
            let at = next_section(&payload);
            payload.resize(at + len, 0);
            (at, len)
        });
        assert_eq!(layout(lens), Some(streamed));
        assert_eq!(layout([usize::MAX; SECTIONS]), None);
    }

    #[test]
    fn form_seven_accepts_directory_magic_in_a_flat_key() -> Result<(), CellsError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut key = [0; 16];
        key[..4].copy_from_slice(&DIRECTORY_MAGIC);
        let directory = CellDirectory::build_from_rows(&[(key, [1; 16]), ([255; 16], [2; 16])], alloc)?;
        let root = directory.current_root();
        let flat = directory.write_flat_rows(root, alloc)?;
        let verified = VerifiedFlatTable::check(&flat)?;
        assert_eq!(verified.rows(), 2);
        let encoded = directory.encode_at(root, alloc)?;
        let payload = write(0, [&[], &[], &[], &[], &[], &[], &[], &flat], alloc);
        for (cell, expected) in [
            (Cell(key), Seen::Is(expand_digest([1; 16]))),
            (Cell([255; 16]), Seen::Is(expand_digest([2; 16]))),
            (Cell([0; 16]), Seen::Absent),
            (Cell([128; 16]), Seen::Absent),
        ] {
            assert_eq!(cell_of(&payload, cell), Ok(expected));
            assert_eq!(cell_of_encoded(CellEncoding::FlatRows(&flat), cell), Ok(expected));
            assert_eq!(cell_of_verified_flat(verified, cell), Ok(expected));
            assert_eq!(cell_of_encoded(CellEncoding::RadixDirectory(&encoded), cell), Ok(expected));
            assert_eq!(cell_of_directory(&encoded, cell), Ok(expected));
        }
        assert!(cell_of_directory(&flat, Cell(key)).is_err());
        Ok(())
    }

    #[test]
    fn corrupt_sibling_refuses_absence_at_the_root() -> Result<(), CellsError> {
        let alloc = blaze_own::testing::heap().alloc();
        let rows = [([0x00; 16], [1; 16]), ([0x01; 16], [2; 16]), ([0xf0; 16], [3; 16])];
        let directory = CellDirectory::build_from_rows(&rows, alloc)?;
        let mut bytes = directory.encode_at(directory.current_root(), alloc)?;
        let verified = VerifiedDirectory::check(&bytes)?;
        assert_eq!(verified.rows(), 3);
        for (key, digest) in rows {
            assert_eq!(cell_of_verified_directory(verified, Cell(key)), Ok(Seen::Is(expand_digest(digest))));
        }
        let absent = Cell([0x80; 16]);
        assert_eq!(cell_of_verified_directory(verified, absent), Ok(Seen::Absent));
        assert_eq!(cell_of_directory(&bytes, absent), Ok(Seen::Absent));

        // BZCD v1 header, root branch head, two offsets, then child depth and mask.
        let child = 16 + 19 + 2 * 4;
        assert_eq!(bytes.get(child..child + 3), Some([1, 3, 0].as_slice()));
        let at = child + 1;
        *bytes.get_mut(at).ok_or(CellsError::NotATable { at })? = 0;
        assert!(VerifiedDirectory::check(&bytes).is_err());
        assert!(cell_of_directory(&bytes, absent).is_err());
        Ok(())
    }

    #[test]
    fn malformed_directory_never_proves_absence() -> Result<(), CellsError> {
        let alloc = blaze_own::testing::heap().alloc();
        let directory = CellDirectory::build_from_rows(&[([0; 16], [1; 16]), ([1; 16], [2; 16])], alloc)?;
        let mut bytes = directory.encode_at(directory.current_root(), alloc)?;
        let absent = Cell([255; 16]);
        for end in 0..bytes.len() {
            assert!(cell_of_directory(&bytes[..end], absent).is_err());
        }
        bytes[0] ^= 1;
        assert!(cell_of_encoded(CellEncoding::RadixDirectory(&bytes), absent).is_err());
        bytes[0] ^= 1;
        bytes.push(0);
        assert!(cell_of_directory(&bytes, absent).is_err());
        assert!(cell_of_encoded(CellEncoding::FlatRows(&[0; 31]), absent).is_err());
        Ok(())
    }
}
