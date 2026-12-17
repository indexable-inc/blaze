//! Wire format for printed diagnostics. The host supplies task kinds and handles compression.

use blaze_ids::ContentId;
use blaze_own::{SharedAlloc, Vec};

/// The record's form.
pub const LINES_MAGIC: &[u8; 4] = b"BEFB";
/// The record's form with its placement digest.
pub const LINES_PLACED_MAGIC: &[u8; 4] = b"BEFC";
/// The forms before a body's note was a noted finding: refused, never migrated.
const OLDER_FORMS: [&[u8; 4]; 4] = [b"BEF3", b"BEF4", b"BEF5", b"BEF6"];
/// The forms before a body's row named its view (D191, [`VIEW`]): refused, never migrated.
const PRE_VIEW_FORMS: [&[u8; 4]; 2] = [b"BEF7", b"BEF8"];
/// The forms before a lint unit's finding was placed in its own text ([`PLACED_OWN`]): refused,
/// never migrated (their lint blocks hold ranges with children's lengths in them).
const PRE_OWN_FORMS: [&[u8; 4]; 2] = [b"BEF9", b"BEFA"];

/// A finding with no path of its own.
pub const NO_PATH: u32 = u32::MAX;
pub const FINDING: u8 = 0;
pub const NOTE: u8 = 1;
pub const PLACED: u8 = 2;
pub const PLACED_TOKENS: u8 = 3;
pub const NOTED: u8 = 4;
pub const VIEW: u8 = 5;
pub const PLACED_OWN: u8 = 6;

/// A [`VIEW`] entry identifies each unit by its crate name and test flag.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ViewUnit<'n> {
    pub test: bool,
    pub name: &'n str,
}

/// What a note counts toward in the command's status (main.rs `close`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Class {
    /// A task that failed: printed, and the command fails.
    Failure = 0,
    /// An item the check could not check: printed, counted apart (main.rs `UNCHECKED_ITEMS`).
    Unchecked = 1,
    /// A task that waited on another's failure: a failure, counted under one line.
    Waited = 2,
    /// A head that could not be frozen: its words are its cell, head and reason
    /// (engine_head_notes.rs `words`), printed grouped by reason after the other notes
    /// (engine_head_notes.rs `print_grouped`), counted apart (`Tally::heads`).
    Head = 3,
    /// Said, counted for nothing: a fact of the plan, not of a check (engine_body_plan.rs: a file
    /// no unit of its crate holds under its cfg). Printed; fails nothing, leaves nothing unchecked.
    Told = 4,
    /// A body whose TYPES were checked whole and whose move and borrow check was refused
    /// (engine_bodies.rs `Said::BorrowsUnchecked`): it leaves the borrows stage not whole
    /// (`Tally::borrows`) and never the types stage (`not_checked_whole`); it fails nothing and is no item left unchecked
    /// (the closing line's "NOT checked: borrows" says it, status 3). Printed like a
    /// `BORROWS_NOT_CHECKED` note (print.rs `finding`): one by one under `--each`, or
    /// always once the borrow check is trusted (`BORROWS_ARE_ERRORS`); counted always.
    Borrows = 5,
    /// A file no unit of its crate holds under its cfg (engine_body_plan.rs `Outside::lines`):
    /// kept in the lines record and counted in the profile; silent by default so normal cfg-gated
    /// modules do not spam `blaze check`/`blaze run`, and printed under `--verbose` / `-v` or
    /// `--each`.
    Outside = 6,
}

impl Class {
    pub fn of_byte(byte: u8) -> Option<Class> {
        match byte {
            0 => Some(Class::Failure),
            1 => Some(Class::Unchecked),
            2 => Some(Class::Waited),
            3 => Some(Class::Head),
            4 => Some(Class::Told),
            5 => Some(Class::Borrows),
            6 => Some(Class::Outside),
            7..=u8::MAX => None,
        }
    }
}

/// One task's block of entries: either borrowed straight from the previous
/// request's mapped lines record (zero allocation and zero copy for standing rows) or owned in
/// the request's arena when made or appended to this request.
pub struct Block<'a> {
    borrowed: &'a [u8],
    owned: Vec<u8, SharedAlloc<'a>>,
}

impl<'a> Block<'a> {
    pub fn new_in(borrowed: &'a [u8], alloc: SharedAlloc<'a>) -> Self {
        Self { borrowed, owned: Vec::new_in(alloc) }
    }

    pub fn as_slice(&self) -> &[u8] {
        if self.owned.is_empty() { self.borrowed } else { self.owned.as_slice() }
    }

    pub fn owned_mut(&mut self) -> &mut Vec<u8, SharedAlloc<'a>> {
        if !self.borrowed.is_empty() {
            self.owned.extend_from_slice(self.borrowed);
            self.borrowed = &[];
        }
        &mut self.owned
    }
}

pub fn word(out: &mut Vec<u8, SharedAlloc<'_>>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SizeError {
    pub what: &'static str,
    pub len: usize,
}

pub fn wire_len(len: usize, what: &'static str) -> Result<u32, SizeError> {
    u32::try_from(len).map_err(|_| SizeError { what, len })
}

fn path_len(len: usize) -> Result<u32, SizeError> {
    let what = "a finding path exceeds the lines record limit";
    match wire_len(len, what)? {
        NO_PATH => Err(SizeError { what, len }),
        size => Ok(size),
    }
}

pub fn finding(
    block: &mut Vec<u8, SharedAlloc<'_>>, rule: u16, start: u32, end: u32, path: Option<&[u8]>, words: &[u8],
) -> Result<(), SizeError> {
    let size = path.map(|p| path_len(p.len())).transpose()?.unwrap_or(NO_PATH);
    let message = wire_len(words.len(), "a finding exceeds the lines record limit")?;
    block.push(FINDING);
    block.extend_from_slice(&rule.to_le_bytes());
    word(block, start);
    word(block, end);
    word(block, size);
    if let Some(path) = path {
        block.extend_from_slice(path);
    }
    word(block, message);
    block.extend_from_slice(words);
    Ok(())
}

/// The three placements share the path, chain, edition, and text fields.
#[derive(Clone, Copy)]
pub enum Placement {
    Item { start: u32, end: u32, chain: u64 },
    Tokens { first: u32, last: u32, inside: Option<(u32, u32)>, chain: u64 },
    Own { start: u32, end: u32, chain: Option<u64> },
}

pub fn placed(
    block: &mut Vec<u8, SharedAlloc<'_>>, rule: u16, place: Placement, path: &[u8],
    edition: blaze_surface::Edition, words: &[u8],
) -> Result<(), SizeError> {
    let size = path_len(path.len())?;
    let message = wire_len(words.len(), "a placed finding exceeds the lines record limit")?;
    let (tag, start, end, chain) = match place {
        Placement::Item { start, end, chain } => (PLACED, start, end, Some(chain)),
        Placement::Tokens { first, last, chain, .. } => (PLACED_TOKENS, first, last, Some(chain)),
        Placement::Own { start, end, chain } => (PLACED_OWN, start, end, chain),
    };
    block.push(tag);
    block.extend_from_slice(&rule.to_le_bytes());
    word(block, start);
    word(block, end);
    if let Placement::Tokens { inside, .. } = place {
        block.push(u8::from(inside.is_some()));
        let (from, to) = inside.unwrap_or((0, 0));
        word(block, from);
        word(block, to);
    }
    word(block, size);
    block.extend_from_slice(path);
    if let Placement::Own { .. } = place {
        block.push(u8::from(chain.is_some()));
    }
    block.extend_from_slice(&chain.unwrap_or(0).to_le_bytes());
    block.push(edition.byte());
    word(block, message);
    block.extend_from_slice(words);
    Ok(())
}

pub fn note(block: &mut Vec<u8, SharedAlloc<'_>>, class: Class, words: &[u8]) -> Result<(), SizeError> {
    let message = wire_len(words.len(), "a note exceeds the lines record limit")?;
    block.push(NOTE);
    block.push(match class {
        Class::Failure => 0,
        Class::Unchecked => 1,
        Class::Waited => 2,
        Class::Head => 3,
        Class::Told => 4,
        Class::Borrows => 5,
        Class::Outside => 6,
    });
    word(block, message);
    block.extend_from_slice(words);
    Ok(())
}

pub fn view(
    block: &mut Vec<u8, SharedAlloc<'_>>, kind: u8, subject: ContentId, at: u32, units: &[ViewUnit<'_>],
) -> Result<(), SizeError> {
    let count = wire_len(units.len(), "too many units in a lines view")?;
    let start = block.len();
    block.push(VIEW);
    block.push(kind);
    block.extend_from_slice(&subject.0);
    word(block, at);
    word(block, count);
    for unit in units.iter() {
        let size = match wire_len(unit.name.len(), "a unit name exceeds the lines record limit") {
            Ok(size) => size,
            Err(error) => {
                block.truncate(start);
                return Err(error);
            }
        };
        block.push(u8::from(unit.test));
        word(block, size);
        block.extend_from_slice(unit.name.as_bytes());
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReadError {
    pub at: usize,
    pub what: &'static str,
}

impl ReadError {
    const fn at(at: usize, what: &'static str) -> Self {
        Self { at, what }
    }
}

/// A cursor over a record's bytes.
pub struct Reader<'m> {
    pub bytes: &'m [u8],
    pub at: usize,
}

impl<'m> Reader<'m> {
    pub fn digest(&mut self, what: &'static str) -> Result<ContentId, ReadError> {
        Ok(ContentId(self.fixed(what)?))
    }

    pub fn take(&mut self, n: usize, what: &'static str) -> Result<&'m [u8], ReadError> {
        let error = ReadError::at(self.at, what);
        let end = self.at.checked_add(n).ok_or(error)?;
        let taken = self.bytes.get(self.at..end).ok_or(error)?;
        self.at = end;
        Ok(taken)
    }

    fn fixed<const N: usize>(&mut self, what: &'static str) -> Result<[u8; N], ReadError> {
        let at = self.at;
        self.take(N, what)?.try_into().map_err(|_| ReadError::at(at, what))
    }

    pub fn byte(&mut self, what: &'static str) -> Result<u8, ReadError> {
        let [byte] = self.fixed(what)?;
        Ok(byte)
    }

    pub fn read_u16(&mut self, what: &'static str) -> Result<u16, ReadError> {
        Ok(u16::from_le_bytes(self.fixed(what)?))
    }

    pub fn read_u32(&mut self, what: &'static str) -> Result<u32, ReadError> {
        Ok(u32::from_le_bytes(self.fixed(what)?))
    }

    pub fn read_u64(&mut self, what: &'static str) -> Result<u64, ReadError> {
        Ok(u64::from_le_bytes(self.fixed(what)?))
    }

    pub fn sized(&mut self, what: &'static str) -> Result<&'m [u8], ReadError> {
        let len = self.read_u32(what)?;
        self.take(usize::try_from(len).map_err(|_| ReadError::at(self.at, what))?, what)
    }

    /// Returns the optional placement digest and the number of task blocks.
    pub fn header(&mut self) -> Result<(Option<ContentId>, u32), ReadError> {
        let placement = match self.take(4, "the form")? {
            form if form == LINES_PLACED_MAGIC => Some(self.digest("the placement facts")?),
            form if form == LINES_MAGIC => None,
            // Before D164 a body's note held only its words.
            form if OLDER_FORMS.iter().any(|old| form == *old) => return Err(ReadError::at(0, "the form is BEF3 to BEF6, older than BEFB and BEFC (a body's note was its words, not a noted finding)")),
            // Before a body's rows at its units' views named their view (D191): refused, and the
            // request is answered in full (rule 26).
            form if PRE_VIEW_FORMS.iter().any(|old| form == *old) => return Err(ReadError::at(0, "the form is BEF7 or BEF8, older than BEFB and BEFC (a body was one row, checked under its first holder: D191)")),
            // Before a lint unit's finding was placed in its own text: refused, and the request is
            // answered in full (rule 26).
            form if PRE_OWN_FORMS.iter().any(|old| form == *old) => return Err(ReadError::at(0, "the form is BEF9 or BEFA, older than BEFB and BEFC (a lint unit's finding held its children's lengths)")),
            _form => return Err(ReadError::at(0, "the form is neither BEFB nor BEFC")),
        };
        let count = self.read_u32("the block count")?;
        Ok((placement, count))
    }
}

#[cfg(test)]
mod tests {
    use super::{Block, Class, NO_PATH, ReadError, Reader, note, path_len, wire_len};

    #[test]
    fn only_paths_reserve_the_largest_length() {
        let max = bstd::int::idx(NO_PATH);
        assert_eq!(path_len(max - 1), Ok(NO_PATH - 1));
        assert!(path_len(max).is_err());
        assert_eq!(wire_len(max, "words"), Ok(u32::MAX));
        if let Some(oversized) = max.checked_add(1) {
            assert!(wire_len(oversized, "words").is_err());
            assert!(path_len(oversized).is_err());
        }
    }

    #[test]
    fn borrowed_block_keeps_its_prefix_when_extended() {
        let mut block = Block::new_in(b"old", blaze_own::testing::heap().shared());
        assert_eq!(note(block.owned_mut(), Class::Borrows, b"a"), Ok(()));
        assert_eq!(note(block.owned_mut(), Class::Outside, b""), Ok(()));
        assert_eq!(block.as_slice(), b"old\x01\x05\x01\0\0\0a\x01\x06\0\0\0\0");
    }

    #[test]
    fn header_distinguishes_absent_and_truncated_placement() {
        let mut plain = Reader { bytes: b"BEFB\x02\0\0\0", at: 0 };
        assert_eq!(plain.header(), Ok((None, 2)));
        let mut short = Reader { bytes: b"BEFC\x02\0\0\0", at: 0 };
        assert_eq!(short.header(), Err(ReadError { at: 4, what: "the placement facts" }));
        assert_eq!(short.at, 4);
    }
}
