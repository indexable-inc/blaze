//! A crate's proc-macro results as ONE record: a sorted table of fixed-width rows over one
//! bytes section, read once a command and searched in place.
//!
//! - **The record.** `crate/<name>` in the records' folder, `name` the crate's
//!   ([`crate_name`]): a locator, never a key (every row carries its call's whole key, so two
//!   crates under one name share rows and nothing else). Its body is a head (the layout word,
//!   the row count, the list count), the rows ([`ROW`] bytes each: the call's base key, its
//!   read list's index, its answer's place), the read lists' places ([`LIST`] bytes each) and
//!   the bytes they point into. Rows are sorted by key, then list; lists by their bytes; so the
//!   body is a function of the set of rows (rule 25) and a call is a binary search.
//! - **Verified once (rule 74).** The file ends in the seal of its body. A command reads it
//!   whole once ([`open`]) and hashes it only when `whole/<name>` does not vouch for it: that
//!   file holds the boot it was written or checked in and the seal checked, so the body is
//!   hashed once a boot (a power cut tears unsynced bytes; nothing else does: the write is a
//!   publish, whole under its name or not there). [`Table`] is made only from bytes so proved
//!   and is the proof of their structure: a row read through it checks nothing again.
//! - **Read lists.** A row names one of the table's distinct read lists (subjects and the
//!   answer each had). A list is valued against the package at most once a command
//!   ([`CrateResults::current`]), whatever the number of calls that share it.
//! - **Written once.** A command that ran new calls writes the crate's table again, whole
//!   ([`CrateResults::keep`]): the rows it opened and its own. Two commands racing leave one
//!   of their two tables, never a mix; the other's new rows are run again by a later command.
//!   A row whose reads were found stale is left out.
//!
//! DEBT: the bytes are read whole through the effect layer (one copy a crate a command), not
//! mapped: bstd has no map effect, and the simulation could not tear one. The rows are laid
//! out for a mapping as they are.

use core::sync::atomic::{AtomicU8, AtomicU64, Ordering};

use blaze_expand::atoms::{ATOM, Atoms, AtomsBuilder, Checked};
use blaze_expand::{Ctx, Edition, Produced, ReadAnswer, ReadKind, Reads, TokenOrigin, TokenStream};
use blaze_ids::ContentId;
use blaze_own::{Alloc, SharedAlloc};
use blaze_own::cap::Vec as CapVec;
use bstd::sync::Lock;
use crate::guarded::{Scratch, SharedGuarded, shared_guard};
#[cfg(test)]
use super::answer_into;

use super::{
    Corrupt, Cursor, DirStore, FilesError, Held, RecordError, RecordName, RecordPlant, RecordStop, SEAL_LEN, answer_len, answer_of, answer_pieces,
    origin_piece, origin_of, tail_of, token_bytes, token_of,
};

/// A pending row's canonical bytes: one block of exactly their length in the allocator the
/// command handed the results ([`open`]).
type Bytes = SharedGuarded<'static, CapVec<u8>>;
use crate::sandbox::{CALL_FILE, Package, answer_now, call_file_digest};

/// The layout word a body starts with. 03: a kept answer's tokens are rows over the table's
/// atoms ([`blaze_expand::atoms`], the token row form's one home) and its origins are runs
/// (02 held each token's kind and text again in every answer: 21 bytes a token). 02: places
/// are 64-bit (01's were 32-bit: a table past 4 GB could not be written).
const MAGIC: u64 = u64::from_le_bytes(*b"bzpmtb03");
/// The head: the layout word, the row count, the list count, the atom count, the atoms'
/// text's length. After it: the rows, the lists' places, the atoms, their text, then the
/// bytes the places point into.
const HEAD: usize = 24;
/// An origin run of a dense answer: how many tokens (32 bits), the origin's tag, the stride
/// (0 or 1), 16 zero bits, the first token's value (32 bits). Token `i` of a run came from
/// (tag, first + i * stride). Runs are greedy and maximal, so they are a function of the
/// origins.
const RUN: usize = 12;
/// A row: the base key (32), the list's index (32 bits), the answer's length (32 bits), the
/// answer's place (64 bits).
pub const ROW: usize = 48;
/// A list's place: where its bytes start (64 bits), their length, how many reads it names.
pub const LIST: usize = 16;
const MAX_READS: usize = 1 << 22;
/// The seal's domain: the digest of a body under it ends the file.
const TABLE_SEAL: &str = "blaze proc-macro results table seal 1";

/// A list's verdict against this command's package: not valued yet, current, stale.
const UNKNOWN: u8 = 0;
const CURRENT: u8 = 1;
const STALE: u8 = 2;

/// The name a crate's results are filed under: the digest of its package's name (cargo's
/// `CARGO_PKG_NAME` among the variables the package gives its macros; of nothing when the
/// package has none). A locator, never a key: rows are valid by their own keys and read
/// lists, so the packages of one name (two versions, a library and its tests) share one
/// table soundly, and a variable or version that changes leaves the table where it was:
/// only the rows that read it miss. (Layout 1 named the table by every variable's value: any
/// change of one gave the crate an empty table.)
pub fn crate_name(package: &Package) -> ContentId {
    // A locator, never a key: a package with no known name (a toolchain crate) files under "".
    let name = match package.env.get("CARGO_PKG_NAME") {
        crate::package_env::EnvAnswer::Set(name) => name,
        crate::package_env::EnvAnswer::Unset | crate::package_env::EnvAnswer::Unknown => "",
    };
    ContentId::of("blaze proc-macro crate results 2", name.as_bytes())
}

fn table_file(krate: &ContentId) -> RecordName {
    DirStore::named(b"crate/", krate)
}

fn whole_file(krate: &ContentId) -> RecordName {
    DirStore::named(b"whole/", krate)
}

fn u32_at(bytes: &[u8], at: usize) -> usize {
    let Some(&[a, b, c, d, ..]) = bytes.get(at..) else {
        return usize::MAX;
    };
    crate::wide(u32::from_le_bytes([a, b, c, d]))
}

/// A 64-bit place at `at`: `usize::MAX` (inside no table) when this machine's addresses do
/// not hold it.
fn place_at(bytes: &[u8], at: usize) -> usize {
    let Some(&[a, b, c, d, e, f, g, h, ..]) = bytes.get(at..) else {
        return usize::MAX;
    };
    usize::try_from(u64::from_le_bytes([a, b, c, d, e, f, g, h])).unwrap_or(usize::MAX)
}

/// A body whose seal was checked, or vouched for in this boot: made only by [`read_whole`].
struct Whole {
    body: Vec<u8>,
}

/// A crate's results table, checked: every place in it lies inside it and its rows are in
/// order. Made only by [`Table::of`]; reads through it check nothing again.
pub struct Table {
    body: Vec<u8>,
    rows: usize,
    lists: usize,
    /// Where the atoms start in `body`, and how many there are; their text follows them.
    atoms_at: usize,
    atoms: usize,
    text_len: usize,
    /// The atoms and their text, proved once by [`Table::of`].
    proved: Checked,
}

/// One row of a [`Table`].
#[derive(Clone, Copy)]
struct Row<'t> {
    key: &'t [u8],
    list: usize,
    answer: &'t [u8],
}

impl Row<'_> {
    const INVALID: Self = Self { key: &[], list: usize::MAX, answer: &[] };

    fn checked(self) -> Result<Self, Corrupt> {
        if self.key.len() != 32 || self.list == usize::MAX {
            return Err(Corrupt::Shape("row outside table"));
        }
        Ok(self)
    }
}

impl Table {
    /// No rows: what a crate with no record has.
    const fn empty() -> Table {
        Table { body: Vec::new(), rows: 0, lists: 0, atoms_at: 0, atoms: 0, text_len: 0, proved: Checked::EMPTY }
    }

    /// The table's atoms: what a dense answer's token rows name.
    fn atoms(&self) -> Result<Atoms<'_>, Corrupt> {
        let text_at = self.atoms_at + self.atoms * ATOM;
        let atoms = self.body.get(self.atoms_at..text_at).ok_or(Corrupt::Shape("atom bounds"))?;
        let text = self.body.get(text_at..text_at + self.text_len).ok_or(Corrupt::Shape("atom text bounds"))?;
        // SAFETY: `proved` is set only where a `Table` is made: in `Table::of`, from
        // the validated atom and text sections, with `text_len` =
        // `data_at - text_at` and these same `atoms_at`, `atoms` and `body` stored beside it; or
        // `Checked::EMPTY` in `Table::empty`, whose sections are both empty. `body` is private to
        // `Table` and no method writes it after it is made (every use takes `&self`), so these are
        // the very bytes the proof was taken of, unchanged.
        unsafe { self.proved.atoms(atoms, text) }
            .ok_or(Corrupt::Shape("atom proof length"))
    }

    /// Row `row`'s answer in the loose form ([`answer_pieces`]'s bytes): what a run's answer is
    /// compared with.
    fn loose_answer<'a>(&self, row: usize, alloc: Alloc<'a>) -> Result<Scratch<'a, u8>, Corrupt> {
        with alloc = alloc { loosen(&self.atoms()?, self.row(row).checked()?.answer) }
    }

    /// `whole`'s body as a table, or what in it is not one.
    fn of(whole: Whole) -> Result<Table, Corrupt> {
        let body = whole.body;
        if body.len() < HEAD {
            return Err(Corrupt::Shape("shorter than its head"));
        }
        if body.get(..8) != Some(MAGIC.to_le_bytes().as_slice()) {
            return Err(Corrupt::Shape("its layout word"));
        }
        let (rows, lists, atoms, text_len) = (u32_at(&body, 8), u32_at(&body, 12), u32_at(&body, 16), u32_at(&body, 20));
        let lists_at = rows.checked_mul(ROW).and_then(|it| it.checked_add(HEAD)).ok_or(Corrupt::Shape("its row count"))?;
        let atoms_at = lists.checked_mul(LIST).and_then(|it| it.checked_add(lists_at)).ok_or(Corrupt::Shape("its list count"))?;
        let text_at = atoms.checked_mul(ATOM).and_then(|it| it.checked_add(atoms_at)).ok_or(Corrupt::Shape("its atom count"))?;
        let data_at = text_at.checked_add(text_len).ok_or(Corrupt::Shape("its atoms' text length"))?;
        if data_at > body.len() {
            return Err(Corrupt::Shape("its tables run past its end"));
        }
        let proved = Atoms::of(body.get(atoms_at..text_at).ok_or(Corrupt::Shape("atom bounds"))?, body.get(text_at..data_at).ok_or(Corrupt::Shape("atom text bounds"))?).map_err(Corrupt::Atoms)?.checked();
        // The writer packs lists then answers. Aliases would let a tiny file
        // multiply a long answer by the row count when rebuilding the table.
        let mut next = data_at;
        for list in 0..lists {
            let entry = lists_at + list * LIST;
            let at = place_at(&body, entry);
            let len = u32_at(&body, entry + 8);
            if at != next || len < 4 || len > body.len() - next || u32_at(&body, at) != u32_at(&body, entry + 12) {
                return Err(Corrupt::Shape("a read list's place"));
            }
            next += len;
        }
        for row in 0..rows {
            let entry = HEAD + row * ROW;
            let len = u32_at(&body, entry + 36);
            if u32_at(&body, entry + 32) >= lists || place_at(&body, entry + 40) != next || len > body.len() - next {
                return Err(Corrupt::Shape("a row's list or answer place"));
            }
            next += len;
            // Key then list index, strictly rising: 36 bytes compared as they lie would order
            // the index by its little-endian bytes, so the two are compared apart.
            if row > 0 {
                let before = entry - ROW;
                let order = body.get(before..before + 32).ok_or(Corrupt::Shape("previous key"))?
                    .cmp(body.get(entry..entry + 32).ok_or(Corrupt::Shape("row key"))?)
                    .then(u32_at(&body, before + 32).cmp(&u32_at(&body, entry + 32)));
                if order != core::cmp::Ordering::Less {
                    return Err(Corrupt::Shape("its rows' order"));
                }
            }
        }
        if next != body.len() {
            return Err(Corrupt::Shape("trailing table bytes"));
        }
        Ok(Table { body, rows, lists, atoms_at, atoms, text_len, proved })
    }

    /// How many rows it holds.
    pub fn len(&self) -> usize {
        self.rows
    }

    pub fn is_empty(&self) -> bool {
        self.rows == 0
    }

    /// The body's bytes: what [`body_of`] wrote.
    pub fn bytes(&self) -> &[u8] {
        &self.body
    }

    fn row(&self, row: usize) -> Row<'_> {
        if row >= self.rows {
            return Row::INVALID;
        }
        let entry = HEAD + row * ROW;
        let (at, len) = (place_at(&self.body, entry + 40), u32_at(&self.body, entry + 36));
        if let (Some(key), Some(answer)) = (self.body.get(entry..entry + 32), self.body.get(at..at.saturating_add(len))) {
            Row { key, list: u32_at(&self.body, entry + 32), answer }
        } else {
            // No valid row has an empty key. Consumers reject this through Row::checked.
            Row::INVALID
        }
    }

    fn list(&self, list: usize) -> &[u8] {
        if list >= self.lists {
            return &[];
        }
        let entry = HEAD + self.rows * ROW + list * LIST;
        let (at, len) = (place_at(&self.body, entry), u32_at(&self.body, entry + 8));
        // A valid list always contains at least its four-byte count.
        self.body.get(at..at.saturating_add(len)).unwrap_or_default()
    }

    /// The rows of `key`, by a binary search of the row table.
    fn rows_of(&self, key: &ContentId) -> core::ops::Range<usize> {
        let (mut low, mut high) = (0, self.rows);
        while low < high {
            let mid = low + (high - low) / 2;
            let entry = HEAD + mid * ROW;
            if self.body.get(entry..entry + 32) < Some(key.0.as_slice()) {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        let mut end = low;
        while end < self.rows && self.body.get(HEAD + end * ROW..HEAD + end * ROW + 32) == Some(key.0.as_slice()) {
            end += 1;
        }
        low..end
    }
}

/// A read list in canonical bytes, each piece handed to `out` in order (measured, then written:
/// [`CrateResults::insert`]). `Err`: the index of a read whose answer a list does not hold,
/// before any piece of that read is handed out.
fn list_pieces(reads: &Reads<'_>, mut out: impl FnMut(&[u8])) -> Result<(), usize> {
    let count = u32::try_from(reads.list().len()).map_err(|_| crate::wide(u32::MAX))?;
    out(&count.to_le_bytes());
    for (at, read) in reads.list().iter().enumerate() {
        let subject = reads.subject(read);
        let answer = match read.answer {
            ReadAnswer::Digest(id) => Some(id),
            ReadAnswer::Absent => None,
            ReadAnswer::Bool(_) | ReadAnswer::Number(_) => return Err(at),
        };
        out(&u32::try_from(subject.len()).map_err(|_| at)?.to_le_bytes());
        out(subject.as_bytes());
        match answer {
            Some(id) => {
                out(&[1]);
                out(&id.0);
            }
            None => out(&[0]),
        }
    }
    Ok(())
}

/// Bound both parts before allocating either. Overflow saturates above MAX_RECORD.
fn row_lengths(produced: &Produced<'_>) -> Result<(usize, usize), usize> {
    let count = produced.reads.list().len();
    if count > MAX_READS || produced.origins.len() != produced.tokens.len()
        || produced.diagnostics.len() > super::MAX_DIAGNOSTICS || produced.text.len() > super::MAX_MESSAGES {
        return Err(count);
    }
    let mut list = 0usize;
    list_pieces(&produced.reads, |piece| list = list.saturating_add(piece.len()))?;
    let answer = answer_len(produced);
    if crate::wire_len(list.saturating_add(answer)) > super::MAX_RECORD {
        return Err(count);
    }
    Ok((list, answer))
}

/// What a call's row holds beside its key, in canonical bytes: `produced`'s read list, then
/// its answer. Two runs gave one row exactly when these are equal. `Err`: the index of a
/// read whose answer a list does not hold, or the list length for an invalid or oversized row.
#[cfg(test)]
fn row_bytes<'a>(produced: &Produced<'a>) -> Result<blaze_build_script::guarded::GuardedVec<'a, u8>, usize> {
    let (list, answer) = row_lengths(produced)?;
    let mut out = blaze_build_script::guarded::GuardedVec::with_capacity_in(list + answer, produced.tokens.allocator());
    list_pieces(&produced.reads, |piece| out.extend_from_slice(piece))?;
    answer_pieces(produced, |piece| out.extend_from_slice(piece));
    Ok(out)
}

/// Every read needs at least a subject length and an answer tag.
fn read_count(c: &mut Cursor<'_>) -> Result<usize, Corrupt> {
    let count = crate::wide(c.u32("the read count")?);
    if count > MAX_READS || count > c.bytes.len() / 5 {
        return Err(Corrupt::Shape("the read count"));
    }
    Ok(count)
}

/// The reads of a read list's bytes, in `alloc`.
fn reads_of<'a>(list: &[u8], alloc: Alloc<'a>) -> Result<Reads<'a>, Corrupt> {
    let mut c = Cursor { bytes: list };
    let mut reads = Reads::new_in(alloc);
    for _ in 0..read_count(&mut c)? {
        let subject = c.str("a read's subject")?;
        reads.push(ReadKind::ProcMacro, subject, c.answer()?).map_err(Corrupt::Stream)?;
    }
    if !c.bytes.is_empty() {
        return Err(Corrupt::Shape("bytes after the read list's end"));
    }
    Ok(reads)
}

/// The [`Produced`] of a row this command ran: its read list's reads and its loose answer.
fn produced_of<'a>(list: &[u8], answer: &[u8], edition: Edition, alloc: Alloc<'a>) -> Result<Produced<'a>, Corrupt> {
    answer_of(Cursor { bytes: answer }, reads_of(list, alloc)?, edition, alloc)
}

/// One origin run at `c` ([`RUN`]): its length, its tag, its first value and its stride.
fn run_of(c: &mut Cursor<'_>) -> Result<(u32, u8, u32, u32), Corrupt> {
    let len = c.u32("an origin run")?;
    // An empty run would bypass origin_of entirely, even with an invalid tag.
    if len == 0 {
        return Err(Corrupt::Shape("an empty origin run"));
    }
    let tag = c.u8("an origin run's tag")?;
    let stride = c.u8("an origin run's stride")?;
    if stride > 1 || (len == 1 && stride != 0) || c.take(2, "an origin run")? != [0, 0] {
        return Err(Corrupt::Shape("an origin run's stride"));
    }
    Ok((len, tag, c.u32("an origin run's first value")?, u32::from(stride)))
}

/// The origin of token `at` of the run (`tag`, `first`, `stride`).
fn run_origin(tag: u8, first: u32, stride: u32, at: u32) -> Result<TokenOrigin, Corrupt> {
    at.checked_mul(stride).and_then(|step| first.checked_add(step)).and_then(|value| origin_of(tag, value)).ok_or(Corrupt::Shape("an origin run's values"))
}

/// Check the same greedy boundaries when expanding a row and when copying its
/// encoded tail into a new table. A kept row need not expand each token.
fn read_runs(
    c: &mut Cursor<'_>,
    count: u32,
    runs: u32,
    mut visit: impl FnMut(u32, u8, u32, u32) -> Result<(), Corrupt>,
) -> Result<(), Corrupt> {
    let mut left = count;
    let mut previous: Option<(u8, u32, Option<u32>)> = None;
    for _ in 0..runs {
        let (len, tag, first, stride) = run_of(c)?;
        left = left.checked_sub(len).ok_or(Corrupt::Shape("origin runs longer than the tokens"))?;
        if let Some((prior_tag, last, step)) = previous {
            // For a singleton, either a repeat or a successor sets the stride.
            let extends = match step {
                None => first == last || last.checked_add(1) == Some(first),
                Some(delta) => last.checked_add(delta) == Some(first),
            };
            if tag == prior_tag && extends {
                return Err(Corrupt::Shape("a nonmaximal origin run"));
            }
        }
        // Every tag admits a contiguous range starting at zero, and stride is 0 or 1.
        let last = first.checked_add((len - 1) * stride).ok_or(Corrupt::Shape("an origin run's values"))?;
        origin_of(tag, last).ok_or(Corrupt::Shape("an origin run's values"))?;
        previous = Some((tag, last, (len > 1).then_some(stride)));
        visit(len, tag, first, stride)?;
    }
    if left != 0 {
        return Err(Corrupt::Shape("origin runs shorter than the tokens"));
    }
    Ok(())
}

/// A dense answer's head at `c`: how many tokens, how many origin runs, and the tokens' rows.
fn dense_head<'b>(c: &mut Cursor<'b>) -> Result<(u32, u32, &'b [u8]), Corrupt> {
    let (count, runs) = (c.u32("the token count")?, c.u32("the origin run count")?);
    if runs > count || (count != 0 && runs == 0) {
        return Err(Corrupt::Shape("the origin run count"));
    }
    let rows = crate::wide(count).checked_mul(blaze_expand::atoms::ROW).ok_or(Corrupt::Shape("the token count"))?;
    Ok((count, runs, c.take(rows, "the token rows")?))
}

/// The [`Produced`] of a table's row: its read list's reads and its dense answer over `atoms`
/// (the token count, the run count, a row a token, the runs, then the diagnostics and their
/// text as the loose form has them). The tokens are read with room made once.
fn dense_produced<'a>(atoms: &Result<Atoms<'_>, Corrupt>, list: &[u8], answer: &[u8], edition: Edition, alloc: Alloc<'a>) -> Result<Produced<'a>, Corrupt> {
    let atoms = atoms.as_ref().map_err(|error| (*error).clone())?;
    let reads = reads_of(list, alloc)?;
    let mut c = Cursor { bytes: answer };
    let (count, runs, rows) = dense_head(&mut c)?;
    let tokens = TokenStream::from_rows(atoms, rows, Ctx::root(edition), alloc).map_err(Corrupt::Atoms)?;
    let mut out = with alloc = alloc { super::new_produced(tokens, reads) };
    read_runs(&mut c, count, runs, |len, tag, first, stride| {
        for at in 0..len {
            out.origins.push(run_origin(tag, first, stride, at)?);
        }
        Ok(())
    })?;
    tail_of(c, &mut out)?;
    Ok(out)
}

/// A dense answer over `atoms` in the loose form: [`answer_pieces`]'s bytes for the same answer.
fn loosen<'a>(atoms: &Atoms<'_>, answer: &[u8]) -> Result<Scratch<'a, u8>, Corrupt> using alloc: Alloc<'a> {
    let mut c = Cursor { bytes: answer };
    let (count, runs, rows) = dense_head(&mut c)?;
    // Measure the repeated atom text, not the compressed ids. Count, kind,
    // text length and origin occupy 4 + 17 * count bytes before the tail.
    let too_large = Corrupt::Shape("the expanded answer length");
    let mut len = crate::wide(count).checked_mul(17).and_then(|n| n.checked_add(4)).ok_or(too_large.clone())?;
    for &row in rows.as_chunks::<{ blaze_expand::atoms::ROW }>().0 {
        let id = u32::from_le_bytes(row);
        let (_, text) = atoms.atom(id).ok_or(Corrupt::Shape("a token row past the table's atoms"))?;
        len = len.checked_add(text.len()).ok_or(too_large.clone())?;
    }
    let mut tail = Cursor { bytes: c.bytes };
    read_runs(&mut tail, count, runs, |_, _, _, _| Ok(()))?;
    len = len.checked_add(tail.bytes.len()).ok_or(too_large.clone())?;
    if crate::wire_len(len) > super::MAX_RECORD {
        return Err(too_large);
    }
    let mut out = Scratch::new();
    out.try_reserve_exact(len).map_err(Corrupt::Allocation)?;
    out.extend_from_slice(&count.to_le_bytes());
    for &row in rows.as_chunks::<{ blaze_expand::atoms::ROW }>().0 {
        let id = u32::from_le_bytes(row);
        let (kind, text) = atoms.atom(id).ok_or(Corrupt::Shape("a token row past the table's atoms"))?;
        out.extend_from_slice(&token_bytes(kind));
        out.extend_from_slice(&u32::try_from(text.len()).map_err(|_| Corrupt::Shape("atom text length"))?.to_le_bytes());
        out.extend_from_slice(text.as_bytes());
    }
    read_runs(&mut c, count, runs, |len, tag, first, stride| {
        for at in 0..len {
            with alloc = alloc { out.extend_from_slice(&origin_piece(run_origin(tag, first, stride, at)?)); }
        }
        Ok(())
    })?;
    out.extend_from_slice(c.bytes);
    Ok(out)
}

/// A row's answer as [`file_of`] is given it.
#[derive(Clone, Copy)]
enum Answer<'r> {
    /// The loose form ([`answer_pieces`]'s bytes): a row this command ran.
    Loose(&'r [u8]),
    /// The dense form over the atoms of the table the command found: a row it found.
    Kept(&'r [u8]),
}

/// What follows an answer's rows in the dense form: its runs, diagnostics and text.
enum Tail<'r> {
    /// A range of the buffer the runs of loose answers are made in.
    Made(core::ops::Range<usize>),
    /// A found row's own bytes.
    Kept(&'r [u8]),
}

/// One answer as [`file_of`] writes it: its counts, where its tokens' interned ids start, and
/// its tail.
struct Part<'r> {
    tokens: u32,
    runs: u32,
    ids: usize,
    tail: Tail<'r>,
}

/// `part`'s tail: of `made`, the buffer loose answers' runs were made in, or its own bytes.
fn tail_bytes<'m>(part: &'m Part<'_>, made: &'m [u8]) -> Option<&'m [u8]> {
    match &part.tail {
        // clone: a range, two words.
        Tail::Made(range) => made.get(range.clone()),
        Tail::Kept(bytes) => Some(*bytes),
    }
}

fn run_bytes((tag, first, len, stride): (u8, u32, u32, u32)) -> [u8; RUN] {
    let [a, b, c, d] = len.to_le_bytes();
    let [e, f, g, h] = first.to_le_bytes();
    [a, b, c, d, tag, u8::from(stride == 1), 0, 0, e, f, g, h]
}

/// A loose answer's part: its tokens interned in `builder` (their ids appended to `ids`), its
/// origins as greedy maximal runs and the rest of it appended to `made`.
fn loose_part<'r>(bytes: &[u8], builder: &mut AtomsBuilder<'_>, ids: &mut CapVec<u32>, made: &mut CapVec<u8>) -> Result<Part<'r>, Corrupt> using alloc: Alloc<'_> {
    let mut c = Cursor { bytes };
    let count = c.u32("the token count")?;
    let first_id = ids.len();
    for _ in 0..count {
        let kind: [u8; 8] = c.take(8, "a token")?.try_into().map_err(|_| Corrupt::Shape("a token"))?;
        let kind = token_of(kind).ok_or(Corrupt::Shape("a token's kind"))?;
        let text = c.str("a token's text")?;
        ids.try_push(builder.intern(kind, text).map_err(Corrupt::Atoms)?).map_err(|refused| Corrupt::Allocation(refused.why))?;
    }
    let start = made.len();
    let mut runs = 0u32;
    // The open run: its tag, its first value, its length, its stride.
    let mut open: Option<(u8, u32, u32, u32)> = None;
    for _ in 0..count {
        let (tag, value) = (c.u8("an origin")?, c.u32("an origin")?);
        origin_of(tag, value).ok_or(Corrupt::Shape("an origin"))?;
        open = Some(match open {
            // The second token of a run sets its stride: the same value, or the next one.
            Some((t, first, 1, _)) if t == tag && (value == first || first.checked_add(1) == Some(value)) => (t, first, 2, value - first),
            Some((t, first, len, stride)) if t == tag && len > 1 && len.checked_mul(stride).and_then(|step| first.checked_add(step)) == Some(value) => (t, first, len + 1, stride),
            Some(run) => {
                made.try_extend_from_slice(&run_bytes(run)).map_err(Corrupt::Allocation)?;
                runs += 1;
                (tag, value, 1, 0)
            }
            None => (tag, value, 1, 0),
        });
    }
    if let Some(run) = open {
        made.try_extend_from_slice(&run_bytes(run)).map_err(Corrupt::Allocation)?;
        runs += 1;
    }
    made.try_extend_from_slice(c.bytes).map_err(Corrupt::Allocation)?;
    Ok(Part { tokens: count, runs, ids: first_id, tail: Tail::Made(start..made.len()) })
}

/// A found row's part: its rows' atoms (of `old`, the found table's) interned in `builder`,
/// each once (`remap`: an old atom's interned id, `u32::MAX` while it has none: an interned
/// id is below that), its tail as it lies.
fn kept_part<'r>(bytes: &'r [u8], old: Option<&Atoms<'_>>, remap: &mut [u32], builder: &mut AtomsBuilder<'_>, ids: &mut CapVec<u32>) -> Result<Part<'r>, Corrupt> using alloc: Alloc<'_> {
    let past = Corrupt::Shape("a token row past the table's atoms");
    let mut c = Cursor { bytes };
    let (count, runs, rows) = dense_head(&mut c)?;
    let first_id = ids.len();
    for &row in rows.as_chunks::<{ blaze_expand::atoms::ROW }>().0 {
        let id = u32::from_le_bytes(row);
        let slot = remap.get_mut(crate::wide(id)).ok_or(past.clone())?;
        if *slot == u32::MAX {
            let (kind, text) = old.and_then(|old| old.atom(id)).ok_or(past.clone())?;
            *slot = builder.intern(kind, text).map_err(Corrupt::Atoms)?;
        }
        ids.try_push(*slot).map_err(|refused| Corrupt::Allocation(refused.why))?;
    }
    let tail = c.bytes;
    read_runs(&mut c, count, runs, |_, _, _, _| Ok(()))?;
    Ok(Part { tokens: count, runs, ids: first_id, tail: Tail::Kept(tail) })
}

/// What valuing a read list found.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Valued {
    /// Each read is answered now as the list says.
    holds: bool,
    /// A read valued was the call's file ([`CALL_FILE`]): the verdict is the call's, not the
    /// package's, and is not kept for the list.
    of_call: bool,
}

/// Whether each read of `list` is answered now, in `package` and for a call in `file` (the
/// call's [`blaze_expand::ProcCall::file`], `None` where the host does not answer it), as the
/// list says; `valued` counts the reads asked.
fn list_holds(list: &[u8], package: &Package, file: Option<&str>, valued: &AtomicU64) -> Result<Valued, Corrupt> {
    let mut c = Cursor { bytes: list };
    let mut of_call = false;
    for _ in 0..read_count(&mut c)? {
        let subject = c.str("a read's subject")?;
        let held = c.answer()?;
        valued.fetch_add(1, Ordering::Relaxed);
        let now = if subject == CALL_FILE {
            of_call = true;
            Ok(file.map(call_file_digest))
        } else {
            answer_now(package, subject)
        };
        let Ok(now) = now else { return Ok(Valued { holds: false, of_call }) };
        if now.map_or(ReadAnswer::Absent, ReadAnswer::Digest) != held {
            return Ok(Valued { holds: false, of_call });
        }
    }
    if !c.bytes.is_empty() {
        return Err(Corrupt::Shape("bytes after the read list's end"));
    }
    Ok(Valued { holds: true, of_call })
}

/// A row a command ran: its key, its read list and its answer, each in canonical bytes.
struct New {
    key: ContentId,
    list: Bytes,
    answer: Bytes,
}

/// Append in execution order, indexing by key and read-list digest. Sorting once in
/// `file_of` avoids shifting the entire pending table on every insert.
struct Pending {
    rows: SharedGuarded<'static, CapVec<New>>,
    index: std::collections::BTreeMap<([u8; 32], [u8; 32]), usize>,
    /// How many of them the last [`CrateResults::keep`] wrote.
    written: usize,
}

/// What a [`CrateResults::keep`] did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kept {
    /// The command ran no call the record did not hold: nothing written.
    Nothing,
    /// The crate's table written again, whole.
    Written { rows: usize, bytes: usize },
}

/// One crate name's results for one command: the table as the command found it and the rows
/// the command ran. Shared by every package of that name the command expands in; each has
/// its own [`Verdicts`].
pub struct CrateResults {
    krate: ContentId,
    table: Table,
    pending: Lock<Pending>,
    /// How many rows are pending: a lookup takes the lock only when there are some.
    pending_rows: AtomicU64,
    /// How many reads were valued against a package.
    valued: AtomicU64,
    /// Where a pending row's bytes are made: the allocator the command handed ([`open`]).
    alloc: SharedAlloc<'static>,
}

/// One package's verdict on each read list of a table: whether the list's reads are answered
/// in that package now as the list says. A list is valued at most once a package a command,
/// whatever the number of calls that share it.
pub struct Verdicts {
    lists: SharedGuarded<'static, CapVec<AtomicU8>>,
}

impl Verdicts {
    /// No list of `results`' table valued yet.
    pub fn of(results: &CrateResults) -> Verdicts {
        let mut lists = shared_guard(CapVec::new(), results.alloc);
        with alloc = results.alloc.local() {
            lists.0.extend_from_iter((0..results.table.lists).map(|_| AtomicU8::new(UNKNOWN)));
        }
        Verdicts { lists }
    }
}

/// The file of the table holding `rows` (key, list bytes, answer bytes), in any order and
/// without two of one key and list: sorted here, so the bytes are the set's. The body, then
/// its seal: what [`write_whole`] publishes as it lies. Its length is the rows' own (places
/// are 64-bit), bounded by the table's storage budget. Each list or answer fits 32 bits.
///
/// Every answer is written dense: a loose one's tokens are interned, a found one's rows
/// (over `old`, the atoms of the table they were found in) are mapped onto the new table's
/// atoms, which are sorted by content: the bytes do not depend on which rows were found and
/// which were run, or in what order.
fn file_of<'a>(krate: &ContentId, old: Option<&Result<Atoms<'_>, Corrupt>>, rows: &mut [(&[u8], &[u8], Answer<'_>)], alloc: Alloc<'a>) -> Result<Scratch<'a, u8>, RecordError> {
    let old = old.map(|result| result.as_ref()).transpose()
        .map_err(|error| RecordError::Table { krate: *krate, what: (*error).clone() })?;
    let allocation = |cause| RecordError::NoRoom { base: *krate, cause };
    let mut lists = with alloc = alloc {
        let mut lists = Scratch::new();
        lists.try_reserve_exact(rows.len()).map_err(allocation)?;
        for row in rows.iter() {
            lists.push(row.1);
        }
        lists
    };
    lists.sort_unstable();
    lists.dedup();
    rows.sort_unstable_by(|a, b| a.0.cmp(b.0).then(a.1.cmp(b.1)));
    let too_large = |what: &'static str, count: usize| RecordError::TooLarge { krate: *krate, what, count };
    let word = |what: &'static str, count: usize| u32::try_from(count).map_err(|_| too_large(what, count));
    let (row_count, list_count) = (word("rows", rows.len())?, word("read lists", lists.len())?);
    // DEBT: a fixed seed named here: `keep`'s callers (other lanes' drivers) pass no seed. No
    // byte written depends on the seed: the atoms are sorted. The interner's scratch is the
    // caller's (`CrateResults`' allocator).
    let mut builder = AtomsBuilder::new_in(alloc, 0);
    let (mut remap, mut ids, mut made, mut parts) = with alloc = alloc {
        let mut remap = Scratch::new();
        remap.try_resize(old.map_or(0, Atoms::len), u32::MAX).map_err(allocation)?;
        let mut parts = Scratch::new();
        parts.try_reserve_exact(rows.len()).map_err(allocation)?;
        (remap, Scratch::new(), Scratch::new(), parts)
    };
    for (key, _, answer) in rows.iter() {
        let base: &[u8; 32] = (*key).try_into().map_err(|_| RecordError::Table { krate: *krate, what: Corrupt::Shape("row key length") })?;
        with alloc = alloc {
            let part = match *answer {
                Answer::Loose(bytes) => loose_part(bytes, &mut builder, &mut ids, &mut made),
                Answer::Kept(bytes) => kept_part(bytes, old, &mut remap, &mut builder, &mut ids),
            };
            parts.push(part.map_err(|what| what.for_row(ContentId(*base)))?);
        }
    }
    let built = builder.finish();
    let (atom_count, text_len) = (word("atoms", built.atoms.len() / ATOM)?, word("bytes of atom text", built.text.len())?);
    let overflow = || RecordError::Table { krate: *krate, what: Corrupt::Shape("table byte budget exceeded") };
    let answer_len = |part: &Part<'_>| {
        let bytes = crate::wide(part.tokens).checked_mul(blaze_expand::atoms::ROW)
            .and_then(|n| n.checked_add(8))
            .and_then(|n| n.checked_add(tail_bytes(part, &made)?.len())).ok_or_else(overflow)?;
        word("bytes of one answer", bytes)
    };
    let lists_at = rows.len().checked_mul(ROW).and_then(|n| n.checked_add(HEAD)).ok_or_else(overflow)?;
    let atoms_at = lists.len().checked_mul(LIST).and_then(|n| n.checked_add(lists_at)).ok_or_else(overflow)?;
    let data_at = atoms_at.checked_add(built.atoms.len()).and_then(|n| n.checked_add(built.text.len())).ok_or_else(overflow)?;
    let mut answer_at = data_at;
    for list in lists.iter() {
        word("bytes of one read list", list.len())?;
        answer_at = answer_at.checked_add(list.len()).ok_or_else(overflow)?;
    }
    let mut bytes = answer_at.checked_add(SEAL_LEN).ok_or_else(overflow)?;
    for part in parts.iter() {
        bytes = bytes.checked_add(crate::wide(answer_len(part)?)).ok_or_else(overflow)?;
    }
    if crate::wire_len(bytes) > super::MAX_TABLE {
        return Err(overflow());
    }
    with alloc = alloc {
        let mut out = Scratch::new();
        out.try_reserve_exact(bytes).map_err(allocation)?;
        out.extend_from_slice(&MAGIC.to_le_bytes());
        out.extend_from_slice(&row_count.to_le_bytes());
        out.extend_from_slice(&list_count.to_le_bytes());
        out.extend_from_slice(&atom_count.to_le_bytes());
        out.extend_from_slice(&text_len.to_le_bytes());
        // The lists' bytes first: a row's answer lies after every list.
        for ((key, list, _), part) in rows.iter().zip(parts.iter()) {
            // Sorted and without a duplicate above: the list is found.
            let index = lists.partition_point(|it| *it < *list);
            out.extend_from_slice(key);
            out.extend_from_slice(&word("list index", index)?.to_le_bytes());
            let len = answer_len(part)?;
            out.extend_from_slice(&len.to_le_bytes());
            out.extend_from_slice(&crate::wire_len(answer_at).to_le_bytes());
            answer_at += crate::wide(len);
        }
        let mut at = data_at;
        for list in lists.iter() {
            out.extend_from_slice(&crate::wire_len(at).to_le_bytes());
            out.extend_from_slice(&word("bytes of one read list", list.len())?.to_le_bytes());
            out.extend_from_slice(list.get(..4).ok_or(RecordError::Table { krate: *krate, what: Corrupt::Shape("short read list") })?);
            at += list.len();
        }
        out.extend_from_slice(&built.atoms);
        out.extend_from_slice(&built.text);
        for list in lists.iter() {
            out.extend_from_slice(list);
        }
        for part in parts.iter() {
            out.extend_from_slice(&part.tokens.to_le_bytes());
            out.extend_from_slice(&part.runs.to_le_bytes());
            let end = part.ids.checked_add(crate::wide(part.tokens)).ok_or_else(overflow)?;
            for id in ids.get(part.ids..end).ok_or_else(overflow)? {
                let atom = built.ids.get(crate::wide(*id)).ok_or(RecordError::Table { krate: *krate, what: Corrupt::Shape("invalid atom id") })?;
                out.extend_from_slice(&atom.to_le_bytes());
            }
            out.extend_from_slice(tail_bytes(part, &made).ok_or_else(overflow)?);
        }
        let seal: [u8; SEAL_LEN] = ContentId::of(TABLE_SEAL, &out).0;
        out.extend_from_slice(&seal);
        Ok(out)
    }
}

/// The whole body filed for `krate`, proved: none when no file is there, when the file is
/// torn (a power cut's: counted in [`DirStore::torn`], and the next keep replaces it), or
/// when another command put a longer table there under this read (counted in
/// [`DirStore::replaced`]: this command runs the crate's calls again, as the loser of two
/// commands' keeps does).
fn read_whole(store: &DirStore, krate: &ContentId) -> Result<Option<Whole>, FilesError> {
    let (mut bytes, single) = match store.files.read(&table_file(krate), super::MAX_TABLE)? {
        Held::Oversized => return Err(FilesError::Stopped { name: table_file(krate), cause: RecordStop::Limit }),
        Held::Absent => return Ok(None),
        Held::Whole(bytes) => (bytes, true),
        Held::Split(bytes) => (bytes, false),
        Held::Replaced => {
            store.replaced.fetch_add(1, Ordering::Relaxed);
            return Ok(None);
        }
    };
    let Some(body_len) = bytes.len().checked_sub(SEAL_LEN) else {
        store.torn.fetch_add(1, Ordering::Relaxed);
        return Ok(None);
    };
    let (body, seal) = bytes.split_at(body_len);
    // A host with no boot fact vouches for nothing: the body is hashed at every open.
    let boot = store.files.boot;
    let mut vouched = false;
    if let (true, Some(boot)) = (single, &boot) {
        if let Held::Whole(said) = store.files.read(&whole_file(krate), crate::wire_len(boot.0.len() + SEAL_LEN))? {
            vouched = said.strip_prefix(boot.0.as_slice()) == Some(seal);
        }
    }
    if !vouched && store.plant != RecordPlant::SealSkipped {
        if ContentId::of(TABLE_SEAL, body).0.as_slice() != seal {
            store.torn.fetch_add(1, Ordering::Relaxed);
            return Ok(None);
        }
        store.hashed.fetch_add(1, Ordering::Relaxed);
        if let Some(boot) = &boot {
            store.files.publish(&whole_file(krate), &voucher(&boot.0, seal, table_file(krate))?)?;
        }
    }
    bytes.truncate(body_len);
    Ok(Some(Whole { body: bytes }))
}

/// What `whole/<name>` holds: the boot a table was written or checked in, then its seal.
fn voucher(boot: &[u8; 16], seal: &[u8], name: RecordName) -> Result<[u8; 16 + SEAL_LEN], FilesError> {
    let seal: &[u8; SEAL_LEN] = seal.try_into().map_err(|_| FilesError::Stopped { name, cause: RecordStop::Limit })?;
    let mut out = [0; 16 + SEAL_LEN];
    let (prefix, suffix) = out.split_at_mut(16);
    prefix.copy_from_slice(boot);
    suffix.copy_from_slice(seal);
    Ok(out)
}

/// `file` ([`file_of`]'s: a body, then its seal) filed as `krate`'s table: whole under its
/// name or not there (a publish of the slice as it lies), then vouched for in this boot, as
/// bytes this process wrote.
fn write_whole(store: &DirStore, krate: &ContentId, file: &[u8]) -> Result<(), FilesError> {
    let seal = file.len().checked_sub(SEAL_LEN).and_then(|start| file.get(start..))
        .ok_or(FilesError::Stopped { name: table_file(krate), cause: RecordStop::Limit })?;
    match store.plant {
        RecordPlant::RenameFirst => store.files.write_in_place(&table_file(krate), file)?,
        RecordPlant::FramedPublish => store.files.publish_framed(&table_file(krate), file)?,
        RecordPlant::None
        | RecordPlant::SealSkipped
        | RecordPlant::BlindOverwrite
        | RecordPlant::UnserializedRepair
        | RecordPlant::SingleReadCProbe => {
            store.files.publish(&table_file(krate), file)?
        }
    }
    if let Some(boot) = store.files.boot {
        store.files.publish(&whole_file(krate), &voucher(&boot.0, seal, table_file(krate))?)?;
    }
    Ok(())
}

/// The results filed for the crate named `krate`, read and proved once for this command; the
/// rows the command runs are made in `alloc` (the hook's: its runtime's heap, handed from the
/// program's entry).
pub fn open(store: &DirStore, krate: ContentId, alloc: SharedAlloc<'static>) -> Result<CrateResults, RecordError> {
    let table = match read_whole(store, &krate).map_err(RecordError::Files)? {
        Some(whole) => Table::of(whole).map_err(|what| RecordError::Table { krate, what })?,
        None => Table::empty(),
    };
    // Keep the first insertion to one allocation per encoded part.
    let rows = with alloc = alloc.local() {
        CapVec::try_with_capacity(1).map_err(|cause| RecordError::NoRoom { base: krate, cause })?
    };
    Ok(CrateResults {
        krate,
        table,
        pending: Lock::new("a crate's proc-macro results of this command", Pending {
            rows: shared_guard(rows, alloc),
            index: std::collections::BTreeMap::new(),
            written: 0,
        }),
        pending_rows: AtomicU64::new(0),
        valued: AtomicU64::new(0),
        alloc,
    })
}

impl CrateResults {
    /// The crate's name ([`crate_name`]).
    pub fn krate(&self) -> ContentId {
        self.krate
    }

    /// The table as this command found it.
    pub fn table(&self) -> &Table {
        &self.table
    }

    /// How many reads were valued against the package so far.
    pub fn valued(&self) -> u64 {
        self.valued.load(Ordering::Relaxed)
    }

    /// Whether the table's read list `list` holds in `package`, whose verdicts on this table
    /// `verdicts` are, for a call in `file`: valued the first time it is asked in this
    /// command, a load of its verdict after. A verdict that valued the call's file is that
    /// call's alone and is not kept: the list is valued again for the next call (two calls of
    /// one key in two files are two rows).
    fn current(&self, verdicts: &Verdicts, list: usize, package: &Package, file: Option<&str>) -> Result<bool, Corrupt> {
        let verdict = verdicts.lists.0.get(list).ok_or(Corrupt::Shape("missing read list verdict"))?;
        match verdict.load(Ordering::Relaxed) {
            CURRENT => Ok(true),
            STALE => Ok(false),
            _ => {
                let valued = list_holds(self.table.list(list), package, file, &self.valued)?;
                // Two workers valuing one list store the same verdict: the package is the
                // command's snapshot.
                if !valued.of_call {
                    verdict.store(if valued.holds { CURRENT } else { STALE }, Ordering::Relaxed);
                }
                Ok(valued.holds)
            }
        }
    }

    fn pending(&self, store: &DirStore) -> Result<bstd::sync::LockGuard<'_, Pending>, RecordError> {
        let name = table_file(&self.krate);
        let cx = store.files.cx(&name).map_err(RecordError::Files)?;
        self.pending.lock(&cx).map_err(|cause| RecordError::Files(FilesError::Stopped { name, cause: RecordStop::Task(cause) }))
    }

    /// The answer of `base` under what its reads are in `package` now, for a call in `file`
    /// (its [`blaze_expand::ProcCall::file`], `None` where the host does not answer it),
    /// decoded in `alloc`: a row of the table whose read list holds by `verdicts` (this
    /// package's, made by [`Verdicts::of`] this value), or a row this command ran whose reads
    /// hold in `package` and `file`.
    pub fn find<'a>(
        &self,
        store: &DirStore,
        base: &ContentId,
        package: &Package,
        verdicts: &Verdicts,
        file: Option<&str>,
        edition: Edition,
        alloc: Alloc<'a>,
    ) -> Result<Option<Produced<'a>>, RecordError> {
        let corrupt = |what: Corrupt| what.for_row(*base);
        for at in self.table.rows_of(base) {
            let row = self.table.row(at).checked().map_err(corrupt)?;
            if self.current(verdicts, row.list, package, file).map_err(corrupt)? {
                return dense_produced(&self.table.atoms(), self.table.list(row.list), row.answer, edition, alloc).map(Some).map_err(corrupt);
            }
        }
        if self.pending_rows.load(Ordering::Acquire) == 0 {
            return Ok(None);
        }
        let pending = self.pending(store)?;
        // Another package of this name may have run the row: its reads are valued here, as a
        // table row's are (a call's own package's hold; a repeat inside one command is rare).
        for (_, &at) in pending.index.range((base.0, [0; 32])..=(base.0, [u8::MAX; 32])) {
            let row = pending.rows.0.get(at).ok_or(RecordError::Corrupt { base: *base, what: Corrupt::Shape("missing pending row") })?;
            if list_holds(row.list.0.as_slice(), package, file, &self.valued).map_err(corrupt)?.holds {
                return produced_of(row.list.0.as_slice(), row.answer.0.as_slice(), edition, alloc).map(Some).map_err(corrupt);
            }
        }
        Ok(None)
    }

    /// `produced` taken as `base`'s answer, to be written by the next [`CrateResults::keep`].
    /// Another answer under the same key, reads and digests is refused
    /// ([`RecordError::TwoAnswers`], rule 21); the same one again is taken once.
    pub fn insert(&self, store: &DirStore, base: ContentId, produced: &Produced<'_>) -> Result<(), RecordError> {
        if produced.origins.len() != produced.tokens.len() {
            return Err(RecordError::Corrupt { base, what: Corrupt::Shape("one origin required per token") });
        }
        // Each in ONE block of its own length: measured, then written (the 2026-11-18 heap log
        // held 380 MB of answers grown a push at a time, up to twice their length each).
        let (list_len, answer_len) = row_lengths(produced).map_err(|read| {
            if read == produced.reads.list().len() {
                RecordError::Corrupt { base, what: Corrupt::Shape("row exceeds the record limits") }
            } else {
                RecordError::Unkeepable { base, read }
            }
        })?;
        let mut list = self.sized(base, list_len)?;
        let alloc = self.alloc.local();
        list_pieces(&produced.reads, |piece| {
            with alloc = alloc { list.0.extend_from_slice(piece) }
        }).map_err(|read| RecordError::Unkeepable { base, read })?;
        let mut answer = self.sized(base, answer_len)?;
        answer_pieces(produced, |piece| {
            with alloc = alloc { answer.0.extend_from_slice(piece) }
        });
        self.insert_bytes(store, base, list, answer)
    }

    /// An empty buffer with room for exactly `len` bytes of `base`'s row, in the results'
    /// allocator; refused by name when it refuses.
    fn sized(&self, base: ContentId, len: usize) -> Result<Bytes, RecordError> {
        let bytes = with alloc = self.alloc.local() {
            CapVec::try_with_capacity(len).map_err(|cause| RecordError::NoRoom { base, cause })?
        };
        Ok(shared_guard(bytes, self.alloc))
    }

    /// [`CrateResults::insert`] of a read list and an answer already in canonical bytes.
    fn insert_bytes(&self, store: &DirStore, base: ContentId, list: Bytes, answer: Bytes) -> Result<(), RecordError> {
        for at in self.table.rows_of(&base) {
            let row = self.table.row(at).checked().map_err(|what| what.for_row(base))?;
            let held_list = self.table.list(row.list);
            if held_list.is_empty() {
                return Err(RecordError::Corrupt { base, what: Corrupt::Shape("missing read list") });
            }
            if held_list == list.0.as_slice() {
                // The found row is dense: compared in the loose form the run's answer is in.
                let held = self.table.loose_answer(at, self.alloc.local()).map_err(|what| what.for_row(base))?;
                return if held.as_slice() == answer.0.as_slice() { Ok(()) } else { Err(RecordError::TwoAnswers { base }) };
            }
        }
        let key = (base.0, ContentId::of("blaze proc-macro pending read list", list.0.as_slice()).0);
        let mut pending = self.pending(store)?;
        if let Some(&at) = pending.index.get(&key) {
            let row = pending.rows.0.get(at).ok_or(RecordError::Corrupt { base, what: Corrupt::Shape("missing pending row") })?;
            if row.list.0.as_slice() != list.0.as_slice() {
                return Err(RecordError::Corrupt { base, what: Corrupt::Shape("read-list digest collision") });
            }
            return if row.answer.0.as_slice() == answer.0.as_slice() { Ok(()) } else { Err(RecordError::TwoAnswers { base }) };
        }
        let at = pending.rows.0.len();
        with alloc = self.alloc.local() {
            pending.rows.0.try_push(New { key: base, list, answer })
                .map_err(|refused| RecordError::NoRoom { base, cause: refused.why })?;
        }
        pending.index.insert(key, at);
        self.pending_rows.store(crate::wire_len(pending.rows.0.len()), Ordering::Release);
        Ok(())
    }

    /// The table this command leaves: the rows it found (but those whose read list some
    /// package of `verdicts` found stale and none found current) and the rows it ran, as a
    /// file. None when it ran nothing since the last keep.
    fn body(&self, pending: &Pending, verdicts: &[&Verdicts]) -> Result<Option<Scratch<'static, u8>>, RecordError> {
        if pending.rows.0.len() == pending.written {
            return Ok(None);
        }
        if verdicts.iter().any(|it| it.lists.0.len() != self.table.lists) {
            return Err(RecordError::Table { krate: self.krate, what: Corrupt::Shape("read list verdict count") });
        }
        let verdict = |list: usize, wanted: u8| verdicts.iter().any(|it| matches!(it.lists.0.get(list), Some(value) if value.load(Ordering::Relaxed) == wanted));
        let alloc = self.alloc.local();
        let mut rows: Scratch<'_, (&[u8], &[u8], Answer<'_>)> = with alloc = alloc { Scratch::new() };
        let count = self.table.rows.checked_add(pending.rows.0.len()).ok_or(RecordError::Table { krate: self.krate, what: Corrupt::Shape("row count") })?;
        with alloc = alloc {
            rows.try_reserve_exact(count).map_err(|cause| RecordError::NoRoom { base: self.krate, cause })?;
        }
        for at in 0..self.table.rows {
            let row = self.table.row(at).checked().map_err(|what| RecordError::Table { krate: self.krate, what })?;
            if verdict(row.list, CURRENT) || !verdict(row.list, STALE) {
                with alloc = alloc { rows.push((row.key, self.table.list(row.list), Answer::Kept(row.answer))); }
            }
        }
        for row in pending.rows.0.iter() {
            with alloc = alloc { rows.push((&row.key.0, row.list.0.as_slice(), Answer::Loose(row.answer.0.as_slice()))); }
        }
        file_of(&self.krate, Some(&self.table.atoms()), &mut rows, self.alloc.local()).map(Some)
    }

    /// Writes the crate's table when this command ran calls it did not hold: whole, under a
    /// temporary name, renamed onto the crate's. `verdicts`: those of every package of this
    /// name the command expanded in (what says which rows it found stale).
    pub fn keep(&self, store: &DirStore, verdicts: &[&Verdicts]) -> Result<Kept, RecordError> {
        let mut pending = self.pending(store)?;
        let Some(file) = self.body(&pending, verdicts)? else { return Ok(Kept::Nothing) };
        write_whole(store, &self.krate, &file).map_err(RecordError::Files)?;
        pending.written = pending.rows.0.len();
        Ok(Kept::Written { rows: u32_at(&file, 8), bytes: file.len() })
    }
}

#[test]
fn dense_origins_require_nonempty_runs_and_canonical_strides() {
    for (len, stride, valid) in [(0, 0, false), (1, 1, false), (1, 0, true), (2, 1, true)] {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&run_bytes((0, 3, len, stride)));
        assert_eq!(run_of(&mut Cursor { bytes: &bytes }).is_ok(), valid);
    }
    for (count, runs) in [(0u32, 1u32), (1, 0), (1, 2)] {
        let mut bytes = count.to_le_bytes().to_vec();
        bytes.extend_from_slice(&runs.to_le_bytes());
        bytes.extend_from_slice(&0u32.to_le_bytes());
        assert!(dense_head(&mut Cursor { bytes: &bytes }).is_err());
    }
    assert!(run_origin(0, u32::MAX, 1, 1).is_err());
    for (len, stride, next, valid) in [(1, 0, 3, false), (1, 0, 4, false), (2, 1, 5, false), (2, 0, 4, true), (2, 1, 4, true)] {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&run_bytes((0, 3, len, stride)));
        bytes.extend_from_slice(&run_bytes((0, next, 1, 0)));
        assert_eq!(read_runs(&mut Cursor { bytes: &bytes }, len + 1, 2, |_, _, _, _| Ok(())).is_ok(), valid);
    }
}

#[cfg(test)]
#[path = "table_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "table_once_tests.rs"]
mod once_tests;
