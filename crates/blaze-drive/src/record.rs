//! The drive's record envelope (drive.md, "Records and validity").
//!
//! One buffer per record, in one of two forms under one magic:
//!
//! - **whole**: the name, the source, the out digest (what a reader of it sees), the read list,
//!   the parts (names this record lists, how each is found, its start in the file), the findings
//!   (rule, item-relative range, message), and the kind's own payload (blaze-surface's record
//!   bytes, a checked body, code). Stored at the task key when the read list is empty, else at
//!   the value key.
//! - **shape**: the read names of a read-addressed record, stored at its task key, so a lookup
//!   that knows only the key can compute the value key from today's digests.
//!
//! A view checks its buffer once when opened; its iterators then replay the same decoder
//! (rule 74).
//!
//! # Writer limits
//!
//! BDR4 stores every count and byte length in a u32, including a separately
//! supplied payload length. Use [`Encoded::try_as_slice`] before publication.
//! Only the HC12 test fixtures in blaze-cli's `engine_answer.rs` and
//! `store/published.rs` still use `Deref` in the CLI. It panics on refusal.

use blaze_id::ContentId;
use blaze_own::{Alloc, DropWith, cap::Vec, replace_linear};

use crate::cells::{CELL_BYTES, Cell, CellRead, read_cell, write_cell};
use crate::condition::Var;
use crate::key::{Key, Name};
use crate::wire::{NAME_BYTES, Reader, WireError, WireWhy, Writer};

/// 2: a whole record holds its split variable (drive.md, "One check covers every
/// configuration"). 3: and the path of each `Locate::File` part ([`PathOf`]). 4: and its cell
/// reads after its whole reads, a shape its cells after its names (cells.rs). A home of an older
/// form is refused by its magic, reported and rebuilt.
pub(crate) const MAGIC: &[u8; 4] = b"BDR4";
const WHOLE: u8 = 1;
const SHAPE: u8 = 2;

/// How the drive finds a part's source.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Locate {
    /// Its source digest, in its home's record (an item's signature or body text).
    Source(ContentId),
    /// A file of the checkout read in `edition` (a crate root, a `mod x;`): the source is the
    /// file's content id from the sweep and the edition.
    File { edition: u8 },
    /// A record of a crate with no text here, by its key: fetched, never made.
    Key(Key),
}

/// A [`Locate::File`] byte that is no edition (blaze-surface's are 0 to 3): the file is read as
/// DATA (`include_str!`, `include_bytes!`), not as Rust. Its task reads the bytes and its out is
/// their content id (blaze-cli data_include.rs); listed and not there, its record carries no
/// finding (`absent_module`): the call that reads it reports it at the call.
pub const DATA_FILE: u8 = 0xD0;

/// A name a record lists: what the driver walks to.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Part {
    pub name: Name,
    pub locate: Locate,
    /// Its first byte in its file (file-relative: the home is keyed by the file's bytes, so this
    /// moves exactly when the home's key does). 0 for a file.
    pub place: u32,
}

/// Where a `Locate::File` part's file is: the record names the path, so a walk that reaches the
/// part with no file for it (a first build, a record from another checkout) opens it there
/// (`Effect::Open`): files are found forward from what was read (drive.md, "The system side").
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PathOf<'a> {
    pub name: Name,
    /// Relative to the checkout, `/`-separated.
    pub path: &'a [u8],
    /// A `mod x;` slot: the path is `x.rs`, and `x/mod.rs` is probed beside it.
    pub module: bool,
}

/// One finding: a lint or an error, no level, its range relative to its item's start (rule 81).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Finding<'a> {
    /// The check's number (a rule id, an error code).
    pub rule: u16,
    pub start: u32,
    pub end: u32,
    pub message: &'a [u8],
}

const READ_BYTES: usize = NAME_BYTES + 32;
const CELL_READ_BYTES: usize = NAME_BYTES + CELL_BYTES + 32;
const SHAPE_CELL_BYTES: usize = NAME_BYTES + CELL_BYTES;
const PART_BYTES: usize = NAME_BYTES + 1 + 32 + 4;
const FINDING_LEAST: usize = 2 + 4 + 4 + 4;
const PATH_LEAST: usize = NAME_BYTES + 1 + 4;

/// A whole record's fields, to write.
pub(crate) struct Whole<'a> {
    pub(crate) name: Name,
    pub(crate) source: ContentId,
    pub(crate) out: ContentId,
    pub(crate) reads: &'a [(Name, ContentId)],
    /// Its part reads, sorted by (name, cell), one entry each.
    pub(crate) cells: &'a [CellRead],
    pub(crate) parts: &'a [Part],
    pub(crate) paths: &'a [PathOf<'a>],
    pub(crate) findings: &'a [Finding<'a>],
    pub(crate) payload: &'a [u8],
    /// A split: the task read this cfg variable unfixed, and its parts are its job re-entered
    /// once per value the space allows (`Locate` as its own; each fork's name is
    /// `key::at_condition`). `None` for every other record.
    pub(crate) split: Option<Var>,
}

/// Why the record could not be encoded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EncodeError {
    Count(usize),
    Size,
    Alignment,
    Alloc(blaze_own::AllocFailure),
}

impl core::fmt::Display for EncodeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Count(len) => write!(f, "BDR4 count or length {len} exceeds the u32 limit"),
            Self::Size => f.write_str("BDR4 record size overflow"),
            Self::Alignment => f.write_str("BDR4 record alignment cannot be zero"),
            Self::Alloc(error) => write!(f, "cannot allocate BDR4 record: {error}"),
        }
    }
}

/// A record or split header that releases its buffer before the allocator can reset.
/// Readers can borrow the bytes without taking ownership of the vector.
pub struct Encoded<'a> {
    bytes: Vec<u8>,
    alloc: Alloc<'a>,
    error: Option<EncodeError>,
}

impl Drop for Encoded<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.bytes, Vec::new()).drop_with(self.alloc);
    }
}

impl<'a> Encoded<'a> {
    fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'a> {
        let (bytes, error) = match Vec::try_with_capacity(capacity) {
            Ok(bytes) => (bytes, None),
            Err(cause) => (Vec::new(), Some(EncodeError::Alloc(cause))),
        };
        Self { bytes, alloc, error }
    }

    fn append(&mut self, chunk: &[u8]) {
        if self.error.is_none() {
            let result = with alloc = self.alloc { self.bytes.try_extend_from_slice(chunk) };
            if let Err(cause) = result {
                self.error = Some(EncodeError::Alloc(cause));
            }
        }
    }

    /// Borrow the complete record or return the reason it could not be written.
    pub fn try_as_slice(&self) -> Result<&[u8], EncodeError> {
        match self.error {
            Some(error) => Err(error),
            None => Ok(self.bytes.as_slice()),
        }
    }

    /// Borrow a record for callers that require a complete encoding.
    ///
    /// # Panics
    /// A refused record has no publishable byte representation. Returning a
    /// sentinel would let infallible callers cache it under a valid task key.
    pub fn as_slice(&self) -> &[u8] {
        match self.try_as_slice() {
            Ok(bytes) => bytes,
            Err(error) => panic!("cannot publish a refused BDR4 record: {error:?}"),
        }
    }
}

impl core::ops::Deref for Encoded<'_> {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        self.as_slice()
    }
}

/// A whole record with no parts, paths, findings or split: the bytes the drive would put for a
/// task that answered `out` with these reads and this payload. For a consumer that reads
/// records at a seam of its own (the cli's sharing choice, D115), so its tests take the drive's
/// envelope instead of a copy of its form.
pub fn write_plain<'a>(
    name: Name,
    source: ContentId,
    out: ContentId,
    reads: &[(Name, ContentId)],
    payload: &[u8],
    alloc: Alloc<'a>,
) -> Encoded<'a> {
    with alloc = alloc { write_whole(&Whole { name, source, out, reads, cells: &[], parts: &[], paths: &[], findings: &[], payload, split: None }, payload.len()) }
}

/// What a record lists besides its reads and payload: its parts, the path of each file part,
/// and its findings, read back through [`WholeView::parts`], [`WholeView::paths`] and
/// [`WholeView::findings`].
#[derive(Clone, Copy, Debug)]
pub struct Listed<'a> {
    pub parts: &'a [Part],
    pub paths: &'a [PathOf<'a>],
    pub findings: &'a [Finding<'a>],
}

/// A whole record with the parts, paths and findings of `listed`, and no cell reads or split:
/// the bytes a consumer puts for a task whose later readers walk its parts (the cli's
/// `blaze engine-check` puts each file's outline so, and a later request that finds the file
/// unchanged reads the outline back instead of reading the file).
pub fn write_listed<'a>(
    name: Name,
    source: ContentId,
    out: ContentId,
    reads: &[(Name, ContentId)],
    listed: &Listed<'_>,
    payload: &[u8],
    alloc: Alloc<'a>,
) -> Encoded<'a> {
    let Listed { parts, paths, findings } = *listed;
    with alloc = alloc { write_whole(&Whole { name, source, out, reads, cells: &[], parts, paths, findings, payload, split: None }, payload.len()) }
}

/// The head of [`write_listed`]'s record for a payload of `payload_len` bytes: every byte before
/// the payload, so the record is this head followed by the payload's bytes, equal to
/// [`write_listed`]'s (blaze-cli engine_store.rs puts the two as two slices, never joined).
pub fn write_listed_head<'a>(name: Name, source: ContentId, out: ContentId, reads: &[(Name, ContentId)], listed: &Listed<'_>, payload_len: usize, alloc: Alloc<'a>) -> Encoded<'a> {
    let Listed { parts, paths, findings } = *listed;
    let whole = Whole { name, source, out, reads, cells: &[], parts, paths, findings, payload: &[], split: None };
    with alloc = alloc { write_whole(&whole, payload_len) }
}

/// The head of [`write_plain`]'s record for a payload of `payload_len` bytes: every byte before
/// the payload, so the record is this head followed by the payload's bytes, equal to
/// [`write_plain`]'s (one writer: [`write_whole`] is this head and the payload). For a writer
/// that hands the store the head and the payload as two slices, never joined (blaze-cli
/// engine_store.rs); read back by [`open`], or by [`open_parts`] over the two.
pub fn write_plain_head<'a>(name: Name, source: ContentId, out: ContentId, reads: &[(Name, ContentId)], payload_len: usize, alloc: Alloc<'a>) -> Encoded<'a> {
    let whole = Whole { name, source, out, reads, cells: &[], parts: &[], paths: &[], findings: &[], payload: &[], split: None };
    with alloc = alloc { write_whole(&whole, payload_len) }
}

/// The public result buffer is also the writer's destination. For a split record,
/// `payload_len` describes the separately supplied bytes and `whole.payload` is empty.
fn write_whole<'a>(whole: &Whole<'_>, payload_len: usize) -> Encoded<'a> using alloc: Alloc<'a> {
    // Reject unrepresentable lists before reserving storage or walking their entries.
    let refused = |len| {
        let mut encoded = Encoded::with_capacity(0);
        encoded.error = Some(EncodeError::Count(len));
        encoded
    };
    for len in [payload_len, whole.reads.len(), whole.cells.len(), whole.parts.len(), whole.paths.len(), whole.findings.len()] {
        if u32::try_from(len).is_err() {
            return refused(len);
        }
    }
    let mut head_len = 130usize
        .saturating_add(whole.reads.len().saturating_mul(READ_BYTES))
        .saturating_add(whole.cells.len().saturating_mul(CELL_READ_BYTES))
        .saturating_add(whole.parts.len().saturating_mul(PART_BYTES));
    for path in whole.paths {
        if u32::try_from(path.path.len()).is_err() {
            return refused(path.path.len());
        }
        head_len = head_len.saturating_add(PATH_LEAST.saturating_add(path.path.len()));
    }
    for finding in whole.findings {
        if u32::try_from(finding.message.len()).is_err() {
            return refused(finding.message.len());
        }
        head_len = head_len.saturating_add(FINDING_LEAST.saturating_add(finding.message.len()));
    }
    let aligned_head = head_len.saturating_add(PAYLOAD_ALIGN - 1) & !(PAYLOAD_ALIGN - 1);
    let cap = aligned_head.saturating_add(whole.payload.len());
    let mut encoded = Encoded::with_capacity(cap);
    if encoded.error.is_some() {
        return encoded;
    }
    let mut w = Writer::new(MAGIC, |chunk| encoded.append(chunk));
    w.u8(WHOLE);
    w.name(whole.name);
    w.id(&whole.source);
    w.id(&whole.out);
    w.split(whole.split);
    w.count(whole.reads.len());
    for (name, saw) in whole.reads {
        w.name(*name);
        w.id(saw);
    }
    w.count(whole.cells.len());
    for read in whole.cells {
        w.name(read.name);
        write_cell(&mut w, read.cell);
        w.id(&read.saw);
    }
    w.count(whole.parts.len());
    for part in whole.parts {
        w.name(part.name);
        match part.locate {
            Locate::Source(id) => {
                w.u8(0);
                w.id(&id);
            }
            Locate::File { edition } => {
                w.u8(1);
                w.u8(edition);
                w.raw(&[0; 31]);
            }
            Locate::Key(key) => {
                w.u8(2);
                w.key(key);
            }
        }
        w.u32(part.place);
    }
    w.count(whole.paths.len());
    for path in whole.paths {
        w.name(path.name);
        w.u8(u8::from(path.module));
        w.bytes(path.path);
    }
    w.count(whole.findings.len());
    for finding in whole.findings {
        w.u16(finding.rule);
        w.u32(finding.start);
        w.u32(finding.end);
        w.bytes(finding.message);
    }
    w.count(payload_len);
    w.pad_to(PAYLOAD_ALIGN);
    w.raw(whole.payload);
    let error = w.error;
    encoded.error = encoded.error.or(error);
    encoded
}

/// Where a payload starts: a multiple of this from the record's first byte, so a blaze-format
/// payload (aligned to `blaze_format::ALIGN`, 16) is aligned in a store buffer aligned to it.
/// The store hands every record in such a buffer (drive.md, "The system side").
pub const PAYLOAD_ALIGN: usize = 16;

#[cfg(test)]
fn write_shape<'a>(name: Name, reads: &[(Name, ContentId)], cells: &[CellRead]) -> Encoded<'a> using alloc: Alloc<'a> {
    let cap = 46usize
        .saturating_add(reads.len().saturating_mul(NAME_BYTES))
        .saturating_add(cells.len().saturating_mul(SHAPE_CELL_BYTES));
    let mut encoded = Encoded::with_capacity(cap);
    let mut w = Writer::new(MAGIC, |chunk| encoded.append(chunk));
    w.u8(SHAPE);
    w.name(name);
    w.count(reads.len());
    for (read, _) in reads {
        w.name(*read);
    }
    w.count(cells.len());
    for read in cells {
        w.name(read.name);
        write_cell(&mut w, read.cell);
    }
    let error = w.error;
    encoded.error = encoded.error.or(error);
    encoded
}

/// A stored record, checked.
pub enum Stored<'a> {
    Whole(WholeView<'a>),
    Shape(ShapeView<'a>),
}

/// A whole record, read in place.
#[derive(Clone, Copy, Debug)]
pub struct WholeView<'a> {
    pub name: Name,
    pub source: ContentId,
    pub out: ContentId,
    /// See [`Whole::split`].
    pub split: Option<Var>,
    reads: Rows<'a, (Name, ContentId)>,
    cells: Rows<'a, CellRead>,
    parts: Rows<'a, Part>,
    paths: Rows<'a, PathOf<'a>>,
    findings: Rows<'a, Finding<'a>>,
    pub payload: &'a [u8],
}

/// A shape: the read names of the records under one task key.
#[derive(Clone, Copy, Debug)]
pub struct ShapeView<'a> {
    pub name: Name,
    names: Rows<'a, Name>,
    cells: Rows<'a, (Name, Cell)>,
}

/// `bytes` as a record of the drive's, checked whole.
pub fn open(bytes: &[u8]) -> Result<Stored<'_>, WireError> {
    open_in(bytes, None)
}

/// A whole record held as two slices, `head` ([`write_plain_head`]: every byte before the
/// payload) and `payload`, checked as [`open`] checks their concatenation, read in place: for a
/// writer that puts the two without joining them (blaze-cli engine_store.rs). A shape has no
/// payload: one handed with it is refused.
pub fn open_parts<'a>(head: &'a [u8], payload: &'a [u8]) -> Result<Stored<'a>, WireError> {
    open_in(head, Some(payload))
}

/// [`open`] over `bytes`, or over `bytes` as a head followed by `payload`.
fn open_in<'a>(bytes: &'a [u8], payload: Option<&'a [u8]>) -> Result<Stored<'a>, WireError> {
    let mut r = Reader::new(bytes, MAGIC, "drive record")?;
    let tag = r.u8()?;
    match tag {
        WHOLE => {
            let name = r.name()?;
            let source = r.id()?;
            let out = r.id()?;
            let split = r.split()?;
            let reads = Rows::read(&mut r, bytes)?;
            let cells = Rows::read(&mut r, bytes)?;
            let parts = Rows::read(&mut r, bytes)?;
            let paths = Rows::read(&mut r, bytes)?;
            let findings = Rows::read(&mut r, bytes)?;
            let payload = match payload {
                None => {
                    let len = r.count(1)?;
                    r.pad_to(PAYLOAD_ALIGN)?;
                    r.take_bytes(len)?
                }
                // The head ends where the payload starts: its length said, its padding read.
                Some(payload) => {
                    let len = r.u32()?;
                    if usize::try_from(len) != Ok(payload.len()) {
                        return Err(r.error(WireWhy::Count(len)));
                    }
                    r.pad_to(PAYLOAD_ALIGN)?;
                    payload
                }
            };
            r.done()?;
            Ok(Stored::Whole(WholeView { name, source, out, split, reads, cells, parts, paths, findings, payload }))
        }
        SHAPE => {
            let name = r.name()?;
            let names = Rows::read(&mut r, bytes)?;
            let cells = Rows::read(&mut r, bytes)?;
            r.done()?;
            if matches!(payload, Some(bytes) if !bytes.is_empty()) {
                return Err(r.error(WireWhy::Trailing));
            }
            Ok(Stored::Shape(ShapeView { name, names, cells }))
        }
        tag => Err(r.error(WireWhy::Tag(tag))),
    }
}

/// Opening and iterating a list use the same decoder. Every row consumes at
/// least LEAST bytes, including those whose last field is a variable-size slice.
trait Row<'a>: Sized {
    const LEAST: usize;
    fn read(r: &mut Reader<'a>) -> Result<Self, WireError>;

    // Check relationships once at open, never on replay of immutable rows.
    fn validate(&self, _previous: Option<&Self>, _r: &Reader<'a>) -> Result<(), WireError> {
        Ok(())
    }
}

impl<'a> Row<'a> for Name {
    const LEAST: usize = NAME_BYTES;

    fn read(r: &mut Reader<'a>) -> Result<Self, WireError> {
        r.name()
    }

    fn validate(&self, previous: Option<&Self>, r: &Reader<'a>) -> Result<(), WireError> {
        if matches!(previous, Some(prev) if prev >= self) {
            return Err(r.error(WireWhy::Unsorted));
        }
        Ok(())
    }
}

impl<'a> Row<'a> for (Name, ContentId) {
    const LEAST: usize = READ_BYTES;

    fn read(r: &mut Reader<'a>) -> Result<Self, WireError> {
        Ok((r.name()?, r.id()?))
    }
}

impl<'a> Row<'a> for (Name, Cell) {
    const LEAST: usize = SHAPE_CELL_BYTES;

    fn read(r: &mut Reader<'a>) -> Result<Self, WireError> {
        Ok((r.name()?, read_cell(r)?))
    }

    fn validate(&self, previous: Option<&Self>, r: &Reader<'a>) -> Result<(), WireError> {
        if matches!(previous, Some(prev) if prev >= self) {
            return Err(r.error(WireWhy::Unsorted));
        }
        Ok(())
    }
}

impl<'a> Row<'a> for CellRead {
    const LEAST: usize = CELL_READ_BYTES;

    fn read(r: &mut Reader<'a>) -> Result<Self, WireError> {
        Ok(CellRead { name: r.name()?, cell: read_cell(r)?, saw: r.id()? })
    }

    fn validate(&self, previous: Option<&Self>, r: &Reader<'a>) -> Result<(), WireError> {
        // The digest is a value, never a tie breaker for duplicate keys.
        if matches!(previous, Some(prev) if (prev.name, prev.cell) >= (self.name, self.cell)) {
            return Err(r.error(WireWhy::Unsorted));
        }
        Ok(())
    }
}

impl<'a> Row<'a> for Part {
    const LEAST: usize = PART_BYTES;

    fn read(r: &mut Reader<'a>) -> Result<Self, WireError> {
        let name = r.name()?;
        let locate = match r.u8()? {
            0 => Locate::Source(r.id()?),
            1 => {
                let edition = r.u8()?;
                if r.take_bytes(31)?.iter().any(|&byte| byte != 0) {
                    return Err(r.error(WireWhy::Pad));
                }
                Locate::File { edition }
            }
            2 => Locate::Key(Key(r.id()?)),
            tag => return Err(r.error(WireWhy::Tag(tag))),
        };
        Ok(Part { name, locate, place: r.u32()? })
    }
}

impl<'a> Row<'a> for PathOf<'a> {
    const LEAST: usize = PATH_LEAST;

    fn read(r: &mut Reader<'a>) -> Result<Self, WireError> {
        let name = r.name()?;
        let module = match r.u8()? {
            0 => false,
            1 => true,
            tag => return Err(r.error(WireWhy::Tag(tag))),
        };
        Ok(PathOf { name, module, path: r.bytes()? })
    }

    fn validate(&self, _previous: Option<&Self>, r: &Reader<'a>) -> Result<(), WireError> {
        if self.name != Name::file(self.path) {
            return Err(WireError { what: "drive file path identity", ..r.error(WireWhy::Magic) });
        }
        Ok(())
    }
}

impl<'a> Row<'a> for Finding<'a> {
    const LEAST: usize = FINDING_LEAST;

    fn read(r: &mut Reader<'a>) -> Result<Self, WireError> {
        Ok(Finding { rule: r.u16()?, start: r.u32()?, end: r.u32()?, message: r.bytes()? })
    }

    fn validate(&self, _previous: Option<&Self>, r: &Reader<'a>) -> Result<(), WireError> {
        if self.start > self.end {
            return Err(WireError { what: "drive finding range", ..r.error(WireWhy::Unsorted) });
        }
        Ok(())
    }
}

/// Only constructed by checking all rows. A copy is an independent cursor over
/// the same immutable bytes, with its decoder fixed by the item type.
#[derive(Clone, Copy, Debug)]
struct Rows<'a, T> {
    bytes: &'a [u8],
    left: usize,
    item: core::marker::PhantomData<T>,
}

impl<'a, T: Row<'a>> Rows<'a, T> {
    fn read(r: &mut Reader<'a>, bytes: &'a [u8]) -> Result<Self, WireError> {
        let left = r.count(T::LEAST)?;
        let start = r.position();
        let mut previous = None;
        for _ in 0..left {
            let row = T::read(r)?;
            row.validate(previous.as_ref(), r)?;
            previous = Some(row);
        }
        let rows = bytes.get(start..r.position()).ok_or(r.error(WireWhy::Short))?;
        Ok(Self { bytes: rows, left, item: core::marker::PhantomData })
    }
}

impl<'a, T: Row<'a>> Iterator for Rows<'a, T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        if self.left == 0 {
            return None;
        }
        let mut r = Reader::raw(self.bytes, "drive record");
        // Rows::read validated these immutable bytes with this decoder. Only
        // exhausting the advertised count can end an ExactSizeIterator.
        let (item, remaining) = match T::read(&mut r) {
            Ok(item) => (item, self.bytes.get(r.position()..)),
            Err(_) => {
                self.left = 0;
                return None;
            }
        };
        self.bytes = remaining?;
        self.left = self.left.checked_sub(1)?;
        Some(item)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.left, Some(self.left))
    }
}

impl<'a, T: Row<'a>> ExactSizeIterator for Rows<'a, T> {}

impl<'a> WholeView<'a> {
    /// The read list in producer order. Native records retain link order.
    pub fn reads(&self) -> impl ExactSizeIterator<Item = (Name, ContentId)> + 'a {
        self.reads
    }

    /// The part reads, sorted by (name, cell).
    pub fn cells(&self) -> impl ExactSizeIterator<Item = CellRead> + 'a {
        self.cells
    }

    pub fn parts(&self) -> impl ExactSizeIterator<Item = Part> + 'a {
        self.parts
    }

    /// The path of each `Locate::File` part, in the order the task gave them.
    pub fn paths(&self) -> impl Iterator<Item = PathOf<'a>> + 'a {
        self.paths
    }

    pub fn findings(&self) -> Findings<'a> {
        Findings { rows: self.findings }
    }

    pub fn finding_count(&self) -> usize {
        self.findings.len()
    }
}

impl<'a> ShapeView<'a> {
    pub fn names(&self) -> impl ExactSizeIterator<Item = Name> + 'a {
        self.names
    }

    /// The cells its value key reads, sorted by (name, cell).
    pub fn cells(&self) -> impl ExactSizeIterator<Item = (Name, Cell)> + 'a {
        self.cells
    }
}

/// A record's findings, in its order.
pub struct Findings<'a> {
    rows: Rows<'a, Finding<'a>>,
}

impl<'a> Iterator for Findings<'a> {
    type Item = Finding<'a>;

    fn next(&mut self) -> Option<Finding<'a>> {
        self.rows.next()
    }
}

#[cfg(test)]
mod head_tests {
    use super::{
        CELL_BYTES, Cell, CellRead, ContentId, DATA_FILE, EncodeError, Finding, Listed, Locate, MAGIC,
        NAME_BYTES, Name, Part, PathOf, Stored, Whole, WireWhy, open, open_parts,
        write_listed_head, write_plain, write_plain_head, write_shape, write_whole,
    };

    #[test]
    #[cfg(target_pointer_width = "64")]
    fn oversized_head_cannot_be_published_as_bytes() {
        let heap = blaze_own::testing::heap();
        let zero = ContentId([0; 32]);
        let name = Name::units();
        let head = write_plain_head(name, zero, zero, &[], usize::MAX, heap.alloc());
        assert_eq!(head.try_as_slice(), Err(EncodeError::Count(usize::MAX)));
    }

    #[test]
    fn file_part_requires_zero_padding_after_edition() -> Result<(), EncodeError> {
        let heap = blaze_own::testing::heap();
        let name = Name::units();
        let part = Part { name, locate: Locate::File { edition: DATA_FILE }, place: 0 };
        let listed = Listed { parts: &[part], paths: &[], findings: &[] };
        let zero = ContentId([0; 32]);
        let head = write_listed_head(name, zero, zero, &[], &listed, 0, heap.alloc());
        let head = head.try_as_slice()?;
        let Ok(Stored::Whole(record)) = open(head) else { panic!("expected whole record") };
        assert!(record.parts().eq([part]));
        let mut bytes = [0u8; 256];
        let bytes = &mut bytes[..head.len()];
        bytes.copy_from_slice(head);
        // The empty lists and payload length after this file part are all zero.
        let Some(edition) = bytes.iter().rposition(|&byte| byte == DATA_FILE) else {
            panic!("missing file edition");
        };
        bytes[edition + 31] = 1;
        assert!(matches!(open(bytes), Err(err) if err.why == WireWhy::Pad));
        assert!(matches!(open_parts(bytes, &[]), Err(err) if err.why == WireWhy::Pad));
        Ok(())
    }

    #[test]
    fn shape_names_and_cell_keys_must_increase_strictly() -> Result<(), EncodeError> {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let name = Name::units();
        let a = (name, ContentId([1; 32]));
        let b = (Name::unit_graph(), ContentId([2; 32]));
        for reads in [[a, a], [b, a]] {
            let bytes = with alloc = alloc { write_shape(name, &reads, &[]) };
            assert!(matches!(open(bytes.try_as_slice()?), Err(err) if err.why == WireWhy::Unsorted));
        }
        let first = CellRead { name, cell: Cell([1; CELL_BYTES]), saw: a.1 };
        let second = CellRead { cell: Cell([2; CELL_BYTES]), ..first };
        let conflict = CellRead { saw: b.1, ..first };
        for cells in [[first, first], [first, conflict], [second, first], [first, second]] {
            let shape = with alloc = alloc { write_shape(name, &[a, b], &cells) };
            let whole = Whole {
                name, source: a.1, out: b.1, reads: &[b, a], cells: &cells, parts: &[],
                paths: &[], findings: &[], payload: &[], split: None,
            };
            let head = with alloc = alloc { write_whole(&whole, 0) };
            let shape = shape.try_as_slice()?;
            let head = head.try_as_slice()?;
            if cells == [first, second] {
                assert!(matches!(open(shape), Ok(Stored::Shape(view)) if view.names().eq([a.0, b.0])));
                assert!(matches!(open(head), Ok(Stored::Whole(view)) if view.cells().eq(cells) && view.reads().eq([b, a])));
            } else {
                assert!(matches!(open(shape), Err(err) if err.why == WireWhy::Unsorted));
                assert!(matches!(open_parts(head, &[]), Err(err) if err.why == WireWhy::Unsorted));
            }
        }
        Ok(())
    }

    #[test]
    fn a_path_must_name_its_file_and_finding_ranges_must_be_ordered() -> Result<(), EncodeError> {
        let heap = blaze_own::testing::heap();
        let name = Name::file(b"a.rs");
        let part = Part { name, locate: Locate::File { edition: 3 }, place: 0 };
        let zero = ContentId([0; 32]);
        let path = PathOf { name, path: b"a.rs", module: true };
        let finding = Finding { rule: 1, start: 4, end: 4, message: b"here" };
        for (row, span, error) in [
            (path, finding, None),
            (PathOf { path: b"b.rs", ..path }, finding, Some(WireWhy::Magic)),
            (path, Finding { start: 5, ..finding }, Some(WireWhy::Unsorted)),
        ] {
            let listed = Listed { parts: &[part], paths: &[row], findings: &[span] };
            let head = write_listed_head(name, zero, zero, &[], &listed, 0, heap.alloc());
            let head = head.try_as_slice()?;
            assert_eq!(open(head).err().map(|err| err.why), error);
            assert_eq!(open_parts(head, &[]).err().map(|err| err.why), error);
        }
        Ok(())
    }

    #[test]
    fn whole_and_split_records_reject_every_torn_prefix_and_extra_bytes() -> Result<(), EncodeError> {
        let heap = blaze_own::testing::heap();
        let zero = ContentId([0; 32]);
        let payload = b"payload";
        let bytes = write_plain(Name::units(), zero, zero, &[], payload, heap.alloc());
        let bytes = bytes.try_as_slice()?;
        let (head, body) = bytes.split_at(bytes.len() - payload.len());
        for cut in 0..bytes.len() {
            assert!(open(&bytes[..cut]).is_err());
            if cut < head.len() {
                assert!(open_parts(&head[..cut], body).is_err());
            } else {
                assert!(open_parts(head, &body[..cut - head.len()]).is_err());
            }
        }
        let mut extended = alloc::vec::Vec::from(bytes);
        extended.push(0);
        assert!(matches!(open(&extended), Err(err) if err.why == WireWhy::Trailing));
        assert!(matches!(open_parts(bytes, body), Err(err) if err.why == WireWhy::Trailing));
        extended[0] ^= 1;
        assert!(matches!(open(&extended), Err(err) if err.why == WireWhy::Magic));

        let mut corrupt = alloc::vec::Vec::from(head);
        // Magic, whole tag, owner name, source, output, split variable.
        let reads = MAGIC.len() + 1 + NAME_BYTES + 32 + 32 + 4;
        corrupt[reads..reads + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(matches!(open_parts(&corrupt, body), Err(err) if err.why == WireWhy::Count(u32::MAX)));
        corrupt[MAGIC.len() + 1] = 0;
        assert!(matches!(open_parts(&corrupt, body), Err(err) if err.why == WireWhy::Kind(0)));
        corrupt[MAGIC.len()] = 0;
        assert!(matches!(open_parts(&corrupt, body), Err(err) if err.why == WireWhy::Tag(0)));
        Ok(())
    }

    #[test]
    fn shape_retains_read_names_and_cell_keys() -> Result<(), EncodeError> {
        let alloc = blaze_own::testing::heap().alloc();
        let name = Name::units();
        let reads = [(name, ContentId([3; 32]))];
        let cell = Cell([5; CELL_BYTES]);
        let cells = [CellRead::new(name, cell, crate::cells::Seen::Absent)];
        let bytes = with alloc = alloc { write_shape(name, &reads, &cells) };
        let Stored::Shape(shape) = crate::ok(open(bytes.try_as_slice()?)) else { panic!("expected shape") };
        assert_eq!(shape.name, name);
        assert!(shape.names().eq([name]));
        assert!(shape.cells().eq([(name, cell)]));
        Ok(())
    }

    /// [`write_plain_head`] and the payload are [`write_plain`]'s bytes, for payloads of each
    /// length around the alignment; [`open_parts`] over the two reads what [`open`] reads of the
    /// whole. CONTROL: a payload of another length than the head says is refused.
    #[test]
    fn a_plain_record_is_its_head_then_its_payload() -> Result<(), EncodeError> {
        let heap = blaze_own::testing::heap();
        let reads = [(Name::units(), ContentId([3; 32]))];
        let bytes: [u8; 101] = core::array::from_fn(|at| crate::ok(u8::try_from(at)));
        for len in [0usize, 1, 15, 16, 17, 100] {
            let payload = &bytes[..len];
            let whole = write_plain(Name::units(), ContentId([1; 32]), ContentId([2; 32]), &reads, payload, heap.alloc());
            let head = write_plain_head(Name::units(), ContentId([1; 32]), ContentId([2; 32]), &reads, len, heap.alloc());
            let whole = whole.try_as_slice()?;
            let head = head.try_as_slice()?;
            assert_eq!(whole.split_at(head.len()), (head, payload), "a payload of {len} bytes: head then payload is the record");
            let (Ok(Stored::Whole(a)), Ok(Stored::Whole(b))) = (open(whole), open_parts(head, payload)) else { panic!("both open as whole records ({len} bytes)") };
            assert_eq!((a.name, a.out, a.payload), (b.name, b.out, b.payload), "{len} bytes");
            assert!(a.reads().eq(b.reads()));
            assert!(open_parts(head, &bytes[..=len]).is_err(), "control: a payload one byte longer than the head says is refused");
        }
        Ok(())
    }
}
