//! The record of one index file: its versions as fixed rows, sorted, its strings in one buffer,
//! and the validators its answer came with. The parser ([`super::line`]) writes it, the cache
//! keeps it as written (one file under the directory grant, [`super::request::cache_path_in`]),
//! and [`IndexView`] reads it in place: every offset, range and code is checked once, when it
//! is opened. Accessors use bounded reads within the verified layout.
//!
//! The form, every number little-endian:
//!
//! ```text
//! header   64 bytes: MAGIC (7) FORMAT (1), counts of versions, deps, features and values and
//!          the strings' length (u32 each), the validator's kind (u8, 3 zero bytes), the
//!          validator and the file's name as spans, the record's whole length (u64), 8 zero
//! versions VERSION_ROW bytes each, sorted by semver precedence, then by the version as
//!          written, then by line
//! deps     DEP_ROW bytes each, every version's in one run
//! features FEATURE_ROW bytes each, `features` and `features2` in the line's order: a name may
//!          come twice, and its values are both rows' together, as cargo adds them
//! values   8 bytes each: a span, the strings of a dependency's or a feature's list
//! strings  UTF-8, every span's text
//! ```
//!
//! A span is an offset and a length into the strings; `u32::MAX` as the offset is "none".

#![blaze::sans_io]

use blaze_json::Str;
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, DropWith, Int as _, LinearGuard, String};
use blaze_text::{Put, Show, Writes as _};

use super::line::{Bad, FIELDS, Field};

pub(super) const MAX_RECORD_BYTES: u64 = 128 << 20;
const MAX_VALIDATOR_BYTES: usize = 16 << 10;

/// The first seven bytes of every index record.
pub const MAGIC: [u8; 7] = *b"blzidx\0";
/// The form this crate writes; a record of another is [`ViewRefused::Old`], rebuilt.
pub const FORMAT: u8 = 1;
pub const HEADER: usize = 64;
pub const VERSION_ROW: usize = 104;
pub const DEP_ROW: usize = 56;
pub const FEATURE_ROW: usize = 16;
pub const VALUE: usize = 8;

const NONE_AT: u32 = u32::MAX;

const STATUS_CANDIDATE: u8 = 0;
const STATUS_YANKED: u8 = 1;
const STATUS_UNSUPPORTED: u8 = 2;
const STATUS_INVALID: u8 = 3;

const VALIDATOR_NONE: u8 = 0;
const VALIDATOR_ETAG: u8 = 1;
const VALIDATOR_LAST_MODIFIED: u8 = 2;

pub(crate) const FLAG_OPTIONAL: u8 = 1;
pub(crate) const FLAG_DEFAULT_FEATURES: u8 = 2;
pub(crate) const FLAG_PUBLIC: u8 = 4;
pub(crate) const FLAG_ARTIFACT: u8 = 8;
const FLAGS_ALL: u8 = FLAG_OPTIONAL | FLAG_DEFAULT_FEATURES | FLAG_PUBLIC | FLAG_ARTIFACT;

/// Text in the record's strings.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Span {
    pub(crate) at: u32,
    pub(crate) len: u32,
}

impl Span {
    pub(crate) const NONE: Span = Span { at: NONE_AT, len: 0 };

    pub(crate) fn is_none(self) -> bool {
        self.at == NONE_AT
    }
}

/// A run of rows: the first and how many.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Run {
    pub(crate) first: u32,
    pub(crate) count: u32,
}

impl Run {
    pub(crate) const EMPTY: Run = Run { first: 0, count: 0 };
}

/// What the registry's answer said its file is, to ask with next time: cargo's
/// `index_version` (an `ETag` before a `Last-Modified`, as cargo prefers).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Validator<'r> {
    /// The answer had neither: the next request is unconditional.
    None,
    Etag(&'r str),
    LastModified(&'r str),
}

/// What cargo does with a version (cargo's `IndexSummary` variants, by name).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Status {
    Candidate,
    Yanked,
    /// Its line is of a schema (`v`) newer than [`super::line::INDEX_V_MAX`].
    Unsupported(u32),
    /// Its line names its crate and version, and `field` is not what an index line holds:
    /// the version is known, never chosen (cargo's `IndexSummary::Invalid`).
    Invalid(Field),
}

/// How a dependency is used (the line's `kind`; an unknown word is normal, as cargo reads it).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DepKind {
    Normal,
    Development,
    Build,
}

impl DepKind {
    pub(crate) fn code(self) -> u8 {
        match self {
            DepKind::Normal => 0,
            DepKind::Development => 1,
            DepKind::Build => 2,
        }
    }

    const KINDS: [Self; 3] = [Self::Normal, Self::Development, Self::Build];
}

/// One version as the parser holds it before the record is written.
#[derive(Clone, Copy, Debug)]
pub(crate) struct VRow {
    pub(crate) name: Span,
    pub(crate) vers: Span,
    pub(crate) cksum: [u8; 32],
    pub(crate) links: Span,
    pub(crate) rust_version: Span,
    pub(crate) pubtime: Span,
    pub(crate) deps: Run,
    pub(crate) features: Run,
    pub(crate) line: u32,
    pub(crate) v: u32,
    pub(crate) status: Status,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct DRow {
    pub(crate) name: Span,
    pub(crate) package: Span,
    pub(crate) req: Span,
    pub(crate) target: Span,
    pub(crate) registry: Span,
    pub(crate) features: Run,
    pub(crate) kind: DepKind,
    pub(crate) flags: u8,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct FRow {
    pub(crate) name: Span,
    pub(crate) values: Run,
}

/// A file's rows as the parser builds them, every string in one buffer.
pub(crate) struct Table<'a> {
    pub(crate) strings: String<Alloc<'a>>,
    pub(crate) versions: CapVec<VRow>,
    pub(crate) deps: CapVec<DRow>,
    pub(crate) features: CapVec<FRow>,
    pub(crate) values: CapVec<Span>,
}

impl Drop for Table<'_> {
    fn drop(&mut self) {
        // The string pool and all four columns grow from the parser's grant.
        let grant = *self.strings.allocator();
        with alloc = grant {
            self.versions.clear_and_free();
            self.deps.clear_and_free();
            self.features.clear_and_free();
            self.values.clear_and_free();
        }
    }
}

impl<'a> Table<'a> {
    pub(crate) fn new_in(alloc: Alloc<'a>) -> Table<'a> {
        Table {
            strings: String::new_in(alloc),
            versions: CapVec::new(),
            deps: CapVec::new(),
            features: CapVec::new(),
            values: CapVec::new(),
        }
    }

    /// `text` decoded into the strings.
    pub(crate) fn text(&mut self, text: &Str<'_>) -> Result<Span, Bad> {
        // JSON unescaping never increases the input byte count.
        self.strings.try_reserve(text.raw().len()).map_err(Bad::Alloc)?;
        let at = self.strings.len();
        text.decode_into(&mut self.strings);
        Ok(self.span(at))
    }

    /// `text` as it is, into the strings.
    pub(crate) fn plain(&mut self, text: &str) -> Span {
        let at = self.strings.len();
        self.strings.push_str(text);
        self.span(at)
    }

    /// The span from `at` to the strings' end. The parser holds a file to `u32::MAX` bytes and
    /// decoding never lengthens a string, so every offset fits; the record's own check is
    /// [`Table::into_record_in`]'s.
    fn span(&self, at: usize) -> Span {
        let to_u32 = |n: usize| u32::try_from(n).unwrap_or(NONE_AT - 1);
        Span { at: to_u32(at), len: to_u32(self.strings.len() - at) }
    }

    pub(crate) fn str(&self, span: Span) -> &str {
        let start = span.at.widen_to::<usize>();
        self.strings.as_str().get(start..).and_then(|tail| tail.get(..span.len.widen_to::<usize>())).unwrap_or("")
    }

    /// The record: the rows in `order` (indices into `versions`), `name` the file's and
    /// `validator` its answer's.
    pub(crate) fn into_record_in(
        mut self,
        order: &[u32],
        name: &str,
        validator: Validator<'_>,
        alloc: Alloc<'a>,
    ) -> Result<LinearGuard<CapVec<u8>, impl FnOnce(CapVec<u8>) + use<'a>>, Bad> {
        let (kind, validator) = match validator {
            Validator::None => (VALIDATOR_NONE, None),
            Validator::Etag(text) => (VALIDATOR_ETAG, Some(text)),
            Validator::LastModified(text) => (VALIDATOR_LAST_MODIFIED, Some(text)),
        };
        // Name and validator are outside the file's byte limit. Check the
        // complete allocation before appending either to the string pool.
        let mut body = HEADER.widen_to::<u64>();
        for (count, width) in [
            (order.len(), VERSION_ROW),
            (self.deps.len(), DEP_ROW),
            (self.features.len(), FEATURE_ROW),
            (self.values.len(), VALUE),
            (self.strings.len(), 1),
        ] {
            body = body.saturating_add(count.widen_to::<u64>().saturating_mul(width.widen_to::<u64>()));
        }
        let validator_len = validator.map_or(0, str::len);
        if validator_len > MAX_VALIDATOR_BYTES {
            return Err(Bad::TooLarge { len: validator_len.widen_to::<u64>(), most: MAX_VALIDATOR_BYTES.widen_to::<u64>() });
        }
        let total = body.saturating_add(name.len().widen_to::<u64>()).saturating_add(validator_len.widen_to::<u64>());
        let most = MAX_RECORD_BYTES;
        if total > most {
            return Err(Bad::TooLarge { len: total, most });
        }
        self.strings.try_reserve(name.len() + validator_len).map_err(Bad::Alloc)?;
        let name = self.plain(name);
        let validator = validator.map_or(Span::NONE, |text| self.plain(text));
        let capacity = usize::try_from(total).map_err(|_overflow| Bad::TooLarge {
            len: total,
            most: usize::MAX.widen_to::<u64>(),
        })?;
        let mut out = LinearGuard::new(
            with alloc = alloc { CapVec::<u8>::try_with_capacity(capacity) }.map_err(Bad::Alloc)?,
            move |bytes| bytes.drop_with(alloc),
        );
        // The size calculation above covers every append, including the two extra strings.
        with alloc = alloc {
            out.extend_from_slice(&MAGIC);
            out.push(FORMAT);
            for count in [order.len(), self.deps.len(), self.features.len(), self.values.len(), self.strings.len()] {
                let count = u32::try_from(count).map_err(|_overflow| Bad::TooLarge {
                    len: count.widen_to::<u64>(),
                    most: u64::from(u32::MAX),
                })?;
                put32(&mut out, count);
            }
            out.extend_from_slice(&[kind, 0, 0, 0]);
            put_span(&mut out, validator);
            put_span(&mut out, name);
            out.extend_from_slice(&total.to_le_bytes());
            out.extend_from_slice(&[0; 8]);
            for at in order {
                let row = self.versions.get((*at).widen_to::<usize>()).ok_or(Bad::TooLarge {
                    len: u64::from(*at) + 1,
                    most: self.versions.len().widen_to::<u64>(),
                })?;
                put_span(&mut out, row.name);
                put_span(&mut out, row.vers);
                out.extend_from_slice(&row.cksum);
                put_span(&mut out, row.links);
                put_span(&mut out, row.rust_version);
                put_span(&mut out, row.pubtime);
                put_run(&mut out, row.deps);
                put_run(&mut out, row.features);
                put32(&mut out, row.line);
                put32(&mut out, row.v);
                let (status, field) = match row.status {
                    Status::Candidate => (STATUS_CANDIDATE, 0),
                    Status::Yanked => (STATUS_YANKED, 0),
                    Status::Unsupported(_) => (STATUS_UNSUPPORTED, 0),
                    Status::Invalid(field) => (STATUS_INVALID, field.code()),
                };
                out.extend_from_slice(&[status, field, 0, 0, 0, 0, 0, 0]);
            }
            for dep in self.deps.as_slice() {
                for span in [dep.name, dep.package, dep.req, dep.target, dep.registry] {
                    put_span(&mut out, span);
                }
                put_run(&mut out, dep.features);
                out.extend_from_slice(&[dep.kind.code(), dep.flags, 0, 0, 0, 0, 0, 0]);
            }
            for feature in self.features.as_slice() {
                put_span(&mut out, feature.name);
                put_run(&mut out, feature.values);
            }
            for value in self.values.as_slice() {
                put_span(&mut out, *value);
            }
            out.extend_from_slice(self.strings.as_bytes());
            if out.len() != capacity {
                return Err(Bad::TooLarge { len: out.len().widen_to::<u64>(), most: total });
            }
        }
        Ok(out)
    }
}

fn put32(out: &mut CapVec<u8>, n: u32) using alloc: Alloc<'_> {
    out.extend_from_slice(&n.to_le_bytes());
}

fn put_span(out: &mut CapVec<u8>, span: Span) using alloc: Alloc<'_> {
    put32(out, span.at);
    put32(out, span.len);
}

fn put_run(out: &mut CapVec<u8>, run: Run) using alloc: Alloc<'_> {
    put32(out, run.first);
    put32(out, run.count);
}

/// Why bytes are not an index record this crate reads.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ViewRefused {
    /// Shorter than its header, or than the header says.
    Short { len: u64, wanted: u64 },
    /// Not an index record at all.
    Magic,
    /// An index record of another form: an old home's, reported and rebuilt.
    Old { format: u8 },
    /// Its header's length is not its length.
    Length { said: u64, len: u64 },
    /// A span past the strings, or not on a character's edge.
    Span { at: u64 },
    /// A run of rows past its table.
    Run { at: u64 },
    /// The strings are not UTF-8.
    Utf8,
    /// A status, dependency kind, flag or field code no writer writes.
    Code { at: u64 },
    /// A record of another file than the one it is kept for.
    OtherFile,
}

impl Show for ViewRefused {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            ViewRefused::Short { len, wanted } => out.str("an index record of ").int(len).str(" bytes, short of ").int(wanted),
            ViewRefused::Magic => out.str("not an index record"),
            ViewRefused::Old { format } => out.str("an index record of form ").int(format).str(", not ").int(FORMAT),
            ViewRefused::Length { said, len } => {
                out.str("an index record of ").int(len).str(" bytes whose header says ").int(said)
            }
            ViewRefused::Span { at } => out.str("an index record with a span off its strings, at byte ").int(at),
            ViewRefused::Run { at } => out.str("an index record with a run of rows off its table, at byte ").int(at),
            ViewRefused::Utf8 => out.str("an index record whose strings are not UTF-8"),
            ViewRefused::Code { at } => out.str("an index record with a code no writer writes, at byte ").int(at),
            ViewRefused::OtherFile => out.str("an index record of another crate's file"),
        };
    }
}

/// An index record, read in place: see the module.
#[derive(Clone, Copy, Debug)]
pub struct IndexView<'r> {
    bytes: &'r [u8],
    strings: &'r str,
    versions: u32,
    deps: u32,
    features: u32,
    values: u32,
}

fn u32_at(bytes: &[u8], at: usize) -> u32 {
    // The layout guarantees a full word except for the absent version row,
    // which has no dependencies, features, line or schema.
    match bytes.get(at..) {
        Some(&[a, b, c, d, ..]) => u32::from_le_bytes([a, b, c, d]),
        Some(_) | None => 0,
    }
}

impl<'r> IndexView<'r> {
    /// `bytes` as a record, every offset, run and code in it checked now.
    pub fn open(bytes: &'r [u8]) -> Result<IndexView<'r>, ViewRefused> {
        let len = bytes.len().widen_to::<u64>();
        if bytes.len() < HEADER {
            return Err(ViewRefused::Short { len, wanted: HEADER.widen_to::<u64>() });
        }
        if !bytes.starts_with(&MAGIC) {
            return Err(ViewRefused::Magic);
        }
        let short = ViewRefused::Short { len, wanted: HEADER.widen_to::<u64>() };
        let format = *bytes.get(7).ok_or(short)?;
        if format != FORMAT {
            return Err(ViewRefused::Old { format });
        }
        let (versions, deps, features, values, strings) =
            (u32_at(bytes, 8), u32_at(bytes, 12), u32_at(bytes, 16), u32_at(bytes, 20), u32_at(bytes, 24));
        let mut length = [0u8; 8];
        length.copy_from_slice(bytes.get(48..56).ok_or(short)?);
        let said = u64::from_le_bytes(length);
        let wanted = HEADER.widen_to::<u64>()
            + u64::from(versions) * VERSION_ROW.widen_to::<u64>()
            + u64::from(deps) * DEP_ROW.widen_to::<u64>()
            + u64::from(features) * FEATURE_ROW.widen_to::<u64>()
            + u64::from(values) * VALUE.widen_to::<u64>()
            + u64::from(strings);
        if said != len {
            return Err(ViewRefused::Length { said, len });
        }
        if wanted != len {
            return Err(ViewRefused::Short { len, wanted });
        }
        let start = bytes.len().checked_sub(strings.widen_to::<usize>()).ok_or(ViewRefused::Short { len, wanted })?;
        let pool = bytes.get(start..).ok_or(ViewRefused::Short { len, wanted })?;
        // The public refusal identifies the string pool as a whole and carries no offset.
        let text = core::str::from_utf8(pool).map_err(|_invalid_pool| ViewRefused::Utf8)?;
        let view = IndexView { bytes, strings: text, versions, deps, features, values };
        view.check()?;
        Ok(view)
    }

    /// Every span, run and code, once.
    fn check(&self) -> Result<(), ViewRefused> {
        let Some(&[kind, 0, 0, 0]) = self.bytes.get(28..32) else {
            return Err(ViewRefused::Code { at: 28 });
        };
        if kind > VALIDATOR_LAST_MODIFIED {
            return Err(ViewRefused::Code { at: 28 });
        }
        self.check_span(32, kind != VALIDATOR_NONE)?;
        if u32_at(self.bytes, 36).widen_to::<usize>() > MAX_VALIDATOR_BYTES {
            return Err(ViewRefused::Span { at: 32 });
        }
        self.check_span(40, true)?;
        for row in 0..self.versions.widen_to::<usize>() {
            let at = self.versions_at() + row * VERSION_ROW;
            self.check_span(at, true)?;
            self.check_span(at + 8, true)?;
            for field in [48, 56, 64] {
                self.check_span(at + field, false)?;
            }
            self.check_run(at + 72, self.deps)?;
            self.check_run(at + 80, self.features)?;
            let Some(&[status, field, 0, 0, 0, 0, 0, 0]) = self.bytes.get(at + 96..at + VERSION_ROW) else {
                return Err(ViewRefused::Code { at: (at + 96).widen_to::<u64>() });
            };
            let known = match status {
                STATUS_CANDIDATE | STATUS_YANKED | STATUS_UNSUPPORTED => field == 0,
                STATUS_INVALID => field != 0 && usize::from(field) <= FIELDS.len(),
                _ => false,
            };
            if !known {
                return Err(ViewRefused::Code { at: (at + 96).widen_to::<u64>() });
            }
        }
        for row in 0..self.deps.widen_to::<usize>() {
            let at = self.deps_at() + row * DEP_ROW;
            self.check_span(at, true)?;
            for field in [8, 24, 32] {
                self.check_span(at + field, false)?;
            }
            self.check_span(at + 16, true)?;
            self.check_run(at + 40, self.values)?;
            let Some(&[kind, flags, 0, 0, 0, 0, 0, 0]) = self.bytes.get(at + 48..at + DEP_ROW) else {
                return Err(ViewRefused::Code { at: (at + 48).widen_to::<u64>() });
            };
            if usize::from(kind) >= DepKind::KINDS.len() || flags & !FLAGS_ALL != 0 {
                return Err(ViewRefused::Code { at: (at + 48).widen_to::<u64>() });
            }
        }
        for row in 0..self.features.widen_to::<usize>() {
            let at = self.features_at() + row * FEATURE_ROW;
            self.check_span(at, true)?;
            self.check_run(at + 8, self.values)?;
        }
        for row in 0..self.values.widen_to::<usize>() {
            self.check_span(self.values_at() + row * VALUE, true)?;
        }
        Ok(())
    }

    fn check_span(&self, at: usize, required: bool) -> Result<(), ViewRefused> {
        let (start, len) = (u32_at(self.bytes, at), u32_at(self.bytes, at + 4));
        if start == NONE_AT && len == 0 && !required {
            return Ok(());
        }
        if self.strings.get(start.widen_to::<usize>()..).and_then(|tail| tail.get(..len.widen_to::<usize>())).is_none() {
            return Err(ViewRefused::Span { at: at.widen_to::<u64>() });
        }
        Ok(())
    }

    fn check_run(&self, at: usize, rows: u32) -> Result<(), ViewRefused> {
        let (first, count) = (u32_at(self.bytes, at), u32_at(self.bytes, at + 4));
        if u64::from(first) + u64::from(count) > u64::from(rows) {
            return Err(ViewRefused::Run { at: at.widen_to::<u64>() });
        }
        Ok(())
    }

    fn versions_at(&self) -> usize {
        HEADER
    }

    fn deps_at(&self) -> usize {
        self.versions_at() + self.versions.widen_to::<usize>() * VERSION_ROW
    }

    fn features_at(&self) -> usize {
        self.deps_at() + self.deps.widen_to::<usize>() * DEP_ROW
    }

    fn values_at(&self) -> usize {
        self.features_at() + self.features.widen_to::<usize>() * FEATURE_ROW
    }

    /// The span at `at`'s text: checked at open.
    fn text(&self, at: usize) -> &'r str {
        self.opt_text(at).unwrap_or("")
    }

    fn opt_text(&self, at: usize) -> Option<&'r str> {
        let span = self.bytes.get(at..at + 8)?;
        let start = u32_at(span, 0);
        if start == NONE_AT {
            return None;
        }
        self.strings.get(start.widen_to::<usize>()..)?.get(..u32_at(span, 4).widen_to::<usize>())
    }

    /// The file's name as it was asked for (lower case).
    pub fn name(&self) -> &'r str {
        self.text(40)
    }

    pub fn validator(&self) -> Validator<'r> {
        match self.bytes.get(28).copied() {
            Some(VALIDATOR_ETAG) => Validator::Etag(self.text(32)),
            Some(VALIDATOR_LAST_MODIFIED) => Validator::LastModified(self.text(32)),
            Some(_) | None => Validator::None,
        }
    }

    /// How many versions the file has.
    pub fn len(&self) -> usize {
        self.versions.widen_to::<usize>()
    }

    pub fn is_empty(&self) -> bool {
        self.versions == 0
    }

    /// Version `at`, in precedence order. Out-of-range rows report
    /// `Status::Invalid(Field::File)` with empty fields and no dependencies.
    pub fn version(&self, at: usize) -> VersionRow<'r> {
        // The verified layout bounds valid offsets. At EOF every field
        // read is absent, even if other tables follow the last version.
        let at = if at < self.len() { self.versions_at() + at * VERSION_ROW } else { self.bytes.len() };
        VersionRow { view: *self, at }
    }

    /// Every version, lowest precedence first.
    pub fn versions(&self) -> impl Iterator<Item = VersionRow<'r>> + 'r {
        let view = *self;
        (0..view.len()).map(move |at| view.version(at))
    }

    /// The bytes it was opened over: what the cache keeps.
    pub fn bytes(&self) -> &'r [u8] {
        self.bytes
    }
}

/// One version of an index record.
#[derive(Clone, Copy, Debug)]
pub struct VersionRow<'r> {
    view: IndexView<'r>,
    at: usize,
}

impl<'r> VersionRow<'r> {
    /// The crate's name as this line writes it (its case is the publisher's).
    pub fn name(&self) -> &'r str {
        self.view.text(self.at)
    }

    /// The version as written (`vers`); it parses by `blaze_semver::Limits::CARGO`.
    pub fn vers(&self) -> &'r str {
        self.view.text(self.at + 8)
    }

    /// The `.crate`'s SHA-256 (`cksum`); zeros for an [`Status::Invalid`] version without one.
    pub fn cksum(&self) -> [u8; 32] {
        let Some(sum) = self.view.bytes.get(self.at + 16..self.at + 48) else {
            return [0; 32];
        };
        sum.try_into().unwrap_or([0; 32])
    }

    pub fn links(&self) -> Option<&'r str> {
        self.view.opt_text(self.at + 48)
    }

    /// `rust_version` as written; the resolver parses it.
    pub fn rust_version(&self) -> Option<&'r str> {
        self.view.opt_text(self.at + 56)
    }

    /// `pubtime`, checked to be cargo's `yyyy-mm-ddThh:mm:ssZ`.
    pub fn pubtime(&self) -> Option<&'r str> {
        self.view.opt_text(self.at + 64)
    }

    /// The line of the file it was read from, from 1.
    pub fn line(&self) -> u32 {
        u32_at(self.view.bytes, self.at + 88)
    }

    /// Its schema (`v`), 1 when the line has none.
    pub fn schema(&self) -> u32 {
        u32_at(self.view.bytes, self.at + 92)
    }

    pub fn status(&self) -> Status {
        match self.view.bytes.get(self.at + 96..self.at + 98) {
            Some(&[STATUS_CANDIDATE, 0]) => Status::Candidate,
            Some(&[STATUS_YANKED, 0]) => Status::Yanked,
            Some(&[STATUS_UNSUPPORTED, 0]) => Status::Unsupported(self.schema()),
            Some(&[STATUS_INVALID, field]) => {
                let code = field.checked_sub(1).and_then(|n| FIELDS.get(usize::from(n)).copied());
                Status::Invalid(code.unwrap_or(Field::File))
            }
            Some(_) | None => Status::Invalid(Field::File),
        }
    }

    /// Its dependencies, in the line's order (none for an [`Status::Invalid`] version).
    pub fn deps(&self) -> impl Iterator<Item = DepRow<'r>> + 'r {
        let view = self.view;
        let (first, count) = (u32_at(view.bytes, self.at + 72).widen_to::<usize>(), u32_at(view.bytes, self.at + 76).widen_to::<usize>());
        (first..first + count).map(move |row| DepRow { view, at: view.deps_at() + row * DEP_ROW })
    }

    /// Its features, `features` and `features2` in the line's order (a name may come twice:
    /// see the module).
    pub fn features(&self) -> impl Iterator<Item = FeatureRow<'r>> + 'r {
        let view = self.view;
        let (first, count) = (u32_at(view.bytes, self.at + 80).widen_to::<usize>(), u32_at(view.bytes, self.at + 84).widen_to::<usize>());
        (first..first + count).map(move |row| FeatureRow { view, at: view.features_at() + row * FEATURE_ROW })
    }
}

/// The values of a run at `at`: a dependency's features or a feature's list.
fn values_of<'r>(view: IndexView<'r>, at: usize) -> impl Iterator<Item = &'r str> + 'r {
    let (first, count) = (u32_at(view.bytes, at).widen_to::<usize>(), u32_at(view.bytes, at + 4).widen_to::<usize>());
    (first..first + count).map(move |row| view.text(view.values_at() + row * VALUE))
}

/// One dependency of a version.
#[derive(Clone, Copy, Debug)]
pub struct DepRow<'r> {
    view: IndexView<'r>,
    at: usize,
}

impl<'r> DepRow<'r> {
    /// The name the depending crate knows it by (the line's `name`).
    pub fn name_in_toml(&self) -> &'r str {
        self.view.text(self.at)
    }

    /// The crate's own name: `package` when the line renames it, else `name`.
    pub fn package(&self) -> &'r str {
        self.view.opt_text(self.at + 8).unwrap_or_else(|| self.name_in_toml())
    }

    /// The requirement as written (`req`); it parses by `blaze_semver::Limits::CARGO`.
    pub fn req(&self) -> &'r str {
        self.view.text(self.at + 16)
    }

    /// `target`: a `cfg(..)` or a target name, as written; the resolver parses it.
    pub fn target(&self) -> Option<&'r str> {
        self.view.opt_text(self.at + 24)
    }

    /// `registry`: the URL of the registry it is from, when not this one.
    pub fn registry(&self) -> Option<&'r str> {
        self.view.opt_text(self.at + 32)
    }

    /// Its features, the empty ones older registries wrote left out, as cargo leaves them.
    pub fn features(&self) -> impl Iterator<Item = &'r str> + 'r {
        values_of(self.view, self.at + 40)
    }

    pub fn kind(&self) -> DepKind {
        self.view.bytes.get(self.at + 48)
            .and_then(|&kind| DepKind::KINDS.get(usize::from(kind)).copied())
            .unwrap_or(DepKind::Normal)
    }

    fn flag(&self, flag: u8) -> bool {
        self.view.bytes.get(self.at + 49).is_some_and(|&flags| flags & flag != 0)
    }

    pub fn optional(&self) -> bool {
        self.flag(FLAG_OPTIONAL)
    }

    pub fn default_features(&self) -> bool {
        self.flag(FLAG_DEFAULT_FEATURES)
    }

    pub fn public(&self) -> bool {
        self.flag(FLAG_PUBLIC)
    }

    /// The line names an artifact (`-Zbindeps`): blaze does not read those, and the resolver
    /// makes the version invalid, as blaze-units did.
    pub fn artifact(&self) -> bool {
        self.flag(FLAG_ARTIFACT)
    }
}

/// One feature of a version and what it enables.
#[derive(Clone, Copy, Debug)]
pub struct FeatureRow<'r> {
    view: IndexView<'r>,
    at: usize,
}

impl<'r> FeatureRow<'r> {
    pub fn name(&self) -> &'r str {
        self.view.text(self.at)
    }

    pub fn values(&self) -> impl Iterator<Item = &'r str> + 'r {
        values_of(self.view, self.at + 8)
    }
}
