//! The import's keys and its read list (rules 21, 65, 77).
//!
//! - [`RequestKey`]: computed from TEXT before any header is read: the request's canonical form
//!   ([`crate::grammar::Request`], already normalized), the target's triple and C ABI facts, the
//!   dialect and the toolchain's digest. It finds the import's last read list.
//! - [`ReadList`]: every file the front end asked for, as the import machine answered it: each
//!   place with the digest of its bytes, or ABSENT (a probe in an earlier search folder that
//!   found nothing is a read too: a header that appears there later changes the result). Sorted,
//!   one entry a place. It is made only by the import ([`crate::import::Import`]) and handed back
//!   with the declarations (rule 76), so no caller keys a record by reads it did not see.
//! - [`ImportKey`]: the request key and the read list together: the declaration record's key.
//!   A record is valid by its import key, or else by its read list checked against today's files
//!   ([`ReadsView::first_change`]).
//!
//! What of a request changes the record, and so is in the request key: the headers in order
//! (each is included after the one before, so their order changes meaning), the include folders
//! in order (the search order), and the defines as a set sorted by name (every define is set
//! before the first header, so their order among themselves and among headers does not matter;
//! a name defined twice is refused by the grammar). What does not, and is left to
//! [`RenderKey`]: the module's name, the `allow` and `block` lists and `link`, which change the
//! rendering only, so two imports that differ in them share one declaration record.
//!
//! `inline_bodies` and `macro_fn` change the rendering AND ask the import's own C unit for code,
//! so they are in [`RenderKey`] and in [`UnitKey`], the unit's key, and never in the request
//! key: the declaration record is the same whatever bodies are asked for (the C compiler
//! expands a `macro_fn`'s macro in the unit; the record needs only that the macro exists).

use core::fmt;

use blaze_format_core::declared::Reflected;
use blaze_format_core::derive_record::usize_to_u64;
use blaze_format_core::{FormatError, Placed, Slice, Writer, WriterOpts, open_as, schema_of, Part, Record, SchemaHash};
use blaze_ids::{ContentId, Hasher};
use blaze_own::Alloc;
use blaze_own::cap::{String, Vec};

use crate::grammar::{MacroType, Request};
use crate::model::IntKind;
use crate::place::{Place, PlaceError, RelPath, Root};
use crate::{at, narrow};

/// A scalar's size and alignment in bytes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Scalar {
    pub size: u8,
    pub align: u8,
}

impl Scalar {
    /// Consecutive array elements must each satisfy the scalar alignment.
    pub const fn is_valid(self) -> bool {
        self.size != 0 && self.align.is_power_of_two() && self.size.is_multiple_of(self.align)
    }
}

/// Integer models supported by the 64-bit preprocessing evaluator.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CDataModel {
    Ilp32,
    Lp64,
    Llp64,
}

impl CDataModel {
    /// Signed and unsigned pointer-sized C integer spellings.
    pub const fn pointer_types(self) -> (&'static str, &'static str) {
        match self {
            Self::Ilp32 => ("int", "unsigned int"),
            Self::Lp64 => ("long", "unsigned long"),
            Self::Llp64 => ("long long", "unsigned long long"),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Endian {
    Little = 0,
    Big = 1,
}

impl Endian {
    const fn byte(self) -> u8 {
        match self {
            Self::Little => 0,
            Self::Big => 1,
        }
    }
}

/// The target's C ABI facts the key holds: what changes a layout or a type the front end gives.
/// They are the toolchain's for the triple (the toolchain's digest covers how they were derived);
/// held in the key too so a request key says what it was computed for without the toolchain.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CAbi {
    pub endian: Endian,
    pub char_signed: bool,
    pub pointer: Scalar,
    pub bool_: Scalar,
    pub short: Scalar,
    pub int: Scalar,
    pub long: Scalar,
    pub long_long: Scalar,
    pub int128: Option<Scalar>,
    pub float: Scalar,
    pub double: Scalar,
    pub long_double: Scalar,
    /// `alignof(max_align_t)`.
    pub max_align: u8,
}

impl CAbi {
    fn scalars(&self) -> [Scalar; 9] {
        [self.pointer, self.bool_, self.short, self.int, self.long, self.long_long,
            self.float, self.double, self.long_double]
    }

    /// max_align_t need not cover extended types such as __int128.
    pub fn biggest_alignment(&self) -> u8 {
        self.scalars().into_iter().chain(self.int128)
            .fold(self.max_align, |align, scalar| align.max(scalar.align))
    }

    pub fn is_valid(&self) -> bool {
        self.max_align.is_power_of_two()
            && self.scalars().into_iter().all(Scalar::is_valid)
            && self.int128.map_or(true, |s| s.is_valid() && s.size == 16)
            && self.short.size >= 2 && self.long.size >= 4 && self.long_long.size >= 8
            && self.short.size <= self.int.size && self.int.size <= self.long.size
            && self.long.size <= self.long_long.size
    }

    /// Refuse unsupported widths before installing fixed-width macros or typing literals.
    pub fn data_model(&self) -> Option<CDataModel> {
        if !self.is_valid() || (self.short.size, self.int.size, self.long_long.size) != (2, 4, 8) {
            return None;
        }
        match (self.pointer.size, self.long.size) {
            (4, 4) => Some(CDataModel::Ilp32),
            (8, 8) => Some(CDataModel::Lp64),
            (8, 4) => Some(CDataModel::Llp64),
            _ => None,
        }
    }

    pub const fn integer(&self, kind: IntKind) -> Option<Scalar> {
        Some(match kind {
            IntKind::Char | IntKind::SChar | IntKind::UChar => Scalar { size: 1, align: 1 },
            IntKind::Short | IntKind::UShort => self.short,
            IntKind::Int | IntKind::UInt => self.int,
            IntKind::Long | IntKind::ULong => self.long,
            IntKind::LongLong | IntKind::ULongLong => self.long_long,
            IntKind::Int128 | IntKind::UInt128 => return self.int128,
        })
    }

    /// The facts in the order the key hashes them.
    fn bytes(&self) -> [u8; 26] {
        let s = |s: Scalar| [s.size, s.align];
        let int128 = self.int128.map_or([0, 0], s);
        let mut out = [0u8; 26];
        let parts = [
            s(self.pointer),
            s(self.bool_),
            s(self.short),
            s(self.int),
            s(self.long),
            s(self.long_long),
            int128,
            s(self.float),
            s(self.double),
            s(self.long_double),
            [self.endian.byte(), u8::from(self.char_signed)],
            [self.max_align, u8::from(self.int128.is_some())],
        ];
        for (slot, byte) in out.iter_mut().zip(parts.into_iter().flatten()) {
            *slot = byte;
        }
        out
    }
}

/// The target an import is for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CTarget<'t> {
    /// The target triple, as the toolchain names it (`aarch64-apple-darwin`).
    pub triple: &'t str,
    pub abi: CAbi,
}

impl CTarget<'_> {
    pub fn is_apple(&self) -> bool {
        self.triple.split('-').any(|part| part == "apple" || part.starts_with("darwin"))
    }

    pub fn is_windows(&self) -> bool {
        self.triple.split('-').any(|part| matches!(part, "windows" | "win32" | "mingw32"))
    }

    /// Platform defaults in the absence of a short-wchar compiler option.
    pub fn wchar_kind(&self) -> IntKind {
        if self.is_windows() {
            IntKind::UShort
        } else if (self.triple.starts_with("arm") || self.triple.starts_with("thumb")
            || self.triple.starts_with("aarch64"))
            && !self.is_apple()
            && !self.triple.contains("android") && !self.triple.contains("musl")
        {
            IntKind::UInt
        } else {
            IntKind::Int
        }
    }
}

/// The C dialect the front end parses in. The import's grammar has no `std` argument yet; the
/// caller passes the toolchain's default for C imports, and the key holds it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CDialect {
    Gnu11 = 0,
    Gnu17 = 1,
    Gnu23 = 2,
    C11 = 3,
    C17 = 4,
    C23 = 5,
}

impl CDialect {
    pub const ALL: [Self; 6] = [Self::C11, Self::C17, Self::C23, Self::Gnu11, Self::Gnu17, Self::Gnu23];

    const fn byte(self) -> u8 {
        match self {
            Self::Gnu11 => 0,
            Self::Gnu17 => 1,
            Self::Gnu23 => 2,
            Self::C11 => 3,
            Self::C17 => 4,
            Self::C23 => 5,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::C11 => "c11",
            Self::C17 => "c17",
            Self::C23 => "c23",
            Self::Gnu11 => "gnu11",
            Self::Gnu17 => "gnu17",
            Self::Gnu23 => "gnu23",
        }
    }

    pub const fn is_c23(self) -> bool {
        matches!(self, Self::C23 | Self::Gnu23)
    }
}

/// The safety mode selected for a native C unit or function.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum CSafetyMode {
    CheckedPointers = 0,
    RawC = 1,
    LeanSfi = 2,
}

impl CSafetyMode {
    pub fn parse(s: &str) -> Option<Self> {
        [Self::CheckedPointers, Self::RawC, Self::LeanSfi]
            .into_iter()
            .find(|mode| mode.as_str() == s)
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CheckedPointers => "checked",
            Self::RawC => "raw",
            Self::LeanSfi => "sfi",
        }
    }

    pub const fn default_for_blaze_edition(is_blaze_edition: bool) -> Self {
        if is_blaze_edition { Self::CheckedPointers } else { Self::RawC }
    }

    pub const fn tag_byte(self) -> u8 {
        match self {
            Self::CheckedPointers => 0,
            Self::RawC => 1,
            Self::LeanSfi => 2,
        }
    }
}

impl fmt::Display for CSafetyMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// What a request key is computed from: all of it text or facts known before the work.
#[derive(Clone, Copy, Debug)]
pub struct KeyInputs<'r> {
    pub request: &'r Request<'r>,
    pub target: CTarget<'r>,
    pub dialect: CDialect,
    /// The digest of the toolchain record the front end is (its clang, its shelf of headers).
    pub toolchain: ContentId,
}

/// The key of an import's declarations before its reads are known.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct RequestKey(pub ContentId);

/// The declaration record's key: the request key and the read list.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ImportKey(pub ContentId);

/// The rendered module's key: the import key and what of the request only the rendering reads.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct RenderKey(pub ContentId);

impl RequestKey {
    pub fn of(inputs: KeyInputs<'_>) -> RequestKey {
        let request = inputs.request;
        let mut h = Hasher::new("blaze-c request key");
        h.part(b"headers");
        h.part(&usize_to_u64(request.headers.len()).to_le_bytes());
        for header in request.headers.iter() {
            h.part(header.as_str().as_bytes());
        }
        h.part(b"include");
        h.part(&usize_to_u64(request.include.len()).to_le_bytes());
        for dir in request.include.iter() {
            h.part(dir.as_str().as_bytes());
        }
        h.part(b"define");
        h.part(&usize_to_u64(request.defines.len()).to_le_bytes());
        for define in request.defines.iter() {
            h.part(define.name.as_bytes());
            match define.value {
                None => h.part(&[0]),
                Some(value) => h.part(&[1, u8::from(value.negative)]).part(value.text.as_bytes()),
            };
        }
        h.part(b"target");
        h.part(inputs.target.triple.as_bytes());
        h.part(&inputs.target.abi.bytes());
        h.part(&[inputs.dialect.byte()]);
        h.id(&inputs.toolchain);
        RequestKey(h.finish())
    }
}

impl ImportKey {
    pub fn of(request: RequestKey, reads: &ReadList<'_>) -> ImportKey {
        let mut h = Hasher::new("blaze-c import key");
        h.id(&request.0);
        h.id(&reads.digest());
        ImportKey(h.finish())
    }
}

impl RenderKey {
    /// `unit`: the import's unit the rendering binds bodies and header-local variables to
    /// ([`UnitKey`]); `None` when there is none (each such declaration is then a finding).
    pub fn of(import: ImportKey, request: &Request<'_>, unit: Option<UnitKey>) -> RenderKey {
        let mut h = Hasher::new("blaze-c render key v3");
        h.id(&import.0);
        h.part(request.module.as_bytes());
        h.opt_part(request.link.map(str::as_bytes));
        for (label, list) in [(b"allow".as_slice(), &request.allow), (b"block".as_slice(), &request.block)] {
            h.part(label);
            h.part(&usize_to_u64(list.len()).to_le_bytes());
            for pattern in list.iter() {
                h.part(pattern.text.as_bytes());
                h.part(&[u8::from(pattern.prefix)]);
            }
        }
        h.part(b"unit");
        h.opt_part(unit.as_ref().map(|u| u.0.0));
        unit_parts(&mut h, request);
        RenderKey(h.finish())
    }
}

/// The key of the import's own C unit: the code record the compile side makes for what the
/// headers define and the request asks for. It holds a thunk for each function the headers
/// define with internal or inline linkage (when `inline_bodies` is on), each header-local
/// variable and an accessor of its address, and a wrapper for each `macro_fn`, each exported
/// under [`UnitKey::symbol`].
///
/// Computed from what is known before any C is compiled (rule 65): the import key (the
/// declaration record, and so the headers' text and the defines), the SITE (the key of the
/// importing item, which the expansion side has: the `import!` call's item key) and what of
/// the request asks the unit for something (`inline_bodies`, the `macro_fn` signatures).
///
/// The declaration record does not depend on the unit, and its key does not change when the
/// unit is compiled: nothing the compile side makes is written into it. The rendering names the
/// unit's symbols by this key alone, so it neither waits for the code nor reads it; the code
/// record is found by this key when `run` needs the symbols.
///
/// Why the site is in the key: C gives each translation unit its own copy of a `static`
/// function and of a `static` variable. A Rust crate's `import!` is one translation unit, so
/// two imports of one header (two crates, or two modules of one) have two units and two
/// `PyArray_API` tables, as two C files including `__multiarray_api.h` do; one import used from
/// anywhere in its crate is one table, as one C file is.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct UnitKey(pub ContentId);

/// How many bytes of the unit key a symbol carries: 64 bits, so two units in one program
/// collide with odds below one in 10^9 for a million imports.
const SYMBOL_KEY_BYTES: usize = 8;

impl UnitKey {
    pub fn of(import: ImportKey, site: ContentId, request: &Request<'_>) -> UnitKey {
        let mut h = Hasher::new("blaze-c unit key");
        h.id(&import.0);
        h.id(&site);
        unit_parts(&mut h, request);
        UnitKey(h.finish())
    }

    /// The symbol the unit exports for the header's `name` (a function's thunk, a header-local
    /// variable's address accessor, a `macro_fn`'s wrapper), into `out`:
    /// `__blaze_c_<16 hex digits of the key>_<name>`. Equal for the rendering and the compile
    /// side, which both compute it from the key; `__` begins a name C reserves, so no header's
    /// own symbol is one.
    pub fn symbol(&self, name: &str, out: &mut String) using alloc: Alloc<'_> {
        out.push_str("__blaze_c_");
        for &byte in self.0.0.iter().take(SYMBOL_KEY_BYTES) {
            let [hi, lo] = blaze_hex::byte(byte);
            out.push(char::from(hi));
            out.push(char::from(lo));
        }
        out.push('_');
        out.push_str(name);
    }
}

/// What of a request asks the unit for something: in the unit key and the render key.
fn unit_parts(h: &mut Hasher, request: &Request<'_>) {
    h.part(b"inline_bodies");
    h.part(&[u8::from(request.inline_bodies)]);
    h.part(b"macro_fn");
    h.part(&usize_to_u64(request.macro_fns.len()).to_le_bytes());
    let ty = |h: &mut Hasher, t: &MacroType<'_>| {
        h.part(t.name.as_bytes());
        h.part(&[t.depth, t.muts]);
    };
    for f in request.macro_fns.iter() {
        h.part(f.name.as_bytes());
        let Some(params) = request.params_of(f) else {
            // Malformed requests never render. Domain-separate them from every
            // valid u32 parameter count without changing any valid key.
            h.part(&u64::MAX.to_le_bytes());
            h.part(&f.params_start.to_le_bytes());
            h.part(&f.params_len.to_le_bytes());
            continue;
        };
        h.part(&usize_to_u64(params.len()).to_le_bytes());
        for p in params {
            h.part(p.name.as_bytes());
            ty(h, &p.ty);
        }
        match &f.result {
            None => {
                h.part(&[0]);
            }
            Some(t) => {
                h.part(&[1]);
                ty(h, t);
            }
        }
    }
}

/// One read: a place and the digest of what was there, `None` for nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Read<'r> {
    pub place: Place<'r>,
    pub digest: Option<ContentId>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Entry {
    root: Root,
    start: u32,
    end: u32,
    digest: Option<ContentId>,
}

/// Why reads are not one read list.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReadsError {
    /// One place answered twice with different bytes (or once present, once absent) during one
    /// import: the file changed under it. The entry is by its index in the sorted list.
    Changed { entry: u32 },
    /// The encoded record would exceed the signed relative offset range.
    RecordTooLarge { bytes: usize, error: core::num::TryFromIntError },
    TooMany,
}

/// The reads of an import while it runs: in the order asked, possibly with repeats.
pub(crate) struct ReadsBuilder<'a> {
    text: Vec<u8>,
    entries: Vec<Entry>,
    alloc: Alloc<'a>,
}

impl Drop for ReadsBuilder<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc {
            self.text.clear_and_free();
            self.entries.clear_and_free();
        }
    }
}

impl<'a> ReadsBuilder<'a> {
    pub(crate) fn new(alloc: Alloc<'a>) -> ReadsBuilder<'a> {
        ReadsBuilder { text: Vec::new(), entries: Vec::new(), alloc }
    }

    pub(crate) fn push(&mut self, place: Place<'_>, bytes: Option<&[u8]>) -> Result<(), ReadsError> {
        with alloc = self.alloc {
            let start = narrow(self.text.len()).ok_or(ReadsError::TooMany)?;
            let path = place.path.as_str().as_bytes();
            let end = self.text.len().checked_add(path.len()).and_then(narrow).ok_or(ReadsError::TooMany)?;
            narrow(self.entries.len()).ok_or(ReadsError::TooMany)?;
            self.text.extend_from_slice(path);
            self.entries.push(Entry { root: place.root, start, end, digest: bytes.map(crate::model::content_digest) });
            Ok(())
        }
    }

    /// The read list: sorted by place, one entry a place, refused when a place was answered two
    /// ways.
    pub(crate) fn seal(mut self) -> Result<ReadList<'a>, ReadsError> {
        with alloc = self.alloc {
            let text = &self.text;
            let path = |e: &Entry| text.as_slice().get(at(e.start)..at(e.end));
            self.entries.sort_unstable_by(|x, y| (x.root, path(x)).cmp(&(y.root, path(y))));
            let mut list = ReadList { text: Vec::new(), entries: Vec::new(), alloc: self.alloc };
            let kept = &mut list.entries;
            for entry in self.entries.iter() {
                match kept.last() {
                    Some(last) if last.root == entry.root && path(last) == path(entry) => {
                        if last.digest != entry.digest {
                            let entry = narrow(kept.len().strict_sub(1)).ok_or(ReadsError::TooMany)?;
                            return Err(ReadsError::Changed { entry });
                        }
                    }
                    None | Some(_) => kept.push(*entry),
                }
            }
            // The text of the kept entries alone, in their order, so equal lists are equal bytes.
            let packed = &mut list.text;
            for entry in kept.iter_mut() {
                let start = narrow(packed.len()).ok_or(ReadsError::TooMany)?;
                packed.extend_from_slice(path(entry).ok_or(ReadsError::TooMany)?);
                entry.start = start;
                entry.end = narrow(packed.len()).ok_or(ReadsError::TooMany)?;
            }
            Ok(list)
        }
    }
}

/// An import's read list: sorted by place, one entry a place (see the module's text).
pub struct ReadList<'a> {
    alloc: Alloc<'a>,
    text: Vec<u8>,
    entries: Vec<Entry>,
}

impl Drop for ReadList<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc {
            self.text.clear_and_free();
            self.entries.clear_and_free();
        }
    }
}

impl<'a> ReadList<'a> {
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn get(&self, k: usize) -> Option<Read<'_>> {
        let e = self.entries.get(k)?;
        let bytes = self.text.as_slice().get(at(e.start)..at(e.end))?;
        let Ok(text) = core::str::from_utf8(bytes) else { return None };
        let Ok(path) = RelPath::new(text) else { return None };
        Some(Read { place: Place { root: e.root, path }, digest: e.digest })
    }

    pub fn iter(&self) -> impl Iterator<Item = Read<'_>> + '_ {
        // seal copies each complete RelPath into an immutable packed range.
        // Every in-range index therefore yields exactly one read.
        (0..self.entries.len()).filter_map(move |k| self.get(k))
    }

    /// The list's digest: what the import key holds of it.
    pub fn digest(&self) -> ContentId {
        let mut h = Hasher::new("blaze-c read list");
        for read in self.iter() {
            h.update(&[read.place.root.byte(), u8::from(read.digest.is_some())]);
            h.part(read.place.path.as_str().as_bytes());
            h.id(&read.digest.unwrap_or_default());
        }
        h.finish()
    }

    /// The list as a record (equal lists, equal bytes), read back by [`ReadsView::open`].
    pub fn encode<'b>(&self) -> Result<crate::RecordBytes<'b>, ReadsError> using alloc: Alloc<'b> {
        // All three columns have byte alignment. Bound the relative offsets
        // and the complete allocation before materializing the wire rows.
        let bytes = self.entries.len().checked_mul(core::mem::size_of::<ReadRow>())
            .and_then(|n| n.checked_add(self.text.len()))
            .and_then(|n| n.checked_add(core::mem::size_of::<ReadsRoot>()))
            .and_then(|n| n.checked_add(blaze_format_core::HEADER_LEN + blaze_format_core::ALIGN - 1))
            .ok_or(ReadsError::TooMany)?;
        i32::try_from(bytes).map_err(|error| ReadsError::RecordTooLarge { bytes, error })?;
        let mut out = Writer::new(WriterOpts { schema: reads_schema(), alloc: crate::RecordIn(alloc), capacity: Some(bytes) });
        let rows = {
            let mut rows = crate::scoped(Vec::<ReadRow>::with_capacity(self.entries.len()));
            for e in self.entries.iter() {
                rows.push(ReadRow {
                    digest: e.digest.unwrap_or_default(),
                    start: e.start,
                    end: e.end,
                    root: e.root.byte(),
                    present: u8::from(e.digest.is_some()),
                    pad: [0; 2],
                });
            }
            rows
        };
        let text = Placed::push(&mut out, self.text.as_slice());
        let rows = Placed::push(&mut out, rows.as_slice());
        let root_at = out.next::<ReadsRoot>();
        let root = ReadsRoot {
            text: crate::canon::column(text, root_at, core::mem::offset_of!(ReadsRoot, text))
                .ok_or(ReadsError::TooMany)?,
            rows: crate::canon::column(rows, root_at, core::mem::offset_of!(ReadsRoot, rows))
                .ok_or(ReadsError::TooMany)?,
        };
        let at = out.push(&root);
        Ok(out.finish(at))
    }
}

/// One read of the record: the digest (zero when absent), the path's bytes in `text`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct ReadRow {
    pub digest: ContentId,
    pub start: u32,
    pub end: u32,
    pub root: u8,
    pub present: u8,
    pub pad: [u8; 2],
}

const _: () = ::core::assert!(
    ::core::mem::size_of::<ReadRow>()
        == 0
            + ::core::mem::size_of::<ContentId>()
            + ::core::mem::size_of::<u32>()
            + ::core::mem::size_of::<u32>()
            + ::core::mem::size_of::<u8>()
            + ::core::mem::size_of::<u8>()
            + ::core::mem::size_of::<[u8; 2]>(),
    "ReadRow has padding: order its fields by alignment",
);

impl blaze_format_core::declared::Declared for ReadRow {
    const SCHEMA: SchemaHash = schema_of(&[
        Part::Str("ReadRow"),
        Part::U64(1),
        Part::Str("digest"),
        Part::U64({
            let offset = Reflected::<ReadRow>::offset::<{ Reflected::<ReadRow>::COUNT }>("digest");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field digest",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<ContentId as Record>::SCHEMA),
        Part::Str("start"),
        Part::U64({
            let offset = Reflected::<ReadRow>::offset::<{ Reflected::<ReadRow>::COUNT }>("start");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field start",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<u32 as Record>::SCHEMA),
        Part::Str("end"),
        Part::U64({
            let offset = Reflected::<ReadRow>::offset::<{ Reflected::<ReadRow>::COUNT }>("end");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field end",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<u32 as Record>::SCHEMA),
        Part::Str("root"),
        Part::U64({
            let offset = Reflected::<ReadRow>::offset::<{ Reflected::<ReadRow>::COUNT }>("root");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field root",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<u8 as Record>::SCHEMA),
        Part::Str("present"),
        Part::U64({
            let offset = Reflected::<ReadRow>::offset::<{ Reflected::<ReadRow>::COUNT }>("present");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field present",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<u8 as Record>::SCHEMA),
        Part::Str("pad"),
        Part::U64({
            let offset = Reflected::<ReadRow>::offset::<{ Reflected::<ReadRow>::COUNT }>("pad");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field pad",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<[u8; 2] as Record>::SCHEMA),
    ]);

    type Layout = blaze_format_core::declared::Fields<(ContentId, (u32, (u32, (u8, (u8, ([u8; 2], ()))))))>;
}

const _: () = blaze_format_core::declared::assert_declared::<ReadRow>();

#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct ReadsRoot {
    pub text: Slice<u8>,
    pub rows: Slice<ReadRow>,
}

const _: () = ::core::assert!(
    ::core::mem::size_of::<ReadsRoot>()
        == 0
            + ::core::mem::size_of::<Slice<u8>>()
            + ::core::mem::size_of::<Slice<ReadRow>>(),
    "ReadsRoot has padding: order its fields by alignment",
);

impl blaze_format_core::declared::Declared for ReadsRoot {
    const SCHEMA: SchemaHash = schema_of(&[
        Part::Str("ReadsRoot"),
        Part::U64(1),
        Part::Str("text"),
        Part::U64({
            let offset = Reflected::<ReadsRoot>::offset::<{ Reflected::<ReadsRoot>::COUNT }>("text");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field text",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<u8> as Record>::SCHEMA),
        Part::Str("rows"),
        Part::U64({
            let offset = Reflected::<ReadsRoot>::offset::<{ Reflected::<ReadsRoot>::COUNT }>("rows");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field rows",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<ReadRow> as Record>::SCHEMA),
    ]);

    type Layout = blaze_format_core::declared::Fields<(Slice<u8>, (Slice<ReadRow>, ()))>;
}

const _: () = blaze_format_core::declared::assert_declared::<ReadsRoot>();

/// The read-list record's schema (D162: derived, never a version by hand).
pub fn reads_schema() -> SchemaHash {
    schema_of(&[Part::Str("blaze-c reads"), Part::Schema(<ReadsRoot as Record>::SCHEMA)])
}

/// Why bytes are not a read-list record.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ReadsOpenError {
    Format(FormatError),
    /// Row `row` is not a read: a path outside the text or not a [`RelPath`], a root or presence
    /// byte no value has, rows out of order or repeated.
    Invalid { row: u32, what: &'static str },
    PathUtf8 { row: u32, error: core::str::Utf8Error },
    Path { row: u32, error: PlaceError },
}

/// A read-list record, checked once by [`ReadsView::open`] and then read in place.
pub struct ReadsView<'b> {
    text: &'b [u8],
    rows: &'b [ReadRow],
}

impl<'b> ReadsView<'b> {
    pub fn open(buffer: &'b [u8]) -> Result<ReadsView<'b>, ReadsOpenError> {
        let root = open_as::<ReadsRoot>(buffer, reads_schema()).map_err(ReadsOpenError::Format)?;
        let text = root.text.follow(buffer).map_err(ReadsOpenError::Format)?;
        let rows = root.rows.follow(buffer).map_err(ReadsOpenError::Format)?;
        let view = ReadsView { text, rows };
        let mut last: Option<(Root, &str)> = None;
        for (k, row) in rows.iter().enumerate() {
            let row_no = narrow(k).ok_or(ReadsOpenError::Invalid { row: u32::MAX, what: "too many rows" })?;
            let bad = |what| ReadsOpenError::Invalid { row: row_no, what };
            let root = Root::from_byte(row.root).ok_or(bad("a root byte no root has"))?;
            if row.present > 1 || row.pad != [0; 2] || (row.present == 0 && row.digest != ContentId::default()) {
                return Err(bad("a presence byte, padding or absent digest that is not zero"));
            }
            let bytes = text.get(at(row.start)..at(row.end)).ok_or(bad("a path outside the text"))?;
            let path = core::str::from_utf8(bytes).map_err(|error| ReadsOpenError::PathUtf8 { row: row_no, error })?;
            RelPath::new(path).map_err(|error| ReadsOpenError::Path { row: row_no, error })?;
            if last.is_some_and(|l| l >= (root, path)) {
                return Err(bad("rows out of order or repeated"));
            }
            last = Some((root, path));
        }
        Ok(view)
    }

    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    pub fn get(&self, k: usize) -> Option<Read<'b>> {
        let row = self.rows.get(k)?;
        let bytes = self.text.get(at(row.start)..at(row.end))?;
        let Ok(text) = core::str::from_utf8(bytes) else { return None };
        let Ok(path) = RelPath::new(text) else { return None };
        Some(Read {
            place: Place {
                root: Root::from_byte(row.root)?,
                path,
            },
            digest: (row.present == 1).then_some(row.digest),
        })
    }

    pub fn iter(&self) -> impl Iterator<Item = Read<'b>> + '_ {
        // open validated every root, range and path against these same
        // immutable bytes. Each in-range lookup yields exactly one read.
        (0..self.rows.len()).filter_map(move |k| self.get(k))
    }

    /// The first read whose place holds something else today (`today` gives a place's digest
    /// now, `None` for nothing there), or `None` when every read still holds: the record under
    /// this list's import key is then the import's answer, and no front end runs.
    pub fn first_change(&self, mut today: impl FnMut(Place<'b>) -> Option<ContentId>) -> Option<Read<'b>> {
        self.iter().find(|read| today(read.place) != read.digest)
    }
}
