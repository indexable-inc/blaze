//! A path as written, in one home for every crate of the item layer (rule 30): how it begins
//! ([`PathKind`]), its segments ([`Path`]), what a `use` leaf binds ([`Rename`], [`UseForm`])
//! and what an `extern crate` names ([`ExternTarget`]); and the columns a record keeps its
//! paths in, read back as a [`PathView`].

use core::fmt;

use blaze_format::FormatError;
use blaze_id::{ContentId, CrateItemKey, Portable};
use blaze_own::cap::{BrandedVecIdx, Vec};
use blaze_own::{Alloc, BrandedAlloc, DropWith, LinearGuard};

use crate::column::{NONE, Strings, Text, at_of_record, check_text, count, text_of, wide};
use crate::error::BuildError;
use crate::kind::{Range, check_byte_enum};

/// How a path begins.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum PathKind {
    /// `a::b`: the first segment is looked up lexically (or, in a 2015 `use`, in the crate root).
    Plain,
    /// `crate::a`.
    Crate,
    /// `self::a`.
    SelfMod,
    /// `super::a` (`Super(1)`), `super::super::a` (`Super(2)`), ...
    Super(u8),
    /// `::a`: the extern prelude (2018 on), or the crate root then the extern prelude (2015).
    Abs,
    /// `$crate::a`, with the crate the `$crate` token's hygiene names.
    DollarCrate(CrateItemKey),
}

/// [`PathKind`]'s byte in a record; `super`'s count and `$crate`'s crate are fields beside it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub(crate) enum PathTag {
    Plain = 0,
    Crate = 1,
    SelfMod = 2,
    Super = 3,
    Abs = 4,
    DollarCrate = 5,
}

impl PathTag {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub(crate) const ALL: [Self; 6] = [
        Self::Plain,
        Self::Crate,
        Self::SelfMod,
        Self::Super,
        Self::Abs,
        Self::DollarCrate,
    ];

    /// The value whose byte is `byte`, if any.
    pub(crate) const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Plain),
            1 => Some(Self::Crate),
            2 => Some(Self::SelfMod),
            3 => Some(Self::Super),
            4 => Some(Self::Abs),
            5 => Some(Self::DollarCrate),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub(crate) const fn byte(self) -> u8 {
        match self {
            Self::Plain => 0,
            Self::Crate => 1,
            Self::SelfMod => 2,
            Self::Super => 3,
            Self::Abs => 4,
            Self::DollarCrate => 5,
        }
    }

    /// Its name, as an error or a report prints it.
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Plain => "plain",
            Self::Crate => "crate",
            Self::SelfMod => "self",
            Self::Super => "super",
            Self::Abs => "::",
            Self::DollarCrate => "$crate",
        }
    }
}

impl fmt::Display for PathTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for PathTag {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for PathTag {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("PathTag"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Plain"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("Crate"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("SelfMod"),
        blaze_format::Part::U64(2),
        blaze_format::Part::Str("Super"),
        blaze_format::Part::U64(3),
        blaze_format::Part::Str("Abs"),
        blaze_format::Part::U64(4),
        blaze_format::Part::Str("DollarCrate"),
        blaze_format::Part::U64(5),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no path start")
    }
}

impl PathKind {
    /// Its bytes as a record holds them: zeros where the kind has no field, so two builders
    /// write equal bytes.
    pub(crate) fn to_record(self) -> (PathTag, u8, ContentId) {
        let zero = ContentId([0; 32]);
        match self {
            PathKind::Plain => (PathTag::Plain, 0, zero),
            PathKind::Crate => (PathTag::Crate, 0, zero),
            PathKind::SelfMod => (PathTag::SelfMod, 0, zero),
            PathKind::Super(depth) => (PathTag::Super, depth, zero),
            PathKind::Abs => (PathTag::Abs, 0, zero),
            PathKind::DollarCrate(krate) => (PathTag::DollarCrate, 0, krate.0),
        }
    }

    /// What [`PathKind::to_record`] wrote.
    pub(crate) fn from_record(tag: PathTag, depth: u8, krate: ContentId) -> PathKind {
        match tag {
            PathTag::Plain => PathKind::Plain,
            PathTag::Crate => PathKind::Crate,
            PathTag::SelfMod => PathKind::SelfMod,
            PathTag::Super => PathKind::Super(depth),
            PathTag::Abs => PathKind::Abs,
            PathTag::DollarCrate => PathKind::DollarCrate(CrateItemKey(krate)),
        }
    }
}

/// A path's segments or an extern crate's selective macro imports. Lists can
/// move between builders, so each retains the grant that owns its storage.
pub struct NameList<'alloc, N> {
    names: Vec<N>,
    alloc: Alloc<'alloc>,
}

impl<'alloc, N> NameList<'alloc, N> {
    pub fn from_iter_in(names: impl IntoIterator<Item = N>, alloc: Alloc<'alloc>) -> Self {
        let mut list = Self { names: Vec::new(), alloc };
        with alloc = alloc { list.names.extend_from_iter(names); }
        list
    }

    pub fn as_slice(&self) -> &[N] {
        self.names.as_slice()
    }

    pub fn push(&mut self, name: N) {
        with alloc = self.alloc { self.names.push(name); }
    }
}

impl<N> Drop for NameList<'_, N> {
    fn drop(&mut self) {
        with alloc = self.alloc { self.names.clear_and_free(); }
    }
}

impl<N> core::ops::Deref for NameList<'_, N> {
    type Target = [N];

    fn deref(&self) -> &[N] {
        self.as_slice()
    }
}

impl<N: PartialEq> PartialEq for NameList<'_, N> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<N: Eq> Eq for NameList<'_, N> {}

impl<N: fmt::Debug> fmt::Debug for NameList<'_, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), f)
    }
}

/// A path as written: how it begins and its segments. `N` is a segment's name: `&str` read
/// from a record, an interned symbol or a test's `&'static str` in a working form.
#[derive(PartialEq, Eq, Debug)]
pub struct Path<'alloc, N> {
    pub kind: PathKind,
    pub segments: NameList<'alloc, N>,
}

impl<'alloc, N> Path<'alloc, N> {
    pub fn from_segments(kind: PathKind, segments: impl IntoIterator<Item = N>) -> Self using alloc: Alloc<'alloc> {
        Path { kind, segments: NameList::from_iter_in(segments, alloc) }
    }
}

/// What a `use` leaf binds its target as.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Rename<N> {
    /// `use a::b;`: as its last segment.
    Same,
    /// `use a::b as c;`.
    To(N),
    /// `use a::b as _;`: as nothing nameable (it still brings a trait's methods into scope).
    Underscore,
}

/// [`Rename`]'s byte in a record; the new name is a field beside it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub(crate) enum RenameTag {
    Same = 0,
    To = 1,
    Underscore = 2,
}

impl RenameTag {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub(crate) const ALL: [Self; 3] = [Self::Same, Self::To, Self::Underscore];

    /// The value whose byte is `byte`, if any.
    pub(crate) const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Same),
            1 => Some(Self::To),
            2 => Some(Self::Underscore),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub(crate) const fn byte(self) -> u8 {
        match self {
            Self::Same => 0,
            Self::To => 1,
            Self::Underscore => 2,
        }
    }

    /// Its name, as an error or a report prints it.
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Same => "same",
            Self::To => "as",
            Self::Underscore => "as _",
        }
    }
}

impl fmt::Display for RenameTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for RenameTag {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for RenameTag {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("RenameTag"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Same"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("To"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Underscore"),
        blaze_format::Part::U64(2),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no rename")
    }
}

impl<N> Rename<N> {
    pub fn as_ref(&self) -> Rename<&N> {
        match self {
            Rename::Same => Rename::Same,
            Rename::To(name) => Rename::To(name),
            Rename::Underscore => Rename::Underscore,
        }
    }

    pub fn map<M>(self, f: impl FnOnce(N) -> M) -> Rename<M> {
        match self {
            Rename::Same => Rename::Same,
            Rename::To(name) => Rename::To(f(name)),
            Rename::Underscore => Rename::Underscore,
        }
    }

    pub(crate) fn split(self) -> (RenameTag, Option<N>) {
        match self {
            Rename::Same => (RenameTag::Same, None),
            Rename::To(name) => (RenameTag::To, Some(name)),
            Rename::Underscore => (RenameTag::Underscore, None),
        }
    }

    pub(crate) fn join(tag: RenameTag, name: impl FnOnce() -> N) -> Rename<N> {
        match tag {
            RenameTag::Same => Rename::Same,
            RenameTag::To => Rename::To(name()),
            RenameTag::Underscore => Rename::Underscore,
        }
    }
}

/// What one leaf of a `use` tree imports: a name, or every name (a glob). `use a::{b, c::*}`
/// is two leaves.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum UseForm<N> {
    /// `use a::b` (`types_only` for `use a::{self}`, which imports only the module).
    Named { rename: Rename<N>, types_only: bool },
    /// `use a::*`.
    Glob,
}

/// What macros a `#[macro_use] extern crate` item imports into the `#[macro_use]` prelude.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MacroUse<L> {
    /// No `#[macro_use]` attribute.
    None,
    /// Bare `#[macro_use]`: every exported macro at the dependency's crate root.
    All,
    /// `#[macro_use(name1, name2, ...)]`: only the named exported macros (an empty list imports none).
    Only(L),
}

/// [`MacroUse`]'s byte in a record.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub(crate) enum MacroUseTag {
    None = 0,
    All = 1,
    Only = 2,
}

impl MacroUseTag {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub(crate) const ALL: [Self; 3] = [Self::None, Self::All, Self::Only];

    /// The value whose byte is `byte`, if any.
    pub(crate) const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::None),
            1 => Some(Self::All),
            2 => Some(Self::Only),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub(crate) const fn byte(self) -> u8 {
        match self {
            Self::None => 0,
            Self::All => 1,
            Self::Only => 2,
        }
    }

    /// Its name, as an error or a report prints it.
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::All => "all",
            Self::Only => "only",
        }
    }
}

impl fmt::Display for MacroUseTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for MacroUseTag {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for MacroUseTag {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("MacroUseTag"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("None"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("All"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Only"),
        blaze_format::Part::U64(2),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no macro_use form")
    }
}

impl<L> MacroUse<L> {
    pub fn is_none(&self) -> bool {
        matches!(self, MacroUse::None)
    }

    pub fn is_some(&self) -> bool {
        !self.is_none()
    }

    pub fn as_ref(&self) -> MacroUse<&L> {
        match self {
            MacroUse::None => MacroUse::None,
            MacroUse::All => MacroUse::All,
            MacroUse::Only(names) => MacroUse::Only(names),
        }
    }

    pub fn map<M>(self, f: impl FnOnce(L) -> M) -> MacroUse<M> {
        match self {
            MacroUse::None => MacroUse::None,
            MacroUse::All => MacroUse::All,
            MacroUse::Only(names) => MacroUse::Only(f(names)),
        }
    }
}

/// A list of names read in place from a record.
#[derive(Clone, Copy)]
pub struct NameListView<'a> {
    names: &'a [Text],
    strings: &'a str,
}

impl<'a> NameListView<'a> {
    pub(crate) fn new(names: &'a [Text], strings: &'a str) -> NameListView<'a> {
        NameListView { names, strings }
    }

    pub fn len(&self) -> usize {
        self.names.len()
    }

    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &'a str> + 'a {
        let strings = self.strings;
        self.names.iter().map(move |text| text_of(strings, *text))
    }

    pub fn contains(&self, name: &str) -> bool {
        let strings = self.strings;
        self.names.iter().any(|text| blaze_unicode::eq_canonical(text_of(strings, *text), name))
    }
}

impl PartialEq for NameListView<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.iter().eq(other.iter())
    }
}

impl Eq for NameListView<'_> {}

impl fmt::Debug for NameListView<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

/// Which crate an `extern crate` names.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ExternTarget<N> {
    /// A dependency by its name.
    Dep(N),
    /// `extern crate self as name;`.
    SelfCrate,
}

blaze_format::record! {
    /// One path of a record: its start, and its segments, a range of the record's segment
    /// column.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) struct PathRow: 1 {
        pub(crate) segments: Range,
        pub(crate) krate: ContentId,
        pub(crate) kind: PathTag,
        pub(crate) depth: u8,
        pub(crate) pad: u16,
    }
}

/// A record's paths while it is written: rows and their segments, in the order pushed. The
/// writer pushes each path where the record's order reaches it, so the bytes are a function
/// of the value written.
#[blaze::linear]
pub(crate) struct PathTable<'id> {
    pub(crate) rows: BrandedVecIdx<'id, PathRow, usize>,
    pub(crate) segments: BrandedVecIdx<'id, Text, usize>,
}

impl<'id> PathTable<'id> {
    pub(crate) fn new_in<'cx, 'a>(
        cx: &'cx BrandedAlloc<'id, Alloc<'a>>,
    ) -> LinearGuard<Self, impl FnOnce(Self) + 'cx> {
        let paths = Self { rows: BrandedVecIdx::new(), segments: BrandedVecIdx::new() };
        LinearGuard::new(paths, move |table| {
            let PathTable { rows, segments } = table;
            (rows, segments).drop_with(cx);
        })
    }

    /// Pushes `path`, its segments' text into `strings`; its row's index.
    pub(crate) fn push<N: AsRef<str>>(
        &mut self,
        cx: &BrandedAlloc<'id, Alloc<'_>>,
        path: &Path<'_, N>,
        strings: &mut Strings<'_>,
        table: &'static str,
    ) -> Result<u32, BuildError> {
        let index = count(self.rows.len(), table)?;
        let start = count(self.segments.len(), table)?;
        for segment in path.segments.iter() {
            self.segments.push(cx, strings.push(segment.as_ref(), table)?);
        }
        let end = count(self.segments.len(), table)?;
        let (kind, depth, krate) = path.kind.to_record();
        self.rows.push(cx, PathRow { segments: Range::new(start, end), krate, kind, depth, pad: 0 });
        Ok(index)
    }

    /// [`PathTable::push`] of an optional path; [`NONE`] for none.
    pub(crate) fn push_opt<N: AsRef<str>>(
        &mut self,
        cx: &BrandedAlloc<'id, Alloc<'_>>,
        path: Option<&Path<'_, N>>,
        strings: &mut Strings<'_>,
        table: &'static str,
    ) -> Result<u32, BuildError> {
        match path {
            Some(path) => self.push(cx, path, strings, table),
            None => Ok(NONE),
        }
    }
}

/// A record's paths read in place.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Paths<'a> {
    rows: &'a [PathRow],
    segments: &'a [Text],
    strings: &'a str,
}

impl<'a> Paths<'a> {
    /// The paths of a record, checked once: every segment's text, every row's range inside
    /// the segment column, a depth only on `super` and a crate only on `$crate`.
    pub(crate) fn read(
        rows: &'a [PathRow],
        segments: &'a [Text],
        strings: &'a str,
        buffer: &[u8],
    ) -> Result<Paths<'a>, FormatError> {
        for text in segments {
            check_text(strings, *text, text, buffer)?;
        }
        for row in rows {
            let inside = row.segments.start <= row.segments.end
                && wide(row.segments.end) <= segments.len();
            let canonical = row.pad == 0
                && (row.kind == PathTag::Super || row.depth == 0)
                && (row.kind == PathTag::DollarCrate || row.krate == ContentId([0; 32]));
            if !inside || !canonical {
                return Err(FormatError::Invalid {
                    at: at_of_record(row, buffer),
                    what: "a path past its record's segments, or with a field its start has not",
                });
            }
        }
        Ok(Paths { rows, segments, strings })
    }

    /// The paths of a record [`Paths::read`] accepted before in this process, with no check
    /// (the in-place views' `trusted`, D114 rule 1).
    pub(crate) fn trusted(rows: &'a [PathRow], segments: &'a [Text], strings: &'a str) -> Paths<'a> {
        Paths { rows, segments, strings }
    }

    /// Whether `index` is a path of the record, or [`NONE`] when `optional`.
    pub(crate) fn check<T: blaze_format::Record>(
        &self,
        index: u32,
        optional: bool,
        row: &T,
        buffer: &[u8],
    ) -> Result<(), FormatError> {
        match (index == NONE && optional) || wide(index) < self.rows.len() {
            true => Ok(()),
            false => Err(FormatError::Invalid { at: at_of_record(row, buffer), what: "a path no row of its record is" }),
        }
    }

    /// The path at `index`, which [`Paths::check`] accepted.
    pub(crate) fn get(&self, index: u32) -> PathView<'a> {
        let row = &self.rows[wide(index)];
        PathView {
            kind: PathKind::from_record(row.kind, row.depth, row.krate),
            segments: &self.segments[row.segments.to_usize()],
            strings: self.strings,
        }
    }
}

/// A path of a record, read in place.
#[derive(Clone, Copy)]
pub struct PathView<'a> {
    kind: PathKind,
    segments: &'a [Text],
    strings: &'a str,
}

impl<'a> PathView<'a> {
    pub fn kind(&self) -> PathKind {
        self.kind
    }

    pub fn len(&self) -> usize {
        self.segments.len()
    }

    pub fn is_empty(&self) -> bool {
        self.segments.is_empty()
    }

    /// Its segments, in order.
    pub fn segments(&self) -> impl ExactSizeIterator<Item = &'a str> + 'a {
        let strings = self.strings;
        self.segments.iter().map(move |text| text_of(strings, *text))
    }

    /// The path as a working form, its segments borrowed from the record, in `alloc`.
    pub fn to_path<'alloc>(&self) -> Path<'alloc, &'a str> using alloc: Alloc<'alloc> {
        Path::from_segments(self.kind, self.segments())
    }
}

impl PartialEq for PathView<'_> {
    /// Two paths read from records are equal when they begin alike and have the same segments'
    /// text, whatever record they are in.
    fn eq(&self, other: &Self) -> bool {
        self.kind == other.kind && self.segments().eq(other.segments())
    }
}

impl Eq for PathView<'_> {}

impl fmt::Debug for PathView<'_> {
    /// `Crate::a::b`: its start, then each segment.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.kind)?;
        for segment in self.segments() {
            write!(f, "::{segment}")?;
        }
        Ok(())
    }
}
