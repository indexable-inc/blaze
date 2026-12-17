//! [`CrateRoot`]: what every module of a crate reads of its crate (docs/plan/design/bottom.md,
//! "The other records names need"); and [`CrateRootBuilder`], the same as a working form.
//!
//! It holds the crate's head ([`CrateRootHead`]: its key, root module and file, edition,
//! `no_std`, `no_core`, prelude), the extern prelude, the dependencies by name, the
//! `#[macro_use]` prelude, the `#[macro_export]` macros written in source, the tool names and
//! the toolchain's built-in attributes. Every list but the `#[macro_use]` prelude, whose order
//! is the source's, is sorted when it is written, so the order it was given in moves no byte.


use blaze_format::{FormatError, Record, Slice, Writer, WriterOpts};
use blaze_id::{ContentId, CrateItemKey, ItemKey, Portable};
use blaze_own::cap::{BrandedVecIdx, Vec};
use blaze_own::{Alloc, BrandedAlloc, DropWith, LinearGuard};

use crate::scratch::{dedup_prefix, scoped_vec};

use crate::column::{
    Column, RecordBytes, Strings, Text, at_of_record, check_increasing, check_text, count,
    finish_with, key_of_word, key_word, text_of, wide,
};
use crate::error::BuildError;
use crate::kind::{Edition, MacroShapes, Range};
use crate::path::NameListView;

mod in_place;

/// rustc's default `#![recursion_limit = "128"]`.
pub const DEFAULT_RECURSION_LIMIT: u32 = 128;

/// What a crate's root record says of the crate itself.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CrateRootHead {
    pub krate: CrateItemKey,
    /// The crate's root module.
    pub root_module: ItemKey,
    /// The content of the crate's root file.
    pub root_file: ContentId,
    pub edition: Edition,
    /// `#![no_std]`.
    pub no_std: bool,
    /// `#![no_core]`.
    pub no_core: bool,
    /// `#![blaze::arbitrary_ints]`: `u1`..`u127` and `i1`..`i127` are builtin types in it.
    pub arbitrary_ints: bool,
    /// Effective macro expansion recursion limit (`#![recursion_limit = "N"]`, default 128).
    pub recursion_limit: u32,
    /// The standard prelude module the crate's modules import (`std::prelude::rust_2021`, or
    /// core's under `no_std`), `None` under `#![no_core]`.
    pub prelude: Option<ItemKey>,
}

/// A dependency of a crate, by the name it is known by.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Dep<N> {
    pub name: N,
    pub krate: CrateItemKey,
    pub root: ItemKey,
}

// SAFETY: keys, and a name that is `Portable` when `N` is.
unsafe impl<N: Portable> Portable for Dep<N> {}

/// One source-ordered macro import. A bare import admits every name.
/// An explicitly empty allowlist admits none.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MacroUseCrate<'a, N> {
    pub root: ItemKey,
    pub only: Option<&'a [N]>,
}

/// The prelude can outlive the solve that produced it. Keep one grant for
/// both private columns and store allowlists as ranges, never owned vectors.
#[derive(Debug)]
pub struct MacroUsePrelude<'a, N> {
    entries: Vec<(ItemKey, Option<core::ops::Range<usize>>)>,
    names: Vec<N>,
    alloc: Alloc<'a>,
}

impl<N: PartialEq> PartialEq for MacroUsePrelude<'_, N> {
    fn eq(&self, other: &Self) -> bool {
        self.iter().eq(other.iter())
    }
}

impl<N> Drop for MacroUsePrelude<'_, N> {
    fn drop(&mut self) {
        self.clear_and_free();
    }
}

impl<'a, N> MacroUsePrelude<'a, N> {
    // A replacement prelude can own a different grant from its builder.
    fn clear_and_free(#[blaze::consumes] &mut self) {
        with alloc = self.alloc {
            self.entries.clear_and_free();
            self.names.clear_and_free();
        }
    }

    pub fn new(alloc: Alloc<'a>) -> Self {
        Self { entries: Vec::new(), names: Vec::new(), alloc }
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn push_all(&mut self, root: ItemKey) {
        with alloc = self.alloc { self.entries.push((root, None)); }
    }

    pub fn push_only(&mut self, root: ItemKey, names: impl IntoIterator<Item = N>) {
        let start = self.names.len();
        with alloc = self.alloc {
            self.names.extend_from_iter(names);
            self.entries.push((root, Some(start..self.names.len())));
        }
    }

    fn entry(&self, row: &(ItemKey, Option<core::ops::Range<usize>>)) -> MacroUseCrate<'_, N> {
        // Only push_only records ranges. Both endpoints are lengths of
        // this append-only column, with start <= end <= its current length.
        let only = row.1.as_ref().map(|range| self.names.split_at(range.end).0.split_at(range.start).1);
        MacroUseCrate { root: row.0, only }
    }

    pub fn get(&self, index: usize) -> Option<MacroUseCrate<'_, N>> {
        self.entries.get(index).map(|row| self.entry(row))
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = MacroUseCrate<'_, N>> {
        self.entries.iter().map(move |row| self.entry(row))
    }
}

impl<N: AsRef<str>> MacroUseCrate<'_, N> {
    /// Whether this entry admits the macro `name` (under Rust's Unicode canonical equivalence).
    pub fn allows(&self, name: &str) -> bool {
        match self.only {
            None => true,
            Some(names) => names.iter().any(|n| blaze_unicode::eq_canonical(n.as_ref(), name)),
        }
    }
}

/// One crate's root record as a working form. [`CrateRootBuilder::write`] writes it as a
/// [`CrateRoot`] record and [`CrateRootBuilder::from`] reads it back, equal when its lists were
/// sorted as the record sorts them.
/// Grow and release the plain columns with one live allocator. The macro
/// prelude retains its own grant across moves and replacement.
#[blaze::linear]
#[derive(PartialEq, Debug)]
pub struct CrateRootBuilder<'alloc, N> {
    pub head: CrateRootHead,
    /// The extern prelude, sorted by name: the `--extern` crates and the root's `extern crate`
    /// items (`extern crate self as name` too), each to its root module.
    pub extern_prelude: Vec<(N, ItemKey)>,
    /// Every dependency by name, sorted: what an `extern crate` and a `$crate` resolve against.
    pub deps: Vec<Dep<N>>,
    /// The crates under `#[macro_use] extern crate` (std's or core's injected one included),
    /// each with its optional allowlist, in expanded source order.
    pub macro_use: MacroUsePrelude<'alloc, N>,
    /// The crate's `#[macro_export]` `macro_rules!` written in source (not macro-expanded),
    /// sorted by name: they are bindings of the root's scope, each with its call shapes.
    pub macro_exports: Vec<(N, ItemKey, MacroShapes)>,
    /// The tool names (`rustfmt`, `clippy`, `register_tool`'s), sorted: an attribute path
    /// beginning with one is inert.
    pub tools: Vec<N>,
    /// The toolchain's built-in attribute names (`inline`, `test`, `derive`, ...), sorted:
    /// a one-segment attribute naming one is inert, and an attribute macro of a nearer scope
    /// shadowing one is ambiguous (rustc's built-in attribute scope).
    pub builtin_attrs: Vec<N>,
    /// The language features the root turns on (`#![feature(default_field_values)]`), sorted:
    /// what a gate of the crate's code reads (front2's `field_default_allowed`).
    pub features: Vec<N>,
}

impl<N> DropWith<Alloc<'_>> for CrateRootBuilder<'_, N> {
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self { head: _head, extern_prelude, deps, mut macro_use, macro_exports, tools, builtin_attrs, features } = self;
        extern_prelude.drop_with(alloc);
        deps.drop_with(alloc);
        macro_use.clear_and_free();
        macro_exports.drop_with(alloc);
        tools.drop_with(alloc);
        builtin_attrs.drop_with(alloc);
        features.drop_with(alloc);
    }
}

impl<'alloc, N> CrateRootBuilder<'alloc, N> {
    /// A crate of `head` with empty lists.
    pub fn new(head: CrateRootHead, alloc: Alloc<'alloc>) -> Self {
        CrateRootBuilder {
            head,
            extern_prelude: Vec::new(),
            deps: Vec::new(),
            macro_use: MacroUsePrelude::new(alloc),
            macro_exports: Vec::new(),
            tools: Vec::new(),
            builtin_attrs: Vec::new(),
            features: Vec::new(),
        }
    }
}

blaze_format::record! {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) struct NamedKeyRow: 1 {
        pub(crate) name: Text,
        pub(crate) key: ContentId,
    }
}

blaze_format::record! {
    /// One `#[macro_export]` macro: its name, its key and the call shapes its arms take.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) struct ExportRow: 1 {
        pub(crate) name: Text,
        pub(crate) key: ContentId,
        pub(crate) shapes: MacroShapes,
        pub(crate) pad: u8,
        pub(crate) pad2: u16,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) struct DepRow: 1 {
        pub(crate) name: Text,
        pub(crate) krate: ContentId,
        pub(crate) root: ContentId,
    }
}

blaze_format::record! {
    /// One `#[macro_use] extern crate` entry: its crate root and optional selective allowlist.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) struct MacroUseRow: 1 {
        pub(crate) root: ContentId,
        pub(crate) names: Range,
        pub(crate) all: bool,
        pub(crate) pad: u8,
        pub(crate) pad2: u16,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy, Debug)]
    /// 4: `features`, the root's `#![feature(..)]` names (a version-3 record is refused by
    /// `open`, and its crate's names are made again).
    /// 5: `recursion_limit`, the crate's effective `#![recursion_limit = "N"]` (a version-4
    /// record is refused by `open`, and its crate's names are made again).
    /// 6: `macro_use` carries selective `#[macro_use(name1, name2)]` allowlists (`MacroUseRow`
    /// + `macro_use_names`).
    pub(crate) struct CrateRootRoot: 6 {
        pub(crate) krate: ContentId,
        pub(crate) root_module: ContentId,
        pub(crate) root_file: ContentId,
        pub(crate) prelude: ContentId,
        pub(crate) externs: Slice<NamedKeyRow>,
        pub(crate) deps: Slice<DepRow>,
        pub(crate) macro_use: Slice<MacroUseRow>,
        pub(crate) macro_use_names: Slice<Text>,
        pub(crate) macro_exports: Slice<ExportRow>,
        pub(crate) tools: Slice<Text>,
        pub(crate) builtin_attrs: Slice<Text>,
        pub(crate) features: Slice<Text>,
        pub(crate) strings: Slice<u8>,
        pub(crate) edition: Edition,
        pub(crate) no_std: bool,
        pub(crate) no_core: bool,
        pub(crate) arbitrary_ints: bool,
        pub(crate) recursion_limit: u32,
    }
}

type CrateRootRootOffsets = crate::RecordOffsets<
    CrateRootRoot, { blaze_format::declared::Reflected::<CrateRootRoot>::COUNT },
>;

const TABLE: &str = "CrateRoot";

/// The indexes of `rows` in the order of `key` (a name, then a key), an exact repeat kept
/// once; with `unique`, two rows of one name are refused as a repeat of that table.
fn sorted_order<'id, T>(
    rows: &[T],
    key: impl Fn(&T) -> (&str, ContentId),
    unique: Option<&'static str>,
    cx: &BrandedAlloc<'id, Alloc<'_>>,
    order: &mut BrandedVecIdx<'id, usize, usize>,
) -> Result<(), BuildError> {
    order.clear();
    order.extend_from_iter(cx, 0..rows.len());
    order.sort_unstable_by(|a, b| key(&rows[*a]).cmp(&key(&rows[*b])));
    let kept = dedup_prefix(order, |a, b| key(&rows[*a]) == key(&rows[*b]));
    order.truncate(kept);
    if let Some(table) = unique {
        if let Some(pair) = order.windows(2).find(|pair| key(&rows[pair[0]]).0 == key(&rows[pair[1]]).0) {
            return Err(BuildError::Twice { table, key: key(&rows[pair[1]]).1 });
        }
    }
    Ok(())
}

impl<N: AsRef<str>> CrateRootBuilder<'_, N> {
    /// The [`CrateRoot`] record of this crate, in `alloc`. Two names of the extern prelude or
    /// of the dependencies that name different crates are refused; an exact repeat is kept once.
    pub fn write<'b>(&self, alloc: Alloc<'b>) -> Result<RecordBytes<'b>, BuildError> {
        BrandedAlloc::scope(alloc, |cx| self.write_record(cx))
    }

    fn write_record<'id, 'b>(&self, cx: &BrandedAlloc<'id, Alloc<'b>>) -> Result<RecordBytes<'b>, BuildError> {
        let alloc = *cx.alloc();
        let mut order = scoped_vec::<usize>(cx, 0);
        let zero = ContentId([0; 32]);
        let mut strings = Strings::new_in(alloc);
        sorted_order(&self.extern_prelude, |(name, key)| (name.as_ref(), key.0), Some("CrateRoot extern prelude"), cx, &mut order)?;
        let mut externs = scoped_vec::<NamedKeyRow>(cx, order.len());
        for &at in order.iter() {
            let (name, key) = &self.extern_prelude[at];
            externs.push(cx, NamedKeyRow { name: strings.push(name.as_ref(), TABLE)?, key: key.0 });
        }
        sorted_order(&self.deps, |d| (d.name.as_ref(), d.krate.0), Some("CrateRoot deps"), cx, &mut order)?;
        let mut deps = scoped_vec::<DepRow>(cx, order.len());
        for &at in order.iter() {
            let d = &self.deps[at];
            deps.push(cx, DepRow { name: strings.push(d.name.as_ref(), TABLE)?, krate: d.krate.0, root: d.root.0 });
        }
        sorted_order(&self.macro_exports, |(name, key, _)| (name.as_ref(), key.0), None, cx, &mut order)?;
        let mut macro_exports = scoped_vec::<ExportRow>(cx, order.len());
        for &at in order.iter() {
            let (name, key, shapes) = &self.macro_exports[at];
            let name = strings.push(name.as_ref(), TABLE)?;
            macro_exports.push(cx, ExportRow { name, key: key.0, shapes: *shapes, pad: 0, pad2: 0 });
        }
        let mut names = |rows: &[N], strings: &mut Strings<'b>| {
            sorted_order(rows, |name| (name.as_ref(), zero), None, cx, &mut order)?;
            let mut out = scoped_vec::<Text>(cx, order.len());
            for &at in order.iter() {
                out.push(cx, strings.push(rows[at].as_ref(), TABLE)?);
            }
            Ok::<_, BuildError>(out)
        };
        let tools = names(&self.tools, &mut strings)?;
        let builtin_attrs = names(&self.builtin_attrs, &mut strings)?;
        let features = names(&self.features, &mut strings)?;
        let mut macro_use = scoped_vec::<MacroUseRow>(cx, self.macro_use.len());
        let mut macro_use_names = scoped_vec::<Text>(cx, 0);
        for entry in self.macro_use.iter() {
            match entry.only {
                None => macro_use.push(cx, MacroUseRow {
                    root: entry.root.0,
                    names: Range::new(0, 0),
                    all: true,
                    pad: 0,
                    pad2: 0,
                }),
                Some(list) => {
                    sorted_order(list, |name| (name.as_ref(), zero), None, cx, &mut order)?;
                    let start = count(macro_use_names.len(), TABLE)?;
                    for &at in order.iter() {
                        if let Some(name) = list.get(at) {
                            macro_use_names.push(cx, strings.push(name.as_ref(), TABLE)?);
                        }
                    }
                    let end = count(macro_use_names.len(), TABLE)?;
                    macro_use.push(cx, MacroUseRow {
                        root: entry.root.0,
                        names: Range::new(start, end),
                        all: false,
                        pad: 0,
                        pad2: 0,
                    });
                }
            }
        }

        let mut out = Writer::new(WriterOpts { schema: <CrateRootRoot as Record>::SCHEMA, alloc: alloc, capacity: None });
        let text = Column::push(&mut out, strings.bytes());
        let externs = Column::push(&mut out, &externs);
        let deps = Column::push(&mut out, &deps);
        let macro_use = Column::push(&mut out, &macro_use);
        let macro_use_names = Column::push(&mut out, &macro_use_names);
        let macro_exports = Column::push(&mut out, &macro_exports);
        let tools = Column::push(&mut out, &tools);
        let builtin_attrs = Column::push(&mut out, &builtin_attrs);
        let features = Column::push(&mut out, &features);
        let head = self.head;
        finish_with(out, "CrateRootRoot", |at| Ok(CrateRootRoot {
            krate: head.krate.0,
            root_module: head.root_module.0,
            root_file: head.root_file,
            prelude: key_word(head.prelude),
            externs: externs.try_slice(at, const { CrateRootRootOffsets::field("externs") })?,
            deps: deps.try_slice(at, const { CrateRootRootOffsets::field("deps") })?,
            macro_use: macro_use.try_slice(at, const { CrateRootRootOffsets::field("macro_use") })?,
            macro_use_names: macro_use_names.try_slice(at, const { CrateRootRootOffsets::field("macro_use_names") })?,
            macro_exports: macro_exports.try_slice(at, const { CrateRootRootOffsets::field("macro_exports") })?,
            tools: tools.try_slice(at, const { CrateRootRootOffsets::field("tools") })?,
            builtin_attrs: builtin_attrs.try_slice(at, const { CrateRootRootOffsets::field("builtin_attrs") })?,
            features: features.try_slice(at, const { CrateRootRootOffsets::field("features") })?,
            strings: text.try_slice(at, const { CrateRootRootOffsets::field("strings") })?,
            edition: head.edition,
            no_std: head.no_std,
            no_core: head.no_core,
            arbitrary_ints: head.arbitrary_ints,
            recursion_limit: head.recursion_limit,
        }))
    }
}

impl<'alloc, 'a> CrateRootBuilder<'alloc, &'a str> {
    /// The working form of a [`CrateRoot`] record, its names borrowed from the record, in
    /// `alloc`.
    pub fn from(view: &CrateRootView<'a>) -> Self using alloc: Alloc<'alloc> {
        let mut out = LinearGuard::new(CrateRootBuilder::new(view.head(), alloc), |builder| builder.drop_with(alloc));
        out.extern_prelude.extend_from_iter(view.externs());
        out.deps.extend_from_iter(view.deps());
        for (root, only) in view.macro_use_entries() {
            match only {
                Some(list) => out.macro_use.push_only(root, list.iter()),
                None => out.macro_use.push_all(root),
            }
        }
        out.macro_exports.extend_from_iter(view.macro_exports());
        out.tools.extend_from_iter(view.tools());
        out.builtin_attrs.extend_from_iter(view.builtin_attrs());
        out.features.extend_from_iter(view.features());
        LinearGuard::dismiss(out)
    }
}

/// A [`CrateRoot`] record read in place.
#[derive(Clone, Copy, Debug)]
pub struct CrateRootView<'a> {
    // Project only the columns each lookup reads from the verified record.
    root: &'a blaze_format::Verified<CrateRootRoot>,
    strings: &'a str,
}

const _: () = assert!(core::mem::size_of::<CrateRootView<'static>>() <= 32);
const _: () = assert!(core::mem::size_of::<Option<CrateRootView<'static>>>() <= 40);

impl<'a> CrateRootView<'a> {
    /// The record in `buffer`, checked once: its layout, every name, and the order of each
    /// sorted list, which the lookups probe by.
    pub fn read(buffer: &'a [u8]) -> Result<CrateRootView<'a>, FormatError> {
        let root = blaze_format::open::<CrateRootRoot>(buffer)?;
        let strings = root.strings.as_str(buffer)?;
        let externs = root.externs.follow(buffer)?;
        let deps = root.deps.follow(buffer)?;
        let macro_use = root.macro_use.follow(buffer)?;
        let macro_use_names = root.macro_use_names.follow(buffer)?;
        let macro_exports = root.macro_exports.follow(buffer)?;
        let tools = root.tools.follow(buffer)?;
        let builtin_attrs = root.builtin_attrs.follow(buffer)?;
        let features = root.features.follow(buffer)?;
        for row in externs {
            check_text(strings, row.name, row, buffer)?;
        }
        for text in macro_use_names {
            check_text(strings, *text, text, buffer)?;
        }
        for row in macro_use {
            let valid = row.pad == 0
                && row.pad2 == 0
                && if row.all {
                    row.names.start == 0 && row.names.end == 0
                } else {
                    row.names.start <= row.names.end && wide(row.names.end) <= macro_use_names.len()
                };
            if !valid {
                return Err(FormatError::Invalid {
                    at: at_of_record(row, buffer),
                    what: "a macro_use row past its record's names or with non-zero padding",
                });
            }
        }
        for row in macro_exports {
            check_text(strings, row.name, row, buffer)?;
        }
        for row in deps {
            check_text(strings, row.name, row, buffer)?;
        }
        for text in tools.iter().chain(builtin_attrs).chain(features) {
            check_text(strings, *text, text, buffer)?;
        }
        check_increasing(externs, buffer, "extern prelude out of order or repeated", |row| text_of(strings, row.name))?;
        check_increasing(deps, buffer, "dependencies out of order or repeated", |row| text_of(strings, row.name))?;
        check_increasing(macro_exports, buffer, "macro exports out of order or repeated", |row| {
            (text_of(strings, row.name), row.key)
        })?;
        for names in [tools, builtin_attrs, features] {
            check_increasing(names, buffer, "names out of order or repeated", |text| text_of(strings, *text))?;
        }
        Ok(CrateRootView { root, strings })
    }

    #[inline]
    pub fn head(&self) -> CrateRootHead {
        let root = self.root;
        CrateRootHead {
            krate: CrateItemKey(root.krate),
            root_module: ItemKey(root.root_module),
            root_file: root.root_file,
            edition: root.edition,
            no_std: root.no_std,
            no_core: root.no_core,
            arbitrary_ints: root.arbitrary_ints,
            recursion_limit: root.recursion_limit,
            prelude: key_of_word(root.prelude),
        }
    }

    /// The root module `name` names in the extern prelude, by one binary search.
    pub fn extern_crate(&self, name: &str) -> Option<ItemKey> {
        let strings = self.strings;
        let rows = blaze_format::field!(self.root, CrateRootRoot, externs).items().as_slice();
        let at = rows.binary_search_by(|row| text_of(strings, row.name).cmp(name)).ok()?;
        Some(ItemKey(rows[at].key))
    }

    /// The extern prelude, by name.
    pub fn externs(&self) -> impl ExactSizeIterator<Item = (&'a str, ItemKey)> + 'a {
        named_of(self.strings, blaze_format::field!(self.root, CrateRootRoot, externs).items().as_slice())
    }

    fn dependency(strings: &'a str, row: &DepRow) -> Dep<&'a str> {
        Dep { name: text_of(strings, row.name), krate: CrateItemKey(row.krate), root: ItemKey(row.root) }
    }

    /// The dependency known by `name`, by one binary search.
    pub fn dep(&self, name: &str) -> Option<Dep<&'a str>> {
        let strings = self.strings;
        let rows = blaze_format::field!(self.root, CrateRootRoot, deps).items().as_slice();
        let at = rows.binary_search_by(|row| text_of(strings, row.name).cmp(name)).ok()?;
        Some(Self::dependency(strings, &rows[at]))
    }

    /// Every dependency, by name.
    pub fn deps(&self) -> impl ExactSizeIterator<Item = Dep<&'a str>> + 'a {
        let strings = self.strings;
        let rows = blaze_format::field!(self.root, CrateRootRoot, deps).items().as_slice();
        rows.iter().map(move |row| Self::dependency(strings, row))
    }

    /// The `#[macro_use]` prelude's crates' root modules, in order.
    pub fn macro_use(&self) -> impl ExactSizeIterator<Item = ItemKey> + 'a {
        blaze_format::field!(self.root, CrateRootRoot, macro_use).items().as_slice().iter().map(|row| ItemKey(row.root))
    }

    /// The `#[macro_use]` prelude's entries in order: each crate's root module and optional
    /// selective allowlist (`None` = bare `#[macro_use]`, all exported macros).
    pub fn macro_use_entries(&self) -> impl ExactSizeIterator<Item = (ItemKey, Option<NameListView<'a>>)> + 'a {
        let (names, strings) = (blaze_format::field!(self.root, CrateRootRoot, macro_use_names).items().as_slice(), self.strings);
        blaze_format::field!(self.root, CrateRootRoot, macro_use).items().as_slice().iter().map(move |row| {
            let only = (!row.all).then(|| {
                let slice = names.get(row.names.to_usize()).unwrap_or(&[]);
                NameListView::new(slice, strings)
            });
            (ItemKey(row.root), only)
        })
    }

    /// The `#[macro_export]` macros written in source, by name.
    pub fn macro_exports(&self) -> impl ExactSizeIterator<Item = (&'a str, ItemKey, MacroShapes)> + 'a {
        let strings = self.strings;
        blaze_format::field!(self.root, CrateRootRoot, macro_exports).items().as_slice().iter().map(move |row| (text_of(strings, row.name), ItemKey(row.key), row.shapes))
    }

    /// The tool names, sorted.
    pub fn tools(&self) -> impl ExactSizeIterator<Item = &'a str> + 'a {
        let strings = self.strings;
        blaze_format::field!(self.root, CrateRootRoot, tools).items().as_slice().iter().map(move |text| text_of(strings, *text))
    }

    /// The built-in attribute names, sorted.
    pub fn builtin_attrs(&self) -> impl ExactSizeIterator<Item = &'a str> + 'a {
        let strings = self.strings;
        blaze_format::field!(self.root, CrateRootRoot, builtin_attrs).items().as_slice().iter().map(move |text| text_of(strings, *text))
    }

    /// The language features the root turns on, sorted.
    pub fn features(&self) -> impl ExactSizeIterator<Item = &'a str> + 'a {
        let strings = self.strings;
        blaze_format::field!(self.root, CrateRootRoot, features).items().as_slice().iter().map(move |text| text_of(strings, *text))
    }

    /// Whether the root turns on the language feature `name` (`#![feature(name)]`), by one
    /// binary search.
    pub fn has_feature(&self, name: &str) -> bool {
        let strings = self.strings;
        blaze_format::field!(self.root, CrateRootRoot, features).items().as_slice().binary_search_by(|text| text_of(strings, *text).cmp(name)).is_ok()
    }
}

fn named_of<'a>(strings: &'a str, rows: &'a [NamedKeyRow]) -> impl ExactSizeIterator<Item = (&'a str, ItemKey)> + 'a {
    rows.iter().map(move |row| (text_of(strings, row.name), ItemKey(row.key)))
}
