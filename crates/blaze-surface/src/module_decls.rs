//! [`ModuleDecls`]: what a module declares itself, before imports and macros, keyed by the
//! module's `FileItems`, the outcomes of the cfg predicates it mentions and the edition; and
//! [`DeclsBuilder`], the same declarations as a working form, which is also what one macro
//! call's expansion adds ([`ExpandedDecls`]).
//!
//! The record holds the module's place too ([`ModuleInfo`]: its crate, its parent, its name in
//! the parent, `#[no_implicit_prelude]`), all read from the parent's `mod` line and the
//! module's own attributes, so a name resolver reads one record per module of its chain.
//!
//! Every list is in source order, which the record's key fixes: the order is meaningful (the
//! first of two declarations of one name is kept, a `use`'s index names it). The string table
//! and the path columns are laid out in the record's own order as it is written.

use core::fmt;

use blaze_format::{FormatError, Record, Slice, Writer, WriterOpts};
use blaze_id::{ContentId, CrateItemKey, ItemKey, Portable};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, BrandedAlloc, DropWith, LinearGuard};

use crate::scratch::scoped_vec;

use crate::column::{
    Column, NONE, RecordBytes, Strings, Text, at_of_record, check_text, count, finish_with,
    key_of_word, key_word, text_of, wide,
};
use crate::error::BuildError;
use crate::kind::{
    CallRole, CallShape, Def, DefKind, DefKindTag, MacroShapes, Namespace, Range, WrittenVis,
    WrittenVisTag, check_byte_enum,
};
use crate::path::{
    ExternTarget, MacroUse, MacroUseTag, NameList, NameListView, Path, PathRow, PathTable, PathView, Paths,
    Rename, RenameTag, UseForm,
};

/// An item the module declares itself, in one namespace (a tuple struct is two of these). `P`
/// is a path: [`Path`] in a working form, [`PathView`] read from a record.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DeclaredItem<N, P> {
    pub name: N,
    pub ns: Namespace,
    pub def: Def,
    pub vis: WrittenVis<P>,
}

/// A `mod` child. `#[path]` and the `foo.rs` / `foo/mod.rs` choice are already decided: the
/// child is named by its key, and which file it is in is the `ModuleFile` record's question.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ChildModDecl<N, P> {
    pub name: N,
    pub module: ItemKey,
    pub vis: WrittenVis<P>,
    /// `#[macro_use] mod child;`: the child's `macro_rules!` stay visible after this line.
    pub macro_use: bool,
    /// Its place in the fragment's source order (unique among the fragment's ordered entries).
    pub pos: u32,
}

/// One leaf of a `use` tree: `use a::{b, c::*}` is two.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct UseDecl<N, P> {
    pub path: P,
    pub leaf: UseForm<N>,
    pub vis: WrittenVis<P>,
    pub pos: u32,
}

/// An `extern crate` item. At the crate root it also contributes to the extern prelude (and
/// when `macro_use` is set, to the `#[macro_use]` prelude), including when written by a macro
/// expansion.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ExternCrateDecl<N, P, L> {
    pub target: ExternTarget<N>,
    pub rename: Rename<N>,
    pub vis: WrittenVis<P>,
    /// `#[macro_use]` / `#[macro_use(a, b)]`: at the crate root, imports the dependency's exported
    /// macros (all, or only the listed names) into the `#[macro_use]` prelude.
    pub macro_use: MacroUse<L>,
    /// Its place in the fragment's source order (unique among the fragment's ordered entries).
    pub pos: u32,
}

/// A `macro_rules!` definition, in the fragment's source order. A `#[macro_export]` one
/// written in source is in the crate root's scope through the root record's macro exports;
/// one a macro expansion writes is listed in its module's scope.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MacroRulesDecl<N> {
    pub name: N,
    pub def: ItemKey,
    pub pos: u32,
    /// `#[macro_export]`.
    pub export: bool,
    /// The call shapes its arms are written for.
    pub shapes: MacroShapes,
}

/// An item-position macro call: a function-like call, an attribute macro on an item (the item
/// is not a declared name until the call expands), or a derive.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MacroCallDecl<P> {
    /// The call's identity: the key its expansion's items are keyed under.
    pub call: ItemKey,
    pub path: P,
    pub kind: CallShape,
    pub pos: u32,
    /// The item an attribute or a derive is on, an index unique in the fragment: a derive's
    /// helper attributes are in scope for the attributes written after it on the same item.
    pub item: Option<u32>,
    /// What the call is to its item ([`CallRole`]); `Call` for every call not on a derived item.
    pub role: CallRole,
}

/// A module's place in its crate, read from its parent's `mod` line and its own attributes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ModuleInfo<N> {
    pub krate: CrateItemKey,
    /// `None` for a crate root.
    pub parent: Option<ItemKey>,
    /// Its name in its parent (`None` for a crate root).
    pub name: Option<N>,
    /// `#[no_implicit_prelude]` on this module (it holds for the modules under it too).
    pub no_implicit_prelude: bool,
}

// SAFETY: keys and a flag; a name is `Portable` when `N` is.
unsafe impl<N: Portable> Portable for ModuleInfo<N> {}

/// What one fragment of a module declares, as a working form: the module's own text (with
/// `cfg` already decided: an item `cfg`'d out is not here), or one macro call's expansion.
/// [`DeclsBuilder::write`] writes it as a [`ModuleDecls`] record and [`DeclsBuilder::from`]
/// reads it back, equal.
///
/// Grow and release the outer columns with one allocator. Paths and
/// macro allowlists retain their own grants when moved into a declaration.
#[blaze::linear]
#[derive(PartialEq, Debug)]
pub struct DeclsBuilder<'alloc, N> {
    pub items: Vec<DeclaredItem<N, Path<'alloc, N>>>,
    pub mods: Vec<ChildModDecl<N, Path<'alloc, N>>>,
    pub uses: Vec<UseDecl<N, Path<'alloc, N>>>,
    pub extern_crates: Vec<ExternCrateDecl<N, Path<'alloc, N>, NameList<'alloc, N>>>,
    pub macro_rules: Vec<MacroRulesDecl<N>>,
    pub calls: Vec<MacroCallDecl<Path<'alloc, N>>>,
}

impl<N> DropWith<Alloc<'_>> for DeclsBuilder<'_, N> {
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self { items, mods, uses, extern_crates, macro_rules, calls } = self;
        items.drop_with(alloc);
        mods.drop_with(alloc);
        uses.drop_with(alloc);
        extern_crates.drop_with(alloc);
        macro_rules.drop_with(alloc);
        calls.drop_with(alloc);
    }
}

/// What a macro call's expansion adds to its module: the same shape as the module's own text.
pub type ExpandedDecls<'alloc, N> = DeclsBuilder<'alloc, N>;

impl<N> DeclsBuilder<'_, N> {
    /// Nothing declared.
    pub fn new() -> Self {
        DeclsBuilder {
            items: Vec::new(),
            mods: Vec::new(),
            uses: Vec::new(),
            extern_crates: Vec::new(),
            macro_rules: Vec::new(),
            calls: Vec::new(),
        }
    }
}

/// [`UseForm`]'s byte in a record.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub(crate) enum UseTag {
    Named = 0,
    Glob = 1,
}

impl UseTag {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub(crate) const ALL: [Self; 2] = [Self::Named, Self::Glob];

    /// The value whose byte is `byte`, if any.
    pub(crate) const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Named),
            1 => Some(Self::Glob),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub(crate) const fn byte(self) -> u8 {
        match self {
            Self::Named => 0,
            Self::Glob => 1,
        }
    }

    /// Its name, as an error or a report prints it.
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Named => "named",
            Self::Glob => "glob",
        }
    }
}

impl fmt::Display for UseTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for UseTag {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for UseTag {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("UseTag"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Named"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("Glob"),
        blaze_format::Part::U64(1),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no use form")
    }
}

/// [`ExternTarget`]'s byte in a record.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub(crate) enum ExternTargetTag {
    Dep = 0,
    SelfCrate = 1,
}

impl ExternTargetTag {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub(crate) const ALL: [Self; 2] = [Self::Dep, Self::SelfCrate];

    /// The value whose byte is `byte`, if any.
    pub(crate) const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Dep),
            1 => Some(Self::SelfCrate),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub(crate) const fn byte(self) -> u8 {
        match self {
            Self::Dep => 0,
            Self::SelfCrate => 1,
        }
    }

    /// Its name, as an error or a report prints it.
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Dep => "dependency",
            Self::SelfCrate => "self",
        }
    }
}

impl fmt::Display for ExternTargetTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for ExternTargetTag {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for ExternTargetTag {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("ExternTargetTag"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Dep"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("SelfCrate"),
        blaze_format::Part::U64(1),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no extern crate target")
    }
}

blaze_format::record! {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) struct ItemRow: 1 {
        pub(crate) name: Text,
        pub(crate) vis_path: u32,
        pub(crate) key: ContentId,
        pub(crate) ns: Namespace,
        pub(crate) kind: DefKindTag,
        pub(crate) shapes: MacroShapes,
        pub(crate) vis: WrittenVisTag,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) struct ModRow: 1 {
        pub(crate) name: Text,
        pub(crate) vis_path: u32,
        pub(crate) pos: u32,
        pub(crate) module: ContentId,
        pub(crate) vis: WrittenVisTag,
        pub(crate) macro_use: bool,
        pub(crate) pad: u16,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) struct UseRow: 1 {
        pub(crate) rename: Text,
        pub(crate) path: u32,
        pub(crate) vis_path: u32,
        pub(crate) pos: u32,
        pub(crate) form: UseTag,
        pub(crate) rename_tag: RenameTag,
        pub(crate) types_only: bool,
        pub(crate) vis: WrittenVisTag,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) struct ExternCrateRow: 3 {
        pub(crate) target: Text,
        pub(crate) rename: Text,
        pub(crate) vis_path: u32,
        pub(crate) pos: u32,
        pub(crate) macro_use_names: Range,
        pub(crate) target_tag: ExternTargetTag,
        pub(crate) rename_tag: RenameTag,
        pub(crate) vis: WrittenVisTag,
        pub(crate) macro_use: MacroUseTag,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) struct RulesRow: 1 {
        pub(crate) name: Text,
        pub(crate) pos: u32,
        pub(crate) def: ContentId,
        pub(crate) export: bool,
        pub(crate) shapes: MacroShapes,
        pub(crate) pad2: u16,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) struct CallRow: 2 {
        pub(crate) path: u32,
        pub(crate) pos: u32,
        pub(crate) item: u32,
        pub(crate) call: ContentId,
        pub(crate) kind: CallShape,
        pub(crate) role: CallRole,
        pub(crate) pad2: u16,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy, Debug)]
    pub(crate) struct ModuleDeclsRoot: 2 {
        pub(crate) module: ContentId,
        pub(crate) krate: ContentId,
        pub(crate) parent: ContentId,
        pub(crate) name: Text,
        pub(crate) items: Slice<ItemRow>,
        pub(crate) mods: Slice<ModRow>,
        pub(crate) uses: Slice<UseRow>,
        pub(crate) externs: Slice<ExternCrateRow>,
        pub(crate) rules: Slice<RulesRow>,
        pub(crate) calls: Slice<CallRow>,
        pub(crate) paths: Slice<PathRow>,
        pub(crate) segments: Slice<Text>,
        pub(crate) macro_use_names: Slice<Text>,
        pub(crate) strings: Slice<u8>,
        pub(crate) has_name: bool,
        pub(crate) no_implicit_prelude: bool,
        pub(crate) pad: u16,
    }
}

type ModuleDeclsRootOffsets = crate::RecordOffsets<
    ModuleDeclsRoot, { blaze_format::declared::Reflected::<ModuleDeclsRoot>::COUNT },
>;

const TABLE: &str = "ModuleDecls";

/// No text: what a row holds where its value has none, so two builders write equal bytes.
pub(crate) const NO_TEXT: Text = Text { at: 0, len: 0 };

/// A written visibility as a row holds it: its byte and its path's row, [`NONE`] for none.
pub(crate) fn vis_row<'id, N: AsRef<str>>(
    cx: &BrandedAlloc<'id, Alloc<'_>>,
    vis: &WrittenVis<Path<'_, N>>,
    paths: &mut PathTable<'id>,
    strings: &mut Strings<'_>,
    table: &'static str,
) -> Result<(WrittenVisTag, u32), BuildError> {
    let (tag, path) = vis.as_ref().split();
    Ok((tag, paths.push_opt(cx, path, strings, table)?))
}

/// Whether a row's visibility names a path exactly when its byte has one.
pub(crate) fn check_vis<T: Record>(
    paths: &Paths<'_>,
    tag: WrittenVisTag,
    index: u32,
    row: &T,
    buffer: &[u8],
) -> Result<(), FormatError> {
    match tag {
        WrittenVisTag::In | WrittenVisTag::WithoutIn => paths.check(index, false, row, buffer),
        WrittenVisTag::Private
        | WrittenVisTag::Pub
        | WrittenVisTag::Crate
        | WrittenVisTag::Super
        | WrittenVisTag::SelfOnly => match index == NONE {
            true => Ok(()),
            false => Err(FormatError::Invalid {
                at: at_of_record(row, buffer),
                what: "a visibility with no path that names one",
            }),
        },
    }
}

/// [`vis_row`] read back.
pub(crate) fn vis_of<'a>(paths: &Paths<'a>, tag: WrittenVisTag, index: u32) -> WrittenVis<PathView<'a>> {
    WrittenVis::join(tag, || paths.get(index))
}

fn text_or_none<N: AsRef<str>>(name: Option<&N>, strings: &mut Strings<'_>) -> Result<Text, BuildError> {
    match name {
        Some(name) => strings.push(name.as_ref(), TABLE),
        None => Ok(NO_TEXT),
    }
}

impl<N: AsRef<str>> DeclsBuilder<'_, N> {
    /// The [`ModuleDecls`] record of `module`, whose place is `info`, in `alloc`.
    pub fn write<'b>(
        &self,
        module: ItemKey,
        info: &ModuleInfo<N>,
        alloc: Alloc<'b>,
    ) -> Result<RecordBytes<'b>, BuildError> {
        BrandedAlloc::scope(alloc, |cx| self.write_record(module, info, cx))
    }

    fn write_record<'b>(
        &self,
        module: ItemKey,
        info: &ModuleInfo<N>,
        cx: &BrandedAlloc<'_, Alloc<'b>>,
    ) -> Result<RecordBytes<'b>, BuildError> {
        let alloc = *cx.alloc();
        let mut strings = Strings::new_in(alloc);
        let mut paths = PathTable::new_in(cx);
        let name = text_or_none(info.name.as_ref(), &mut strings)?;

        let mut items = scoped_vec::<ItemRow>(cx, self.items.len());
        for it in self.items.iter() {
            let name = strings.push(it.name.as_ref(), TABLE)?;
            let (vis, vis_path) = vis_row(cx, &it.vis, &mut paths, &mut strings, TABLE)?;
            let (kind, shapes) = it.def.kind.to_record();
            items.push(cx, ItemRow { name, vis_path, key: it.def.key.0, ns: it.ns, kind, shapes, vis });
        }
        let mut mods = scoped_vec::<ModRow>(cx, self.mods.len());
        for m in self.mods.iter() {
            let name = strings.push(m.name.as_ref(), TABLE)?;
            let (vis, vis_path) = vis_row(cx, &m.vis, &mut paths, &mut strings, TABLE)?;
            mods.push(cx, ModRow { name, vis_path, pos: m.pos, module: m.module.0, vis, macro_use: m.macro_use, pad: 0 });
        }
        let mut uses = scoped_vec::<UseRow>(cx, self.uses.len());
        for u in self.uses.iter() {
            let path = paths.push(cx, &u.path, &mut strings, TABLE)?;
            let (form, rename_tag, rename, types_only) = match u.leaf {
                UseForm::Glob => (UseTag::Glob, RenameTag::Same, NO_TEXT, false),
                UseForm::Named { ref rename, types_only } => {
                    let (tag, name) = rename.as_ref().split();
                    (UseTag::Named, tag, text_or_none(name, &mut strings)?, types_only)
                }
            };
            let (vis, vis_path) = vis_row(cx, &u.vis, &mut paths, &mut strings, TABLE)?;
            uses.push(cx, UseRow { rename, path, vis_path, pos: u.pos, form, rename_tag, types_only, vis });
        }
        let mut externs = scoped_vec::<ExternCrateRow>(cx, self.extern_crates.len());
        let mut macro_use_names = scoped_vec::<Text>(cx, 0);
        for ec in self.extern_crates.iter() {
            let (target_tag, target) = match &ec.target {
                ExternTarget::Dep(name) => (ExternTargetTag::Dep, strings.push(name.as_ref(), TABLE)?),
                ExternTarget::SelfCrate => (ExternTargetTag::SelfCrate, NO_TEXT),
            };
            let (rename_tag, name) = ec.rename.as_ref().split();
            let rename = text_or_none(name, &mut strings)?;
            let (vis, vis_path) = vis_row(cx, &ec.vis, &mut paths, &mut strings, TABLE)?;
            let (macro_use, range) = match &ec.macro_use {
                MacroUse::None => (MacroUseTag::None, Range::new(0, 0)),
                MacroUse::All => (MacroUseTag::All, Range::new(0, 0)),
                MacroUse::Only(names) => {
                    let start = count(macro_use_names.len(), TABLE)?;
                    for name in names.iter() {
                        macro_use_names.push(cx, strings.push(name.as_ref(), TABLE)?);
                    }
                    let end = count(macro_use_names.len(), TABLE)?;
                    (MacroUseTag::Only, Range::new(start, end))
                }
            };
            externs.push(cx, ExternCrateRow {
                target,
                rename,
                vis_path,
                pos: ec.pos,
                macro_use_names: range,
                target_tag,
                rename_tag,
                vis,
                macro_use,
            });
        }
        let mut rules = scoped_vec::<RulesRow>(cx, self.macro_rules.len());
        for mr in self.macro_rules.iter() {
            let name = strings.push(mr.name.as_ref(), TABLE)?;
            rules.push(cx, RulesRow { name, pos: mr.pos, def: mr.def.0, export: mr.export, shapes: mr.shapes, pad2: 0 });
        }
        let mut calls = scoped_vec::<CallRow>(cx, self.calls.len());
        for c in self.calls.iter() {
            let path = paths.push(cx, &c.path, &mut strings, TABLE)?;
            let item = match c.item {
                Some(NONE) => return Err(BuildError::BadIndex { table: "ModuleDecls calls", index: NONE }),
                Some(item) => item,
                None => NONE,
            };
            calls.push(cx, CallRow { path, pos: c.pos, item, call: c.call.0, kind: c.kind, role: c.role, pad2: 0 });
        }

        let mut out = Writer::new(WriterOpts { schema: <ModuleDeclsRoot as Record>::SCHEMA, alloc: alloc, capacity: None });
        let text = Column::push(&mut out, strings.bytes());
        let items = Column::push(&mut out, &items);
        let mods = Column::push(&mut out, &mods);
        let uses = Column::push(&mut out, &uses);
        let externs = Column::push(&mut out, &externs);
        let rules = Column::push(&mut out, &rules);
        let calls = Column::push(&mut out, &calls);
        let path_rows = Column::push(&mut out, &paths.rows);
        let segments = Column::push(&mut out, &paths.segments);
        let macro_use_names = Column::push(&mut out, &macro_use_names);
        finish_with(out, "ModuleDeclsRoot", |at| Ok(ModuleDeclsRoot {
            module: module.0,
            krate: info.krate.0,
            parent: key_word(info.parent),
            name,
            items: items.try_slice(at, const { ModuleDeclsRootOffsets::field("items") })?,
            mods: mods.try_slice(at, const { ModuleDeclsRootOffsets::field("mods") })?,
            uses: uses.try_slice(at, const { ModuleDeclsRootOffsets::field("uses") })?,
            externs: externs.try_slice(at, const { ModuleDeclsRootOffsets::field("externs") })?,
            rules: rules.try_slice(at, const { ModuleDeclsRootOffsets::field("rules") })?,
            calls: calls.try_slice(at, const { ModuleDeclsRootOffsets::field("calls") })?,
            paths: path_rows.try_slice(at, const { ModuleDeclsRootOffsets::field("paths") })?,
            segments: segments.try_slice(at, const { ModuleDeclsRootOffsets::field("segments") })?,
            macro_use_names: macro_use_names.try_slice(at, const { ModuleDeclsRootOffsets::field("macro_use_names") })?,
            strings: text.try_slice(at, const { ModuleDeclsRootOffsets::field("strings") })?,
            has_name: info.name.is_some(),
            no_implicit_prelude: info.no_implicit_prelude,
            pad: 0,
        }))
    }
}

impl<'a> WrittenVis<PathView<'a>> {
    fn into_owned_path<'alloc>(self) -> WrittenVis<Path<'alloc, &'a str>> using alloc: Alloc<'alloc> {
        match self {
            WrittenVis::Private => WrittenVis::Private,
            WrittenVis::Pub => WrittenVis::Pub,
            WrittenVis::Crate => WrittenVis::Crate,
            WrittenVis::Super => WrittenVis::Super,
            WrittenVis::SelfOnly => WrittenVis::SelfOnly,
            WrittenVis::In(path) => WrittenVis::In(path.to_path()),
            WrittenVis::WithoutIn(path) => WrittenVis::WithoutIn(path.to_path()),
        }
    }
}

impl<'alloc, 'a> DeclsBuilder<'alloc, &'a str> {
    /// The working form of a [`ModuleDecls`] record, its names borrowed from the record, in
    /// `alloc`: equal to the builder that wrote it.
    pub fn from(view: &ModuleDeclsView<'a>) -> Self using alloc: Alloc<'alloc> {
        let mut out = LinearGuard::new(DeclsBuilder::new(), |builder| builder.drop_with(alloc));
        let items = view.items();
        out.items.reserve(items.len());
        for it in items {
            out.items.push(DeclaredItem {
                name: it.name, ns: it.ns, def: it.def, vis: it.vis.into_owned_path(),
            });
        }
        let mods = view.mods();
        out.mods.reserve(mods.len());
        for m in mods {
            out.mods.push(ChildModDecl {
                name: m.name,
                module: m.module,
                vis: m.vis.into_owned_path(),
                macro_use: m.macro_use,
                pos: m.pos,
            });
        }
        let uses = view.uses();
        out.uses.reserve(uses.len());
        for u in uses {
            out.uses.push(UseDecl {
                path: u.path.to_path(), leaf: u.leaf, vis: u.vis.into_owned_path(), pos: u.pos,
            });
        }
        let externs = view.extern_crates();
        out.extern_crates.reserve(externs.len());
        for ec in externs {
            out.extern_crates.push(ExternCrateDecl {
                target: ec.target,
                rename: ec.rename,
                vis: ec.vis.into_owned_path(),
                macro_use: match ec.macro_use {
                    MacroUse::None => MacroUse::None,
                    MacroUse::All => MacroUse::All,
                    MacroUse::Only(list) => MacroUse::Only(NameList::from_iter_in(list.iter(), alloc)),
                },
                pos: ec.pos,
            });
        }
        out.macro_rules.extend_from_iter(view.macro_rules());
        let calls = view.calls();
        out.calls.reserve(calls.len());
        for c in calls {
            out.calls.push(MacroCallDecl {
                call: c.call,
                path: c.path.to_path(),
                kind: c.kind,
                pos: c.pos,
                item: c.item,
                role: c.role,
            });
        }
        LinearGuard::dismiss(out)
    }
}

/// A [`ModuleDecls`] record read in place.
#[derive(Clone, Copy, Debug)]
pub struct ModuleDeclsView<'a> {
    module: ItemKey,
    info: ModuleInfo<&'a str>,
    items: &'a [ItemRow],
    mods: &'a [ModRow],
    uses: &'a [UseRow],
    externs: &'a [ExternCrateRow],
    rules: &'a [RulesRow],
    calls: &'a [CallRow],
    paths: Paths<'a>,
    macro_use_names: &'a [Text],
    strings: &'a str,
}

impl<'a> ModuleDeclsView<'a> {
    /// The record in `buffer`, checked once: its layout, every name, every path a row names.
    pub fn read(buffer: &'a [u8]) -> Result<ModuleDeclsView<'a>, FormatError> {
        let root = blaze_format::open::<ModuleDeclsRoot>(buffer)?;
        let strings = root.strings.as_str(buffer)?;
        let paths = Paths::read(root.paths.follow(buffer)?, root.segments.follow(buffer)?, strings, buffer)?;
        let macro_use_names = root.macro_use_names.follow(buffer)?;
        for text in macro_use_names {
            check_text(strings, *text, text, buffer)?;
        }
        check_text(strings, root.name, blaze_format::Verified::get(root), buffer)?;
        let items = root.items.follow(buffer)?;
        for row in items {
            check_text(strings, row.name, row, buffer)?;
            check_vis(&paths, row.vis, row.vis_path, row, buffer)?;
        }
        let mods = root.mods.follow(buffer)?;
        for row in mods {
            check_text(strings, row.name, row, buffer)?;
            check_vis(&paths, row.vis, row.vis_path, row, buffer)?;
        }
        let uses = root.uses.follow(buffer)?;
        for row in uses {
            check_text(strings, row.rename, row, buffer)?;
            paths.check(row.path, false, row, buffer)?;
            check_vis(&paths, row.vis, row.vis_path, row, buffer)?;
        }
        let externs = root.externs.follow(buffer)?;
        for row in externs {
            check_text(strings, row.target, row, buffer)?;
            check_text(strings, row.rename, row, buffer)?;
            check_vis(&paths, row.vis, row.vis_path, row, buffer)?;
            let range = row.macro_use_names;
            let valid = match row.macro_use {
                MacroUseTag::Only => range.start <= range.end && wide(range.end) <= macro_use_names.len(),
                MacroUseTag::None | MacroUseTag::All => range.start == 0 && range.end == 0,
            };
            if !valid {
                return Err(FormatError::Invalid {
                    at: at_of_record(row, buffer),
                    what: "an extern crate macro_use allowlist range past its record's names",
                });
            }
        }
        let rules = root.rules.follow(buffer)?;
        for row in rules {
            check_text(strings, row.name, row, buffer)?;
        }
        let calls = root.calls.follow(buffer)?;
        for row in calls {
            paths.check(row.path, false, row, buffer)?;
        }
        Ok(ModuleDeclsView {
            module: ItemKey(root.module),
            info: ModuleInfo {
                krate: CrateItemKey(root.krate),
                parent: key_of_word(root.parent),
                name: root.has_name.then(|| text_of(strings, root.name)),
                no_implicit_prelude: root.no_implicit_prelude,
            },
            items,
            mods,
            uses,
            externs,
            rules,
            calls,
            paths,
            macro_use_names,
            strings,
        })
    }

    pub fn module(&self) -> ItemKey {
        self.module
    }

    /// The module's place in its crate.
    pub fn info(&self) -> ModuleInfo<&'a str> {
        self.info
    }

    /// The items declared, in source order.
    pub fn items(&self) -> impl ExactSizeIterator<Item = DeclaredItem<&'a str, PathView<'a>>> + 'a {
        let (strings, paths) = (self.strings, self.paths);
        self.items.iter().map(move |row| DeclaredItem {
            name: text_of(strings, row.name),
            ns: row.ns,
            def: Def { key: ItemKey(row.key), kind: DefKind::from_record(row.kind, row.shapes) },
            vis: vis_of(&paths, row.vis, row.vis_path),
        })
    }

    /// The `mod` children, in source order.
    pub fn mods(&self) -> impl ExactSizeIterator<Item = ChildModDecl<&'a str, PathView<'a>>> + 'a {
        let (strings, paths) = (self.strings, self.paths);
        self.mods.iter().map(move |row| ChildModDecl {
            name: text_of(strings, row.name),
            module: ItemKey(row.module),
            vis: vis_of(&paths, row.vis, row.vis_path),
            macro_use: row.macro_use,
            pos: row.pos,
        })
    }

    /// The `use` leaves, in source order: a leaf's index here is its `UseSite::index`.
    pub fn uses(&self) -> impl ExactSizeIterator<Item = UseDecl<&'a str, PathView<'a>>> + 'a {
        let (strings, paths) = (self.strings, self.paths);
        self.uses.iter().map(move |row| UseDecl {
            path: paths.get(row.path),
            leaf: match row.form {
                UseTag::Glob => UseForm::Glob,
                UseTag::Named => UseForm::Named {
                    rename: Rename::join(row.rename_tag, || text_of(strings, row.rename)),
                    types_only: row.types_only,
                },
            },
            vis: vis_of(&paths, row.vis, row.vis_path),
            pos: row.pos,
        })
    }

    /// The `extern crate` items, in source order.
    pub fn extern_crates(&self) -> impl ExactSizeIterator<Item = ExternCrateDecl<&'a str, PathView<'a>, NameListView<'a>>> + 'a {
        let (strings, paths, macro_use_names) = (self.strings, self.paths, self.macro_use_names);
        self.externs.iter().map(move |row| ExternCrateDecl {
            target: match row.target_tag {
                ExternTargetTag::Dep => ExternTarget::Dep(text_of(strings, row.target)),
                ExternTargetTag::SelfCrate => ExternTarget::SelfCrate,
            },
            rename: Rename::join(row.rename_tag, || text_of(strings, row.rename)),
            vis: vis_of(&paths, row.vis, row.vis_path),
            macro_use: match row.macro_use {
                MacroUseTag::None => MacroUse::None,
                MacroUseTag::All => MacroUse::All,
                MacroUseTag::Only => {
                    let slice = macro_use_names.get(row.macro_use_names.to_usize()).unwrap_or(&[]);
                    MacroUse::Only(NameListView::new(slice, strings))
                }
            },
            pos: row.pos,
        })
    }

    /// The `macro_rules!` definitions, in source order.
    pub fn macro_rules(&self) -> impl ExactSizeIterator<Item = MacroRulesDecl<&'a str>> + 'a {
        let strings = self.strings;
        self.rules.iter().map(move |row| MacroRulesDecl {
            name: text_of(strings, row.name),
            def: ItemKey(row.def),
            pos: row.pos,
            export: row.export,
            shapes: row.shapes,
        })
    }

    /// The item-position macro calls, in source order.
    pub fn calls(&self) -> impl ExactSizeIterator<Item = MacroCallDecl<PathView<'a>>> + 'a {
        let paths = self.paths;
        self.calls.iter().map(move |row| MacroCallDecl {
            call: ItemKey(row.call),
            path: paths.get(row.path),
            kind: row.kind,
            pos: row.pos,
            item: (row.item != NONE).then_some(row.item),
            role: row.role,
        })
    }
}
