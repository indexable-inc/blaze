//! [`ModuleScope`]: a module's resolved scope, read per name (docs/plan/design/bottom.md,
//! "Name resolution without resolving a crate"); and [`ScopeBuilder`], the same scope as a
//! working form, which a name resolver fills and [`ScopeBuilder::write`] writes.
//!
//! It is found by its own `ModuleDecls` and is valid by its read list (read-addressed), never
//! keyed by the scopes it imports from. A reader asks one `(namespace, name)` ([`ScopeView::get`])
//! or the module's glob edges ([`ScopeView::globs`], read with [`globs_digest`]), and its read
//! list holds exactly that, so an item added to a module moves no reader that did not ask for
//! its name. The read list itself is the store's, not this record's.
//!
//! The record holds everything the working form does, so [`ScopeBuilder::from`] reads back an
//! equal scope: the module's own bindings with their origin, depth and state, its glob edges
//! (a name reached through a glob is found at lookup, never copied), the errors of user code, the
//! module's `macro_rules!` sequence and its children's marks in it, the `use .. as _` traits
//! and the macro-expanded `#[macro_export]`s. Nothing of how it was solved is in it (a cycle's
//! members are solved together, and which modules that was depends on the schedule): two
//! builders of one module write equal bytes whatever their order.

use core::fmt;
use core::mem::{align_of, size_of};

use blaze_format::zero_copy::align_up;
use blaze_format::{ALIGN, FormatError, HEADER_LEN, Record, Slice, Writer};
use blaze_id::{ContentId, CrateItemKey, ItemKey, Portable};
use blaze_own::cap::{BrandedVecIdx, Vec};
use blaze_own::{Alloc, BrandedAlloc, DropWith, Int, LinearGuard};

use crate::scratch::{scoped_vec, scratch_map};

use crate::column::{
    Column, NONE, RecordBytes, Strings, Text, at_of_record, check_increasing, check_text,
    finish_with, key_of_word, key_word, text_of,
};
use crate::error::BuildError;
use crate::kind::{
    AmbiguityKind, Binding, BindingState, Def, DefKind, DefKindTag, MacroShapes, Namespace, Origin,
    ScopeEntry, StateTag, Visibility, VisibilityTag, check_byte_enum,
};
use crate::module_decls::NO_TEXT;
use crate::path::{Path, PathRow, PathTable, PathView, Paths};

mod in_place;
pub use in_place::Globs;

/// One `macro_rules!` of a textual scope, in source order (later shadows earlier).
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct TextualDef<N> {
    pub name: N,
    pub def: ItemKey,
    /// Expansion depth it was defined at (0 in source).
    pub expansion: u16,
    /// The call shapes its arms are written for.
    pub shapes: MacroShapes,
}

/// Where a child module's `mod` line falls in its parent's textual sequence: the child's
/// textual entry is the parent's entry followed by the first `len` defs of
/// [`ScopeBuilder::textual`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct TextualMark {
    pub child: ItemKey,
    pub len: u32,
}

/// A resolved `use path::*;` of a scope: the module or enum it imports from, the visibility of
/// what it imports (the narrower of this and each name's own), and how deep in macro
/// expansions it was written. A name reached through it is found at lookup, never copied
/// (docs/plan/design/bottom.md, "Globs are edges, not copies").
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct GlobEdge {
    pub source: Def,
    pub vis: Visibility,
    pub expansion: u16,
}

/// A `use path as _;` that resolved: it binds no name, and brings its target (a trait) into
/// scope for method resolution.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct AnonImport {
    pub site: UseSite,
    pub def: Def,
    pub vis: Visibility,
}

/// A `use` item, named by the fragment it is written in (`None` for the module's own text, or
/// the macro call whose expansion wrote it) and its index among that fragment's `use`s.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct UseSite {
    pub expansion: Option<ItemKey>,
    pub index: u32,
}

/// Where an early resolution was made: an import or a macro call.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Site {
    Import(UseSite),
    Call(ItemKey),
}

/// Why a path segment did not resolve.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Unresolved {
    /// No binding of the name in any scope searched.
    NotFound,
    /// A binding exists and the importing module may not name it.
    Private,
    /// The segment before names something that is not a module or an enum.
    NotAModule,
    /// `super` above the crate root.
    NoParent,
    /// `$crate` of a crate that is not a dependency.
    NoCrate,
    /// The binding is ambiguous.
    Ambiguous(AmbiguityKind),
    /// A macro of the wrong call shape (a function-like macro used as an attribute, ...).
    WrongMacroKind,
    /// An attribute macro written after a derive on an item takes the item, and a `#[derive]`
    /// is written after the attribute on the same item: rustc runs that derive only on the
    /// macro's output; blaze sends it on the item as written (its helpers are in scope for the
    /// attributes before it), so it would run twice. Refused by name instead (attr-bang-kind-2,
    /// rule 3): move the `#[derive]` before the attribute macro, or into its output. The error's
    /// path is the attribute macro's, its place the item's.
    /// Only the `AttrOrder::DerivesAtOnce` control reaches this refusal.
    DeriveAfterAttrMacro,
}

/// [`Unresolved`]'s byte in a record; an ambiguity's kind is a field beside it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub(crate) enum UnresolvedTag {
    NotFound = 0,
    Private = 1,
    NotAModule = 2,
    NoParent = 3,
    NoCrate = 4,
    Ambiguous = 6,
    WrongMacroKind = 7,
    DeriveAfterAttrMacro = 8,
}

impl UnresolvedTag {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub(crate) const ALL: [Self; 8] = [
        Self::NotFound,
        Self::Private,
        Self::NotAModule,
        Self::NoParent,
        Self::NoCrate,
        Self::Ambiguous,
        Self::WrongMacroKind,
        Self::DeriveAfterAttrMacro,
    ];

    /// The value whose byte is `byte`, if any.
    pub(crate) const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::NotFound),
            1 => Some(Self::Private),
            2 => Some(Self::NotAModule),
            3 => Some(Self::NoParent),
            4 => Some(Self::NoCrate),
            6 => Some(Self::Ambiguous),
            7 => Some(Self::WrongMacroKind),
            8 => Some(Self::DeriveAfterAttrMacro),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub(crate) const fn byte(self) -> u8 {
        match self {
            Self::NotFound => 0,
            Self::Private => 1,
            Self::NotAModule => 2,
            Self::NoParent => 3,
            Self::NoCrate => 4,
            Self::Ambiguous => 6,
            Self::WrongMacroKind => 7,
            Self::DeriveAfterAttrMacro => 8,
        }
    }

    /// Its name, as an error or a report prints it.
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::NotFound => "not found",
            Self::Private => "private",
            Self::NotAModule => "not a module",
            Self::NoParent => "no parent",
            Self::NoCrate => "no crate",
            Self::Ambiguous => "ambiguous",
            Self::WrongMacroKind => "wrong macro kind",
            Self::DeriveAfterAttrMacro => "derive after attribute macro",
        }
    }
}

impl fmt::Display for UnresolvedTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for UnresolvedTag {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for UnresolvedTag {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("UnresolvedTag"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("NotFound"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("Private"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("NotAModule"),
        blaze_format::Part::U64(2),
        blaze_format::Part::Str("NoParent"),
        blaze_format::Part::U64(3),
        blaze_format::Part::Str("NoCrate"),
        blaze_format::Part::U64(4),
        blaze_format::Part::Str("Ambiguous"),
        blaze_format::Part::U64(6),
        blaze_format::Part::Str("WrongMacroKind"),
        blaze_format::Part::U64(7),
        blaze_format::Part::Str("DeriveAfterAttrMacro"),
        blaze_format::Part::U64(8),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no unresolved reason")
    }
}

impl Unresolved {
    /// The reason from its two record bytes (a finding of an `Imports` record); `None` for a
    /// byte that is no reason or no ambiguity kind.
    pub(crate) fn from_record_bytes(tag: u8, kind: u8) -> Option<Unresolved> {
        Some(Unresolved::from_record(UnresolvedTag::from_byte(tag)?, AmbiguityKind::from_byte(kind)?))
    }

    pub(crate) fn to_record(self) -> (UnresolvedTag, AmbiguityKind) {
        let none = AmbiguityKind::GlobVsGlob;
        match self {
            Unresolved::NotFound => (UnresolvedTag::NotFound, none),
            Unresolved::Private => (UnresolvedTag::Private, none),
            Unresolved::NotAModule => (UnresolvedTag::NotAModule, none),
            Unresolved::NoParent => (UnresolvedTag::NoParent, none),
            Unresolved::NoCrate => (UnresolvedTag::NoCrate, none),
            Unresolved::Ambiguous(kind) => (UnresolvedTag::Ambiguous, kind),
            Unresolved::WrongMacroKind => (UnresolvedTag::WrongMacroKind, none),
            Unresolved::DeriveAfterAttrMacro => (UnresolvedTag::DeriveAfterAttrMacro, none),
        }
    }

    fn from_record(tag: UnresolvedTag, kind: AmbiguityKind) -> Unresolved {
        match tag {
            UnresolvedTag::NotFound => Unresolved::NotFound,
            UnresolvedTag::Private => Unresolved::Private,
            UnresolvedTag::NotAModule => Unresolved::NotAModule,
            UnresolvedTag::NoParent => Unresolved::NoParent,
            UnresolvedTag::NoCrate => Unresolved::NoCrate,
            UnresolvedTag::Ambiguous => Unresolved::Ambiguous(kind),
            UnresolvedTag::WrongMacroKind => Unresolved::WrongMacroKind,
            UnresolvedTag::DeriveAfterAttrMacro => Unresolved::DeriveAfterAttrMacro,
        }
    }
}

/// Why a macro call's expansion was refused: what [`ScopeError::Refused`] holds, and what a
/// path that looks a name up behind it answers (blaze-scope `names::Why::Refused`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum RefusedWhy {
    /// `env!("OUT_DIR")` of a package whose build script's outputs are missing: cargo sets
    /// `OUT_DIR` for a package with a build script ("the folder in which all output and
    /// intermediate artifacts should be placed", the cargo book), and no outputs record is
    /// joined, so the script has not run here. The error's name is `OUT_DIR`.
    BuildScriptOutputs,
    /// An `env!` (or `option_env!`) of a variable this build could not answer; the error's name
    /// is the variable.
    UnknownEnv,
    /// Any other refusal (a definition not held, a lex error, a proc macro's failure); the
    /// error's name is the macro's path as written, the crate's notes hold the whole reason.
    Expansion,
}

impl RefusedWhy {
    /// What a name behind such a call is, in words.
    pub fn text(self) -> &'static str {
        match self {
            RefusedWhy::BuildScriptOutputs => {
                "unknown: a macro call that could write it was refused: `env!(\"OUT_DIR\")` of a package whose build script's outputs are missing (the build script has not run)"
            }
            RefusedWhy::UnknownEnv => "unknown: a macro call that could write it was refused: an `env!` of a variable this build could not answer",
            RefusedWhy::Expansion => "unknown: a macro call that could write it was refused (the crate's notes say why)",
        }
    }
}

/// An error of user code, kept in the scope as a value (a resolver never panics on one). `P`
/// is a path: [`Path`] in a working form, [`PathView`] read from a record.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ScopeError<N, P> {
    /// A `use` did not resolve: its path, the index of the segment that failed, and why.
    Import { site: UseSite, path: P, segment: u32, why: Unresolved },
    /// A macro call's path did not resolve.
    Macro { call: ItemKey, path: P, segment: u32, why: Unresolved },
    /// An `extern crate` of a crate that is no dependency.
    ExternCrate { name: N },
    /// A `pub(in path)` whose path is not an ancestor of the module.
    RestrictedNotAncestor { path: P },
    /// Two different non-glob bindings of one name (rustc E0252, E0254, E0255, E0428).
    Duplicate { ns: Namespace, name: N, first: Def, second: Def },
    /// A `use` re-exports a binding wider than the binding itself is visible (E0364, E0365).
    WiderReexport { site: UseSite, ns: Namespace, name: N, def: Def },
    /// An early resolution (an import's or a macro path's first segment) that the final scope
    /// makes ambiguous.
    Ambiguous { site: Site, ns: Namespace, name: N, kind: AmbiguityKind, first: Def, second: Def },
    /// An early resolution that the final scope resolves to another target, with no rustc
    /// ambiguity kind to name it.
    Inconsistent { site: Site, ns: Namespace, name: N, early: Def, last: Def },
    /// A macro call nested deeper than the recursion limit.
    RecursionLimit { call: ItemKey },
    /// A macro call of the module whose expansion was refused: what it might have written is
    /// unknown, never absent. `name`: the variable for an `env!` refusal, else the macro's path.
    Refused { call: ItemKey, name: N, why: RefusedWhy },
}

impl<'a> ScopeError<&'a str, PathView<'a>> {
    fn into_owned_path<'alloc>(self) -> ScopeError<&'a str, Path<'alloc, &'a str>> using alloc: Alloc<'alloc> {
        use ScopeError as E;
        match self {
            E::Import { site, path, segment, why } => E::Import { site, path: path.to_path(), segment, why },
            E::Macro { call, path, segment, why } => E::Macro { call, path: path.to_path(), segment, why },
            E::ExternCrate { name } => E::ExternCrate { name },
            E::RestrictedNotAncestor { path } => E::RestrictedNotAncestor { path: path.to_path() },
            E::Duplicate { ns, name, first, second } => E::Duplicate { ns, name, first, second },
            E::WiderReexport { site, ns, name, def } => E::WiderReexport { site, ns, name, def },
            E::Ambiguous { site, ns, name, kind, first, second } => E::Ambiguous { site, ns, name, kind, first, second },
            E::Inconsistent { site, ns, name, early, last } => E::Inconsistent { site, ns, name, early, last },
            E::RecursionLimit { call } => E::RecursionLimit { call },
            E::Refused { call, name, why } => E::Refused { call, name, why },
        }
    }
}

/// A module's scope as a working form: what a resolver writes, and what a [`ModuleScope`]
/// record holds (docs/plan/design/bottom.md).
///
/// `bindings` is sorted by namespace then name, one entry per pair; `marks` by child. `errors`
/// is in the order the module's text and expansions are written in.
/// Grow and release the outer columns with one allocator. Error paths retain
/// their own grants.
#[blaze::linear]
#[derive(PartialEq, Debug)]
pub struct ScopeBuilder<'alloc, N> {
    pub module: ItemKey,
    /// The module's own bindings: no name reached through a glob is here.
    pub bindings: Vec<ScopeEntry<N>>,
    /// The module's glob edges, sorted by source, one per source.
    pub globs: Vec<GlobEdge>,
    pub errors: Vec<ScopeError<N, Path<'alloc, N>>>,
    /// The `macro_rules!` defined in this module and in its `#[macro_use]` children, in the
    /// order they are visible: what a `#[macro_use]` on this module carries out to the parent
    /// (its `TextualOut`), and, by [`ScopeBuilder::marks`], each child's textual entry.
    pub textual: Vec<TextualDef<N>>,
    /// For each `mod` child (sorted by child key), where its `mod` line falls in `textual`.
    pub marks: Vec<TextualMark>,
    /// The `use .. as _` imports, in the module's tree order: the traits they bring into scope.
    /// (A glob does not carry them on yet.)
    pub traits: Vec<AnonImport>,
    /// The `#[macro_export]` `macro_rules!` a macro expansion of this module wrote, in tree
    /// order. They are bindings of the crate root for other crates: the writer of the crate's
    /// records adds them to the root's answers once every module of the crate is done. In
    /// their own crate they are not reachable by path (rustc refuses that too).
    pub macro_exports: Vec<TextualDef<N>>,
}

impl<N> DropWith<Alloc<'_>> for ScopeBuilder<'_, N> {
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self { module: _module, bindings, globs, errors, textual, marks, traits, macro_exports } = self;
        bindings.drop_with(alloc);
        globs.drop_with(alloc);
        errors.drop_with(alloc);
        textual.drop_with(alloc);
        marks.drop_with(alloc);
        traits.drop_with(alloc);
        macro_exports.drop_with(alloc);
    }
}

impl<N> ScopeBuilder<'_, N> {
    /// The empty scope of `module`.
    pub fn new(module: ItemKey) -> Self {
        ScopeBuilder {
            module,
            bindings: Vec::new(),
            errors: Vec::new(),
            textual: Vec::new(),
            marks: Vec::new(),
            globs: Vec::new(),
            traits: Vec::new(),
            macro_exports: Vec::new(),
        }
    }
}

impl<N: Ord + Copy> ScopeBuilder<'_, N> {
    /// The binding of `name` in `ns`, by one binary search.
    pub fn get(&self, ns: Namespace, name: N) -> Option<&Binding> {
        self.bindings
            .binary_search_by(|e| (e.ns, e.name).cmp(&(ns, name)))
            .ok()
            .map(|at| &self.bindings[at].binding)
    }

    /// The glob edges, by source.
    pub fn globs(&self) -> &[GlobEdge] {
        &self.globs
    }

    /// The textual mark of `child`, if it is a child of this module.
    pub fn mark(&self, child: ItemKey) -> Option<u32> {
        self.marks.binary_search_by(|m| m.child.cmp(&child)).ok().map(|at| self.marks[at].len)
    }
}

impl<N, P> ScopeError<N, P> {
    /// Its path, if it has one.
    pub fn path(&self) -> Option<&P> {
        match self {
            ScopeError::Import { path, .. }
            | ScopeError::Macro { path, .. }
            | ScopeError::RestrictedNotAncestor { path } => Some(path),
            ScopeError::ExternCrate { .. }
            | ScopeError::Duplicate { .. }
            | ScopeError::WiderReexport { .. }
            | ScopeError::Ambiguous { .. }
            | ScopeError::Inconsistent { .. }
            | ScopeError::RecursionLimit { .. }
            | ScopeError::Refused { .. } => None,
        }
    }
}

/// [`ScopeError`]'s byte in a record.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub(crate) enum ErrorTag {
    Import = 0,
    Macro = 1,
    ExternCrate = 2,
    RestrictedNotAncestor = 3,
    Duplicate = 4,
    WiderReexport = 5,
    Ambiguous = 6,
    Inconsistent = 7,
    RecursionLimit = 8,
    RefusedScript = 9,
    RefusedEnv = 10,
    RefusedExpansion = 11,
}

impl ErrorTag {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub(crate) const ALL: [Self; 12] = [
        Self::Import,
        Self::Macro,
        Self::ExternCrate,
        Self::RestrictedNotAncestor,
        Self::Duplicate,
        Self::WiderReexport,
        Self::Ambiguous,
        Self::Inconsistent,
        Self::RecursionLimit,
        Self::RefusedScript,
        Self::RefusedEnv,
        Self::RefusedExpansion,
    ];

    /// The value whose byte is `byte`, if any.
    pub(crate) const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Import),
            1 => Some(Self::Macro),
            2 => Some(Self::ExternCrate),
            3 => Some(Self::RestrictedNotAncestor),
            4 => Some(Self::Duplicate),
            5 => Some(Self::WiderReexport),
            6 => Some(Self::Ambiguous),
            7 => Some(Self::Inconsistent),
            8 => Some(Self::RecursionLimit),
            9 => Some(Self::RefusedScript),
            10 => Some(Self::RefusedEnv),
            11 => Some(Self::RefusedExpansion),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub(crate) const fn byte(self) -> u8 {
        match self {
            Self::Import => 0,
            Self::Macro => 1,
            Self::ExternCrate => 2,
            Self::RestrictedNotAncestor => 3,
            Self::Duplicate => 4,
            Self::WiderReexport => 5,
            Self::Ambiguous => 6,
            Self::Inconsistent => 7,
            Self::RecursionLimit => 8,
            Self::RefusedScript => 9,
            Self::RefusedEnv => 10,
            Self::RefusedExpansion => 11,
        }
    }

    /// Its name, as an error or a report prints it.
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Import => "import",
            Self::Macro => "macro",
            Self::ExternCrate => "extern crate",
            Self::RestrictedNotAncestor => "restricted to no ancestor",
            Self::Duplicate => "duplicate",
            Self::WiderReexport => "wider re-export",
            Self::Ambiguous => "ambiguous",
            Self::Inconsistent => "inconsistent",
            Self::RecursionLimit => "recursion limit",
            Self::RefusedScript => "refused: build script outputs",
            Self::RefusedEnv => "refused: unknown env",
            Self::RefusedExpansion => "refused expansion",
        }
    }
}

impl fmt::Display for ErrorTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for ErrorTag {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for ErrorTag {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("ErrorTag"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Import"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("Macro"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("ExternCrate"),
        blaze_format::Part::U64(2),
        blaze_format::Part::Str("RestrictedNotAncestor"),
        blaze_format::Part::U64(3),
        blaze_format::Part::Str("Duplicate"),
        blaze_format::Part::U64(4),
        blaze_format::Part::Str("WiderReexport"),
        blaze_format::Part::U64(5),
        blaze_format::Part::Str("Ambiguous"),
        blaze_format::Part::U64(6),
        blaze_format::Part::Str("Inconsistent"),
        blaze_format::Part::U64(7),
        blaze_format::Part::Str("RecursionLimit"),
        blaze_format::Part::U64(8),
        blaze_format::Part::Str("RefusedScript"),
        blaze_format::Part::U64(9),
        blaze_format::Part::Str("RefusedEnv"),
        blaze_format::Part::U64(10),
        blaze_format::Part::Str("RefusedExpansion"),
        blaze_format::Part::U64(11),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no scope error")
    }
}

/// [`Site`]'s byte in a record, `None` for an error made at no site.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub(crate) enum SiteTag {
    None = 0,
    Import = 1,
    Call = 2,
}

impl SiteTag {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub(crate) const ALL: [Self; 3] = [Self::None, Self::Import, Self::Call];

    /// The value whose byte is `byte`, if any.
    pub(crate) const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::None),
            1 => Some(Self::Import),
            2 => Some(Self::Call),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub(crate) const fn byte(self) -> u8 {
        match self {
            Self::None => 0,
            Self::Import => 1,
            Self::Call => 2,
        }
    }

    /// Its name, as an error or a report prints it.
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::Import => "import",
            Self::Call => "call",
        }
    }
}

impl fmt::Display for SiteTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for SiteTag {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for SiteTag {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("SiteTag"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("None"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("Import"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Call"),
        blaze_format::Part::U64(2),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no resolution site")
    }
}

/// Sentinel `vis_key` table index for `Visibility::Public` (and any visibility with no key).
pub(crate) const NO_VIS_KEY: u16 = u16::MAX;

blaze_format::record! {
    /// Form 2: `vis_key` is a `u16` index into `ModuleScopeRoot::vis_keys` (`NO_VIS_KEY` for
    /// public), shrinking each binding row from 84 to 52 bytes (-38%).
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) struct BindingRow: 2 {
        pub(crate) name: Text,
        pub(crate) def: ContentId,
        pub(crate) expansion: u16,
        pub(crate) vis_key: u16,
        pub(crate) ns: Namespace,
        pub(crate) origin: Origin,
        pub(crate) def_kind: DefKindTag,
        pub(crate) shape: MacroShapes,
        pub(crate) vis: VisibilityTag,
        pub(crate) state: StateTag,
        pub(crate) ambiguity: AmbiguityKind,
        pub(crate) pad: u8,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) struct ErrorRow: 2 {
        pub(crate) name: Text,
        pub(crate) path: u32,
        pub(crate) segment: u32,
        pub(crate) site_index: u32,
        pub(crate) pad: u16,
        pub(crate) site_key: ContentId,
        pub(crate) first: ContentId,
        pub(crate) second: ContentId,
        pub(crate) tag: ErrorTag,
        pub(crate) site: SiteTag,
        pub(crate) ns: Namespace,
        pub(crate) why: UnresolvedTag,
        pub(crate) ambiguity: AmbiguityKind,
        pub(crate) first_kind: DefKindTag,
        pub(crate) first_shape: MacroShapes,
        pub(crate) second_kind: DefKindTag,
        pub(crate) second_shape: MacroShapes,
        pub(crate) pad2: u8,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) struct TextualRow: 1 {
        pub(crate) name: Text,
        pub(crate) def: ContentId,
        pub(crate) expansion: u16,
        pub(crate) shapes: MacroShapes,
        pub(crate) pad: u8,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) struct MarkRow: 1 {
        pub(crate) len: u32,
        pub(crate) child: ContentId,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) struct TraitRow: 2 {
        pub(crate) index: u32,
        pub(crate) expansion: ContentId,
        pub(crate) def: ContentId,
        pub(crate) vis_key: u16,
        pub(crate) def_kind: DefKindTag,
        pub(crate) shape: MacroShapes,
        pub(crate) vis: VisibilityTag,
        pub(crate) pad0: u8,
        pub(crate) pad1: u16,
    }
}

blaze_format::record! {
    /// One glob edge: the module or enum a `use ..::*` of the scope imports from.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) struct GlobRow: 2 {
        pub(crate) source: ContentId,
        pub(crate) expansion: u16,
        pub(crate) vis_key: u16,
        pub(crate) def_kind: DefKindTag,
        pub(crate) shape: MacroShapes,
        pub(crate) vis: VisibilityTag,
        pub(crate) pad: u8,
    }
}

blaze_format::record! {
    /// Form 4: adds `vis_keys` dictionary so restricted visibility keys are stored once per
    /// distinct module per scope instead of 32 zero/repeated bytes on every binding/glob/trait row.
    #[derive(Clone, Copy, Debug)]
    pub(crate) struct ModuleScopeRoot: 4 {
        pub(crate) module: ContentId,
        pub(crate) bindings: Slice<BindingRow>,
        pub(crate) globs: Slice<GlobRow>,
        pub(crate) errors: Slice<ErrorRow>,
        pub(crate) textual: Slice<TextualRow>,
        pub(crate) marks: Slice<MarkRow>,
        pub(crate) traits: Slice<TraitRow>,
        pub(crate) macro_exports: Slice<TextualRow>,
        pub(crate) paths: Slice<PathRow>,
        pub(crate) segments: Slice<Text>,
        pub(crate) strings: Slice<u8>,
        pub(crate) vis_keys: Slice<ContentId>,
    }
}

type ModuleScopeRootOffsets = crate::RecordOffsets<
    ModuleScopeRoot, { blaze_format::declared::Reflected::<ModuleScopeRoot>::COUNT },
>;

const TABLE: &str = "ModuleScope";
const ZERO: ContentId = ContentId([0; 32]);

/// A def where a row has none: so two builders write equal bytes.
fn def_parts(def: Option<Def>) -> (ContentId, DefKindTag, MacroShapes) {
    match def {
        Some(def) => {
            let (kind, shape) = def.kind.to_record();
            (def.key.0, kind, shape)
        }
        None => (ZERO, DefKindTag::Other, MacroShapes::FN_LIKE),
    }
}

fn def_of(key: ContentId, kind: DefKindTag, shape: MacroShapes) -> Def {
    Def { key: ItemKey(key), kind: DefKind::from_record(kind, shape) }
}

fn site_parts(site: Option<Site>) -> (SiteTag, ContentId, u32) {
    match site {
        None => (SiteTag::None, ZERO, 0),
        Some(Site::Import(site)) => (SiteTag::Import, key_word(site.expansion), site.index),
        Some(Site::Call(call)) => (SiteTag::Call, call.0, 0),
    }
}

fn use_site_of(row: &ErrorRow) -> UseSite {
    UseSite { expansion: key_of_word(row.site_key), index: row.site_index }
}

/// The domain of a `Globs` digest.
pub const GLOBS_DOMAIN: &str = "blaze surface globs 2";

/// The digest of a module's glob edges (in order), its crate and its chain of modules from
/// itself up to its crate's root: everything a lookup through its edges reads of it besides
/// its names. A finished scope holds no undetermined binding, so there is none to digest.
pub fn globs_digest(edges: &[GlobEdge], krate: CrateItemKey, chain: &[ItemKey], alloc: Alloc<'_>) -> ContentId {
    BrandedAlloc::scope(alloc, |cx| {
        let mut bytes = scoped_vec::<u8>(cx, 0);
        for e in edges {
            let (kind, shape) = e.source.kind.to_record();
            let (vis, vis_key) = e.vis.to_record();
            bytes.extend_from_slice(cx, &e.source.key.0.0);
            bytes.extend_from_slice(cx, &[kind.byte(), shape.byte(), vis.byte()]);
            bytes.extend_from_slice(cx, &vis_key.0);
            bytes.extend_from_slice(cx, &e.expansion.to_le_bytes());
        }
        bytes.push(cx, 0xff);
        bytes.extend_from_slice(cx, &krate.0.0);
        for m in chain {
            bytes.extend_from_slice(cx, &m.0.0);
        }
        ContentId::of(GLOBS_DOMAIN, &bytes)
    })
}

/// The domain of a `TextualEntry` or `TextualOut` digest.
pub const TEXTUAL_DOMAIN: &str = "blaze surface textual 2";

/// The digest of a textual scope (`macro_rules!` in the order they are visible): what a
/// `TextualEntry` or `TextualOut` read saw. One function for every answerer, so a read list
/// written by one driver holds against another's answers.
pub fn textual_digest<N: AsRef<str>>(defs: &[TextualDef<N>], alloc: Alloc<'_>) -> ContentId {
    BrandedAlloc::scope(alloc, |cx| {
        let mut bytes = scoped_vec::<u8>(cx, 0);
        for d in defs {
            let name = d.name.as_ref();
            bytes.extend_from_slice(cx, &name.len().widen_to::<u64>().to_le_bytes());
            bytes.extend_from_slice(cx, name.as_bytes());
            bytes.extend_from_slice(cx, &d.def.0.0);
            bytes.extend_from_slice(cx, &d.expansion.to_le_bytes());
            bytes.push(cx, d.shapes.byte());
        }
        ContentId::of(TEXTUAL_DOMAIN, &bytes)
    })
}

impl<N: AsRef<str> + Copy> ScopeBuilder<'_, N> {
    /// Serialized byte length of [`Self::write`] with zero heap allocation (exact for up to 64
    /// distinct restricted visibility targets; a proven upper bound above 64).
    pub fn encoded_len(&self) -> usize {
        fn push_col<T>(pos: usize, len: usize) -> usize {
            if len == 0 {
                return pos;
            }
            align_up(pos, align_of::<T>())
                .unwrap_or(usize::MAX)
                .saturating_add(len.saturating_mul(size_of::<T>()))
        }
        let mut str_bytes = 0usize;
        for e in self.bindings.iter() {
            str_bytes = str_bytes.saturating_add(e.name.as_ref().len());
        }
        let mut path_rows = 0usize;
        let mut path_segments = 0usize;
        for error in self.errors.iter() {
            let name_len = match error {
                ScopeError::ExternCrate { name }
                | ScopeError::Duplicate { name, .. }
                | ScopeError::WiderReexport { name, .. }
                | ScopeError::Ambiguous { name, .. }
                | ScopeError::Inconsistent { name, .. }
                | ScopeError::Refused { name, .. } => name.as_ref().len(),
                ScopeError::Import { .. }
                | ScopeError::Macro { .. }
                | ScopeError::RestrictedNotAncestor { .. }
                | ScopeError::RecursionLimit { .. } => 0,
            };
            str_bytes = str_bytes.saturating_add(name_len);
            if let Some(path) = error.path() {
                path_rows = path_rows.saturating_add(1);
                path_segments = path_segments.saturating_add(path.segments.len());
                for seg in path.segments.iter() {
                    str_bytes = str_bytes.saturating_add(seg.as_ref().len());
                }
            }
        }
        for d in self.textual.iter() {
            str_bytes = str_bytes.saturating_add(d.name.as_ref().len());
        }
        for d in self.macro_exports.iter() {
            str_bytes = str_bytes.saturating_add(d.name.as_ref().len());
        }
        let mut seen_vis = [ZERO; 64];
        let mut vis_len = 0usize;
        let mut extra_vis = 0usize;
        let mut count_vis = |vis: Visibility| {
            let (tag, key) = vis.to_record();
            if tag == VisibilityTag::Public && key == ZERO {
                return;
            }
            if seen_vis.get(..vis_len).map_or(false, |prefix| prefix.contains(&key)) {
                return;
            }
            if let Some(slot) = seen_vis.get_mut(vis_len) {
                *slot = key;
                vis_len = vis_len.saturating_add(1);
            } else {
                extra_vis = extra_vis.saturating_add(1);
            }
        };
        for e in self.bindings.iter() {
            count_vis(e.binding.vis);
        }
        for g in self.globs.iter() {
            count_vis(g.vis);
        }
        for t in self.traits.iter() {
            count_vis(t.vis);
        }
        let vis_keys_bound = vis_len.saturating_add(extra_vis);

        let mut pos = HEADER_LEN;
        pos = push_col::<u8>(pos, str_bytes);
        pos = push_col::<BindingRow>(pos, self.bindings.len());
        pos = push_col::<GlobRow>(pos, self.globs.len());
        pos = push_col::<ErrorRow>(pos, self.errors.len());
        pos = push_col::<TextualRow>(pos, self.textual.len());
        pos = push_col::<MarkRow>(pos, self.marks.len());
        pos = push_col::<TraitRow>(pos, self.traits.len());
        pos = push_col::<TextualRow>(pos, self.macro_exports.len());
        pos = push_col::<PathRow>(pos, path_rows);
        pos = push_col::<Text>(pos, path_segments);
        pos = push_col::<ContentId>(pos, vis_keys_bound);
        pos = push_col::<ModuleScopeRoot>(pos, 1);
        align_up(pos, ALIGN).unwrap_or(usize::MAX)
    }

    /// The [`ModuleScope`] record of this scope, in `alloc`. The bindings are sorted by
    /// namespace and name and the marks by child, so the order they are in moves no byte; two
    /// bindings of one slot are refused.
    pub fn write<'b>(&self, alloc: Alloc<'b>) -> Result<RecordBytes<'b>, BuildError> {
        self.write_sorted(true, alloc)
    }

    /// Writes this scope reusing `scratch` as the `blaze_format::Writer` buffer (zero buffer
    /// reallocation once `scratch` holds the largest scope) and appends the finished record bytes
    /// directly onto `out`, returning the number of bytes appended.
    pub fn write_into<'b>(
        &self,
        scratch: &mut RecordBytes<'b>,
        out: &mut RecordBytes<'_>,
        alloc: Alloc<'b>,
    ) -> Result<usize, BuildError> {
        self.write_sorted_into(true, scratch, out, alloc)
    }

    /// [`ScopeBuilder::write`], with the planted bug of the order test: `sort` off.
    pub(crate) fn write_sorted<'b>(&self, sort: bool, alloc: Alloc<'b>) -> Result<RecordBytes<'b>, BuildError> {
        let mut buf = RecordBytes::with_capacity_in(self.encoded_len().max(HEADER_LEN), alloc);
        self.write_sorted_with_buffer(sort, &mut buf, alloc)?;
        Ok(buf)
    }

    fn write_sorted_into<'b>(
        &self,
        sort: bool,
        scratch: &mut RecordBytes<'b>,
        out: &mut RecordBytes<'_>,
        alloc: Alloc<'b>,
    ) -> Result<usize, BuildError> {
        self.write_sorted_with_buffer(sort, scratch, alloc)?;
        out.extend_from_slice(scratch);
        Ok(scratch.len())
    }

    fn write_sorted_with_buffer<'b>(&self, sort: bool, buf: &mut RecordBytes<'b>, alloc: Alloc<'b>) -> Result<(), BuildError> {
        BrandedAlloc::scope(alloc, |cx| self.write_record(sort, buf, cx))
    }

    fn write_record<'b>(&self, sort: bool, buf: &mut RecordBytes<'b>, cx: &BrandedAlloc<'_, Alloc<'b>>) -> Result<(), BuildError> {
        let alloc = *cx.alloc();
        let mut strings = Strings::new_in(alloc);
        let mut paths = PathTable::new_in(cx);
        let mut vis_keys = scoped_vec::<ContentId>(cx, 0);
        // Only the vector sets serialization order. Index first occurrences across all three columns.
        let mut vis_index = scratch_map::<ContentId, u16>(alloc);
        let mut intern_vis = |vis: Visibility| -> Result<(VisibilityTag, u16), BuildError> {
            let (tag, key) = vis.to_record();
            if tag == VisibilityTag::Public && key == ZERO {
                return Ok((tag, NO_VIS_KEY));
            }
            if let Some(&idx) = vis_index.0.get(&key) {
                return Ok((tag, idx));
            }
            let idx = u16::try_from(vis_keys.len()).ok().filter(|&n| n < NO_VIS_KEY)
                .ok_or(BuildError::TooLarge { table: "ModuleScope vis_keys" })?;
            vis_keys.push(cx, key);
            with alloc = alloc {
                vis_index.0.insert(key, idx);
            }
            Ok((tag, idx))
        };

        let mut order = scoped_vec::<usize>(cx, self.bindings.len());
        order.extend_from_iter(cx, 0..self.bindings.len());
        let bindings = &self.bindings;
        let slot = |at: &usize| (bindings[*at].ns, bindings[*at].name.as_ref());
        if sort {
            order.sort_unstable_by(|a, b| slot(a).cmp(&slot(b)));
        }
        if let Some(pair) = order.windows(2).find(|pair| slot(&pair[0]) == slot(&pair[1])) {
            return Err(BuildError::Twice { table: "ModuleScope bindings", key: bindings[pair[1]].binding.def.key.0 });
        }
        let mut rows = scoped_vec::<BindingRow>(cx, order.len());
        for &at in order.iter() {
            let e = bindings[at];
            let (def, def_kind, shape) = def_parts(Some(e.binding.def));
            let (vis, vis_key) = intern_vis(e.binding.vis)?;
            let (state, ambiguity) = e.binding.state.to_record();
            rows.push(cx, BindingRow {
                name: strings.push(e.name.as_ref(), TABLE)?,
                def,
                expansion: e.binding.expansion,
                vis_key,
                ns: e.ns,
                origin: e.binding.origin,
                def_kind,
                shape,
                vis,
                state,
                ambiguity,
                pad: 0,
            });
        }

        let mut errors = scoped_vec::<ErrorRow>(cx, self.errors.len());
        for error in self.errors.iter() {
            errors.push(cx, error_row(cx, error, &mut paths, &mut strings)?);
        }
        let mut textual = scoped_vec::<TextualRow>(cx, self.textual.len());
        textual_rows(cx, &self.textual, &mut strings, &mut textual)?;
        let mut macro_exports = scoped_vec::<TextualRow>(cx, self.macro_exports.len());
        textual_rows(cx, &self.macro_exports, &mut strings, &mut macro_exports)?;

        let mut glob_order = scoped_vec::<usize>(cx, self.globs.len());
        glob_order.extend_from_iter(cx, 0..self.globs.len());
        if sort {
            glob_order.sort_unstable_by_key(|&i| self.globs.get(i).map(|g| g.source.key.0));
        }
        let mut globs = scoped_vec::<GlobRow>(cx, glob_order.len());
        for edge in glob_order.iter().filter_map(|&i| self.globs.get(i)) {
            let (source, def_kind, shape) = def_parts(Some(edge.source));
            let (vis, vis_key) = intern_vis(edge.vis)?;
            globs.push(cx, GlobRow { source, expansion: edge.expansion, vis_key, def_kind, shape, vis, pad: 0 });
        }
        if let Some(pair) = globs.windows(2).find(|pair| pair[0].source == pair[1].source) {
            return Err(BuildError::Twice { table: "ModuleScope globs", key: pair[1].source });
        }
        let mut marks = scoped_vec::<MarkRow>(cx, self.marks.len());
        marks.extend_from_iter(cx, self.marks.iter().map(|m| MarkRow { len: m.len, child: m.child.0 }));
        if sort {
            marks.sort_unstable_by_key(|m| m.child);
        }
        if let Some(pair) = marks.windows(2).find(|pair| pair[0].child == pair[1].child) {
            return Err(BuildError::Twice { table: "ModuleScope marks", key: pair[1].child });
        }
        let mut traits = scoped_vec::<TraitRow>(cx, self.traits.len());
        for t in self.traits.iter() {
            let (def, def_kind, shape) = def_parts(Some(t.def));
            let (vis, vis_key) = intern_vis(t.vis)?;
            traits.push(cx, TraitRow {
                index: t.site.index,
                expansion: key_word(t.site.expansion),
                def,
                vis_key,
                def_kind,
                shape,
                vis,
                pad0: 0,
                pad1: 0,
            });
        }

        let taken = core::mem::replace(buf, RecordBytes::new_in(alloc));
        let mut out = Writer::with_buffer(<ModuleScopeRoot as Record>::SCHEMA, taken);
        let text = Column::push(&mut out, strings.bytes());
        let bindings = Column::push(&mut out, &rows);
        let globs = Column::push(&mut out, &globs);
        let errors = Column::push(&mut out, &errors);
        let textual = Column::push(&mut out, &textual);
        let marks = Column::push(&mut out, &marks);
        let traits = Column::push(&mut out, &traits);
        let macro_exports = Column::push(&mut out, &macro_exports);
        let path_rows = Column::push(&mut out, &paths.rows);
        let segments = Column::push(&mut out, &paths.segments);
        let vis_keys = Column::push(&mut out, &vis_keys);
        *buf = finish_with(out, "ModuleScopeRoot", |at| Ok(ModuleScopeRoot {
            module: self.module.0,
            bindings: bindings.try_slice(at, const { ModuleScopeRootOffsets::field("bindings") })?,
            globs: globs.try_slice(at, const { ModuleScopeRootOffsets::field("globs") })?,
            errors: errors.try_slice(at, const { ModuleScopeRootOffsets::field("errors") })?,
            textual: textual.try_slice(at, const { ModuleScopeRootOffsets::field("textual") })?,
            marks: marks.try_slice(at, const { ModuleScopeRootOffsets::field("marks") })?,
            traits: traits.try_slice(at, const { ModuleScopeRootOffsets::field("traits") })?,
            macro_exports: macro_exports.try_slice(at, const { ModuleScopeRootOffsets::field("macro_exports") })?,
            paths: path_rows.try_slice(at, const { ModuleScopeRootOffsets::field("paths") })?,
            segments: segments.try_slice(at, const { ModuleScopeRootOffsets::field("segments") })?,
            strings: text.try_slice(at, const { ModuleScopeRootOffsets::field("strings") })?,
            vis_keys: vis_keys.try_slice(at, const { ModuleScopeRootOffsets::field("vis_keys") })?,
        }))?;
        Ok(())
    }
}

fn textual_rows<'id, N: AsRef<str>>(
    cx: &BrandedAlloc<'id, Alloc<'_>>,
    defs: &[TextualDef<N>],
    strings: &mut Strings<'_>,
    rows: &mut BrandedVecIdx<'id, TextualRow, usize>,
) -> Result<(), BuildError> {
    for d in defs {
        rows.push(cx, TextualRow { name: strings.push(d.name.as_ref(), TABLE)?, def: d.def.0, expansion: d.expansion, shapes: d.shapes, pad: 0 });
    }
    Ok(())
}

fn error_row<'id, N: AsRef<str>>(
    cx: &BrandedAlloc<'id, Alloc<'_>>,
    error: &ScopeError<N, Path<'_, N>>,
    paths: &mut PathTable<'id>,
    strings: &mut Strings<'_>,
) -> Result<ErrorRow, BuildError> {
    use ScopeError as E;
    let (tag, site, name, ns, why, ambiguity, first, second) = match error {
        E::Import { site, why, .. } => (ErrorTag::Import, Some(Site::Import(*site)), None, Namespace::Types, Some(*why), None, None, None),
        E::Macro { call, why, .. } => (ErrorTag::Macro, Some(Site::Call(*call)), None, Namespace::Types, Some(*why), None, None, None),
        E::ExternCrate { name } => (ErrorTag::ExternCrate, None, Some(name), Namespace::Types, None, None, None, None),
        E::RestrictedNotAncestor { .. } => (ErrorTag::RestrictedNotAncestor, None, None, Namespace::Types, None, None, None, None),
        E::Duplicate { ns, name, first, second } => {
            (ErrorTag::Duplicate, None, Some(name), *ns, None, None, Some(*first), Some(*second))
        }
        E::WiderReexport { site, ns, name, def } => {
            (ErrorTag::WiderReexport, Some(Site::Import(*site)), Some(name), *ns, None, None, Some(*def), None)
        }
        E::Ambiguous { site, ns, name, kind, first, second } => {
            (ErrorTag::Ambiguous, Some(*site), Some(name), *ns, None, Some(*kind), Some(*first), Some(*second))
        }
        E::Inconsistent { site, ns, name, early, last } => {
            (ErrorTag::Inconsistent, Some(*site), Some(name), *ns, None, None, Some(*early), Some(*last))
        }
        E::RecursionLimit { call } => (ErrorTag::RecursionLimit, Some(Site::Call(*call)), None, Namespace::Types, None, None, None, None),
        E::Refused { call, name, why } => {
            let tag = match why {
                RefusedWhy::BuildScriptOutputs => ErrorTag::RefusedScript,
                RefusedWhy::UnknownEnv => ErrorTag::RefusedEnv,
                RefusedWhy::Expansion => ErrorTag::RefusedExpansion,
            };
            (tag, Some(Site::Call(*call)), Some(name), Namespace::Types, None, None, None, None)
        }
    };
    let segment = match error {
        E::Import { segment, .. } | E::Macro { segment, .. } => *segment,
        E::ExternCrate { .. }
        | E::RestrictedNotAncestor { .. }
        | E::Duplicate { .. }
        | E::WiderReexport { .. }
        | E::Ambiguous { .. }
        | E::Inconsistent { .. }
        | E::RecursionLimit { .. }
        | E::Refused { .. } => 0,
    };
    let (why, why_kind) = why.map_or((UnresolvedTag::NotFound, AmbiguityKind::GlobVsGlob), Unresolved::to_record);
    let ambiguity = ambiguity.unwrap_or(why_kind);
    let (site, site_key, site_index) = site_parts(site);
    let (first, first_kind, first_shape) = def_parts(first);
    let (second, second_kind, second_shape) = def_parts(second);
    let name = match name {
        Some(name) => strings.push(name.as_ref(), TABLE)?,
        None => NO_TEXT,
    };
    let path = paths.push_opt(cx, error.path(), strings, TABLE)?;
    Ok(ErrorRow {
        name,
        path,
        segment,
        site_index,
        pad: 0,
        site_key,
        first,
        second,
        tag,
        site,
        ns,
        why,
        ambiguity,
        first_kind,
        first_shape,
        second_kind,
        second_shape,
        pad2: 0,
    })
}

impl<'alloc, 'a> ScopeBuilder<'alloc, &'a str> {
    /// The working form of a [`ModuleScope`] record, its names borrowed from the record, in
    /// `alloc`: equal to the scope that wrote it.
    pub fn from(view: &ScopeView<'a>) -> Self using alloc: Alloc<'alloc> {
        let mut out = LinearGuard::new(ScopeBuilder::new(view.module()), |builder| builder.drop_with(alloc));
        out.bindings.extend_from_iter(view.bindings());
        out.globs.extend_from_iter(view.globs());
        let errors = view.errors();
        out.errors.reserve(errors.len());
        for error in errors {
            out.errors.push(error.into_owned_path());
        }
        out.textual.extend_from_iter(view.textual());
        out.marks.extend_from_iter(view.marks());
        out.traits.extend_from_iter(view.traits());
        out.macro_exports.extend_from_iter(view.macro_exports());
        LinearGuard::dismiss(out)
    }
}

/// A [`ModuleScope`] record read in place.
#[derive(Clone, Copy, Debug)]
pub struct ScopeView<'a> {
    // Project only the columns each lookup reads from the verified record.
    root: &'a blaze_format::Verified<ModuleScopeRoot>,
    strings: &'a str,
}

const _: () = assert!(core::mem::size_of::<ScopeView<'static>>() <= 32);
const _: () = assert!(core::mem::size_of::<Option<ScopeView<'static>>>() <= 40);

pub(crate) fn vis_of(vis_keys: &[ContentId], vis: VisibilityTag, idx: u16) -> Visibility {
    let key = if idx == NO_VIS_KEY { ZERO } else { vis_keys.get(usize::from(idx)).copied().unwrap_or(ZERO) };
    Visibility::from_record(vis, key)
}

fn check_vis_key<T: Record>(vis_keys: &[ContentId], idx: u16, row: &T, buffer: &[u8]) -> Result<(), FormatError> {
    if idx != NO_VIS_KEY && usize::from(idx) >= vis_keys.len() {
        return Err(FormatError::Invalid { at: at_of_record(row, buffer), what: "visibility key index out of range" });
    }
    Ok(())
}

impl<'a> ScopeView<'a> {
    /// The record in `buffer`, checked once: its layout, every name and path, and that its
    /// bindings are in strictly increasing order of namespace and name, which
    /// [`ScopeView::get`] probes by (its glob edges and marks likewise by their keys).
    pub fn read(buffer: &'a [u8]) -> Result<ScopeView<'a>, FormatError> {
        let root = blaze_format::open::<ModuleScopeRoot>(buffer)?;
        let strings = root.strings.as_str(buffer)?;
        let paths = Paths::read(root.paths.follow(buffer)?, root.segments.follow(buffer)?, strings, buffer)?;
        let bindings = root.bindings.follow(buffer)?;
        let globs = root.globs.follow(buffer)?;
        let traits = root.traits.follow(buffer)?;
        let errors = root.errors.follow(buffer)?;
        let textual = root.textual.follow(buffer)?;
        let macro_exports = root.macro_exports.follow(buffer)?;
        let marks = root.marks.follow(buffer)?;
        let vis_keys = root.vis_keys.follow(buffer)?;
        for row in bindings {
            check_text(strings, row.name, row, buffer)?;
            check_vis_key(vis_keys, row.vis_key, row, buffer)?;
        }
        check_increasing(bindings, buffer, "bindings out of order or two of one slot", |row| {
            (row.ns, text_of(strings, row.name))
        })?;
        for row in globs {
            check_vis_key(vis_keys, row.vis_key, row, buffer)?;
        }
        check_increasing(globs, buffer, "glob edges out of order or two of one source", |row| row.source)?;
        for row in traits {
            check_vis_key(vis_keys, row.vis_key, row, buffer)?;
        }
        for row in errors {
            check_text(strings, row.name, row, buffer)?;
            let has_path = matches!(row.tag, ErrorTag::Import | ErrorTag::Macro | ErrorTag::RestrictedNotAncestor);
            match has_path {
                true => paths.check(row.path, false, row, buffer)?,
                false if row.path == NONE => {}
                false => {
                    return Err(FormatError::Invalid { at: at_of_record(row, buffer), what: "a path on an error that has none" });
                }
            }
        }
        for row in textual.iter().chain(macro_exports) {
            check_text(strings, row.name, row, buffer)?;
        }
        check_increasing(marks, buffer, "textual marks out of order or repeated", |row| row.child)?;
        Ok(ScopeView { root, strings })
    }

    #[inline]
    fn rows(&self) -> &'a [BindingRow] {
        blaze_format::field!(self.root, ModuleScopeRoot, bindings).items().as_slice()
    }

    pub fn module(&self) -> ItemKey {
        ItemKey(self.root.module)
    }

    fn decode(&self, row: &BindingRow) -> ScopeEntry<&'a str> {
        ScopeEntry {
            ns: row.ns,
            name: text_of(self.strings, row.name),
            binding: Binding {
                def: def_of(row.def, row.def_kind, row.shape),
                vis: vis_of(blaze_format::field!(self.root, ModuleScopeRoot, vis_keys).items().as_slice(), row.vis, row.vis_key),
                origin: row.origin,
                expansion: row.expansion,
                state: BindingState::from_record(row.state, row.ambiguity),
            },
        }
    }

    /// The binding of `name` in `ns`, by one binary search. A probe compares the namespace and
    /// the first eight bytes of the names as one word each (blaze-format's `rows::prefix_in`,
    /// one load from the string table), and the names' bytes only where those tie
    /// (`rows::order_by_prefix`: the same order as `str`'s, so the same probes and the same
    /// answer as comparing `(ns, &str)`): most names differ in their first eight bytes, so
    /// `memcmp` runs about once a lookup, where it ran once a probe, and no probe re-checks a
    /// name's character boundaries, which `read` checked once (rule 74).
    pub fn get(&self, ns: Namespace, name: &str) -> Option<Binding> {
        let strings = self.strings.as_bytes();
        let (want, name) = (blaze_format::rows::prefix(name.as_bytes()), name.as_bytes());
        let rows = self.rows();
        let at = rows
            .binary_search_by(|row| {
                row.ns.cmp(&ns).then_with(|| {
                    // Inside `strings`: `read` checked every binding's name (`check_text`).
                    let range = row.name.range();
                    let probe_prefix = blaze_format::rows::prefix_in(strings, range.start, range.len());
                    blaze_format::rows::order_by_prefix(probe_prefix, &strings[range], want, name)
                })
            })
            .ok()?;
        Some(self.decode(&rows[at]).binding)
    }

    /// Every binding, by namespace and name.
    pub fn bindings(&self) -> impl ExactSizeIterator<Item = ScopeEntry<&'a str>> + 'a {
        let view = *self;
        self.rows().iter().map(move |row| view.decode(row))
    }

    /// The glob edges, by source.
    pub fn globs(&self) -> impl ExactSizeIterator<Item = GlobEdge> + 'a {
        let vis_keys = blaze_format::field!(self.root, ModuleScopeRoot, vis_keys).items().as_slice();
        blaze_format::field!(self.root, ModuleScopeRoot, globs).items().as_slice().iter().map(move |row| GlobEdge {
            source: def_of(row.source, row.def_kind, row.shape),
            vis: vis_of(vis_keys, row.vis, row.vis_key),
            expansion: row.expansion,
        })
    }


    /// The errors of user code, in the order the module's text and expansions are written in.
    pub fn errors(&self) -> impl ExactSizeIterator<Item = ScopeError<&'a str, PathView<'a>>> + 'a {
        let strings = self.strings;
        let paths = Paths::trusted(
            blaze_format::field!(self.root, ModuleScopeRoot, paths).items().as_slice(),
            blaze_format::field!(self.root, ModuleScopeRoot, segments).items().as_slice(),
            strings,
        );
        blaze_format::field!(self.root, ModuleScopeRoot, errors).items().as_slice().iter().map(move |row| {
            use ScopeError as E;
            let name = text_of(strings, row.name);
            let why = Unresolved::from_record(row.why, row.ambiguity);
            let first = def_of(row.first, row.first_kind, row.first_shape);
            let second = def_of(row.second, row.second_kind, row.second_shape);
            let site = match row.site {
                SiteTag::Call => Site::Call(ItemKey(row.site_key)),
                SiteTag::Import | SiteTag::None => Site::Import(use_site_of(row)),
            };
            match row.tag {
                ErrorTag::Import => E::Import { site: use_site_of(row), path: paths.get(row.path), segment: row.segment, why },
                ErrorTag::Macro => E::Macro { call: ItemKey(row.site_key), path: paths.get(row.path), segment: row.segment, why },
                ErrorTag::ExternCrate => E::ExternCrate { name },
                ErrorTag::RestrictedNotAncestor => E::RestrictedNotAncestor { path: paths.get(row.path) },
                ErrorTag::Duplicate => E::Duplicate { ns: row.ns, name, first, second },
                ErrorTag::WiderReexport => E::WiderReexport { site: use_site_of(row), ns: row.ns, name, def: first },
                ErrorTag::Ambiguous => E::Ambiguous { site, ns: row.ns, name, kind: row.ambiguity, first, second },
                ErrorTag::Inconsistent => E::Inconsistent { site, ns: row.ns, name, early: first, last: second },
                ErrorTag::RecursionLimit => E::RecursionLimit { call: ItemKey(row.site_key) },
                ErrorTag::RefusedScript => E::Refused { call: ItemKey(row.site_key), name, why: RefusedWhy::BuildScriptOutputs },
                ErrorTag::RefusedEnv => E::Refused { call: ItemKey(row.site_key), name, why: RefusedWhy::UnknownEnv },
                ErrorTag::RefusedExpansion => E::Refused { call: ItemKey(row.site_key), name, why: RefusedWhy::Expansion },
            }
        })
    }

    /// The module's `macro_rules!` sequence, in the order they are visible.
    pub fn textual(&self) -> impl ExactSizeIterator<Item = TextualDef<&'a str>> + 'a {
        textual_of(self.strings, blaze_format::field!(self.root, ModuleScopeRoot, textual).items().as_slice())
    }

    /// Where each `mod` child's line falls in [`ScopeView::textual`], by child.
    pub fn marks(&self) -> impl ExactSizeIterator<Item = TextualMark> + 'a {
        blaze_format::field!(self.root, ModuleScopeRoot, marks).items().as_slice().iter().map(|row| TextualMark { child: ItemKey(row.child), len: row.len })
    }

    /// The textual mark of `child`, by one binary search.
    pub fn mark(&self, child: ItemKey) -> Option<u32> {
        let marks = blaze_format::field!(self.root, ModuleScopeRoot, marks).items().as_slice();
        let at = marks.binary_search_by(|row| row.child.cmp(&child.0)).ok()?;
        Some(marks[at].len)
    }

    /// The `use .. as _` imports, in the module's tree order.
    pub fn traits(&self) -> impl ExactSizeIterator<Item = AnonImport> + 'a {
        let vis_keys = blaze_format::field!(self.root, ModuleScopeRoot, vis_keys).items().as_slice();
        blaze_format::field!(self.root, ModuleScopeRoot, traits).items().as_slice().iter().map(move |row| AnonImport {
            site: UseSite { expansion: key_of_word(row.expansion), index: row.index },
            def: def_of(row.def, row.def_kind, row.shape),
            vis: vis_of(vis_keys, row.vis, row.vis_key),
        })
    }

    /// The `#[macro_export]` `macro_rules!` this module's expansions wrote, in tree order.
    pub fn macro_exports(&self) -> impl ExactSizeIterator<Item = TextualDef<&'a str>> + 'a {
        textual_of(self.strings, blaze_format::field!(self.root, ModuleScopeRoot, macro_exports).items().as_slice())
    }
}

fn textual_of<'a>(strings: &'a str, rows: &'a [TextualRow]) -> impl ExactSizeIterator<Item = TextualDef<&'a str>> + 'a {
    rows.iter().map(move |row| TextualDef { name: text_of(strings, row.name), def: ItemKey(row.def), expansion: row.expansion, shapes: row.shapes })
}

/// `ScopeView::get`'s prefix-first probe against its scalar twin, the probe it replaced.
#[cfg(test)]
mod prefix_probe {
    use blaze_format::AlignedIn;
    use blaze_own::{DropWith, LinearGuard};
    use blaze_id::{ContentId, ItemKey};
    use blaze_sim::{Broke, Config, Tape};

    use super::{ScopeBuilder, ScopeView};
    use crate::kind::{Binding, BindingState, Def, DefKind, Namespace, Origin, ScopeEntry, Visibility};

    impl ScopeView<'_> {
        /// The twin: the probe `get` made before, `(ns, &str)` compared whole at every step.
        fn get_whole(&self, ns: Namespace, name: &str) -> Option<Binding> {
            let strings = self.strings;
            let rows = self.rows();
            let at = rows.binary_search_by(|row| (row.ns, super::text_of(strings, row.name)).cmp(&(ns, name))).ok()?;
            Some(self.decode(&rows[at]).binding)
        }
    }

    /// A name of up to twelve characters from a small alphabet with a two-byte one in it: names
    /// share their first eight bytes often, end inside another's prefix, and some are empty.
    fn drawn_name(tape: &Tape) -> String {
        tape.vec(0..=12, "name", |tape| ['a', 'b', '_', 'é'][tape.index(4, "char")]).into_iter().collect()
    }

    /// Every drawn binding is found by both probes, and every drawn query (bound or not, in each
    /// namespace) gets one answer from both. Prints nothing.
    #[test]
    fn get_answers_what_the_whole_name_probe_does() {
        let heap = blaze_own::testing::heap().alloc();
        blaze_sim::check(Config::cases(400), |tape| with alloc = heap {
            let names: Vec<String> = tape.vec(0..=40, "names", drawn_name);
            let spaces = [Namespace::Types, Namespace::Values, Namespace::Macros];
            let mut builder = LinearGuard::new(ScopeBuilder::<&str>::new(ItemKey(ContentId([9; 32]))), |scope| scope.drop_with(heap));
            let mut bound = crate::scratch::ScratchVec::new_in(heap);
            for (n, name) in names.iter().enumerate() {
                let ns = spaces[tape.index(3, "ns")];
                if bound.contains(&(ns, name.as_str())) {
                    continue;
                }
                bound.push((ns, name.as_str()));
                let byte = u8::try_from(n).map_err(|why| Broke::Oracle(format!("name index {n}: {why}")))?;
                let key = ItemKey(ContentId([byte; 32]));
                let binding = Binding { def: Def { key, kind: DefKind::Other }, vis: Visibility::Public, origin: Origin::Declared, expansion: 0, state: BindingState::Determined };
                builder.bindings.push(ScopeEntry { ns, name: name.as_str(), binding });
            }
            let bytes = builder.write_sorted(true, heap).map_err(|why| Broke::Oracle(format!("{why:?}")))?;
            let buffer = AlignedIn::copy_from(&bytes, heap);
            let view = ScopeView::read(&buffer).map_err(|why| Broke::Oracle(format!("{why}")))?;
            let queries: Vec<String> = tape.vec(0..=12, "queries", drawn_name);
            for ns in spaces {
                for query in queries.iter().chain(&names) {
                    let (fast, whole) = (view.get(ns, query), view.get_whole(ns, query));
                    if fast != whole {
                        return Err(Broke::Oracle(format!("{ns:?} {query:?}: prefix-first {fast:?}, whole {whole:?}")));
                    }
                    if bound.contains(&(ns, query.as_str())) != fast.is_some() {
                        return Err(Broke::Oracle(format!("{ns:?} {query:?}: bound is not found, or unbound is")));
                    }
                }
            }
            Ok(())
        });
    }

    #[test]
    fn encoded_len_and_write_into_match_write_byte_for_byte() {
        use super::{
            Binding, BindingState, ContentId, Def, DefKind, GlobEdge, ItemKey, MacroShapes,
            Namespace, Origin, Path, RecordBytes, ScopeBuilder, ScopeEntry, ScopeError, TextualDef,
            Unresolved, UseSite, Visibility,
        };
        let heap = blaze_own::testing::heap().alloc();
        with alloc = heap {
            let mut builder = LinearGuard::new(ScopeBuilder::<&str>::new(ItemKey(ContentId([3; 32]))), |scope| scope.drop_with(heap));
            let vis_mod = ItemKey(ContentId([7; 32]));
            builder.bindings.push(ScopeEntry {
                ns: Namespace::Types,
                name: "VeryLongBindingNameForEncodedLenCheck",
                binding: Binding {
                    def: Def { key: ItemKey(ContentId([1; 32])), kind: DefKind::Other },
                    vis: Visibility::Restricted(vis_mod),
                    origin: Origin::Declared,
                    expansion: 0,
                    state: BindingState::Determined,
                },
            });
            builder.macro_exports.push(TextualDef {
                name: "exported_macro_with_long_identifier_name",
                def: ItemKey(ContentId([2; 32])),
                expansion: 0,
                shapes: MacroShapes::FN_LIKE,
            });
            builder.textual.push(TextualDef {
                name: "local_macro",
                def: ItemKey(ContentId([4; 32])),
                expansion: 0,
                shapes: MacroShapes::FN_LIKE,
            });
            builder.globs.push(GlobEdge {
                source: Def { key: ItemKey(ContentId([5; 32])), kind: DefKind::Module },
                vis: Visibility::Restricted(vis_mod),
                expansion: 0,
            });
            builder.errors.push(ScopeError::Import {
                site: UseSite { expansion: None, index: 0 },
                path: Path::from_segments(crate::path::PathKind::Plain, ["missing_mod", "missing_item"]),
                segment: 1,
                why: Unresolved::NotFound,
            });
            builder.errors.push(ScopeError::ExternCrate { name: "absent_extern_crate" });

            let expected = match builder.write(heap) {
                Ok(bytes) => bytes,
                Err(why) => panic!("write: {why:?}"),
            };
            assert_eq!(builder.encoded_len(), expected.len(), "encoded_len must match exact serialized length");

            let mut scratch = RecordBytes::with_capacity_in(builder.encoded_len(), heap);
            let scratch_ptr = scratch.as_ptr();
            let mut dst = RecordBytes::with_capacity_in(builder.encoded_len(), heap);
            let dst_ptr = dst.as_ptr();
            let written = match builder.write_into(&mut scratch, &mut dst, heap) {
                Ok(len) => len,
                Err(why) => panic!("write_into: {why:?}"),
            };
            assert_eq!(written, expected.len());
            assert_eq!(dst.as_slice(), expected.as_slice(), "write_into must be byte-identical to write");
            assert_eq!(scratch.as_ptr(), scratch_ptr, "scratch must not reallocate");
            assert_eq!(dst.as_ptr(), dst_ptr, "pre-sized dst must not reallocate");
        }
    }
}
