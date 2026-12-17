//! The project world's two source-independent pieces (end-state.md D157):
//!
//! - THE LIST of the program's own bodies ([`list_bodies`]), asked of any names source
//!   ([`NamesSource`]: the solved names or each crate's records) through the same questions,
//!   so `ProjectWorld::bodies` answers the same over both;
//! - ONE BODY IDENTITY ([`ByChain`]): a body found by (its file, its item chain). The command
//!   names a body by its file and the chain of its outline entry
//!   (`blaze_zir::item_chain`, the chain's one home); the front end names it by a
//!   [`BodyRef`]. The index is built once per world ([`index_by_chain`]): each file that holds
//!   a body is outlined once (over the solved names the solve's own outline is used, nothing
//!   is outlined again), each body's chain is computed from its outline entry, and the rows
//!   are sorted by (file, chain) so [`ByChain::get`] is one binary search.
//!
//! Two bodies under one (file, chain) is a typed refusal ([`ChainError::Collision`], rule 21:
//! the fix is then the chain, never the lookup), as is an entry that is not the fn the names
//! source said it is. A body a macro wrote has no entry in a file's outline: it is listed with
//! no place and is not in the index (the command names such a body by its call's expansion,
//! which this identity does not cover yet: [`ByChain::unplaced`] counts them). It IS checked:
//! the whole-project check asks `ProjectWorld::each_body` (project/every_body.rs), which
//! reaches every listed body and, through each body's lowering, the fns declared in it (D104's
//! written `main` is one: a local fn of std::main's launcher).
//!
//! The chain function is a parameter of [`index_by_chain`] (rule 78): the world passes
//! `blaze_zir::item_chain`; tests/front2_project_records.rs passes a chain without the
//! enclosing entries' part and asserts the collision of two members of one name is refused.

use blaze_zir::file_items::Outline;
use blaze_id::ItemKey as LibKey;
use blaze_ids::ContentId;
use blaze_own::{Alloc, cap::Vec};
use crate::guarded::{Covariant, guard};
use blaze_scope::resolve::{At, Names};
use blaze_surface::{FileItemsView, Item, ItemIndex, ItemKind};

use super::keys::MemberKind;
use super::project::{BodyAt, BodyRef};
use super::source::{self, NamesSource};

/// A names source that can also give the program's own files: what a body's place and chain
/// are read from.
pub trait BodySource<'n>: NamesSource<'n> {
    /// The whole text of file `file` (an [`At::File`]'s index) of the program's own crate
    /// (crate 0), as it is now.
    fn own_file(self, file: u32) -> Option<&'n str>;

    /// Calls `each` once with the text of file `file` of the program's own crate and its
    /// outline; `false`, `each` not called, when there is no such text. An outline made for
    /// the call is made in `alloc`.
    fn with_outline(self, file: u32, alloc: Alloc<'_>, each: &mut dyn FnMut(&str, &Outline<'_>)) -> bool;

    /// The text the item `key` is written in (a file or an expansion), from its row alone: no
    /// text is read and no file is proved at item grain ([`list_files_with`] asks it of every
    /// item, to read the texts of its files' items only). `None`: the row has no place. By
    /// default the item's place ([`NamesSource::place_of`]: over the solved names, read in place;
    /// over a source that records its reads, recorded as that question is); the records answer
    /// from the row alone.
    fn written_in(self, key: LibKey) -> Option<At> {
        NamesSource::place_of(self, key).map(|p| p.at)
    }
}

impl<'n> BodySource<'n> for &'n Names<'n> {
    fn own_file(self, file: u32) -> Option<&'n str> {
        self.outline_at(0, At::File(file)).map(|(text, _)| text)
    }

    fn with_outline(self, file: u32, _alloc: Alloc<'_>, each: &mut dyn FnMut(&str, &Outline<'_>)) -> bool {
        // The solve's own outline of the file: nothing is outlined twice.
        match self.outline_at(0, At::File(file)) {
            Some((text, outline)) => {
                each(text, outline);
                true
            }
            None => false,
        }
    }
}

impl<'n> BodySource<'n> for &'n source::Records<'n> {
    fn written_in(self, key: LibKey) -> Option<At> {
        // The items row's place alone (source.rs `Records::text_at`): no expansion record and
        // no file text is read.
        self.text_at(key)
    }

    fn own_file(self, file: u32) -> Option<&'n str> {
        // The file as it is now: every body listed from it was read at item grain
        // (source/item_grain.rs), so after a body edit the file's other bodies still list.
        self.file_now(0, file)
    }

    fn with_outline(self, file: u32, alloc: Alloc<'_>, each: &mut dyn FnMut(&str, &Outline<'_>)) -> bool {
        let Some(text) = self.file_now(0, file) else { return false };
        let Some(edition) = self.edition_of(0) else { return false };
        // The outline today's item rows' `outline` indexes are in: the same function over the
        // file as it is now (each listed item proved at item grain) and edition.
        let is_bl = self.file_paths(0, file).is_some_and(|p| parser::is_bl_file(p.package.as_str()))
            || self.file_paths(0, 0).is_some_and(|p| parser::is_bl_file(p.package.as_str()));
        let mut extensions = self.blaze_edition(0).map_or(blaze_zir::Extensions::NONE, |blaze| {
            blaze.default_extensions()
        });
        if is_bl {
            extensions = extensions.with(blaze_zir::Extensions::ALL_BLAZE);
        }
        let (written, local) = blaze_zir::syntax_settings(text);
        let verification = if local.is_enabled() { local } else { self.verification_enabled(0) };
        let outline = blaze_zir::file_items::outline_with_syntax(
            text, edition, blaze_zir::Bodies::Skipped, extensions.with(written), verification, alloc,
        );
        each(text, &outline);
        true
    }
}

/// One listed body: what it is, where its text starts, and its entry in its file's outline.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Listed<'n> {
    pub body: BodyRef<'n>,
    /// Its file and the start of the text it is lowered from; `None` when a macro wrote it.
    pub at: Option<BodyAt>,
    /// Its file and its entry in that file's outline; `None` when a macro wrote it.
    pub entry: Option<(u32, ItemIndex)>,
}

/// Which bodies a listing holds (rule 78: one listing, the choice a parameter).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Listing {
    /// Fns only: what the whole-program walks (`each_body`, the run path) and their tests read.
    Fns,
    /// Fns, and each `const` and `static` initializer: free items and `const` members of impls
    /// and traits (the Reference, "Constant items", "Static items", "Associated constants").
    /// What `blaze check` checks an outline entry's own body by (blaze-cli body_types.rs).
    /// A `const` or `static` with no initializer (a trait's `const N: u8;`, an `extern`
    /// block's `static`) is listed too and refused as `NoBody` if checked: its outline entry
    /// has no body, so the command never asks for it.
    FnsAndInitializers,
}

/// Every body of the program's own crate (crate 0) over `names`, sorted by [`BodyRef`]: each
/// free fn with a body, then each fn member of each impl and trait. A free fn's row that is
/// also filed as a member is one body, the member.
pub fn list_bodies<'n, 'a, S: BodySource<'n>>(names: S, alloc: Alloc<'a>) -> Covariant<'a, Vec<Listed<'n>>> {
    list_with(names, Listing::Fns, alloc)
}

/// [`list_bodies`] holding what `listing` names.
pub fn list_with<'n, 'a, S: BodySource<'n>>(names: S, listing: Listing, alloc: Alloc<'a>) -> Covariant<'a, Vec<Listed<'n>>> {
    list_crate_with(names, 0, listing, alloc)
}

/// Lists a crate's bodies in a shared names world.
pub fn list_crate_with<'n, 'a, S: BodySource<'n>>(names: S, krate: usize, listing: Listing, alloc: Alloc<'a>) -> Covariant<'a, Vec<Listed<'n>>> {
    list_in(names, krate, listing, None, alloc)
}

/// [`list_with`] of the items written in the files `files` alone (indexes of the program's own
/// crate, any order): each fn, initializer and impl or trait member whose item (or container)
/// is written in one of them ([`BodySource::written_in`], which reads no text), so an item of another
/// file is never asked for its text. The one listing (rule 30): every listed body is the one
/// [`list_with`] lists, with the same `at` and `entry`, for the bodies whose item or container is
/// in `files`. A member's text is inside its container's text, one text per file or expansion,
/// so a free row also filed as a member is in the same file as its container and is dropped as
/// [`list_with`] drops it. A body a macro wrote at module level is placed in its expansion, in no
/// file, and is not listed here (blaze-cli engine_member_rows.rs keeps what a check asks of
/// those bodies, by the crate's records).
pub fn list_files_with<'n, 'a, S: BodySource<'n>>(names: S, listing: Listing, files: &[u32], alloc: Alloc<'a>) -> Covariant<'a, Vec<Listed<'n>>> {
    list_in(names, 0, listing, Some(files), alloc)
}

/// The one listing of [`list_with`] and [`list_files_with`]: `files` `None` lists every item.
fn list_in<'n, 'a, S: BodySource<'n>>(names: S, krate: usize, listing: Listing, files: Option<&[u32]>, alloc: Alloc<'a>) -> Covariant<'a, Vec<Listed<'n>>> {
    let initializers = listing == Listing::FnsAndInitializers;
    // Whether the item `key` is listed by `files`: asked only of an item with text (a fn,
    // initializer or container), whose row has a place, so no row without one is asked.
    let selected = files.map(|files| {
        let mut selected = guard(blaze_hash::cap::Set::new(), alloc);
        with alloc = alloc {
            for &file in files {
                selected.0.insert(file);
            }
        }
        selected
    });
    let in_files = |key: LibKey| match &selected {
        None => true,
        Some(files) => matches!(names.written_in(key), Some(At::File(file)) if files.0.contains(&file)),
    };
    let mut items = Covariant::new(Vec::new(), alloc);
    names.each_item(krate, &mut |key, _module| with alloc = alloc { items.push(key) });
    // Each file's text, asked once: a body's start is its text's offset in it.
    let mut files = guard(blaze_hash::cap::Map::new(), alloc);
    let mut start_in = |file: u32, text: &str| -> Option<u32> {
        let base = match files.0.get(&file) {
            Some(base) => *base,
            None => {
                let base = if krate == 0 { names.own_file(file) } else { names.file_text(krate, file) };
                with alloc = alloc { files.0.insert(file, base); }
                base
            }
        }?;
        super::project::every_body::offset_in(base, text)
    };
    let mut out = Covariant::new(Vec::new(), alloc);
    let mut members = Covariant::new(Vec::new(), alloc);
    for &key in items.iter() {
        let Some(kind) = names.kind_of_item(key) else { continue };
        let value = matches!(kind, ItemKind::Const | ItemKind::Static);
        match kind {
            ItemKind::Function | ItemKind::Const | ItemKind::Static if !value || initializers => {
                if !names.has_text(key) || !in_files(key) {
                    continue;
                }
                let Some(it) = names.text_of(key) else { continue };
                // A fn's declaration with no body; a value's text always ends in `;`.
                if !value && it.text.trim_end().ends_with(';') {
                    continue;
                }
                let place = names.place_of(key);
                let file = place.and_then(|p| match p.at {
                    At::File(file) => Some((file, p.item)),
                    At::Expansion(_) => None,
                });
                let at = file.and_then(|(file, _)| start_in(file, it.text).map(|start| BodyAt { file, start }));
                // A text outside its file's (a macro wrote it) has no entry in the file's outline.
                let entry = if at.is_some() { file } else { None };
                with alloc = alloc { out.push(Listed { body: BodyRef::Free(key), at, entry }); }
            }
            ItemKind::Impl | ItemKind::Trait => {
                if !in_files(key) {
                    continue;
                }
                let file = names.place_of(key).and_then(|p| match p.at {
                    At::File(file) => Some(file),
                    At::Expansion(_) => None,
                });
                let is_trait = kind == ItemKind::Trait;
                names.each_member(key, &mut |m| {
                    with alloc = alloc { members.push(m.key); }
                    let Some(name) = m.name else { return };
                    let kind = if m.kind == ItemKind::Function {
                        MemberKind::Fn
                    } else if initializers && m.kind == ItemKind::Const {
                        MemberKind::Const
                    } else {
                        return;
                    };
                    // A trait's fn declared with no default body (`fn f(&self);`, `async fn
                    // g(&self) -> R;`) is no body, as a free fn's declaration above: the
                    // Reference, "Traits": "If the trait function defines a body, this
                    // definition acts as a default"; one without is only a signature, checked
                    // with the trait's head. An impl's fn with no body stays listed: its
                    // lowering refuses it by name (the Reference, "Implementations").
                    if is_trait && kind == MemberKind::Fn && m.text.trim_end().ends_with(';') {
                        return;
                    }
                    let at = file.and_then(|file| start_in(file, m.text).map(|start| BodyAt { file, start }));
                    let entry = match (at, m.written_by) {
                        (Some(at), None) => Some((at.file, m.item)),
                        (None, _) | (Some(_), Some(_)) => None,
                    };
                    with alloc = alloc {
                        out.push(Listed { body: BodyRef::Member { container: key, is_trait, kind, name }, at, entry });
                    }
                });
            }
            ItemKind::Function | ItemKind::Const | ItemKind::Static | ItemKind::Struct
            | ItemKind::Enum | ItemKind::Union | ItemKind::TypeAlias | ItemKind::Module
            | ItemKind::MacroRules | ItemKind::Use | ItemKind::ExternCrate | ItemKind::Variant
            | ItemKind::Field | ItemKind::Macro2 | ItemKind::TraitAlias | ItemKind::ExternBlock
            | ItemKind::MacroCall | ItemKind::Error | ItemKind::Unhandled => {}
        }
    }
    if !members.is_empty() {
        members.sort_unstable();
        out.retain_mut(|row| !matches!(row.body, BodyRef::Free(k) if members.binary_search(&k).is_ok()));
    }
    out.sort_unstable_by(|a, b| a.body.cmp(&b.body));
    out
}

/// Why the bodies could not be indexed by chain. Each names the file (its index in the
/// program's own crate) and the entry or the bodies it is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChainError<'n> {
    /// The names source has no text for a file a body is placed in.
    NoFile { file: u32, body: BodyRef<'n> },
    /// The file's outline has no entry at the index the names source gave for the body.
    NoEntry { file: u32, entry: u32, body: BodyRef<'n> },
    /// The entry at the body's index is not of the body's kind (a fn's, a `const`'s or a
    /// `static`'s): the outline is not the one the names source's indexes were made in.
    NotItsKind { file: u32, entry: u32, found: ItemKind, body: BodyRef<'n> },
    /// Two bodies of one file have one chain (rule 21, keys-cover-every-input): the chain
    /// misses what tells them apart.
    Collision { file: u32, chain: ContentId, first: BodyRef<'n>, second: BodyRef<'n> },
    /// A singular lookup by `(file, chain)` matched multiple distinct bodies at the same outline
    /// entry (one physical file mounted into multiple modules via `#[path = "..."]`): callers
    /// that handle multi-mounted files must use [`ByChain::all`].
    Ambiguous { file: u32, chain: ContentId, first: BodyRef<'n>, second: BodyRef<'n> },
}

impl core::fmt::Display for ChainError<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ChainError::NoFile { file, body } => write!(f, "file {file} of the program's crate has no text, and the body {body:?} is placed in it"),
            ChainError::NoEntry { file, entry, body } => write!(f, "file {file} of the program's crate: its outline has no entry {entry}, where the body {body:?} is placed"),
            ChainError::NotItsKind { file, entry, found, body } => write!(f, "file {file} of the program's crate: entry {entry} of its outline is {found:?}, not the item of the body {body:?}"),
            ChainError::Collision { file, chain, first, second } => {
                write!(f, "file {file} of the program's crate: the bodies {first:?} and {second:?} have one item chain {chain:?} (rule keys-cover-every-input)")
            }
            ChainError::Ambiguous { file, chain, first, second } => {
                write!(f, "file {file} of the program's crate: item chain {chain:?} matches multiple mounted bodies ({first:?} and {second:?}); use `ByChain::all`")
            }
        }
    }
}

/// How an entry's chain is computed: `blaze_zir::item_chain`, or a test's planted bug.
pub type ChainOf<'c> = &'c dyn Fn(&Outline<'_>, &Item, &str) -> ContentId;

/// The program's own bodies by (file, chain), sorted: a lookup is one binary search.
pub struct ByChain<'n> {
    rows: Covariant<'n, Vec<(u32, ContentId, BodyRef<'n>)>>,
    unplaced: u32,
}

impl core::fmt::Debug for ByChain<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ByChain")
            .field("rows", &self.rows.as_slice())
            .field("unplaced", &self.unplaced)
            .finish()
    }
}

impl<'n> ByChain<'n> {
    /// The unique body of file `file` (its index in the program's own crate) whose outline entry
    /// has the chain `chain`. Returns `Err(ChainError::Ambiguous { .. })` when multiple module
    /// mounts of `file` (`#[path = "..."]`) share that entry; use [`ByChain::all`] to visit every
    /// mount's body.
    pub fn get(&self, file: u32, chain: ContentId) -> Result<Option<BodyRef<'n>>, ChainError<'n>> {
        let mut iter = self.all(file, chain);
        let Some(first) = iter.next() else { return Ok(None) };
        if let Some(second) = iter.next() {
            return Err(ChainError::Ambiguous { file, chain, first, second });
        }
        Ok(Some(first))
    }

    /// Every body of file `file` (its index in the program's own crate) whose outline entry has
    /// the chain `chain`, in sorted [`BodyRef`] order.
    pub fn all(&self, file: u32, chain: ContentId) -> impl Iterator<Item = BodyRef<'n>> + '_ {
        let from = self.rows.partition_point(|row| (row.0, &row.1.0) < (file, &chain.0));
        self.rows.iter().skip(from).take_while(move |row| row.0 == file && row.1 == chain).map(|row| row.2)
    }

    /// Every indexed body with its file and chain, sorted by (file, chain, body).
    pub fn rows(&self) -> &[(u32, ContentId, BodyRef<'n>)] {
        &self.rows
    }

    /// How many listed bodies have no entry in a file's outline (a macro wrote them) and so
    /// are not in the index.
    pub fn unplaced(&self) -> u32 {
        self.unplaced
    }
}

/// The index of `listed` (from [`list_bodies`] over the same `names`) by (file, chain), each
/// chain computed by `chain` from the body's entry in its file's outline. Each file is
/// outlined at most once; the rows and any outline made live in `alloc`.
pub fn index_by_chain<'n, S: BodySource<'n>>(names: S, listed: &[Listed<'n>], chain: ChainOf<'_>, alloc: Alloc<'n>) -> Result<ByChain<'n>, ChainError<'n>> {
    let mut placed = Covariant::new(Vec::new(), alloc);
    let mut unplaced = 0u32;
    for l in listed {
        match l.entry {
            Some((file, entry)) => with alloc = alloc { placed.push((file, entry.0, l.body)) },
            None => unplaced += 1,
        }
    }
    placed.sort_unstable();
    let mut rows = Covariant::new(Vec::new(), alloc);
    let mut remaining = placed.as_slice();
    while let Some(&(file, entry, body)) = remaining.first() {
        let count = remaining.iter().take_while(|row| row.0 == file).count();
        let run = remaining.get(..count).ok_or(ChainError::NoEntry { file, entry, body })?;
        let mut refused: Option<ChainError<'n>> = None;
        let outlined = names.with_outline(file, alloc, &mut |text, outline| {
            let result = with alloc = alloc {
                chain_rows(file, run.iter().map(|&(_, entry, body)| (entry, body)), text, outline, chain, &mut rows)
            };
            if let Err(error) = result {
                refused = Some(error);
            }
        });
        if !outlined {
            return Err(ChainError::NoFile { file, body });
        }
        if let Some(error) = refused {
            return Err(error);
        }
        remaining = remaining.get(count..).ok_or(ChainError::NoEntry { file, entry, body })?;
    }
    by_chain_of(rows, unplaced, alloc)
}

/// [`index_by_chain`] of the bodies of one file, `file`, whose text `text` and outline `outline`
/// the caller holds (the outline [`BodySource::with_outline`] gives of it): `listed` are that
/// file's listed bodies (each with `entry` `Some((file, _))`; a body of another file, or with no
/// entry, is refused as `NoEntry` at entry `u32::MAX`). The same rows and the same refusals as
/// [`index_by_chain`] over those bodies, with no outline made: a caller that walks the file's
/// entries in its own `with_outline` call keys them by chain in that call, the file outlined once.
pub fn index_outlined_by_chain<'n>(
    file: u32,
    listed: &[Listed<'n>],
    text: &str,
    outline: &Outline<'_>,
    chain: ChainOf<'_>,
    alloc: Alloc<'n>,
) -> Result<ByChain<'n>, ChainError<'n>> {
    let mut placed = with alloc = alloc { Covariant::new(Vec::with_capacity(listed.len()), alloc) };
    for l in listed {
        match l.entry {
            Some((at, entry)) if at == file => with alloc = alloc { placed.push((entry.0, l.body)) },
            None | Some(_) => return Err(ChainError::NoEntry { file, entry: u32::MAX, body: l.body }),
        }
    }
    placed.sort_unstable();
    let mut rows = with alloc = alloc { Covariant::new(Vec::with_capacity(placed.len()), alloc) };
    with alloc = alloc {
        chain_rows(file, placed.iter().copied(), text, outline, chain, &mut rows)?;
    }
    by_chain_of(rows, 0, alloc)
}

/// [`index_outlined_by_chain`] over an already-serialized [`FileItemsView`], avoiding re-lexing
/// and re-parsing the file when its `FileItems` record is already in hand.
///
/// When `only_entries` is `Some(wanted)` (sorted ascending by outline index), every listed body
/// in `listed` is still validated for file match, entry bounds, and item kind, while `chain` is
/// computed only for entries present in `wanted`.
pub fn index_view_by_chain<'n>(
    file: u32,
    listed: &[Listed<'n>],
    view: FileItemsView<'_>,
    only_entries: Option<&[u32]>,
    chain: &dyn Fn(FileItemsView<'_>, ItemIndex) -> ContentId,
    alloc: Alloc<'n>,
) -> Result<ByChain<'n>, ChainError<'n>> {
    let mut placed = with alloc = alloc { Covariant::new(Vec::with_capacity(listed.len()), alloc) };
    for l in listed {
        match l.entry {
            Some((at, entry)) if at == file => with alloc = alloc { placed.push((entry.0, l.body)) },
            None | Some(_) => return Err(ChainError::NoEntry { file, entry: u32::MAX, body: l.body }),
        }
    }
    placed.sort_unstable();
    let cap = only_entries.map_or(placed.len(), |wanted| wanted.len().min(placed.len()));
    let mut rows = with alloc = alloc { Covariant::new(Vec::with_capacity(cap), alloc) };
    for &(entry, body) in placed.iter() {
        let idx = ItemIndex(entry);
        let Some(found) = view.item(idx) else {
            return Err(ChainError::NoEntry { file, entry, body });
        };
        let kind = found.item.kind();
        if !body_fits_kind(body, kind) {
            return Err(ChainError::NotItsKind { file, entry, found: kind, body });
        }
        if only_entries.map_or(true, |wanted| wanted.binary_search(&entry).is_ok()) {
            let id = chain(view, idx);
            with alloc = alloc { rows.push((file, id, entry, body)); }
        }
    }
    by_chain_of(rows, 0, alloc)
}

fn body_fits_kind(body: BodyRef<'_>, kind: ItemKind) -> bool {
    match body {
        BodyRef::Free(_) => matches!(kind, ItemKind::Function | ItemKind::Const | ItemKind::Static),
        BodyRef::Member { kind: MemberKind::Fn, .. } => kind == ItemKind::Function,
        BodyRef::Member { kind: MemberKind::Const, .. } => kind == ItemKind::Const,
        BodyRef::Member { .. } => false,
    }
}

/// Each of `run` (an entry of `file`'s outline and its body, sorted by entry) keyed by its
/// entry's chain onto `rows`: the one check that the entry is there and is the body's kind.
fn chain_rows<'n>(
    file: u32,
    run: impl Iterator<Item = (u32, BodyRef<'n>)>,
    text: &str,
    outline: &Outline<'_>,
    chain: ChainOf<'_>,
    rows: &mut Vec<(u32, ContentId, u32, BodyRef<'n>)>,
) -> Result<(), ChainError<'n>> using alloc: Alloc<'_> {
    for (entry, body) in run {
        let Some(item) = usize::try_from(entry).ok().and_then(|at| outline.items().get(at)) else {
            return Err(ChainError::NoEntry { file, entry, body });
        };
        if !body_fits_kind(body, item.kind()) {
            return Err(ChainError::NotItsKind { file, entry, found: item.kind(), body });
        }
        rows.push((file, chain(outline, item, text), entry, body));
    }
    Ok(())
}

/// The rows sorted by `(file, chain, body)`. Two distinct outline entries in the same file sharing
/// one `(file, chain)` (a chain key bug, rule 21), or two identical `(file, chain, body)` rows,
/// are refused with [`ChainError::Collision`]. Multiple distinct `BodyRef`s at the exact same
/// `(file, chain, entry)` — produced when one physical file is mounted in multiple modules of the
/// same crate via `#[path = "..."]` — are all preserved in deterministic `BodyRef` order.
fn by_chain_of<'n>(mut rows: Covariant<'n, Vec<(u32, ContentId, u32, BodyRef<'n>)>>, unplaced: u32, alloc: Alloc<'n>) -> Result<ByChain<'n>, ChainError<'n>> {
    rows.sort_unstable_by(|a, b| (a.0, &a.1.0, a.3, a.2).cmp(&(b.0, &b.1.0, b.3, b.2)));
    for pair in rows.windows(2) {
        if let [first, second] = pair {
            if first.0 == second.0 && first.1 == second.1 && (first.2 != second.2 || first.3 == second.3) {
                return Err(ChainError::Collision { file: first.0, chain: first.1, first: first.3, second: second.3 });
            }
        }
    }
    let mut kept = with alloc = alloc { Covariant::new(Vec::with_capacity(rows.len()), alloc) };
    with alloc = alloc {
        kept.extend_from_iter(rows.iter().map(|&(file, chain, _, body)| (file, chain, body)));
    }
    Ok(ByChain { rows: kept, unplaced })
}

#[cfg(test)]
mod tests {
    use super::{BodyRef, ChainError, ContentId, Covariant, LibKey, Vec, by_chain_of};

    fn key(byte: u8) -> LibKey {
        LibKey(ContentId([byte; 32]))
    }

    #[test]
    fn by_chain_preserves_multi_mounted_same_entry_and_refuses_collisions() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let chain = ContentId([7u8; 32]);
        let body_a = BodyRef::Free(key(1));
        let body_b = BodyRef::Free(key(2));

        // Positive: two distinct BodyRefs at the exact same (file, chain, entry) — two mounts of
        // one physical file via `#[path = "..."]` — are both preserved.
        let multi = with alloc = alloc {
            let mut rows = Covariant::new(Vec::new(), alloc);
            rows.push((0, chain, 5, body_b));
            rows.push((0, chain, 5, body_a));
            rows
        };
        let by = crate::must_ok(by_chain_of(multi, 0, alloc), "multi-mounted same entry must succeed");
        let got = with alloc = alloc {
            let mut out = Covariant::new(Vec::new(), alloc);
            out.extend_from_iter(by.all(0, chain));
            out
        };
        assert_eq!(got.as_slice(), &[body_a, body_b]);
        // Negative control: singular lookup on multi-mounted `(file, chain)` must reject ambiguity.
        assert_eq!(by.get(0, chain), Err(ChainError::Ambiguous { file: 0, chain, first: body_a, second: body_b }));

        // Positive: singular lookup on unique `(file, chain)` succeeds.
        let unique_chain = ContentId([8u8; 32]);
        let single = with alloc = alloc {
            let mut rows = Covariant::new(Vec::new(), alloc);
            rows.push((0, unique_chain, 2, body_a));
            rows
        };
        let by_single = crate::must_ok(by_chain_of(single, 0, alloc), "unique entry must succeed");
        assert_eq!(by_single.get(0, unique_chain), Ok(Some(body_a)));
        assert_eq!(by_single.get(0, chain), Ok(None));

        // Negative 1: two DIFFERENT outline entries sharing one (file, chain) must collide.
        let diff_entry = with alloc = alloc {
            let mut rows = Covariant::new(Vec::new(), alloc);
            rows.push((0, chain, 4, body_a));
            rows.push((0, chain, 6, body_b));
            rows
        };
        assert!(matches!(by_chain_of(diff_entry, 0, alloc), Err(ChainError::Collision { file: 0, .. })));

        // Negative 2: duplicate identical (file, chain, entry, body) must collide.
        let dup_body = with alloc = alloc {
            let mut rows = Covariant::new(Vec::new(), alloc);
            rows.push((0, chain, 5, body_a));
            rows.push((0, chain, 5, body_a));
            rows
        };
        assert!(matches!(by_chain_of(dup_body, 0, alloc), Err(ChainError::Collision { file: 0, .. })));
    }
}
