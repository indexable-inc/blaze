//! Source and expansion outlines for the `FileItems` record.
//!
//! Items are in preorder. An item's own extent is file-relative, while its name,
//! signature, body, attributes and visibility are relative to the item. Digests
//! exclude those positions so an edit elsewhere preserves the item's identity.
//!
//! The grammar writes rows as items close and recovers after syntax errors. Parts
//! can be outlined independently and joined with [`Assembled`].

mod assembly;
mod chain;
mod digest;
mod flags;
#[cfg(test)]
mod names_digest;
mod parallel;
mod walk;

use core::fmt;

use blaze_own::{Alloc, cap::Vec};
use crate::scratch::{Guarded, guard};
use blaze_surface::{
    Attr, AttrSpan, BuildError, Edition, FileItems, Item, ItemFlags, ItemIndex, RecordBytes,
    SyntaxError,
};

pub use crate::parser_edition;
pub use crate::{
    Bodies, GenericsError, HeaderError, ImplHeader, body_paths, declared_lifetimes,
    detect_blaze_extensions, detect_verification_enabled, impl_delegate_expr, impl_header, impl_may_dangle_params, nested,
    place_bytes, syntax_kind,
    token_place,
};
pub use crate::{BpTree, BpTreeBuilder, BpTreeError, BpTreeView};
pub use assembly::Assembled;
pub use blaze_ids::ContentId;
pub(crate) use chain::file_chain;
pub use chain::{CHAIN_DOMAIN, chain_at, chain_digest, head_of, item_chain};
pub use parallel::{outline_parallel, outline_parallel_with_ranges};
pub use parser::{Extensions, SyntaxKind};
pub(crate) use walk::rows::copy_rendered_tokens;
pub(crate) use walk::rows::project;

pub use crate::{ITEM_DOMAIN, NAMES_DOMAIN, SIGNATURE_DOMAIN, SURFACE_DOMAIN};

// Bound eager reservations only. Larger outlines grow as rows arrive.
pub(super) const INITIAL_ROWS: usize = 1024;

/// The outline of `text`, a source file of `edition`, in `alloc`: every item it declares at any
/// module-level nesting, in source order, and the syntax errors of the parse. It always
/// returns: what did not parse is in [`Outline::errors`], and an item-level stretch the parser
/// could not read is an [`ItemDetail::Error`](blaze_surface::ItemDetail::Error) entry.
///
/// The parse is Rust's syntax, with none of blaze's syntax extensions on
/// (`parser::Extensions::NONE`).
///
/// Files larger than `u32::MAX` bytes cannot be represented by lexer offsets.
///
/// A `fn` body is read only as far as it may hold an item or a macro call ([`Bodies::Skipped`]):
/// the syntax errors are those outside the bodies it leaves unread.
pub fn outline<'a>(text: &str, edition: Edition, alloc: Alloc<'a>) -> Outline<'a> {
    outline_with(text, edition, Bodies::Skipped, alloc)
}

/// [`outline`], each entry's text fed to its digests as `F` says: [`ByTokens`] is [`outline`];
/// [`ByBytes`], every entry by its bytes, is the control that puts trivia back in the keys.
pub fn outline_fed_by<'a, F: Feed>(text: &str, edition: Edition) -> Outline<'a> using alloc: Alloc<'a> {
    source_outline::<SideBySide, F>(text, edition, Bodies::Skipped, Extensions::NONE, detect_verification_enabled(text))
}

pub use walk::OutlineScratch;

/// The outline functions, each growing in the caller's scratch (emptied first) and copying the
/// outline into `alloc` at its exact size. A worker makes one [`OutlineScratch`] in its own
/// allocator and hands it to every outline it makes.
impl OutlineScratch<'_> {
    /// The outline of `text`, a source file of `edition`, in `alloc` (see [`outline`] for what
    /// it holds).
    pub fn outline<'a>(&mut self, text: &str, edition: Edition, alloc: Alloc<'a>) -> Outline<'a> {
        self.outline_with(text, edition, Bodies::Skipped, alloc)
    }

    /// [`OutlineScratch::outline`], each entry's text fed to its digests as `F` says
    /// ([`outline_fed_by`]).
    pub fn outline_fed_by<'a, F: Feed>(
        &mut self,
        text: &str,
        edition: Edition,
    ) -> Outline<'a> using alloc: Alloc<'a> {
        walk::rows::outline::<SideBySide, F>(
            text,
            parser_edition(edition),
            Bodies::Skipped,
            Extensions::NONE,
            detect_verification_enabled(text),
            self,
        );
        self.out.copy_in(alloc)
    }

    /// The outline of `text` from its `tokens`, with no lexer ([`outline_tokens`]).
    pub fn outline_tokens<'a>(
        &mut self,
        text: &str,
        tokens: &TokenColumns<'_>,
        edition: Edition,
    ) -> Result<Outline<'a>, TokensRefused> using alloc: Alloc<'a> {
        walk::rows::outline_tokens::<SideBySide, ByTokens>(
            text,
            tokens,
            parser_edition(edition),
            self,
        )?;
        Ok(self.out.copy_in(alloc))
    }

    /// The outline of one part of a file ([`outline_item`]).
    pub fn outline_item<'a>(
        &mut self,
        part: &str,
        edition: Edition,
        alloc: Alloc<'a>,
    ) -> Outline<'a> {
        self.outline(part, edition, alloc)
    }

    /// [`OutlineScratch::outline`] with `fn` bodies read as `bodies` says ([`outline_with`]).
    pub fn outline_with<'a>(
        &mut self,
        text: &str,
        edition: Edition,
        bodies: Bodies,
        alloc: Alloc<'a>,
    ) -> Outline<'a> {
        with alloc = alloc { self.outline_with_extensions(text, edition, bodies, Extensions::NONE) }
    }

    /// [`OutlineScratch::outline_with`] with blaze syntax extensions on the parser
    /// ([`outline_with_extensions`]).
    pub fn outline_with_extensions<'a>(
        &mut self,
        text: &str,
        edition: Edition,
        bodies: Bodies,
        extensions: Extensions,
    ) -> Outline<'a> using alloc: Alloc<'a> {
        self.outline_with_syntax(text, edition, bodies, extensions, detect_verification_enabled(text))
    }

    /// Parse a slice using its parent file's syntax even when the slice omits the attributes.
    pub fn outline_with_syntax<'a>(
        &mut self,
        text: &str,
        edition: Edition,
        bodies: Bodies,
        extensions: Extensions,
        verification: parser::VerificationEnabled,
    ) -> Outline<'a> using alloc: Alloc<'a> {
        walk::rows::outline::<SideBySide, ByTokens>(
            text,
            parser_edition(edition),
            bodies,
            extensions,
            verification,
            self,
        );
        self.out.copy_in(alloc)
    }

    /// [`OutlineScratch::outline_with_extensions`] with the extensions `text`'s leading inner
    /// attributes declare ([`outline_auto_extensions`]).
    pub fn outline_auto_extensions<'a>(
        &mut self,
        text: &str,
        edition: Edition,
        bodies: Bodies,
    ) -> Outline<'a> using alloc: Alloc<'a> {
        let (extensions, verification) = crate::syntax_settings(text);
        self.outline_with_syntax(text, edition, bodies, extensions, verification)
    }

    /// [`OutlineScratch::outline_with`], its digests hashed by `C` ([`outline_hashed_by`]).
    pub fn outline_hashed_by<'a, C: Compress>(
        &mut self,
        text: &str,
        edition: Edition,
        bodies: Bodies,
    ) -> Outline<'a> using alloc: Alloc<'a> {
        walk::rows::outline::<C, ByTokens>(
            text,
            parser_edition(edition),
            bodies,
            Extensions::NONE,
            detect_verification_enabled(text),
            self,
        );
        self.out.copy_in(alloc)
    }
}

/// The outline of `text`, a text written from tokens (an expansion rendered), read back with no
/// lexer: `tokens` are its tokens as its writer has them, one [`TokenColumns::push`] each, in
/// order. `edition` is the file's, as [`outline`]'s is; each token's own is in its word.
///
/// The entries, digests, attributes, flags and parser findings match [`outline`] when the tokens
/// match the lexer's. The lexer's findings are absent because no lexing takes place.
///
/// Refused, by name ([`TokensRefused`]): a text longer than `u32::MAX` bytes, a token that
/// ends past the text or is cut inside one of its characters.
pub fn outline_tokens<'a>(
    text: &str,
    tokens: &TokenColumns<'_>,
    edition: Edition,
    alloc: Alloc<'a>,
) -> Result<Outline<'a>, TokensRefused> {
    let mut scratch = OutlineScratch::new_in(alloc);
    walk::rows::outline_tokens::<SideBySide, ByTokens>(
        text,
        tokens,
        parser_edition(edition),
        &mut scratch,
    )?;
    with alloc = alloc { Ok(scratch.into_outline()) }
}

pub use walk::rows::{DelimToken, LitToken, TokenColumns, TokensRefused};

/// The outline of an expansion's token record (drive.md D122 rule 3), with no text: names are
/// lexemes, every extent a `TokenRange`, every digest the record's token digest
/// (`file_items::walk::token_outline`).
pub use walk::token_outline::{
    TokenEntry, TokenOutline, TokenOutlineRefused, outline_token_record,
};

/// The outline of one part of a file ([`split_top_level`]), from its bytes and the edition
/// alone: [`outline`] of the part's text, so positions are relative to the part's start, and
/// the top-level disambiguators count only the part's entries until [`Assembled`] recounts
/// them.
pub fn outline_item<'a>(part: &str, edition: Edition, alloc: Alloc<'a>) -> Outline<'a> {
    outline(part, edition, alloc)
}

/// [`outline`] with `fn` bodies read as `bodies` says: [`Bodies::Skipped`] is [`outline`], and
/// [`Bodies::Parsed`] parses every body with the rest of the file.
pub fn outline_with<'a>(
    text: &str,
    edition: Edition,
    bodies: Bodies,
    alloc: Alloc<'a>,
) -> Outline<'a> {
    outline_with_extensions(text, edition, bodies, Extensions::NONE, alloc)
}

/// [`outline_with`] with explicit blaze syntax extensions ([`Extensions`]) enabled on the parser.
pub fn outline_with_extensions<'a>(
    text: &str,
    edition: Edition,
    bodies: Bodies,
    extensions: Extensions,
    alloc: Alloc<'a>,
) -> Outline<'a> {
    outline_with_syntax(text, edition, bodies, extensions, detect_verification_enabled(text), alloc)
}

/// For fragments inheriting their parent file's syntax, including the verification gate.
pub fn outline_with_syntax<'a>(
    text: &str,
    edition: Edition,
    bodies: Bodies,
    extensions: Extensions,
    verification: parser::VerificationEnabled,
    alloc: Alloc<'a>,
) -> Outline<'a> {
    with alloc = alloc {
        source_outline::<SideBySide, ByTokens>(text, edition, bodies, extensions, verification)
    }
}

/// [`outline_with_extensions`] using the blaze syntax extensions declared in `text`'s leading
/// `#![blaze::...]` inner attributes ([`detect_blaze_extensions`]).
pub fn outline_auto_extensions<'a>(
    text: &str,
    edition: Edition,
    bodies: Bodies,
    alloc: Alloc<'a>,
) -> Outline<'a> {
    outline_with_defaults(text, edition, bodies, Extensions::NONE, alloc)
}

/// Outlines a file with its unit's default extensions and the file's own attributes.
pub fn outline_with_defaults<'a>(
    text: &str,
    edition: Edition,
    bodies: Bodies,
    defaults: Extensions,
    alloc: Alloc<'a>,
) -> Outline<'a> {
    let (extensions, verification) = crate::syntax_settings(text);
    outline_with_syntax(text, edition, bodies, defaults.with(extensions), verification, alloc)
}

/// [`outline_with`], its digests hashed by `C`: the seam [`SideBySide`] and its twin
/// [`OneByOne`] are tested equal at.
pub fn outline_hashed_by<'a, C: Compress>(
    text: &str,
    edition: Edition,
    bodies: Bodies,
) -> Outline<'a> using alloc: Alloc<'a> {
    source_outline::<C, ByTokens>(text, edition, bodies, Extensions::NONE, detect_verification_enabled(text))
}

fn source_outline<'a, C: Compress, F: Feed>(
    text: &str,
    edition: Edition,
    bodies: Bodies,
    extensions: Extensions,
    verification: parser::VerificationEnabled,
) -> Outline<'a> using alloc: Alloc<'a> {
    let mut scratch = OutlineScratch::new_in(alloc);
    walk::rows::outline::<C, F>(text, parser_edition(edition), bodies, extensions, verification, &mut scratch);
    scratch.into_outline()
}

pub use digest::{ByBytes, ByTokens, Feed};

pub use crate::{
    Compress, OneByOne, PART_DOMAIN, Part, Resplit, SideBySide, Speculated, chunk_starts,
    SkipOptions, common_prefix, common_suffix, join, join_with, part_digest, part_digests, resplit,
    resplit_with, skip_options, speculate, speculate_with, split_top_level, split_top_level_par,
    split_top_level_par_with, split_top_level_with,
};

/// What [`outline`] gives: plain data in the allocator `'a` names, the working form of a file's
/// `FileItems` record ([`Outline::to_file_items`]).
pub struct Outline<'a> {
    items: Guarded<'a, Vec<Item>>,
    /// Preorder topology. The parser's in-progress scratch outline has no topology yet.
    topology: Option<BpTree<'a>>,
    attrs: Guarded<'a, Vec<Attr>>,
    file_attrs: AttrSpan,
    errors: Guarded<'a, Vec<SyntaxError>>,
    /// The errors' messages, one after another, each copied from a `&str`.
    messages: Guarded<'a, Vec<u8>>,
    /// Each top-level entry and its sibling key (its parent, kind and name or head), in order:
    /// what its disambiguator counts.
    keys: Guarded<'a, Vec<(ItemIndex, ContentId)>>,
    /// Each entry's names digest, beside `items`: what [`Outline::surface`]
    /// hashes. A column of the outline, not a field of blaze-surface's `Item`, so the record's
    /// form is unchanged; position-free, so a part's are the whole file's.
    names: Guarded<'a, Vec<ContentId>>,
    /// The digest of the file's inner attributes but its doc comments, by their text
    /// (`crate::names_digest::file_names_digest`): what the name solver reads of them, hashed
    /// first by [`Outline::surface`] (names-attr-4, rule 21).
    file_names: ContentId,
    /// The flags of the file's own tokens, outside every entry.
    own_flags: ItemFlags,
    /// `own_flags` and every entry's together.
    flags: ItemFlags,
    /// The blaze syntax extensions active when this outline was parsed.
    extensions: Extensions,
    verification: parser::VerificationEnabled,
}

impl Outline<'_> {
    /// Storage kept by the outline's owned columns and topology.
    pub fn retained_bytes(&self) -> usize {
        fn bytes<T>(column: &Vec<T>) -> usize {
            column.capacity().saturating_mul(core::mem::size_of::<T>())
        }
        bytes(&self.items)
            .saturating_add(bytes(&self.attrs))
            .saturating_add(bytes(&self.errors))
            .saturating_add(bytes(&self.messages))
            .saturating_add(bytes(&self.keys))
            .saturating_add(bytes(&self.names))
            .saturating_add(self.topology.as_ref().map_or(0, |tree| tree.as_bytes().len()))
    }

    /// Copy every column at its exact length into the caller's allocator. The names resolver
    /// uses this to move a file worker's result into the owning crate's frame.
    pub fn copy_in<'b>(&self, alloc: Alloc<'b>) -> Outline<'b> {
        with alloc = alloc {
            let mut out = self.copy_rows();
            out.topology = Some(match &self.topology {
                Some(topology) => topology.copy_in(),
                None => BpTree::from_items(&out.items),
            });
            out
        }
    }

    fn copy_rows<'b>(&self) -> Outline<'b> using alloc: Alloc<'b> {
        Outline {
            items: guard(Vec::from_slice(&self.items), alloc),
            topology: None,
            attrs: guard(Vec::from_slice(&self.attrs), alloc),
            file_attrs: self.file_attrs,
            errors: guard(Vec::from_slice(&self.errors), alloc),
            messages: guard(Vec::from_slice(&self.messages), alloc),
            keys: guard(Vec::from_slice(&self.keys), alloc),
            names: guard(Vec::from_slice(&self.names), alloc),
            file_names: self.file_names,
            own_flags: self.own_flags,
            flags: self.flags,
            extensions: self.extensions,
            verification: self.verification,
        }
    }

    /// The blaze syntax extensions active when this outline was parsed.
    pub fn extensions(&self) -> Extensions {
        self.extensions
    }

    /// The parse-wide gate used for every item and deferred body in this file.
    pub fn verification(&self) -> parser::VerificationEnabled {
        self.verification
    }

    /// Every flag the file's tokens set, its own and its entries' ([`ItemFlags`]).
    pub fn flags(&self) -> ItemFlags {
        self.flags
    }

    /// The flags of the file's own tokens, outside every entry (`#![..]`).
    pub fn own_flags(&self) -> ItemFlags {
        self.own_flags
    }

    /// The `FileItems` record of this outline of `text`, the file whose content is `file`, in
    /// `alloc`: every value the outline holds, and each entry's name's text. Refused only when
    /// the outline is not one of `text`, whose names it would cut.
    pub fn to_file_items<'b>(
        &self,
        text: &str,
        file: ContentId,
        alloc: Alloc<'b>,
    ) -> Result<RecordBytes<'b>, BuildError> {
        let parts = FileItems {
            file,
            text,
            items: &self.items,
            attrs: &self.attrs,
            file_attrs: self.file_attrs,
            errors: &self.errors,
            messages: &self.messages,
            file_flags: self.own_flags,
        };
        parts.write(alloc)
    }

    /// Every entry, in source order: an entry comes before the entries written inside it.
    pub fn items(&self) -> &[Item] {
        &self.items
    }

    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// The file's surface: what name resolution reads of it, never a body or a type. For each
    /// entry outside a function's body, in order, its kind, its parent's place and its names
    /// digest ([`Outline::names_digest`]: name, visibility, attributes, a struct's or variant's
    /// form, a `use` tree, an impl's header; the whole entry under a derive or an attribute
    /// macro, and a macro's or macro call's tokens). A body edit, and an edit to a type, a bound
    /// or a const's value, leaves it equal (the drive's `Surface` part; blaze-world's `names
    /// --records`). First the file's inner attributes but its doc comments, by their text
    /// (`file_names`): the root's `#![register_tool]`, `#![no_std]`, `#![no_core]`, a module's
    /// `#![cfg]`, which every module's lowering or the crate's prelude reads.
    pub fn surface(&self) -> ContentId {
        crate::names_digest::surface_digest(
            self.file_names,
            self.extensions,
            self.verification,
            &self.items,
            &self.names,
        )
    }

    /// The names digest of the entry at `at`, in [`NAMES_DOMAIN`]: what name resolution can
    /// observe of it without its types (`crate::names_digest`, which lists what the solver reads
    /// and what of it is digested).
    pub fn names_digest(&self, at: ItemIndex) -> ContentId {
        self.names.get(at.at()).copied().unwrap_or(ContentId([0; 32]))
    }

    /// The entry at `at`, or an error item if the index is outside this outline.
    pub fn item(&self, at: ItemIndex) -> &Item {
        self.items.get(at.at()).unwrap_or(&walk::PLACEHOLDER)
    }

    /// The compressed topology of the outline, indexed in the order of its items.
    pub fn topology(&self) -> BpTreeView<'_> {
        self.topology.as_ref().map_or_else(BpTreeView::empty, BpTree::view)
    }

    /// The enclosing item, if any.
    pub fn parent(&self, item: ItemIndex) -> Option<ItemIndex> {
        self.topology().parent(item.0).map(ItemIndex)
    }

    /// The first item directly inside this item, if any.
    pub fn first_child(&self, item: ItemIndex) -> Option<ItemIndex> {
        self.topology().first_child(item.0).map(ItemIndex)
    }

    /// The next sibling, including adjacent file-level items.
    pub fn next_sibling(&self, item: ItemIndex) -> Option<ItemIndex> {
        self.topology().next_sibling(item.0).map(ItemIndex)
    }

    /// The number of items in the subtree, including this item.
    pub fn subtree_size(&self, item: ItemIndex) -> u32 {
        self.topology().subtree_size(item.0)
    }

    /// The number of enclosing items. A file-level item has depth zero.
    pub fn depth(&self, item: ItemIndex) -> u32 {
        self.topology().depth(item.0)
    }

    /// The lowest common ancestor, including either input if it encloses the other.
    pub fn lca(&self, left: ItemIndex, right: ItemIndex) -> Option<ItemIndex> {
        self.topology().lca(left.0, right.0).map(ItemIndex)
    }

    /// The entries written directly in `parent` (in the file itself, for `None`), in order.
    pub fn children(&self, parent: Option<ItemIndex>) -> Children<'_> {
        let topology = self.topology();
        let next = match parent {
            None => (!topology.is_empty()).then_some(0),
            Some(parent) => topology.first_child(parent.0),
        };
        Children { items: &self.items, topology, next }
    }

    /// The attributes and doc comments of `item`.
    pub fn attrs(&self, item: &Item) -> &[Attr] {
        self.span(item.attrs)
    }

    /// The file's own inner attributes and doc comments (`#![..]`, `//!`).
    pub fn file_attrs(&self) -> &[Attr] {
        self.span(self.file_attrs)
    }

    fn span(&self, span: AttrSpan) -> &[Attr] {
        self.attrs.get(span.to_usize()).unwrap_or_default()
    }

    /// The syntax errors: the parser's, in the order it found them, then the lexer's.
    pub fn errors(&self) -> &[SyntaxError] {
        &self.errors
    }

    /// What `error`, one of [`Outline::errors`], says.
    pub fn message(&self, error: &SyntaxError) -> &str {
        let Some(bytes) = self.messages.get(error.message.to_usize()) else {
            return "invalid diagnostic range";
        };
        core::str::from_utf8(bytes).unwrap_or("invalid diagnostic encoding")
    }
}

/// The entries written directly in one entry or in the file ([`Outline::children`]).
pub struct Children<'o> {
    items: &'o [Item],
    topology: BpTreeView<'o>,
    next: Option<u32>,
}

impl<'o> Iterator for Children<'o> {
    type Item = (ItemIndex, &'o Item);

    fn next(&mut self) -> Option<Self::Item> {
        let index = ItemIndex(self.next?);
        self.next = self.topology.next_sibling(index.0);
        Some((index, self.items.get(index.at())?))
    }
}

impl PartialEq for Outline<'_> {
    fn eq(&self, other: &Outline<'_>) -> bool {
        self.items.as_slice() == other.items.as_slice()
            && self.attrs.as_slice() == other.attrs.as_slice()
            && self.file_attrs == other.file_attrs
            && self.errors.as_slice() == other.errors.as_slice()
            && self.messages.as_slice() == other.messages.as_slice()
            && self.keys.as_slice() == other.keys.as_slice()
            && self.names.as_slice() == other.names.as_slice()
            && self.file_names == other.file_names
            && self.own_flags == other.own_flags
            && self.flags == other.flags
            && self.extensions == other.extensions
            && self.verification == other.verification
    }
}

impl Eq for Outline<'_> {}

impl fmt::Debug for Outline<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Outline")
            .field("items", &self.items.as_slice())
            .field("attrs", &self.attrs.as_slice())
            .field("file_attrs", &self.file_attrs)
            .field("errors", &self.errors.as_slice())
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod extensions_tests {
    use blaze_surface::ItemKind;

    use super::{
        Assembled, Bodies, Edition, Extensions, ItemIndex, OutlineScratch, chain_at,
        detect_blaze_extensions, guard, outline, parser_edition,
    };

    #[test]
    fn zir_projection_recovers_and_preserves_exact_rows() -> Result<(), crate::ParseError> {
        let text = concat!(
            "#![no_std]\n",
            "mod outer {\n",
            "#![cfg(all())]\n",
            "#[cfg(any())] pub(in crate::outer) struct Packet(u8);\n",
            "const BROKEN: u8 = ;\n",
            "unsafe fn sibling() { helper!(); }\n",
            "}",
        );
        let alloc = blaze_own::testing::heap().alloc();
        let exact = outline(text, Edition::E2024, alloc);
        assert!(!exact.errors().is_empty());
        let file = guard(
            with alloc = alloc { crate::outline(text, parser_edition(Edition::E2024)) }?,
            alloc,
        );
        let zir = file.view().outline();
        assert_eq!(zir.surface(), Some(exact.surface()));
        assert!(zir.surface_items().map(|entry| entry.item).eq(exact.items().iter().copied()));
        assert!(zir.file_attrs().eq(exact.file_attrs().iter().copied()));
        for item in exact.items() {
            assert!(zir.attrs(item).eq(exact.attrs(item).iter().copied()));
        }
        let count = exact.topology().len();
        assert_eq!(usize::try_from(count), Ok(exact.len()));
        for at in (0..count).map(ItemIndex) {
            assert_eq!(zir.names_digest(at), Some(exact.names_digest(at)));
            assert_eq!(zir.view().item_chain(at), Some(chain_at(&exact, at, text)));
        }
        assert!(zir.errors().eq(exact.errors().iter().copied()));
        for error in exact.errors() {
            assert_eq!(zir.message(error), Some(exact.message(error)));
        }
        assert!(zir.surface_items().any(|entry| entry.name == "sibling"));
        Ok(())
    }

    #[test]
    fn bp_tree_outline_children() -> Result<(), core::num::TryFromIntError> {
        let alloc = blaze_own::testing::heap().alloc();
        let first = "mod m { struct S { x: u32 } fn f() {} } fn repeated() {}";
        let second = "enum E { A, B(u32) } fn repeated() {}";
        let left = outline(first, Edition::E2024, alloc);
        let right = outline(second, Edition::E2024, alloc);
        let parts = [(0, &left), (u32::try_from(first.len())?, &right)];
        let placed = with alloc = alloc { Assembled::new(parts.into_iter()) };
        for (index, item) in placed.items().enumerate() {
            assert_eq!(placed.item(ItemIndex(u32::try_from(index)?)), item);
        }
        let assembled = with alloc = alloc { placed.to_outline() };
        let copied = assembled.copy_in(alloc);
        for outline in [&left, &right, &assembled, &copied] {
            let topology = outline.topology();
            assert_eq!(usize::try_from(topology.len())?, outline.items().len());
            for (index, item) in outline.items().iter().enumerate() {
                let index = ItemIndex(u32::try_from(index)?);
                assert_eq!(outline.parent(index), item.parent);
                assert_eq!(outline.subtree_size(index), item.end.0 - index.0);
                let ancestors = core::iter::successors(Some(index), |&id| outline.item(id).parent);
                assert_eq!(usize::try_from(outline.depth(index))?, ancestors.clone().count() - 1);
                for other in (0..topology.len()).map(ItemIndex) {
                    let expected = ancestors.clone().find(|&ancestor| {
                        ancestor.0 <= other.0 && other.0 < outline.item(ancestor).end.0
                    });
                    assert_eq!(outline.lca(index, other), expected);
                }
            }
            for parent in
                core::iter::once(None).chain((0..topology.len()).map(|id| Some(ItemIndex(id))))
            {
                let expected = (0..topology.len())
                    .zip(outline.items())
                    .filter(|(_, item)| item.parent == parent)
                    .map(|(index, _)| ItemIndex(index));
                assert!(outline.children(parent).map(|(index, _)| index).eq(expected.clone()));
                let mut expected = expected.peekable();
                if let Some(parent) = parent {
                    assert_eq!(outline.first_child(parent), expected.peek().copied());
                }
                while let Some(child) = expected.next() {
                    assert_eq!(outline.next_sibling(child), expected.peek().copied());
                }
            }
        }
        Ok(())
    }

    #[test]
    fn detect_and_outline_uniq_and_records_extensions() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let src = "//! UI module\n#![blaze::uniq]\n#![blaze::records]\nfn obj_row(ui: &uniq UiWorld, p: { name: &str, depth: u32 = 0, open: bool = false }) {}\n";
        let detected = detect_blaze_extensions(src);
        assert_eq!(detected, Extensions::UNIQ.with(Extensions::RECORDS));

        let mut scratch = OutlineScratch::new_in(alloc);
        let out = with alloc = alloc {
            scratch.outline_auto_extensions(src, Edition::E2024, Bodies::Skipped)
        };
        assert_eq!(out.extensions(), Extensions::UNIQ.with(Extensions::RECORDS));
        assert!(
            out.errors().is_empty(),
            "expected zero syntax errors with auto extensions, got {:?}",
            out.errors()
        );
        assert_eq!(out.items().len(), 1);
        assert_eq!(out.items()[0].kind(), ItemKind::Function);
        assert_eq!(out.items()[0].name.map(|n| out.items()[0].text(src, n)), Some("obj_row"));

        // Surface digest is sensitive to active syntax extensions even without inner attributes.
        let plain = "fn f(x: &u32) {}\n";
        let s_none = with alloc = alloc {
            scratch.outline_with_extensions(plain, Edition::E2024, Bodies::Skipped, Extensions::NONE).surface()
        };
        let s_uniq = with alloc = alloc {
            scratch.outline_with_extensions(plain, Edition::E2024, Bodies::Skipped, Extensions::UNIQ).surface()
        };
        assert_ne!(s_none, s_uniq, "extensions must participate in Outline::surface()");
    }

    #[test]
    fn detect_compute_numeric_schedule_and_edition_2027_extensions() {
        assert_eq!(detect_blaze_extensions("#![blaze::compute]\nfn f() {}\n"), Extensions::COMPUTE);
        assert_eq!(detect_blaze_extensions("#![blaze::numeric]\nfn f() {}\n"), Extensions::NUMERIC);
        assert_eq!(
            detect_blaze_extensions("#![blaze::schedule]\nfn f() {}\n"),
            Extensions::SCHEDULE
        );
        assert_eq!(
            detect_blaze_extensions(
                "#![blaze::compute]\n#![blaze::numeric]\n#![blaze::schedule]\nfn f() {}\n"
            ),
            Extensions::COMPUTE.with(Extensions::NUMERIC).with(Extensions::SCHEDULE),
        );
        assert_eq!(
            detect_blaze_extensions("#![blaze::edition = \"2027\"]\nfn f() {}\n"),
            Extensions::BLAZE_2027
        );
        assert_eq!(
            detect_blaze_extensions("#![blaze::edition=\"2027\"]\nfn f() {}\n"),
            Extensions::BLAZE_2027
        );
        assert_eq!(
            detect_blaze_extensions(
                "//! doc\n#![no_std]\n#![blaze::edition = \"2027\"]\nfn f() {}\n"
            ),
            Extensions::BLAZE_2027,
        );
        assert_eq!(
            detect_blaze_extensions("#![blaze::edition = \"2026.11\"]\nfn f() {}\n"),
            Extensions::ALL_BLAZE
        );
        assert_eq!(
            detect_blaze_extensions(
                "#![blaze::edition = \"2026.11\"]\n#![blaze::compute]\nfn f() {}\n"
            ),
            Extensions::ALL_BLAZE,
        );
        assert_eq!(
            detect_blaze_extensions("#![blaze::enum_literals]\nfn f() {}\n"),
            Extensions::ENUM_LITERALS
        );
        assert_eq!(
            detect_blaze_extensions("#![blaze::edition = \"unknown\"]\nfn f() {}\n"),
            Extensions::NONE
        );
        assert_eq!(
            detect_blaze_extensions("#![blaze::edition_extra = \"2027\"]\nfn f() {}\n"),
            Extensions::NONE
        );
        assert_eq!(detect_blaze_extensions("#[blaze::compute]\nfn f() {}\n"), Extensions::NONE);

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut scratch = OutlineScratch::new_in(alloc);
        let src = "#![blaze::edition = \"2027\"]\nfn kernel(x: &u32) {}\n";
        let out = with alloc = alloc {
            scratch.outline_auto_extensions(src, Edition::E2024, Bodies::Skipped)
        };
        assert_eq!(out.extensions(), Extensions::BLAZE_2027);
        assert!(
            out.errors().is_empty(),
            "expected zero syntax errors for edition 2027, got {:?}",
            out.errors()
        );
        assert_eq!(out.items().len(), 1);
        assert_eq!(out.items()[0].name.map(|n| out.items()[0].text(src, n)), Some("kernel"));
    }

    #[test]
    fn outline_surface_digest_changes_for_each_new_extension_bit() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut scratch = OutlineScratch::new_in(alloc);
        let plain = "fn f(x: &u32) {}\n";
        let sets = [
            Extensions::NONE,
            Extensions::UNIQ,
            Extensions::ERROR_UNIONS,
            Extensions::RECORDS,
            Extensions::COMPUTE,
            Extensions::NUMERIC,
            Extensions::SCHEDULE,
            Extensions::ENUM_LITERALS,
            Extensions::BLAZE_2027,
        ];
        let surfaces = sets.map(|ext| with alloc = alloc {
            scratch.outline_with_extensions(plain, Edition::E2024, Bodies::Skipped, ext).surface()
        });
        for i in 0..sets.len() {
            for j in (i + 1)..sets.len() {
                assert_ne!(
                    surfaces[i], surfaces[j],
                    "Outline::surface() must differ between {:?} and {:?}",
                    sets[i], sets[j],
                );
            }
        }
    }
}
