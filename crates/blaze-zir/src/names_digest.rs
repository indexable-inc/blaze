//! Each entry's names digest ([`names_digests`]): what name resolution can observe of the entry
//! without its types (docs/plan/design/read-addressed.md, "End state: what an edit costs",
//! the Surface row and piece 2). [`surface_digest`] hashes these in
//! place of the signature digests, so an edit to a parameter's, a field's or a return type, a
//! bound, a where clause, a const's value or a doc comment leaves a file's surface equal and its
//! crate's names are not solved again; a rename, a visibility, an attribute, a variant, a struct's
//! form or a new member moves it.
//!
//! # What the name solver reads of an entry (blaze-scope task/lower.rs, `Lower::item`,
//! `Lower::assoc`, `Lower::attrs`, `Lower::vis`, `Lower::impl_header`, `Lower::fn_like_call`)
//!
//! | Field it reads | How | In the digest |
//! |---|---|---|
//! | `detail`'s kind | the arm taken, the key's kind tag | the kind byte |
//! | `name` | declared, keyed | its text |
//! | `visibility` | every declaration's `WrittenVis`, `pub(in path)`'s path | its form and the path's text |
//! | `attrs` (all but `Doc`) | `cfg`, `cfg_attr`, `derive`, `path`, `macro_use`, `macro_export`, `lang`, `proc_macro*`, `rustc_builtin_macro`, attribute macros | each one's text and whether inner |
//! | `body`'s first byte (struct, variant) | unit or tuple struct also a value; a braced variant is no value | the form byte |
//! | `Fn`/`Const`/`Static`'s `body_holds_items` | `BodySrc::of`: the body's blocks are scanned for items | the flag, and the body-elided structural digest (`nested::digest_body_blocks`) when set |
//! | the whole text under an attribute macro or a derive | the call's input (`CallSrc::input`) | the entry's raw bytes, including its children |
//! | `Impl`'s header (`impl_header`: the signature without its outer attributes) | the impl's trait path, self type and parameters | [`Item::signature_hash`] |
//! | `Use`'s `tree` | `use_leaves` | its text |
//! | `ExternCrate`'s `rename` | the name it binds | its form and text |
//! | `Mod`'s `inline`, `path` | the module's file | the flag and the path's text |
//! | `MacroRules`'s `exported` and body; `MacroDef`'s body | the rules' shapes, the macro's tokens | the entry's raw bytes |
//! | `MacroCall`'s `path` and `input` | the call's path and its tokens | the entry's raw bytes |
//! | `ExternBlock` | its entries are lowered in its place | its ABI's text |
//! | `Error`, `Unhandled` | a note | the entry's raw bytes |
//! | `range` (`ItemText::text`, `Member::text`, `Loc`) | where its text is: a position, not a name | no: positions are not in a surface (rule 71) |
//!
//! Not in it: parameter and return types, field types (`Field`'s `ty`, `default`), a variant's
//! discriminant, generics and their bounds, where clauses, bodies, a const's or static's type and
//! value, doc comments, comments and whitespace outside an attribute, and the entry's place in the
//! file. An entry whose text the solver hands on whole (a derive's or an attribute macro's input,
//! a macro's tokens, a body it scans) is digested whole, so nothing that entry's expansion can see
//! is left out (AGENTS.md rule 21, `keys-cover-every-input`).
//!
//! An attribute is taken to be an attribute macro, or to hold one (`cfg_attr`, `unsafe(..)`),
//! unless its name is [`inert`] (`blaze_surface::builtin_attrs`, the solver's own list) or a `rustc_`
//! name, or its path starts with a tool of `blaze_surface::tool_attrs::TOOLS`: a name missing from
//! the list only costs a solve, never an answer. Entries the solver lowers for attribute macros
//! (`Lower::item`: the file's, a module's and an extern block's; `Lower::assoc`: a trait's and an
//! impl's members) have attribute macros called with their text; a variant and a field have none
//! called directly, so theirs do not make the entry whole: a derive or an attribute macro on their
//! owner does.
//!
//! The file's own inner attributes are no entry's: [`file_names_digest`] holds each one's text
//! but a doc comment's (blaze-scope task/lower.rs `file_attrs`: the root's `register_tool`,
//! `no_std`, `no_core`, `recursion_limit`, a module's `cfg`, `macro_use`, `no_implicit_prelude`),
//! and [`surface_digest`] hashes it first (names-attr-4).

#![blaze::spelling_table = "builtin attribute names classified before computing the names digest"]

use blaze_ids::{ContentId, Domain};
use blaze_own::{Alloc, cap::Vec};

use crate::scratch::Guarded;
use crate::{Extensions, split::Compress};
use blaze_surface::builtin_attrs::BUILTIN_ATTRS;
use blaze_surface::tool_attrs::TOOLS;
use blaze_surface::{Attr, AttrKind, Item, ItemDetail, Range, Rename, WrittenVis};

const BATCH: usize = 64;
const BATCH_BYTES: usize = 32 * 1024;

/// [`NAMES_DOMAIN`](crate::NAMES_DOMAIN), its context key derived once.
static NAMES: Domain = Domain::new(crate::NAMES_DOMAIN);

/// The domain of [`file_names_digest`].
static FILE_NAMES: Domain = Domain::new("blaze v2 file inner attributes names 1");

/// Whether an attribute named `name` makes the name solver read no item text: a built-in
/// attribute (`blaze_surface::builtin_attrs::BUILTIN_ATTRS`, the list the solver's lowering
/// reads), so the solver never calls it as an attribute macro and reads only the attribute's own
/// text, which the digest holds. Left out on purpose: `cfg_attr` and `unsafe` (each holds another
/// attribute), `derive` and `derive_const` (the item is the derive's input), `global_allocator`
/// (the item is its expansion's input: blaze-expand global_allocator.rs writes the static back
/// with the allocator fns), `cfg_eval` and `define_opaque` (built-in attribute macros), and a
/// derive's helper (`default`). Bare `#[test]` / `#[bench]` on a plain `fn` is handled directly in
/// [`takes_the_item`] so parameterized `#[test(..)]` or non-`fn` uses remain conservatively whole.
fn inert(name: &str) -> bool {
    BUILTIN_ATTRS.binary_search(&name).is_ok() && !matches!(name, "cfg_attr" | "unsafe")
}

/// Each entry of `items` (an outline of `text` in the edition whose hash byte is `edition`, its
/// `hash` and `signature_hash` set, its attributes in `attrs`) its names digest, in order, into
/// `out` (emptied first). The messages are copied into `scratch` and hashed side by side by `C`,
/// up to [`BATCH`] or [`BATCH_BYTES`] at a time, as the entries' other digests are
/// (crate::digest): the same bytes as one hasher an entry gives (`names_digest`, the definition,
/// in the tests), a message being short and a hasher's fixed cost most of a short one's.
pub(crate) fn names_digests<C: Compress>(
    text: &str,
    edition: u8,
    items: &[Item],
    attrs: &[Attr],
    out: &mut Guarded<'_, Vec<ContentId>>,
    scratch: &mut Vec<u8>,
) using alloc: Alloc<'_> {
    // The outline can outlive the scratch that batches its messages.
    let output = out.alloc();
    let additional = items.len().saturating_sub(out.len());
    with alloc = output { out.reserve(additional) }
    out.clear();
    scratch.clear();
    let mut ends = [0usize; BATCH + 1];
    let mut count = 0;
    for (at, item) in items.iter().enumerate() {
        let calls_macros =
            item.parent.map_or(true, |parent| items.get(parent.at()).map_or(true, |owner| lowered_one_by_one(owner.detail)));
        let mut sink = Message(|bytes: &[u8]| with alloc = alloc { scratch.extend_from_slice(bytes) });
        if let Some(attrs) = attrs.get(item.attrs.to_usize()) {
            message(&mut sink, text, edition, item, attrs, calls_macros);
        } else {
            sink.part(b"invalid attribute span").id(&item.hash);
            if let Some(source) = item.range.get(text) {
                sink.part(source.as_bytes());
            }
        }
        count += 1;
        let Some(end) = ends.get_mut(count) else { return };
        *end = scratch.len();
        if count == BATCH || scratch.len() >= BATCH_BYTES || at + 1 == items.len() {
            let mut inputs: [&[u8]; BATCH] = [&[]; BATCH];
            let Some(inputs) = inputs.get_mut(..count) else { return };
            let mut start = 0;
            for (input, &end) in inputs.iter_mut().zip(ends.iter().skip(1)) {
                let Some(bytes) = scratch.get(start..end) else { return };
                *input = bytes;
                start = end;
            }
            let mut digests = [[0u8; 32]; BATCH];
            let Some(digests) = digests.get_mut(..count) else { return };
            C::derive_many(NAMES.context_key(), inputs, digests);
            with alloc = output {
                out.extend_from_iter(digests.iter().map(|digest| ContentId(*digest)));
            }
            scratch.clear();
            count = 0;
        }
    }
}

/// The digest of a file's inner attributes `attrs` (its `file_attrs`) in `text`: each one's text
/// but a doc comment's, in order. What the name solver reads of them (names-attr-4): an edit to
/// `#![register_tool(x)]` moves it, a crate doc comment or blank lines between them do not.
pub fn file_names_digest(text: &str, attrs: &[Attr]) -> ContentId {
    let mut hasher = blaze_ids::Hasher::of(&FILE_NAMES);
    for attr in attrs {
        if attr.kind == AttrKind::Doc {
            continue;
        }
        if let Some(written) = attr.range.get(text) {
            hasher.part(written.as_bytes());
        } else {
            hasher.part(&[0xff]).part(text.as_bytes());
        }
    }
    hasher.finish()
}

/// Whether the solver calls attribute macros on entries written directly in an entry of `detail`:
/// modules and extern blocks (`Lower::item`), plus traits and impls (`Lower::assoc`). A struct's,
/// enum's, union's and variant's children (variants and fields) are not lowered with attribute
/// macros of their own. Any other owner is taken as one that does.
pub const fn lowered_one_by_one(detail: ItemDetail) -> bool {
    !matches!(
        detail,
        ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union | ItemDetail::Variant { .. }
    )
}

/// The names digest of `item`, an entry of an outline of `text`, whose attributes are `attrs`;
/// `calls_macros`: whether an attribute macro on it is called with its text. The definition:
/// [`message`] streamed through one hasher in [`NAMES_DOMAIN`](crate::NAMES_DOMAIN), which
/// [`names_digests`] is tested equal to.
pub fn names_digest(
    text: &str,
    edition: u8,
    item: &Item,
    attrs: &[Attr],
    calls_macros: bool,
) -> ContentId using alloc: Alloc<'_> {
    let mut hasher = blaze_ids::Hasher::of(&NAMES);
    let mut sink = Message(|bytes: &[u8]| {
        hasher.update(bytes);
    });
    message(&mut sink, text, edition, item, attrs, calls_macros);
    hasher.finish()
}

/// The message a names digest is the digest of, into `sink`: one definition, whether the bytes
/// are streamed through a hasher or copied to be hashed side by side with other entries'.
fn message(
    sink: &mut Message<impl FnMut(&[u8])>,
    text: &str,
    edition: u8,
    item: &Item,
    attrs: &[Attr],
    calls_macros: bool,
) using alloc: Alloc<'_> {
    let Some(source) = item.range.get(text) else {
        sink.part(b"invalid item range").id(&item.hash);
        return;
    };
    // A malformed relative span must invalidate on every edit to its owner.
    let written_at = |range: Range| range.get(source).unwrap_or(source);
    let own = |range: Range| written_at(range).as_bytes();
    sink.part(&[edition, item.kind().byte()]);
    match item.name {
        Some(name) => sink.part(&[1]).part(own(name)),
        None => sink.part(&[0]),
    };
    match item.visibility {
        WrittenVis::Private => sink.part(&[0]),
        WrittenVis::Pub => sink.part(&[1]),
        WrittenVis::Crate => sink.part(&[2]),
        WrittenVis::Super => sink.part(&[3]),
        WrittenVis::SelfOnly => sink.part(&[4]),
        WrittenVis::In(path) => sink.part(&[5]).part(own(path)),
        WrittenVis::WithoutIn(path) => sink.part(&[6]).part(own(path)),
    };
    let mut whole = false;
    for attr in attrs {
        // `Lower::attrs` passes over a doc comment and `#[doc ..]`.
        if attr.kind == AttrKind::Doc {
            continue;
        }
        let written = written_at(attr.range);
        sink.part(&[u8::from(attr.inner)]).part(written.as_bytes());
        whole |= calls_macros && takes_the_item(attr.kind, written, item.detail);
    }
    match item.detail {
        ItemDetail::Fn { body_holds_items }
        | ItemDetail::Const { body_holds_items }
        | ItemDetail::Static { body_holds_items } => {
            sink.part(&[u8::from(body_holds_items)]);
            // `BodySrc::of`: a body that holds items, or a signature whose const generic
            // arguments / `where` clause write a block with items or macros, is scanned for the
            // modules its blocks make. `nested::digest_body_blocks` hashes only the body's
            // written-block tree, gating `#[cfg]`/`#[cfg_attr]` attributes, inner items, and
            // macro invocations (eliding ordinary expression/statement tokens, non-written
            // blocks, and pure bare `STD_EXPR_MACROS` arguments; shadowed std macros are guarded
            // in `engine_names.rs` via `shadowed_in_names`). Unbalanced delimiters return
            // `whole = true`.
            let sig = written_at(item.signature);
            let sig_writes = crate::nested::has_writing_block(sig);
            if sig_writes {
                // Signature-level head blocks/macros are not covered by `engine_names.rs`'s
                // `body_holds_items` shadow guard, so hash the signature itself whenever it
                // writes a block or calls a macro (e.g. a shadowed `line!(A)` -> `line!(B)`).
                sink.id(&item.signature_hash);
            }
            if body_holds_items {
                whole |=
                    crate::nested::digest_body_blocks(source, &mut |bytes| {
                        sink.part(bytes);
                    });
            }
        }
        ItemDetail::Struct => {
            sink.part(&form(source, item));
            let body = source;
            // ADTs are not guarded by `engine_names.rs`'s `body_holds_items` shadow check, so
            // any ADT with a writing block or direct macro call (which may shadow a name in
            // `STD_EXPR_MACROS`) hashes whole.
            if crate::nested::adt_has_writing_block(body) {
                whole = true;
            }
        }
        ItemDetail::Variant { discriminant: _ } => {
            sink.part(&form(source, item));
        }
        ItemDetail::Enum | ItemDetail::Union => {
            let body = source;
            if crate::nested::adt_has_writing_block(body) {
                whole = true;
            }
        }
        ItemDetail::Trait => {
            let head = crate::nested::trait_head(source);
            if crate::nested::has_writing_block(head) {
                sink.part(head.as_bytes());
            }
        }
        ItemDetail::TraitAlias | ItemDetail::TypeAlias => {
            let body = source;
            if crate::nested::has_writing_block(body) {
                whole = true;
            }
        }
        ItemDetail::Field { ty: _, default: _ } => {}
        ItemDetail::Impl => {
            // `Lower::impl_header`: the header, every byte of it, is read for the impl's trait,
            // self type and parameters.
            sink.id(&item.signature_hash);
        }
        ItemDetail::Mod { inline, path } => {
            sink.part(&[u8::from(inline)]);
            optional(sink, path.map(own));
        }
        ItemDetail::Use { tree } => optional(sink, tree.map(own)),
        ItemDetail::ExternCrate { rename } => {
            match rename {
                Rename::Same => sink.part(&[0]),
                Rename::To(to) => sink.part(&[1]).part(own(to)),
                Rename::Underscore => sink.part(&[2]),
            };
        }
        ItemDetail::ExternBlock { abi } => optional(sink, abi.map(own)),
        ItemDetail::MacroRules { exported } => {
            sink.part(&[u8::from(exported)]);
            whole = true;
        }
        ItemDetail::MacroDef | ItemDetail::MacroCall { path: _, input: _ } | ItemDetail::Error => {
            whole = true
        }
        ItemDetail::Unhandled { syntax } => {
            sink.part(&syntax.to_le_bytes());
            whole = true;
        }
    }
    if whole {
        // A macro can observe layout inside children whose item hashes omit trivia.
        sink.part(&[1]).id(&item.hash).part(source.as_bytes());
    } else {
        sink.part(&[0]);
    }
}

/// `bytes`, or that there are none, into `sink`.
fn optional(sink: &mut Message<impl FnMut(&[u8])>, bytes: Option<&[u8]>) {
    match bytes {
        Some(bytes) => sink.part(&[1]).part(bytes),
        None => sink.part(&[0]),
    };
}

/// A struct's or a variant's form as the solver reads it (`Lower::item`'s `Struct` and `Enum`
/// arms): the first byte of its body, trimmed, `(` for a tuple form, `{` for a braced one, and
/// none for a unit one.
fn form(text: &str, item: &Item) -> [u8; 2] {
    match item.body {
        None => [0, 0],
        Some(body) => match body.get(text).unwrap_or(text).trim_start().as_bytes().first() {
            None => [1, 0],
            Some(&first) => [2, first],
        },
    }
}

/// Whether `written` is a bare `#[test]` or `#[bench]` outer attribute with no arguments and no
/// path prefix. Parameterized (`#[test(args)]`, `#[test = "x"]`), inner (`#![test]`), or
/// path-qualified (`#[my_macros::test]`) attributes return `false` so [`takes_the_item`]
/// conservatively hashes the whole item.
fn is_bare_test_attr(written: &str) -> bool {
    let Some(rest) = written.trim().strip_prefix('#') else { return false };
    let Some(rest) = rest.trim_start().strip_prefix('[') else { return false };
    let Some(inner) = rest.strip_suffix(']') else { return false };
    matches!(inner.trim(), "test" | "bench")
}

/// Whether an attribute of `kind` written `written` (`#[..]` or `#![..]`) may hand its entry's
/// whole text to a macro: a derive, an attribute macro, or one that holds another attribute.
///
/// Bare `#[test]` / `#[bench]` on a `fn` item does not set `whole = true` (its attribute text,
/// name, visibility, and `body_holds_items` are still hashed into `SURFACE`); if a crate shadows
/// `test` / `bench` with a user attribute proc-macro, `engine_names.rs` records
/// `definition_cell(entry_name)` in `CrateScope`'s read list (rule 21).
fn takes_the_item(kind: AttrKind, written: &str, detail: ItemDetail) -> bool {
    match kind {
        AttrKind::Doc | AttrKind::Cfg | AttrKind::Path { literal: _ } | AttrKind::MacroExport => {
            false
        }
        AttrKind::CfgAttr => true,
        AttrKind::Other => {
            if matches!(detail, ItemDetail::Fn { .. }) && is_bare_test_attr(written) {
                return false;
            }
            match head(written) {
                Head::Name(name) => !(name.starts_with("rustc_") || inert(name)),
                Head::Path(first) => !TOOLS.contains(&first),
                Head::Unread => true,
            }
        }
    }
}

/// The path an attribute starts with, as far as [`takes_the_item`] needs it.
enum Head<'t> {
    /// One segment: its name.
    Name(&'t str),
    /// Two or more: the first.
    Path(&'t str),
    /// Neither read: an absolute path, a raw name or a form not expected.
    Unread,
}

/// The [`Head`] of `written`, an attribute's text from its `#`.
fn head(written: &str) -> Head<'_> {
    let Some(rest) = written.trim_start().strip_prefix('#') else { return Head::Unread };
    let rest = rest.trim_start();
    let rest = rest.strip_prefix('!').unwrap_or(rest).trim_start();
    let Some(rest) = rest.strip_prefix('[') else { return Head::Unread };
    let rest = rest.trim_start();
    let len = rest.bytes().take_while(|byte| byte.is_ascii_alphanumeric() || *byte == b'_').count();
    if len == 0 {
        return Head::Unread;
    }
    // The prefix contains only ASCII, so its end is a UTF-8 boundary.
    let Some((first, after)) = rest.get(..len).zip(rest.get(len..)) else { return Head::Unread };
    if after.starts_with('#') || after.as_bytes().first().is_some_and(|b| !b.is_ascii()) {
        // A raw name or a Unicode continuation may extend a built-in prefix.
        return Head::Unread;
    }
    if after.trim_start().starts_with("::") { Head::Path(first) } else { Head::Name(first) }
}

struct Message<F>(F);

impl<F: FnMut(&[u8])> Message<F> {
    fn part(&mut self, bytes: &[u8]) -> &mut Self {
        (self.0)(&u64::try_from(bytes.len()).unwrap_or(u64::MAX).to_le_bytes());
        (self.0)(bytes);
        self
    }

    fn id(&mut self, id: &ContentId) -> &mut Self {
        (self.0)(&id.0);
        self
    }
}

/// The file surface from its exact name digests and complete source-ordered entries.
pub fn surface_digest(
    file_names: ContentId,
    extensions: Extensions,
    verification: parser::VerificationEnabled,
    items: &[Item],
    names: &[ContentId],
) -> ContentId {
    let mut hasher = blaze_ids::Hasher::new(crate::SURFACE_DOMAIN);
    hasher.id(&file_names);
    if items.len() != names.len() {
        let count = u64::try_from(items.len()).unwrap_or(u64::MAX);
        hasher.part(b"invalid names count").part(&count.to_le_bytes());
        for name in names {
            hasher.id(name);
        }
        for item in items {
            hasher.id(&item.hash);
        }
    }
    if extensions != Extensions::NONE {
        hasher.part(&[extensions.bits()]);
    }
    if verification.is_enabled() {
        hasher.part(b"blaze_verify");
    }
    let mut at = 0;
    while let Some((item, name)) = items.get(at).zip(names.get(at)) {
        let parent = item.parent.map_or(u32::MAX, |p| p.0);
        hasher.part(&[item.kind().byte()]).part(&parent.to_le_bytes()).id(name);
        at = if item.kind() == blaze_surface::ItemKind::Function {
            item.end.at().max(at + 1)
        } else {
            at + 1
        };
    }
    hasher.finish()
}

#[cfg(test)]
#[test]
fn names_digest_tracks_field_layout_for_macro_inputs() {
    use blaze_surface::{Edition, ItemIndex};

    let alloc = blaze_own::testing::heap().alloc();
    let digest = |text: &str| {
        let outline = crate::file_items::outline(text, Edition::E2024, alloc);
        assert!(outline.errors().is_empty());
        outline.names_digest(ItemIndex(0))
    };
    assert_ne!(
        digest("#[derive(D)] struct S { x: u8 }"),
        digest("#[derive(D)] struct S { x:    u8 }"),
    );
    assert_ne!(
        digest("#[inspect] enum E { V { x: u8 } }"),
        digest("#[inspect] enum E { V { x: /*gap*/ u8 } }"),
    );
    assert_eq!(digest("struct P { y: u8 }"), digest("struct P { y:    u8 }"));
}
