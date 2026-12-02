//! Each entry's names digest ([`names_digests`]): what name resolution can observe of the entry
//! without its types (docs/v2/plan/design/read-addressed.md, "End state: what an edit costs",
//! the Surface row and piece 2). [`Outline::surface`](crate::Outline::surface) hashes these in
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
//! | the whole text under an attribute macro or a derive | the call's input (`CallSrc::input`) | the whole digest ([`Item::hash`]) |
//! | `Impl`'s header (`impl_header`: the signature without its outer attributes) | the impl's trait path, self type and parameters | [`Item::signature_hash`] |
//! | `Use`'s `tree` | `use_leaves` | its text |
//! | `ExternCrate`'s `rename` | the name it binds | its form and text |
//! | `Mod`'s `inline`, `path` | the module's file | the flag and the path's text |
//! | `MacroRules`'s `exported` and body; `MacroDef`'s body | the rules' shapes, the macro's tokens | the whole digest |
//! | `MacroCall`'s `path` and `input` | the call's path and its tokens | the whole digest |
//! | `ExternBlock` | its entries are lowered in its place | its ABI's text |
//! | `Error`, `Unhandled` | a note | the whole digest |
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
//! and [`Outline::surface`](crate::Outline::surface) hashes it first (names-attr-4).

use blaze_ids::{ContentId, Domain};
use blaze_own::AVec;

use crate::digest::{BATCH, BATCH_BYTES, Compress, Sink};
use blaze_surface::builtin_attrs::BUILTIN_ATTRS;
use blaze_surface::tool_attrs::TOOLS;
use blaze_surface::{Attr, AttrKind, Item, ItemDetail, Range, Rename, WrittenVis};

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
pub(crate) fn inert(name: &str) -> bool {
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
    out: &mut AVec<'_, ContentId>,
    scratch: &mut AVec<'_, u8>,
) {
    out.clear();
    out.reserve(items.len());
    scratch.clear();
    let mut ends = [0usize; BATCH + 1];
    let mut count = 0;
    let alloc = *scratch.allocator();
    for (at, item) in items.iter().enumerate() {
        let calls_macros = item.parent.is_none_or(|parent| lowered_one_by_one(items[parent.at()].detail));
        message(scratch, text, edition, item, &attrs[item.attrs.to_usize()], calls_macros, alloc);
        count += 1;
        ends[count] = scratch.len();
        if count == BATCH || scratch.len() >= BATCH_BYTES || at + 1 == items.len() {
            let mut inputs: [&[u8]; BATCH] = [&[]; BATCH];
            for (at, input) in inputs[..count].iter_mut().enumerate() {
                *input = &scratch[ends[at]..ends[at + 1]];
            }
            let mut digests = [[0u8; 32]; BATCH];
            C::derive_many(NAMES.context_key(), &inputs[..count], &mut digests[..count]);
            out.extend(digests[..count].iter().map(|digest| ContentId(*digest)));
            scratch.clear();
            count = 0;
        }
    }
}

/// The digest of a file's inner attributes `attrs` (its `file_attrs`) in `text`: each one's text
/// but a doc comment's, in order. What the name solver reads of them (names-attr-4): an edit to
/// `#![register_tool(x)]` moves it, a crate doc comment or blank lines between them do not.
pub(crate) fn file_names_digest(text: &str, attrs: &[Attr]) -> ContentId {
    let mut hasher = blaze_ids::Hasher::of(&FILE_NAMES);
    for attr in attrs {
        if attr.kind == AttrKind::Doc {
            continue;
        }
        hasher.part(attr.range.of(text).as_bytes());
    }
    hasher.finish()
}

/// Whether the solver calls attribute macros on entries written directly in an entry of `detail`:
/// modules and extern blocks (`Lower::item`), plus traits and impls (`Lower::assoc`). A struct's,
/// enum's, union's and variant's children (variants and fields) are not lowered with attribute
/// macros of their own. Any other owner is taken as one that does.
const fn lowered_one_by_one(detail: ItemDetail) -> bool {
    !matches!(
        detail,
        ItemDetail::Struct
            | ItemDetail::Enum
            | ItemDetail::Union
            | ItemDetail::Variant { .. }
    )
}

/// The names digest of `item`, an entry of an outline of `text`, whose attributes are `attrs`;
/// `calls_macros`: whether an attribute macro on it is called with its text. The definition:
/// [`message`] streamed through one hasher in [`NAMES_DOMAIN`](crate::NAMES_DOMAIN), which
/// [`names_digests`] is tested equal to.
#[cfg(test)]
pub(crate) fn names_digest(text: &str, edition: u8, item: &Item, attrs: &[Attr], calls_macros: bool) -> ContentId {
    let mut hasher = blaze_ids::Hasher::of(&NAMES);
    message(&mut hasher, text, edition, item, attrs, calls_macros, blaze_own::testing::heap().alloc());
    hasher.finish()
}

/// The message a names digest is the digest of, into `sink`: one definition, whether the bytes
/// are streamed through a hasher or copied to be hashed side by side with other entries'.
fn message(sink: &mut impl Sink, text: &str, edition: u8, item: &Item, attrs: &[Attr], calls_macros: bool, alloc: blaze_own::Alloc<'_>) {
    let own = |range: Range| item.text(text, range).as_bytes();
    sink.part(&[edition, item.kind() as u8]);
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
        let written = item.text(text, attr.range);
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
            let sig = item.text(text, item.signature);
            let sig_writes = crate::nested::has_writing_block(sig);
            if sig_writes {
                // Signature-level head blocks/macros are not covered by `engine_names.rs`'s
                // `body_holds_items` shadow guard, so hash the signature itself whenever it
                // writes a block or calls a macro (e.g. a shadowed `line!(A)` -> `line!(B)`).
                sink.id(&item.signature_hash);
            }
            if body_holds_items {
                whole |= crate::nested::digest_body_blocks(item.range.of(text), alloc, &mut |bytes| {
                    sink.part(bytes);
                });
            }
        }
        ItemDetail::Struct => {
            sink.part(&form(text, item));
            let body = item.range.of(text);
            // ADTs are not guarded by `engine_names.rs`'s `body_holds_items` shadow check, so
            // any ADT with a writing block or direct macro call (which may shadow a name in
            // `STD_EXPR_MACROS`) hashes whole.
            if crate::nested::adt_has_writing_block(body) {
                whole = true;
            }
        }
        ItemDetail::Variant { discriminant: _ } => {
            sink.part(&form(text, item));
        }
        ItemDetail::Enum | ItemDetail::Union => {
            let body = item.range.of(text);
            if crate::nested::adt_has_writing_block(body) {
                whole = true;
            }
        }
        ItemDetail::Trait => {
            let head = crate::nested::trait_head(item.range.of(text));
            if crate::nested::has_writing_block(head) {
                sink.part(head.as_bytes());
            }
        }
        ItemDetail::TraitAlias | ItemDetail::TypeAlias => {
            let body = item.range.of(text);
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
            optional(sink,path.map(own));
        }
        ItemDetail::Use { tree } => optional(sink,tree.map(own)),
        ItemDetail::ExternCrate { rename } => {
            match rename {
                Rename::Same => sink.part(&[0]),
                Rename::To(to) => sink.part(&[1]).part(own(to)),
                Rename::Underscore => sink.part(&[2]),
            };
        }
        ItemDetail::ExternBlock { abi } => optional(sink,abi.map(own)),
        ItemDetail::MacroRules { exported } => {
            sink.part(&[u8::from(exported)]);
            whole = true;
        }
        ItemDetail::MacroDef | ItemDetail::MacroCall { path: _, input: _ } | ItemDetail::Error => whole = true,
        ItemDetail::Unhandled { syntax } => {
            sink.part(&syntax.to_le_bytes());
            whole = true;
        }
    }
    if whole {
        sink.part(&[1]).id(&item.hash);
    } else {
        sink.part(&[0]);
    }
}

/// `bytes`, or that there are none, into `sink`.
fn optional(sink: &mut impl Sink, bytes: Option<&[u8]>) {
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
        Some(body) => match item.text(text, body).trim_start().as_bytes().first() {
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
        AttrKind::Doc | AttrKind::Cfg | AttrKind::Path { literal: _ } | AttrKind::MacroExport => false,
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
    let (first, after) = rest.split_at(len);
    if after.starts_with('#') {
        // `r#name`: a raw name.
        return Head::Unread;
    }
    if after.trim_start().starts_with("::") { Head::Path(first) } else { Head::Name(first) }
}

#[cfg(test)]
mod tests {
    use blaze_own::{Alloc, String};
    use blaze_surface::{Edition, ItemIndex};

    use super::*;

    /// The outline of `text` (edition 2024) in `alloc`, grown in a scratch of its own.
    fn outline<'a>(text: &str, alloc: Alloc<'a>) -> crate::Outline<'a> {
        crate::OutlineScratch::new_in(alloc).outline(text, Edition::E2024, alloc)
    }

    /// Every form [`message`] has an arm for, then enough entries to fill more than one batch,
    /// one of them with an attribute longer than a batch's bytes.
    fn fixture(alloc: Alloc<'_>) -> String<Alloc<'_>> {
        let mut text = String::from_str_in(
            "#![no_std]\n\
             extern crate alloc as a;\nextern crate core as _;\nextern crate std;\n\
             pub use a::{b, c as d};\npub(crate) mod m { pub(super) fn f() {} pub(in crate::m) struct U; }\n\
             #[path = \"x.rs\"] mod n;\n\
             #[derive(Clone)] pub struct S { pub a: u8, b: u16 }\nstruct T(u8);\nstruct V;\n\
             #[repr(u8)] enum E { A, B(u8), C { x: u8 } = 3 }\nunion W { a: u8 }\n\
             trait Tr { type A; const C: u8; fn f(&self); }\ntrait Al = Tr;\n\
             impl<X: Tr> Tr for X { type A = u8; const C: u8 = 1; fn f(&self) {} }\n\
             type Ty = u8;\nconst K: u8 = { struct In; 1 };\nstatic ST: u8 = 2;\n\
             extern \"C\" { fn ext(); static EXT: u8; }\n\
             #[macro_export] macro_rules! mr { () => {}; }\nmacro md() {}\nmr!();\n\
             #[tokio::main] fn attr_macro() {}\n#[rustfmt::skip] fn tool() {}\n#[cfg_attr(a, b)] fn held() {}\n\
             fn holds() { struct Inner; }\n/// docs\n#[inline] fn docs() {}\n",
            alloc,
        );
        text.push_str("#[doc(alias = \"");
        for _ in 0..BATCH_BYTES + 7 {
            text.push('x');
        }
        text.push_str("\")] fn long() {}\n");
        for at in 0..3 * BATCH + 5 {
            blaze_own::format_into!(&mut text, "pub fn f{at}(a: u8) -> u8 {{ a }}\n");
        }
        text
    }

    /// The names digests hashed side by side are, entry for entry, the definition: each
    /// entry's message through one hasher of its own. An outline's are made by
    /// [`names_digests`], in batches that end at [`BATCH`] entries, at [`BATCH_BYTES`] and at
    /// the last entry; the fixture crosses each of the three.
    #[test]
    fn side_by_side_is_one_hasher_an_entry() {
        let alloc = blaze_own::testing::heap().alloc();
        let text = fixture(alloc);
        let outline = outline(&text, alloc);
        assert!(outline.items().len() > 3 * BATCH + 40, "{} entries", outline.items().len());
        assert!(outline.errors().is_empty(), "{:?}", outline.errors());
        for (at, item) in outline.items().iter().enumerate() {
            let calls_macros =
                item.parent.is_none_or(|parent| lowered_one_by_one(outline.item(parent).detail));
            let one = names_digest(&text, Edition::E2024 as u8, item, outline.attrs(item), calls_macros);
            let index = ItemIndex(u32::try_from(at).expect("a small fixture"));
            assert_eq!(outline.names_digest(index), one, "entry {at}: {item:?}");
        }
    }

    #[test]
    fn bare_test_and_bench_fn_body_edits_do_not_move_surface() {
        let alloc = blaze_own::testing::heap().alloc();
        let before = "#[test]\nfn my_test() { let x = 1; }\n#[bench]\nfn my_bench() { let y = 2; }\n";
        let after = "#[test]\nfn my_test() { let x = 999; }\n#[bench]\nfn my_bench() { let y = 888; }\n";
        let o_before = outline(before, alloc);
        let o_after = outline(after, alloc);
        assert_eq!(o_before.surface(), o_after.surface(), "editing a bare #[test]/#[bench] plain fn body must not move Outline::surface()");

        // Changing the attribute itself MUST still move Outline::surface().
        let attr_changed = "#[inline]\nfn my_test() { let x = 1; }\n#[bench]\nfn my_bench() { let y = 2; }\n";
        let o_attr = outline(attr_changed, alloc);
        assert_ne!(o_before.surface(), o_attr.surface(), "changing #[test] attr must move Outline::surface()");

        // Adding an item/macro inside the body (`body_holds_items = true`) MUST move surface.
        let with_item = "#[test]\nfn my_test() { struct Inner; }\n#[bench]\nfn my_bench() { let y = 2; }\n";
        let o_item = outline(with_item, alloc);
        assert_ne!(o_before.surface(), o_item.surface(), "adding an item inside #[test] body must move Outline::surface()");

        // Parameterized `#[test(args)]` or non-`fn` `#[test] struct` MUST conservatively hash whole.
        let param_before = "#[test(foo)]\nfn p() { let x = 1; }\n";
        let param_after = "#[test(foo)]\nfn p() { let x = 2; }\n";
        assert_ne!(
            outline(param_before, alloc).surface(),
            outline(param_after, alloc).surface(),
            "#[test(args)] must hash the whole item into Outline::surface()"
        );
        let struct_before = "#[test]\nstruct S { a: u8 }\n";
        let struct_after = "#[test]\nstruct S { a: u16 }\n";
        assert_ne!(
            outline(struct_before, alloc).surface(),
            outline(struct_after, alloc).surface(),
            "#[test] on non-fn item must hash the whole item into Outline::surface()"
        );
    }

    #[test]
    fn std_expr_macros_in_fn_body_edits_do_not_move_surface() {
        let alloc = blaze_own::testing::heap().alloc();
        let before = "#[test]\nfn test_19_9() {\n    let x = 1;\n    assert_eq!(x, 1);\n    assert!(x != 2);\n    let s = format!(\"v={}\", x);\n    let v = vec![1, 2];\n    println!(\"{} {:?}\", s, v);\n}\n";
        let after = "#[test]\nfn test_19_9() {\n    let x = 42;\n    assert_eq!(x, 42);\n    assert!(x != 99);\n    let s = format!(\"val={} {}\", x, x + 1);\n    let v = vec![10, 20, 30];\n    println!(\"out={} {:?}\", s, v);\n}\n";
        let o_before = outline(before, alloc);
        let o_after = outline(after, alloc);
        assert_eq!(o_before.surface(), o_after.surface(), "editing expressions inside bare std expr macros in #[test] fn must not move Outline::surface()");

        // Path-qualified `std::assert_eq!` MUST hash whole and move surface.
        let qual_before = "#[test]\nfn q() { std::assert_eq!(1, 1); }\n";
        let qual_after = "#[test]\nfn q() { std::assert_eq!(1, 2); }\n";
        assert_ne!(
            outline(qual_before, alloc).surface(),
            outline(qual_after, alloc).surface(),
            "path-qualified std::assert_eq! must hash whole into Outline::surface()"
        );

        // Non-std macro MUST hash whole and move surface.
        let custom_before = "fn c() { my_macro!(1); }\n";
        let custom_after = "fn c() { my_macro!(2); }\n";
        assert_ne!(
            outline(custom_before, alloc).surface(),
            outline(custom_after, alloc).surface(),
            "unknown macro call must hash whole into Outline::surface()"
        );

        // Item inside macro arg MUST hash whole and move surface.
        let arg_item_before = "fn a() { assert_eq!({ struct S; 1 }, 1); }\n";
        let arg_item_after = "fn a() { assert_eq!({ struct S; 2 }, 1); }\n";
        assert_ne!(
            outline(arg_item_before, alloc).surface(),
            outline(arg_item_after, alloc).surface(),
            "nested item inside std macro arg must hash whole into Outline::surface()"
        );
    }

    #[test]
    fn head_block_and_call_cfg_gates_move_names_digest() {
        let alloc = blaze_own::testing::heap().alloc();

        // Changing `#[cfg(any())]` -> `#[cfg(all())]` on a fn param around a scanned head block
        // (whose only macro is a bare std expr macro) MUST change `Outline::surface()`.
        let fn_off = "fn f(#[cfg(any())] _: [u8; { matches!(0, 0) as usize }]) {}\n";
        let fn_on = "fn f(#[cfg(all())] _: [u8; { matches!(0, 0) as usize }]) {}\n";
        assert_ne!(
            crate::outline(fn_off, Edition::E2024, alloc).surface(),
            crate::outline(fn_on, Edition::E2024, alloc).surface(),
            "changing #[cfg] on a fn param around a scanned head block must move Outline::surface()"
        );

        // Moving `#[cfg(any())]` across a parameter comma MUST also move `Outline::surface()`.
        let fn_param0 = "fn f(#[cfg(any())] _: u8, _: [u8; { matches!(0, 0) as usize }]) {}\n";
        let fn_param1 = "fn f(_: u8, #[cfg(any())] _: [u8; { matches!(0, 0) as usize }]) {}\n";
        assert_ne!(
            crate::outline(fn_param0, Edition::E2024, alloc).surface(),
            crate::outline(fn_param1, Edition::E2024, alloc).surface(),
            "moving #[cfg] from an unrelated param onto the scanned head block param must move Outline::surface()"
        );

        // Same for `#[cfg_attr(..., cfg(...))]` and tuple struct fields.
        let tup_off = "struct T(#[cfg_attr(all(), cfg(any()))] [u8; { matches!(0, 0) as usize }]);\n";
        let tup_on = "struct T(#[cfg_attr(all(), cfg(all()))] [u8; { matches!(0, 0) as usize }]);\n";
        assert_ne!(
            crate::outline(tup_off, Edition::E2024, alloc).surface(),
            crate::outline(tup_on, Edition::E2024, alloc).surface(),
            "changing #[cfg_attr(..., cfg(...))] on a tuple field around a scanned head block must move Outline::surface()"
        );

        // Direct head macro call gated by `#[cfg(...)]` or raw `#[r#cfg(...)]` MUST move `Outline::surface()`.
        let call_off = "fn f(#[cfg(any())] _: [u8; make_len!()]) {}\n";
        let call_on = "fn f(#[cfg(all())] _: [u8; make_len!()]) {}\n";
        assert_ne!(
            crate::outline(call_off, Edition::E2024, alloc).surface(),
            crate::outline(call_on, Edition::E2024, alloc).surface(),
            "changing #[cfg] on a direct head macro call must move Outline::surface()"
        );
        let raw_off = "fn f(#[r#cfg(any())] _: [u8; { matches!(0, 0) as usize }]) {}\n";
        let raw_on = "fn f(#[r#cfg(all())] _: [u8; { matches!(0, 0) as usize }]) {}\n";
        assert_ne!(
            crate::outline(raw_off, Edition::E2024, alloc).surface(),
            crate::outline(raw_on, Edition::E2024, alloc).surface(),
            "changing #[r#cfg] on a scanned head block param must move Outline::surface()"
        );

        // Round 15 P1 #5: editing arguments of a potentially shadowed std expr macro (`line!(A)`
        // -> `line!(B)`) inside ADT / alias / trait / fn signatures MUST move `Outline::surface()`.
        for (what, before, after) in [
            ("struct field", "struct S { x: [u8; line!(A)] }\n", "struct S { x: [u8; line!(B)] }\n"),
            ("enum variant", "enum E { V([u8; line!(A)]) }\n", "enum E { V([u8; line!(B)]) }\n"),
            ("type alias", "type A = [u8; line!(A)];\n", "type A = [u8; line!(B)];\n"),
            ("trait where", "trait T where [(); line!(A)]: {}\n", "trait T where [(); line!(B)]: {}\n"),
            ("fn signature", "fn f(_: [u8; line!(A)]) {}\n", "fn f(_: [u8; line!(B)]) {}\n"),
        ] {
            assert_ne!(
                crate::outline(before, Edition::E2024, alloc).surface(),
                crate::outline(after, Edition::E2024, alloc).surface(),
                "changing shadowed `line!(A)` -> `line!(B)` in {what} must move Outline::surface()"
            );
        }
    }

    #[test]
    fn body_elided_surface_digest_ignores_ordinary_stmts_around_inner_items_and_macros() {
        let alloc = blaze_own::testing::heap().alloc();

        // 1. Plain fn body edit (including byte-length shift before downstream items) keeps
        //    `Outline::surface()` equal and preserves live item body span lookup in `FileItemsView`.
        let plain_before = "use crate::{Flags, Op, flags::FlagKind};\n\
            pub(super) fn unmodelled(op: Op, flags: Flags) -> Option<&'static str> {\n\
                if flags == Flags::NONE { return None; }\n\
                match op { _ => Some(\"x\") }\n\
            }\n\
            pub(super) fn inbounds_step(offset: i128) -> i128 { offset }\n";
        let plain_after = "use crate::{Flags, Op, flags::FlagKind};\n\
            pub(super) fn unmodelled(op: Op, flags: Flags) -> Option<&'static str> {\n\
                // Pure optimization hints never alter execution semantics.\n\
                let flags = flags.without(op.info().flags.of_kind(FlagKind::Hint));\n\
                if flags == Flags::NONE { return None; }\n\
                match op { _ => Some(\"y\") }\n\
            }\n\
            pub(super) fn inbounds_step(offset: i128) -> i128 { offset }\n";
        let o_plain_before = outline(plain_before, alloc);
        let o_plain_after = outline(plain_after, alloc);
        assert_eq!(o_plain_before.surface(), o_plain_after.surface(), "plain fn body edit must not move Outline::surface()");
        // Downstream item's live range in the edited outline accurately slices `inbounds_step`.
        let down_before = o_plain_before.items().last().expect("inbounds_step before");
        let down_after = o_plain_after.items().last().expect("inbounds_step after");
        assert_eq!(down_before.range.of(plain_before), down_after.range.of(plain_after));
        assert!(down_after.range.start > down_before.range.start, "downstream byte offset shifted while surface stayed equal");

        // 2. Ordinary statement/expression edits (including `*const`, `fn(u8)`, `#[allow]`,
        //    non-written blocks, and > 128 blocks) around inner items and custom/qualified
        //    macros MUST keep `Outline::surface()` equal.
        let rich_before = "\
            pub fn work(p: *const u8) -> usize {\n\
                use crate::helper::Thing;\n\
                const LIMIT: usize = 16;\n\
                static COUNT: usize = 1;\n\
                fn inner(x: u8) -> u8 { x + 1 }\n\
                struct Local { v: u8 }\n\
                impl Copy for Local {}\n\
                macro_rules! mk { ($e:expr) => { $e }; }\n\
                #[allow(clippy::too_many_lines)]\n\
                let a = 1usize;\n\
                let f: fn(u8) -> u8 = inner;\n\
                let _s = blaze_own::format_in!(buf, \"a={}\", a);\n\
                let _m = mk!(42);\n\
                let _d = include_str!(\"data.txt\");\n\
                if a > 0 { let b = a + 1; }\n\
                assert_eq!(a, 1);\n\
                a + LIMIT + COUNT + (f(0) as usize) + (p as usize)\n\
            }\n";
        let rich_after = "\
            pub fn work(p: *const u8) -> usize {\n\
                use crate::helper::Thing;\n\
                const LIMIT: usize = 16;\n\
                static COUNT: usize = 1;\n\
                fn inner(x: u8) -> u8 { x + 1 }\n\
                struct Local { v: u8 }\n\
                impl Copy for Local {}\n\
                macro_rules! mk { ($e:expr) => { $e }; }\n\
                #[allow(clippy::too_many_lines)]\n\
                let a = 999usize;\n\
                let extra_hint = a.wrapping_mul(3);\n\
                let f: fn(u8) -> u8 = inner;\n\
                let _s = blaze_own::format_in!(buf, \"a={}\", a);\n\
                let _m = mk!(42);\n\
                let _d = include_str!(\"data.txt\");\n\
                if extra_hint > 10 { let b = extra_hint + 2; if b > 0 { let c = b; } }\n\
                assert_eq!(extra_hint, 999);\n\
                extra_hint + LIMIT + COUNT + (f(1) as usize) + (p as usize)\n\
            }\n";
        assert_eq!(
            outline(rich_before, alloc).surface(),
            outline(rich_after, alloc).surface(),
            "editing ordinary statements around inner items, custom macros, and #[allow] must not move Outline::surface()"
        );

        // 3. Large function with > 128 non-written blocks + a custom macro call still elides
        //    ordinary statements without hitting any fixed block cap.
        let make_many_blocks = |val: &str| {
            let mut s = String::from_str_in("pub fn big() {\n", alloc);
            for _ in 0..140 {
                s.push_str("    if true { let _ = ");
                s.push_str(val);
                s.push_str("; }\n");
            }
            s.push_str("    my_macro!(keep);\n}\n");
            s
        };
        let big_before = make_many_blocks("1");
        let big_after = make_many_blocks("2");
        assert_eq!(
            outline(big_before.as_str(), alloc).surface(),
            outline(big_after.as_str(), alloc).surface(),
            "editing ordinary statements across > 128 non-written blocks must not move Outline::surface()"
        );
    }

    #[test]
    fn body_elided_surface_digest_invalidates_on_every_name_affecting_edit() {
        let alloc = blaze_own::testing::heap().alloc();

        for (what, before, after) in [
            ("visibility pub", "fn f() { let x = 1; }\n", "pub fn f() { let x = 1; }\n"),
            ("item name", "fn f() { let x = 1; }\n", "fn g() { let x = 1; }\n"),
            ("top-level use", "use crate::A;\nfn f() { let x = 1; }\n", "use crate::B;\nfn f() { let x = 1; }\n"),
            ("top-level #[cfg]", "#[cfg(unix)]\nfn f() { let x = 1; }\n", "#[cfg(windows)]\nfn f() { let x = 1; }\n"),
            ("inner use", "fn f() { use crate::A; let x = 1; }\n", "fn f() { use crate::B; let x = 1; }\n"),
            ("inner fn", "fn f() { fn h() { let a = 1; } let x = 1; }\n", "fn f() { fn h() { let a = 2; } let x = 1; }\n"),
            ("inner const", "fn f() { const K: u8 = 1; let x = 1; }\n", "fn f() { const K: u8 = 2; let x = 1; }\n"),
            ("inner static mut", "fn f() { static S: u8 = 1; let x = 1; }\n", "fn f() { static mut S: u8 = 1; let x = 1; }\n"),
            ("inner struct", "fn f() { struct S; let x = 1; }\n", "fn f() { struct T; let x = 1; }\n"),
            ("inner enum", "fn f() { enum E { A } let x = 1; }\n", "fn f() { enum E { B } let x = 1; }\n"),
            ("inner trait", "fn f() { trait Tr {} let x = 1; }\n", "fn f() { trait Tr2 {} let x = 1; }\n"),
            ("inner impl", "fn f() { impl Tr for A {} let x = 1; }\n", "fn f() { impl Tr for B {} let x = 1; }\n"),
            ("inner type", "fn f() { type T = u8; let x = 1; }\n", "fn f() { type T = u16; let x = 1; }\n"),
            ("inner mod", "fn f() { mod m {} let x = 1; }\n", "fn f() { mod n {} let x = 1; }\n"),
            ("inner extern", "fn f() { extern \"C\" { fn c(); } let x = 1; }\n", "fn f() { extern \"C\" { fn d(); } let x = 1; }\n"),
            ("inner macro_rules!", "fn f() { macro_rules! m { () => { 1 }; } let x = 1; }\n", "fn f() { macro_rules! m { () => { 2 }; } let x = 1; }\n"),
            ("custom macro call", "fn f() { let x = 1; blaze_own::format_in!(b, \"a\"); }\n", "fn f() { let x = 1; blaze_own::format_in!(b, \"b\"); }\n"),
            ("include!", "fn f() { let x = 1; include!(\"a.rs\"); }\n", "fn f() { let x = 1; include!(\"b.rs\"); }\n"),
            ("include_str!", "fn f() { let x = 1; let _ = include_str!(\"a.txt\"); }\n", "fn f() { let x = 1; let _ = include_str!(\"b.txt\"); }\n"),
            ("include_bytes!", "fn f() { let x = 1; let _ = include_bytes!(\"a.bin\"); }\n", "fn f() { let x = 1; let _ = include_bytes!(\"b.bin\"); }\n"),
            ("block #[cfg] around macro", "fn f() { #[cfg(unix)] { my_macro!(); } }\n", "fn f() { #[cfg(windows)] { my_macro!(); } }\n"),
            ("block #[cfg] around inner fn", "fn f() { #[cfg(unix)] { fn h() {} } }\n", "fn f() { #[cfg(windows)] { fn h() {} } }\n"),
            ("const unbraced macro", "const C: usize = 1 + my_macro!(a);\n", "const C: usize = 1 + my_macro!(b);\n"),
            ("reorder macro_rules and call", "fn f() { macro_rules! m { () => {}; } m!(); }\n", "fn f() { m!(); macro_rules! m { () => {}; } }\n"),
            ("move call into nested block", "fn f() { my_macro!(); if true {} }\n", "fn f() { if true { my_macro!(); } }\n"),
        ] {
            assert_ne!(
                outline(before, alloc).surface(),
                outline(after, alloc).surface(),
                "editing {what} MUST move Outline::surface()"
            );
        }
    }
}
