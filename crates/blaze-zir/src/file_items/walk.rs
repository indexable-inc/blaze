//! What makes an [`Outline`]: the item grammar's sink that writes the rows as each item closes
//! ([`rows`]), and here what it reads a node by: which kinds are items and lists,
//! how a visibility, a rename and an attribute are read off their tokens, and the
//! worker's scratch the making grows in.

use blaze_ids::ContentId;
use blaze_own::{Alloc, cap::Vec};
use blaze_surface::{
    Attr, AttrKind, AttrSpan, ErrorOrigin, Item, ItemDetail, ItemFlags, ItemIndex, Range, Rename,
    SyntaxError, WrittenVis,
};
use parser::SyntaxKind::{
    self, ASSOC_ITEM_LIST, BANG, COLON, COLON2, CONST, CONST_KW, CRATE_KW, DOC_COMMENT, ENUM, ENUM_KW,
    EOF, EQ, EXTERN_BLOCK, EXTERN_CRATE, EXTERN_ITEM_LIST, EXTERN_KW, FN, FN_KW, IDENT, IMPL, IMPL_KW,
    INNER_DOC_COMMENT, ITEM_LIST, L_PAREN, MACHINE_DEF, MACHINE_KW, MACRO_CALL, MACRO_DEF,
    MACRO_ITEMS, MACRO_KW, MACRO_RULES, MODULE, MOD_KW, NAME, NAME_REF, RECORD_FIELD_LIST, R_ANGLE,
    SELF_KW, SELF_TYPE_KW, SOURCE_FILE, STAR, STATIC, STATIC_KW, STRING, STRUCT, STRUCT_KW,
    SUPER_KW, TRAIT, TRAIT_KW, TUPLE_FIELD_LIST, TYPE_ALIAS, TYPE_KW, UNDERSCORE, UNION, UNION_KW,
    UNSAFE_KW, USE, USE_KW, VARIANT_LIST,
};

use crate::lower::MAX_OPEN_NODES;
use crate::scratch::vector;
use self::rows::is_error_entry;
use super::{Outline, digest};

/// What an entry is before the walk closes it.
pub(super) const PLACEHOLDER: Item = Item {
    detail: ItemDetail::Error,
    parent: None,
    end: ItemIndex(0),
    range: Range::new(0, 0),
    name: None,
    visibility: WrittenVis::Private,
    signature: Range::new(0, 0),
    body: None,
    attrs: AttrSpan { start: 0, end: 0 },
    disambiguator: 0,
    hash: ContentId([0; 32]),
    signature_hash: ContentId([0; 32]),
    flags: ItemFlags::NONE,
};

/// What an outline's making grows and no caller keeps, owned by the caller (one per worker,
/// made once in the worker's allocator and handed to every outline it makes; D170 C1 and C3:
/// the allocator is named by the caller, nothing is per-thread): the outline as the sink
/// appends to it and the sink's working vectors. In a bump frame two vectors that grow by
/// turns copy each other at every step, and a working vector is never freed while a kept one
/// is above it, so the frame would hold twice the outline and the working set beside it; here
/// the caller's frame takes the outline once, at its exact size ([`Outline::copy_in`]), and the
/// scratch stops growing once warm, at the most one outline ever needed.
///
/// Each outline starts by emptying it ([`OutlineScratch::empty`]), so what an earlier outline
/// left is never read; its capacity is kept.
pub struct OutlineScratch<'s> {
    pub(crate) out: Outline<'s>,
    pub(crate) working: Working<'s>,
}

impl<'s> OutlineScratch<'s> {
    /// Empty, in `alloc` (the worker's allocator, which it grows in for its whole life): nothing
    /// is allocated until the first outline.
    pub fn new_in(alloc: Alloc<'s>) -> OutlineScratch<'s> {
        OutlineScratch {
            out: Outline {
                items: vector::<Item>(alloc),
                topology: None,
                attrs: vector::<Attr>(alloc),
                file_attrs: AttrSpan::default(),
                errors: vector::<SyntaxError>(alloc),
                messages: vector::<u8>(alloc),
                keys: vector::<(ItemIndex, ContentId)>(alloc),
                names: vector::<ContentId>(alloc),
                file_names: crate::names_digest::file_names_digest("", &[]),
                own_flags: ItemFlags::NONE,
                flags: ItemFlags::NONE,
                extensions: parser::Extensions::NONE,
                verification: parser::VerificationEnabled::Disabled,
            },
            working: with alloc = alloc { Working::new() },
        }
    }

    /// Empties the outline it grows, keeping every capacity. The working vectors are cleared
    /// by the next outline, each as it starts.
    pub(crate) fn empty(&mut self) {
        let out = &mut self.out;
        let Outline {
            items,
            topology,
            attrs,
            file_attrs,
            errors,
            messages,
            keys,
            names,
            file_names,
            own_flags,
            flags,
            extensions,
            verification,
        } = out;
        *topology = None;
        items.clear();
        attrs.clear();
        errors.clear();
        messages.clear();
        keys.clear();
        names.clear();
        *file_names = crate::names_digest::file_names_digest("", &[]);
        *file_attrs = AttrSpan::default();
        *own_flags = ItemFlags::NONE;
        *flags = ItemFlags::NONE;
        *extensions = parser::Extensions::NONE;
        *verification = parser::VerificationEnabled::Disabled;
    }

    /// What it holds without growing: the outline's item column and the token columns.
    pub fn held(&self) -> usize {
        self.out.items.capacity().saturating_add(self.working.columns.held())
    }

    pub(super) fn into_outline(self) -> Outline<'s> using alloc: Alloc<'s> {
        let Self { mut out, working } = self;
        drop(working);
        out.topology = Some(crate::BpTree::from_items(&out.items));
        out
    }
}

/// The working vectors of an outline's making, which no outline keeps: the token columns the
/// grammar and its sink read, the sink's stacks, and the digests' scratch. One set serves text
/// after text, cleared and never freed (rule 11; docs/plan/design/memory.md, the frame
/// reset per item).
pub(crate) struct Working<'a> {
    rows: rows::Stacks<'a>,
    columns: rows::Columns<'a>,
    digest: digest::Scratch<'a>,
}

pub(crate) mod rows;
pub(crate) mod token_outline;

impl<'a> Working<'a> {
    /// Empty: nothing is allocated until the first outline.
    fn new() -> Working<'a> using alloc: Alloc<'a> {
        Working {
            rows: rows::Stacks::new(),
            columns: rows::Columns::new(),
            digest: digest::Scratch::new(),
        }
    }
}

/// Whether the parser has a `{ .. }` body that holds an item or a macro call at any depth
/// (an `is_item` node) among input tokens `from..from + len`, when the tokens may say so: false
/// only when none of them can start one. Every item but a macro call starts with its keyword
/// (`fn`, `struct`, `enum`, `trait`, `impl`, `const`, `static`, `type`, `mod`, `use`,
/// `extern`, `macro`, or contextual `union` or `machine`); `macro_rules!` and every macro call have a
/// `!` right after a path, whose last token is an identifier, a path keyword or a generic
/// argument list's `>`. The grammar takes a `!` there as a call's (`path_expr`, `type_path`,
/// `path_or_macro_pat`) unless it is a joint `!=` in an expression or type; only a pattern
/// right before a joint `!=` (`let a != b`), which nothing valid has, is a call this misses.
/// A `const` right after `*` is a pointer type's, never an item's.
fn may_hold_items(input: parser::Tokens<'_>, from: usize, len: usize) -> bool {
    let mut prev = EOF;
    let Some(end) = from.checked_add(len).filter(|&end| end <= input.len()) else { return true };
    for at in from..end {
        let kind = input.kind(at);
        let item = matches!(
            kind,
            FN_KW | STRUCT_KW | ENUM_KW | TRAIT_KW | IMPL_KW | STATIC_KW | TYPE_KW | MOD_KW
                | USE_KW | EXTERN_KW | MACRO_KW
        ) || (kind == CONST_KW && prev != STAR)
            || (kind == IDENT && matches!(input.contextual_kind(at), UNION_KW | MACHINE_KW))
            || (kind == BANG
                && matches!(prev, IDENT | SELF_KW | SUPER_KW | CRATE_KW | SELF_TYPE_KW | R_ANGLE)
                && !(input.is_joint(at) && input.kind(at + 1) == EQ));
        if item {
            return true;
        }
        prev = kind;
    }
    false
}

/// A token of a visibility, a rename or an attribute, recorded for reading it
/// ([`crate::written_visibility`], [`rename_of`], [`attr_of`]).
#[derive(Clone, Copy)]
struct Tok {
    kind: SyntaxKind,
    range: Range,
}

/// Pushes an error at `range` with `message`, copied onto the end of `messages`.
pub(super) fn push_error(
    errors: &mut Vec<SyntaxError>,
    messages: &mut Vec<u8>,
    range: Range,
    origin: ErrorOrigin,
    message: &str,
) using alloc: Alloc<'_> {
    // Preserve the error location even if its message cannot fit the byte column.
    let message = match (u32::try_from(messages.len()), u32::try_from(message.len())) {
        (Ok(start), Ok(len)) => match start.checked_add(len) {
            Some(end) => {
                messages.extend_from_slice(message.as_bytes());
                Range::new(start, end)
            }
            None => Range::new(0, 0),
        },
        (Err(_), Ok(_)) | (Err(_), Err(_)) | (Ok(_), Err(_)) => Range::new(0, 0),
    };
    errors.push(SyntaxError { range, origin, message });
}

/// `part`, a range of the file inside an item starting at `base`, relative to the item.
fn relative(part: Range, base: u32) -> Range {
    let at = |offset: u32| offset.saturating_sub(base);
    Range::new(at(part.start), at(part.end))
}

/// The kinds of node an item list holds as items (and a body holds as items or macro calls).
fn is_item(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        CONST
            | ENUM
            | EXTERN_BLOCK
            | EXTERN_CRATE
            | FN
            | IMPL
            | MACRO_CALL
            | MACRO_RULES
            | MACRO_DEF
            | MACHINE_DEF
            | MODULE
            | STATIC
            | STRUCT
            | TRAIT
            | TYPE_ALIAS
            | UNION
            | USE
    )
}

/// Whether a direct child supplies the outline entry's name. For `extern crate x as y;`
/// the name is the crate reference `x`: scope lowering resolves that target, then uses
/// the separate rename to determine the local binding.
fn is_name_child(entry: SyntaxKind, child: SyntaxKind) -> bool {
    child == NAME || (entry == EXTERN_CRATE && child == NAME_REF)
}

/// The lists whose children are items, and may hold their owner's inner attributes.
fn is_item_list(kind: SyntaxKind) -> bool {
    matches!(kind, SOURCE_FILE | MACRO_ITEMS | ITEM_LIST | ASSOC_ITEM_LIST | EXTERN_ITEM_LIST)
}

/// The bodies whose node children are entries.
fn is_list(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        ITEM_LIST
            | ASSOC_ITEM_LIST
            | EXTERN_ITEM_LIST
            | VARIANT_LIST
            | RECORD_FIELD_LIST
            | TUPLE_FIELD_LIST
    )
}

/// The kind of an entry as one byte of its sibling key: its variant, not its payload.
fn tag_of(kind: ItemDetail) -> u8 {
    match kind {
        ItemDetail::Fn { .. } => 0,
        ItemDetail::Struct => 1,
        ItemDetail::Enum => 2,
        ItemDetail::Union => 3,
        ItemDetail::Trait => 4,
        ItemDetail::TraitAlias => 5,
        ItemDetail::Impl => 6,
        ItemDetail::Const { .. } => 7,
        ItemDetail::Static { .. } => 8,
        ItemDetail::TypeAlias => 9,
        ItemDetail::Mod { .. } => 10,
        ItemDetail::Use { .. } => 11,
        ItemDetail::ExternCrate { .. } => 12,
        ItemDetail::ExternBlock { .. } => 13,
        ItemDetail::MacroRules { .. } => 14,
        ItemDetail::MacroDef => 15,
        ItemDetail::MacroCall { .. } => 16,
        ItemDetail::Variant { .. } => 17,
        ItemDetail::Field { .. } => 18,
        ItemDetail::Error => 19,
        ItemDetail::Unhandled { .. } => 20,
    }
}

/// An `extern crate`'s rename from its tokens: `as`, then a name or `_`.
fn rename_of(tokens: &[Tok]) -> Option<Rename<Range>> {
    match tokens.get(1) {
        Some(token) if token.kind == UNDERSCORE => Some(Rename::Underscore),
        Some(token) => Some(Rename::To(token.range)),
        None => None,
    }
}

/// Whether an attribute (`#[..]`, `#![..]`) or doc comment is inner, and what it is, from its
/// tokens; a `#[path]` literal's range is the file's.
fn attr_of(kind: SyntaxKind, tokens: &[Tok], text: &str) -> (bool, AttrKind) {
    if kind == DOC_COMMENT {
        return (
            tokens.first().is_some_and(|token| token.kind == INNER_DOC_COMMENT),
            AttrKind::Doc,
        );
    }
    let is = |at: usize, kind: SyntaxKind| tokens.get(at).is_some_and(|token| token.kind == kind);
    let inner = is(1, BANG);
    // Past `#`, `!` and `[`, and an `unsafe(` around the meta.
    let mut at = if inner { 3 } else { 2 };
    if is(at, UNSAFE_KW) && is(at + 1, L_PAREN) {
        at += 2;
    }
    // A path of one segment: `a::b` names none of these.
    let Some(first) = tokens
        .get(at)
        .filter(|token| token.kind == IDENT && !is(at + 1, COLON) && !is(at + 1, COLON2))
    else {
        return (inner, AttrKind::Other);
    };
    let Some(name) = first.range.get(text) else {
        return (inner, AttrKind::Other);
    };
    let attr = match name.strip_prefix("r#").unwrap_or(name) {
        "cfg" => AttrKind::Cfg,
        "cfg_attr" => AttrKind::CfgAttr,
        "doc" => AttrKind::Doc,
        "macro_export" => AttrKind::MacroExport,
        "path" if is(at + 1, EQ) => tokens.get(at + 2)
            .filter(|token| token.kind == STRING)
            .map_or(AttrKind::Other, |token| AttrKind::Path { literal: token.range }),
        _ => AttrKind::Other,
    };
    (inner, attr)
}

#[cfg(test)]
mod tests {
    use blaze_surface::{AttrKind, Edition};
    use crate::{ZirFile, ZirTag, blaze_flags, file_items, item_flags, repr_flags, scratch::guard};

    #[test]
    fn raw_attribute_names_preserve_outline_kinds_and_qualification() -> Result<(), &'static str> {
        let text = r#"#[r#cfg(any())] #[r#cfg_attr(all(), inline)] #[r#doc = "doc"]
            #[r#macro_export] #[r#path = "m.rs"] #[r#cfg::other] mod m;"#;
        let outline = file_items::outline(text, Edition::E2024, blaze_own::testing::heap().alloc());
        let item = &outline.items()[0];
        let attrs = outline.attrs(item);
        assert_eq!(attrs.len(), 6);
        assert_eq!(attrs[0].kind, AttrKind::Cfg);
        assert_eq!(attrs[1].kind, AttrKind::CfgAttr);
        assert_eq!(attrs[2].kind, AttrKind::Doc);
        assert_eq!(attrs[3].kind, AttrKind::MacroExport);
        let AttrKind::Path { literal } = attrs[4].kind else { return Err("expected path") };
        assert_eq!(item.text(text, literal), "\"m.rs\"");
        assert_eq!(attrs[5].kind, AttrKind::Other);
        Ok(())
    }

    #[test]
    fn raw_attribute_names_lower_as_builtins_without_rewriting_tokens() -> Result<(), crate::ParseError> {
        let text = r#"#[r#cfg(any())] #[r#cfg_attr(all(), inline)] #[r#doc = "doc"]
            #[r#repr(r#C)] #[r#blaze::r#linear] struct S;"#;
        let alloc = blaze_own::testing::heap().alloc();
        let file = guard(with alloc = alloc { ZirFile::parse(text) }?, alloc);
        assert_eq!(file.tags.iter().filter(|&&tag| tag == ZirTag::CfgGate.byte()).count(), 2);
        assert_eq!(file.item_flags[0], item_flags::CFG_GATED);
        assert_eq!(file.item_metadata(0).repr.flags, repr_flags::C);
        assert_eq!(file.item_metadata(0).blaze, blaze_flags::LINEAR);
        assert_eq!(file.view().raw_token_text(2), "r#cfg");
        Ok(())
    }
}
