//! Item-relative semantic fingerprints and the separate byte coordinates for diagnostics.
//! The crate's no_std and sans-IO attributes apply to this module.

use blaze_blake3::Hasher;
use blaze_expand::HoleOf;
use blaze_ids::Domain;
use blaze_own::{Alloc, DropWith, cap::Vec};
use parser::SyntaxKind as K;

use crate::file_items::INITIAL_ROWS;
use crate::record::opaque::{ENDS_IN_DOT, FLOAT_SPLIT};
use crate::scratch::{Guarded, guard};
use crate::syntax::{edition_byte, wide};
use crate::{Edition, ItemIdx, ItemKind, ItemSpan, NONE, RangeU32, ZirFile, ZirTag, ZirView,
    inst_flags};

mod persisted;
pub use persisted::verify_file_items_cutoff;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ItemSigHash(pub [u8; 32]);
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ItemBodyHash(pub [u8; 32]);
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ItemIdentityKey(pub [u8; 32]);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ItemFingerprint {
    pub identity: ItemIdentityKey,
    pub kind: ItemKind,
    pub sig_hash: ItemSigHash,
    pub body_hash: ItemBodyHash,
    pub exports_body: bool,
}

/// Compile-time controls for the cutoff oracle's planted failures.
pub trait FingerprintPolicy {
    const LEAK_ABSOLUTE_SPAN: bool = false;
    const OMIT_EXPORTED_BODY_FROM_SIG: bool = false;
}

pub struct CanonicalPolicy;
impl FingerprintPolicy for CanonicalPolicy {}
pub struct LeakAbsoluteSpanPolicy;
impl FingerprintPolicy for LeakAbsoluteSpanPolicy {
    const LEAK_ABSOLUTE_SPAN: bool = true;
}
pub struct OmitInlineBodyFromSigPolicy;
impl FingerprintPolicy for OmitInlineBodyFromSigPolicy {
    const OMIT_EXPORTED_BODY_FROM_SIG: bool = true;
}

pub const FINGERPRINT_SIG_DOMAIN: &str = "blaze ZIR span-free item sig 1";
pub const FINGERPRINT_EXPANSION_SIG_DOMAIN: &str = "blaze ZIR span-free expansion sig 3";
pub const FINGERPRINT_BODY_DOMAIN: &str = "blaze ZIR span-free item body 1";
pub const FINGERPRINT_EXPANSION_BODY_DOMAIN: &str = "blaze ZIR span-free expansion body 3";
pub const FINGERPRINT_IDENTITY_DOMAIN: &str = "blaze ZIR span-free item identity 1";

static IDENTITY: Domain = Domain::new(FINGERPRINT_IDENTITY_DOMAIN);

fn kind(view: ZirView<'_>, item: usize) -> ItemKind {
    // Invalid queries must not hide body dependencies from the cutoff oracle.
    view.item_kind.get(item).copied().and_then(ItemKind::from_byte).unwrap_or(ItemKind::MacroCall)
}

/// Type and attribute facts can occur at any depth. Check even the rows
/// skipped by direct-child walks before reporting a negative result.
fn signature_nodes(
    view: ZirView<'_>, item: usize, mut matches_node: impl FnMut(usize, ZirTag, K) -> bool,
) -> Option<bool> {
    let range = *view.item_sig_range.get(item)?;
    let body = *view.item_body_range.get(item)?;
    if range.is_empty() || range.end != body.start || body.start > body.end
        || wide(body.end) > view.tags.len()
    {
        return None;
    }
    let mut found = false;
    for row in range.start..range.end {
        let inst = wide(row);
        let tag = ZirTag::from_byte(*view.tags.get(inst)?)?;
        let data = *view.data.get(inst)?;
        let flags = *view.flags.get(inst)?;
        let owner = wide(*view.inst_item.get(inst)?);
        let tokens = *view.inst_tokens.get(inst)?;
        let &[lo, len, ..] = view.inst_span_delta.get(inst.checked_mul(2)?..)? else { return None };
        if lo == u16::MAX {
            let overflow = view.span_overflow_inst.binary_search(&row).ok()?;
            view.span_overflow.get(overflow)?;
        }
        if (lo == u16::MAX) != (len == u16::MAX)
            || tokens.start > tokens.end || wide(tokens.end) > view.raw_tokens.len()
            || (tag == ZirTag::Token) != (flags & inst_flags::TOKEN != 0)
        {
            return None;
        }
        if owner != item {
            // An item defined inside a const expression has its own signature.
            let start = view.item_sig_range.get(owner)?.start;
            let end = view.item_body_range.get(owner)?.end;
            if start <= range.start || start > row || row >= end || end > range.end {
                return None;
            }
        }
        // Macro payloads store an event count, not a subtree size.
        if tag == ZirTag::MacroCall {
            let call = view.macro_call(crate::ZirInst(row))?;
            if call.path_inst.0 != row { return None; }
            view.macro_events(inst)?;
            found |= owner == item && matches_node(inst, tag, K::MACRO_CALL);
            continue;
        }
        if tag == ZirTag::Token {
            let kind = data & 0xffff;
            if tokens.is_empty() || flags != inst_flags::TOKEN
                || kind >= u64::from(u16::from(K::__LAST))
            {
                return None;
            }
            if data != kind {
                let &[word] = view.raw_tokens.get(tokens.as_range())? else { return None };
                let split = FLOAT_SPLIT | if word & parser::JOINT == 0 { ENDS_IN_DOT } else { 0 };
                if !crate::body::valid_word(word) || parser::word_kind(word) != K::FLOAT_NUMBER
                    || data != (u64::from(u16::from(K::FLOAT_NUMBER)) | split)
                {
                    return None;
                }
            }
            continue;
        }
        let kind = crate::syntax_kind(u16::try_from(data & u64::from(u32::MAX)).ok()?);
        if kind == K::ERROR { return None; }
        let size = u32::try_from(data >> 32).ok()?;
        let end = row.checked_add(size)?;
        // Only the item root spans the body as well as the signature.
        if size == 0 || (row == range.start && end != body.end)
            || (row != range.start && end > range.end)
        {
            return None;
        }
        found |= owner == item && matches_node(inst, tag, kind);
    }
    Some(found)
}

/// Check the raw extent independently of the packed subtree size. The outer
/// group must close on the last token, never before a following qualifier.
fn header_decoration(kind: K, words: &[u32]) -> Option<()> {
    let (&first, rest) = words.split_first()?;
    if !words.iter().copied().all(crate::body::valid_word) {
        return None;
    }
    let head = parser::word_kind(first);
    if kind == K::DOC_COMMENT {
        return (head == K::OUTER_DOC_COMMENT && rest.is_empty()).then_some(());
    }
    if kind == K::ABI {
        return (head == K::EXTERN_KW && (rest.is_empty()
            || matches!(rest, [word] if parser::word_kind(*word) == K::STRING))).then_some(());
    }
    let (open, close) = if kind == K::ATTR && head == K::POUND {
        (K::L_BRACK, K::R_BRACK)
    } else if kind == K::VISIBILITY && head == K::PUB_KW {
        if rest.is_empty() {
            return Some(());
        }
        (K::L_PAREN, K::R_PAREN)
    } else if kind == K::IMPL_RESTRICTION && head == K::IMPL_KW {
        (K::L_PAREN, K::R_PAREN)
    } else {
        return None;
    };
    let [left, inner @ .., right] = rest else { return None };
    if inner.is_empty() || parser::word_kind(*left) != open || parser::word_kind(*right) != close {
        return None;
    }
    let mut depth = 0usize;
    for &word in inner {
        let token = parser::word_kind(word);
        if token == open {
            depth = depth.checked_add(1)?;
        } else if token == close {
            depth = depth.checked_sub(1)?;
        }
    }
    (depth == 0).then_some(())
}

/// Direct children tile the signature's raw token prefix. Cross-check each
/// jump in the preorder instruction stream against that independent coordinate.
fn generator_header(view: ZirView<'_>, item: usize) -> Option<bool> {
    let range = view.item_sig_range.get(item)?.as_range();
    let signature = *view.item_sig_tokens.get(item)?;
    if view.tags.get(range.start) != Some(&ZirTag::FnSig.byte())
        || wide(*view.inst_item.get(range.start)?) != item
        || view.inst_tokens.get(range.start)?.start != signature.start
    {
        return None;
    }
    let mut at = range.start.checked_add(1)?;
    let mut next = signature.start;
    let children = core::iter::from_fn(|| {
        if at >= range.end || wide(*view.inst_item.get(at)?) != item {
            return None;
        }
        let tokens = *view.inst_tokens.get(at)?;
        if tokens.start != next || tokens.is_empty() || tokens.end > signature.end {
            return None;
        }
        next = tokens.end;
        let words = view.raw_tokens.get(tokens.as_range())?;
        let tag = ZirTag::from_byte(*view.tags.get(at)?)?;
        let data = *view.data.get(at)?;
        if tag == ZirTag::MacroCall {
            let call = view.macro_call(crate::ZirInst(u32::try_from(at).ok()?))?;
            if !matches!(call.place, crate::MacroPlace::Attribute | crate::MacroPlace::Derive)
                || call.tok_start != tokens.start || call.tok_len != tokens.len()
            {
                return None;
            }
            header_decoration(K::ATTR, words)?;
            at = at.checked_add(1)?;
            return Some(K::ATTR);
        }
        if tag == ZirTag::Token {
            // Tokens store just the remapped kind. In particular, no structural
            // row (even a leaf with a keyword kind) can end the header.
            let kind = crate::syntax_kind(u16::try_from(data).ok()?);
            let &[raw] = words else { return None };
            if *view.flags.get(at)? != inst_flags::TOKEN || !crate::body::valid_word(raw) {
                return None;
            }
            let raw_kind = parser::word_kind(raw);
            // Hazard identifiers stay identifiers, even when their spelling is
            // contextual. The shared header fold checks their position and separators.
            if parser::FnQualifier::is_hazard_token(kind) {
                let text = view.raw_token_text(wide(tokens.start));
                if raw_kind != kind || text.is_empty()
                    || kind.fixed_text().is_some_and(|fixed| fixed != text)
                {
                    return None;
                }
            } else {
                let expected = if raw_kind == K::IDENT {
                    K::from_contextual_keyword(view.raw_token_text(wide(tokens.start)), view.edition)?
                } else {
                    raw_kind
                };
                if kind != expected || !parser::FnQualifier::is_header_keyword(kind) {
                    return None;
                }
            }
            at = at.checked_add(1)?;
            return Some(kind);
        }
        let kind = crate::syntax_kind(u16::try_from(data & u64::from(u32::MAX)).ok()?);
        if !matches!((tag, kind),
            (ZirTag::Attr | ZirTag::CfgGate, K::ATTR)
            | (ZirTag::Syntax, K::ABI | K::DOC_COMMENT | K::VISIBILITY | K::IMPL_RESTRICTION))
        {
            return None;
        }
        header_decoration(kind, words)?;
        let size = usize::try_from(data >> 32).ok()?;
        let end = at.checked_add(size).filter(|&end| end <= range.end)?;
        let first = at.checked_add(1)?;
        if first >= end {
            return None;
        }
        // The boundary leaves cover the entire ABI, doc comment or bare pub.
        if (kind == K::ABI || words.len() == 1) && end.checked_sub(first)? != words.len() {
            return None;
        }
        for (inst, token) in [(first, tokens.start), (end.checked_sub(1)?, tokens.end.checked_sub(1)?)] {
            let span = view.inst_tokens.get(inst)?;
            let raw = *view.raw_tokens.get(wide(token))?;
            if view.tags.get(inst) != Some(&ZirTag::Token.byte())
                || wide(*view.inst_item.get(inst)?) != item
                || span.start != token || span.len() != 1
                || *view.flags.get(inst)? != inst_flags::TOKEN
                || *view.data.get(inst)? != u64::from(u16::from(parser::word_kind(raw)))
            {
                return None;
            }
        }
        at = end;
        Some(kind)
    });
    let (generator, modifiers) = parser::FnQualifier::fold_header(
        children, (false, 0u8), |(generator, flags), q| {
            (generator || q == parser::FnQualifier::Gen, flags | crate::lower::fn_modifier_flag(q))
        },
    )?;
    // An omitted root bit must never conceal a body dependency.
    let mask = inst_flags::COMPTIME | inst_flags::CONST | inst_flags::ASYNC | inst_flags::UNSAFE;
    ((modifiers & mask) == (*view.flags.get(range.start)? & mask)).then_some(generator)
}

/// A negative qualifier query needs a complete walk. Each packed jump must
/// agree with the next sibling in both instruction and raw token coordinates.
fn signature_children(
    view: ZirView<'_>, item: usize, nodes: RangeU32, tokens: RangeU32,
    mut visit: impl FnMut(ZirTag, K, RangeU32, RangeU32) -> Option<()>,
) -> Option<()> {
    let mut start = nodes.start.checked_add(1)?;
    let mut next = tokens.start;
    while start < nodes.end {
        let row = wide(start);
        let span = *view.inst_tokens.get(row)?;
        if wide(*view.inst_item.get(row)?) != item || span.start != next
            || span.is_empty() || span.end > tokens.end
        {
            return None;
        }
        let tag = ZirTag::from_byte(*view.tags.get(row)?)?;
        let data = *view.data.get(row)?;
        let (kind, size) = if tag == ZirTag::MacroCall {
            // Opaque calls encode an extra-pool offset and event count.
            (K::MACRO_CALL, 1)
        } else if tag == ZirTag::Token {
            (crate::syntax_kind(u16::try_from(data).ok()?), 1)
        } else {
            let kind = crate::syntax_kind(u16::try_from(data & u64::from(u32::MAX)).ok()?);
            let size = u32::try_from(data >> 32).ok()?;
            if size <= 1 { return None; }
            (kind, size)
        };
        let end = start.checked_add(size).filter(|&end| end <= nodes.end)?;
        if kind == K::ERROR || view.inst_tokens.get(wide(end.checked_sub(1)?))?.end != span.end {
            return None;
        }
        visit(tag, kind, RangeU32 { start, end }, span)?;
        start = end;
        next = span.end;
    }
    (start == nodes.end && next == tokens.end).then_some(())
}

/// Check the header once for both generator and comptime queries. Only direct
/// parameters qualify the function, never nested closures or function pointers.
fn function_qualifiers(view: ZirView<'_>, item: usize) -> Option<(bool, bool)> {
    let generator = generator_header(view, item)?;
    let signature = *view.item_sig_range.get(item)?;
    let tokens = *view.item_sig_tokens.get(item)?;
    let body = *view.item_body_range.get(item)?;
    let root = wide(signature.start);
    let data = *view.data.get(root)?;
    let extent = *view.inst_tokens.get(root)?;
    let body_token = if body.is_empty() { extent.end } else { view.inst_tokens.get(wide(body.start))?.start };
    if view.tags.get(root) != Some(&ZirTag::FnSig.byte()) || wide(*view.inst_item.get(root)?) != item
        || data & u64::from(u32::MAX) != u64::from(u16::from(K::FN))
        || extent.start != tokens.start || tokens.end != body_token || tokens.end > extent.end
        || signature.end != body.start || body.end < body.start
        || signature.start.checked_add(u32::try_from(data >> 32).ok()?)? != body.end
        || wide(body.end) > view.tags.len() || wide(tokens.end) > view.raw_tokens.len()
    {
        return None;
    }
    let mut qualified = *view.flags.get(root)? & inst_flags::COMPTIME != 0;
    let mut found = false;
    signature_children(view, item, signature, tokens, |tag, kind, list, span| {
        if kind != K::PARAM_LIST { return Some(()); }
        if found || tag != ZirTag::Syntax || span.len() < 2 { return None; }
        found = true;
        let mut after_param = false;
        signature_children(view, item, list, span, |tag, kind, child, raw| {
            let row = wide(child.start);
            if raw.start == span.start || raw.end == span.end || tag == ZirTag::Token {
                let expected = if raw.start == span.start { K::L_PAREN }
                    else if raw.end == span.end { K::R_PAREN } else { K::COMMA };
                let word = *view.raw_tokens.get(wide(raw.start))?;
                if tag != ZirTag::Token || kind != expected || raw.len() != 1
                    || (kind == K::COMMA && !after_param)
                    || *view.flags.get(row)? != inst_flags::TOKEN
                    || !crate::body::valid_word(word) || parser::word_kind(word) != expected
                {
                    return None;
                }
            } else if after_param {
                return None;
            } else if tag == ZirTag::Syntax && kind == K::PARAM {
                let mut comptime = false;
                signature_children(view, item, child, raw, |tag, kind, _, _| {
                    comptime |= tag == ZirTag::Token && kind == K::COMPTIME_KW;
                    Some(())
                })?;
                if comptime != (*view.flags.get(row)? & inst_flags::COMPTIME != 0) {
                    return None;
                }
                qualified |= comptime;
            } else if tag != ZirTag::Receiver || kind != K::SELF_PARAM {
                return None;
            }
            after_param = tag != ZirTag::Token;
            Some(())
        })
    })?;
    found.then_some((generator, qualified))
}

fn comptime_qualifier(view: ZirView<'_>, item: usize) -> Option<bool> {
    function_qualifiers(view, item).map(|(_, comptime)| comptime)
}

/// Deferred parsing enables syntax only on positive evidence. The cutoff
/// query below also exports the body when the evidence is incomplete.
pub(crate) fn has_comptime_qualifier(view: ZirView<'_>, item: usize) -> bool {
    comptime_qualifier(view, item) == Some(true)
        && signature_nodes(view, item, |_, _, _| false).is_some()
}

const MAX_CFG_ATTR_DEPTH: usize = 16;

fn cfg_attr_contains_inline<'a, I: Iterator<Item = &'a str>>(
    tokens: &mut I,
    nest_limit: usize,
) -> bool {
    if nest_limit == 0 {
        return true;
    }
    if tokens.next() != Some("(") {
        return false;
    }
    let max_frames = nest_limit.min(MAX_CFG_ATTR_DEPTH);
    // Only top-level arguments after the cfg predicate are attributes. Use an explicit stack for
    // nested `cfg_attr(...)` arguments so `#[cfg_attr(a, cfg_attr(b, inline))]` is recognized
    // without unbounded recursion.
    let mut frames = [(0usize, false); MAX_CFG_ATTR_DEPTH];
    let mut top = 1usize;
    while top > 0 {
        let Some(token) = tokens.next() else {
            return false;
        };
        let Some((depth, at_attribute)) = frames.get_mut(top - 1) else { return true };
        if *at_attribute {
            if token == "inline" {
                match tokens.next() {
                    Some("," | ")") => return true,
                    Some("(") => match tokens.next() {
                        Some("always") => return true,
                        Some(")") => {}
                        Some(_) | None => *depth += 1,
                    },
                    Some(_) | None => {}
                }
                *at_attribute = false;
                continue;
            }
            if token == "cfg_attr" {
                *at_attribute = false;
                if top >= max_frames {
                    return true;
                }
                if tokens.next() == Some("(") {
                    let Some(next) = frames.get_mut(top) else { return true };
                    *next = (0, false);
                    top += 1;
                }
                continue;
            }
        }
        *at_attribute = *depth == 0 && token == ",";
        match token {
            "(" | "[" | "{" => *depth += 1,
            ")" | "]" | "}" if *depth == 0 => top -= 1,
            ")" | "]" | "}" => *depth -= 1,
            _ => {}
        }
    }
    false
}

fn is_inline_attr(mut view: ZirView<'_>, inst: usize) -> bool {
    let Some(range) = view.inst_tokens.get(inst) else { return true };
    let Some(words) = view.raw_tokens.get(range.as_range()) else { return true };
    // The string pool can contain interned bytes beyond the source.
    let Some(source) = view.strings.get(..wide(view.source_len)) else { return true };
    view.strings = source;
    // Raw tokens are nonempty. Missing ranges, truncated bytes and invalid UTF-8
    // all yield an empty slice from raw_token_text.
    if words.is_empty() || !words.iter().copied().all(crate::body::valid_word)
        || range.as_range().any(|token| view.raw_token_text(token).is_empty())
    {
        return true;
    }
    let mut text = range.as_range().zip(words.iter().copied())
        .filter(|&(_, word)| {
            let kind = parser::word_kind(word);
            !kind.is_trivia() && !is_doc_comment(kind)
        })
        .map(|(token, _)| {
            let text = view.raw_token_text(token);
            text.strip_prefix("r#").unwrap_or(text)
        });
    if text.next() != Some("#") || text.next() != Some("[") {
        return false;
    }
    match text.next() {
        Some("inline") => match text.next() {
            Some("]") => true,
            Some("(") => text.next() == Some("always")
                && matches!(text.next(), Some("," | ")")),
            Some(_) | None => false,
        },
        Some("cfg_attr") => cfg_attr_contains_inline(&mut text, MAX_CFG_ATTR_DEPTH),
        Some(_) | None => false,
    }
}

/// Whether callers can observe the item body. This reads structural columns only,
/// so it also works on the builder's view before either digest column is filled.
pub fn item_exports_body(view: ZirView<'_>, item: usize) -> bool {
    item_exports_body_with_cache(view, item, None)
}

fn item_exports_body_with_cache(
    view: ZirView<'_>,
    item: usize,
    owner_generic: Option<&[u8]>,
) -> bool {
    match kind(view, item) {
        ItemKind::Const | ItemKind::Struct | ItemKind::Enum | ItemKind::Union
        | ItemKind::Type | ItemKind::TraitAlias | ItemKind::MacroRules | ItemKind::MacroDef
        | ItemKind::MacroCall | ItemKind::ExternBlock => true,
        ItemKind::Fn => {
            let Some(range) = view.item_sig_range.get(item) else { return true };
            let Some(&flags) = view.flags.get(wide(range.start)) else { return true };
            // `IMPL_TRAIT_TYPE` covers APIT/RPIT opaque types, `INFER_TYPE` / `UNDERSCORE_EXPR`
            // cover inferred signature placeholders (such as `-> Result<T, _>` or `-> [T; _]`),
            // and signature `MacroCall`s can expand to any of them — all depend on the body.
            if flags & (inst_flags::CONST | inst_flags::ASYNC) != 0
                || function_qualifiers(view, item) != Some((false, false))
                || signature_nodes(view, item, |inst, tag, kind| {
                    matches!(
                        kind,
                        K::TYPE_PARAM | K::CONST_PARAM | K::IMPL_TRAIT_TYPE
                            | K::INFER_TYPE | K::UNDERSCORE_EXPR
                    )
                        || tag == ZirTag::MacroCall
                        || (matches!(tag, ZirTag::Attr | ZirTag::CfgGate) && is_inline_attr(view, inst))
                }) != Some(false)
            {
                return true;
            }
            let Some(&parent) = view.item_parent.get(item) else { return true };
            if parent == NONE {
                return false;
            }
            let owner = wide(parent);
            let owner_kind = kind(view, owner);
            if owner_kind == ItemKind::Trait && view.item_body_range.get(item).map_or(true, |body| !body.is_empty()) {
                return true;
            }
            // Only methods directly owned by a generic `impl` or `trait` inherit its type/const
            // parameters; local functions inside a method body do not inherit enclosing generics.
            if !matches!(owner_kind, ItemKind::Impl | ItemKind::Trait) {
                return false;
            }
            if let Some(cached) = owner_generic {
                cached.get(owner).copied() != Some(0)
            } else {
                declares_generics(view, owner)
            }
        }
        ItemKind::Trait | ItemKind::Impl | ItemKind::Mod | ItemKind::Use | ItemKind::Static
        | ItemKind::ExternCrate | ItemKind::Variant | ItemKind::Field | ItemKind::Machine => false,
    }
}

fn declares_generics(view: ZirView<'_>, owner: usize) -> bool {
    signature_nodes(view, owner, |_, _, kind| matches!(kind, K::TYPE_PARAM | K::CONST_PARAM))
        != Some(false)
}

fn is_doc_comment(kind: K) -> bool {
    matches!(kind, K::OUTER_DOC_COMMENT | K::INNER_DOC_COMMENT)
}

/// Both attributes and macro inputs retain doc comments. Only macro inputs
/// preserve arbitrary token adjacency, including calls nested in attributes.
#[derive(Default)]
struct MacroTtTracker {
    path_end: bool,
    after_bang: bool,
    after_pound: bool,
    macro_tt_depth: usize,
    attr_depth: usize,
}

impl MacroTtTracker {
    fn in_macro_tt(&self) -> bool {
        self.macro_tt_depth != 0
    }

    fn keep(&mut self, kind: K, macro_item: bool) -> bool {
        if kind.is_trivia() {
            return false;
        }
        if macro_item {
            return true;
        }
        if is_doc_comment(kind) {
            return self.in_macro_tt() || self.attr_depth != 0;
        }
        let opens_attr = self.after_pound && kind == K::L_BRACK;
        if kind.is_l_delimiter() {
            if self.in_macro_tt() || self.after_bang {
                self.macro_tt_depth += 1;
            }
            if self.attr_depth != 0 || opens_attr {
                self.attr_depth += 1;
            }
        } else if kind.is_r_delimiter() {
            self.macro_tt_depth = self.macro_tt_depth.saturating_sub(1);
            self.attr_depth = self.attr_depth.saturating_sub(1);
        }
        self.after_bang = (self.path_end && kind == K::BANG) || (self.after_bang && kind == K::IDENT);
        self.after_pound = kind == K::POUND || (self.after_pound && kind == K::BANG);
        self.path_end = matches!(kind, K::IDENT | K::SELF_KW | K::SUPER_KW | K::CRATE_KW | K::R_PAREN);
        true
    }
}

#[inline]
#[blaze::max_complexity(O(1))]
fn hash_token_bytes(hash: &mut Hasher, kind: K, bytes: &[u8], joint: bool) {
    let [a, b] = u16::from(kind).to_le_bytes();
    let Ok(len) = u32::try_from(bytes.len()) else { return };
    let [c, d, e, f] = len.to_le_bytes();
    let header = [a, b, c, d, e, f];
    if bytes.len() <= 57 {
        let mut buf = [0u8; 64];
        let end = header.len() + bytes.len();
        let Some(prefix) = buf.get_mut(..header.len()) else { return };
        prefix.copy_from_slice(&header);
        let Some(payload) = buf.get_mut(header.len()..end) else { return };
        payload.copy_from_slice(bytes);
        let Some(flag) = buf.get_mut(end) else { return };
        *flag = u8::from(joint);
        let Some(frame) = buf.get(..=end) else { return };
        hash.update(frame);
        return;
    }
    hash.update(&header);
    hash.update(bytes);
    hash.update(&[u8::from(joint)]);
}

fn hash_token(hash: &mut Hasher, kind: K, text: &str, joint: bool) {
    hash_token_bytes(hash, kind, text.as_bytes(), joint);
}

// Each token feeds the signature, the body, or both in a single pass.
#[inline]
fn hash_source_token<const N: usize>(
    hashes: &mut [&mut Hasher; N], kind: K, bytes: &[u8], joint: bool,
) {
    for hash in hashes {
        hash_token_bytes(hash, kind, bytes, joint);
    }
}

#[inline]
fn hash_expansion_token<const N: usize>(
    hashes: &mut [&mut Hasher; N], header: &[u8; 14], bytes: &[u8],
    input_contexts: &[u32], contexts: &[[u8; 32]],
) -> Option<()> {
    for hash in hashes {
        hash.update(header);
        hash.update(bytes);
        for &context in input_contexts {
            hash.update(contexts.get(wide(context))?);
        }
    }
    Some(())
}

#[blaze::max_complexity(O(N))]
fn hash_normalized_tokens<const N: usize>(
    mut hashes: [&mut Hasher; N], view: ZirView<'_>, range: RangeU32, preserve_adjacency: bool,
    contexts: &[[u8; 32]],
) {
    let mut tracker = MacroTtTracker::default();
    let mut tokens = range.as_range().take_while(|&index| index < view.raw_tokens.len()).filter_map(|index| {
        let word = *view.raw_tokens.get(index)?;
        if !crate::body::valid_word(word) { return None; }
        let kind = parser::word_kind(word);
        let was_in_attr = tracker.attr_depth != 0;
        if !tracker.keep(kind, preserve_adjacency) {
            return None;
        }
        let preserve = preserve_adjacency || tracker.in_macro_tt();
        // Include the closing bracket's join to the following token.
        Some((index, kind, preserve, was_in_attr || tracker.attr_depth != 0))
    }).peekable();
    let has_ctx = !view.token_contexts.is_empty();
    // Input mapping and record validation guarantee a single hole per word,
    // in token order. Normalization keeps every placeholder literal.
    let first = view.holes.partition_point(|hole| hole.token < range.start);
    let mut holes = view.holes.iter().skip(first).peekable();
    while let Some((index, kind, preserve, in_attr)) = tokens.next() {
        let Some(range) = view.token_ranges.get(index) else { return };
        let Some(bytes) = view.strings.get(range.as_range()) else { return };
        let joint = tokens.peek().is_some_and(|&(next, next_kind, _, _)| {
            view.token_ranges.get(next).is_some_and(|next| range.end == next.start)
                && (preserve || parser::token_key::joined(kind, next_kind))
        });
        if !has_ctx {
            hash_source_token(&mut hashes, kind, bytes, joint);
        } else {
            // Rendered expansion words carry incidental joins (e.g. `repr(`).
            // Retain semantic punctuation joins and the parser's float mark.
            let Some(mut word) = view.raw_tokens.get(index).copied() else { return };
            // The final word's join can refer to a token outside this item.
            if kind != K::FLOAT_NUMBER && (tokens.peek().is_none() || (in_attr && !preserve && !joint)) {
                word &= !parser::JOINT;
            }
            // One parser word can cover multiple inputs (lifetimes and folded `$crate`).
            let Ok(index) = u32::try_from(index) else { return };
            let Some(inputs) = view.token_input(index) else { return };
            let Some(input_contexts) = view.token_contexts.get(inputs.as_range()) else { return };
            let [a, b, c, d] = word.to_le_bytes();
            let [e, f, g, h] = range.len().to_le_bytes();
            let [i, j, k, l] = inputs.len().to_le_bytes();
            let location = match holes.next_if(|hole| hole.token == index).and_then(|hole| hole.kind()) {
                None => 0,
                Some(HoleOf::Line) => 1,
                Some(HoleOf::Column) => 2,
                Some(HoleOf::File) => 3,
                Some(HoleOf::ModulePath) => 4,
            };
            let header = [a, b, c, d, e, f, g, h, i, j, k, l, u8::from(joint), location];
            let Some(()) = hash_expansion_token(&mut hashes, &header, bytes, input_contexts, contexts)
                else { return };
        }
    }
}

/// Hash a standalone text fragment with the same token framing as source ZIR.
pub fn normalized_token_hash(text: &str, edition: Edition, domain: &str) -> [u8; 32] {
    let mut hash = Hasher::new_derive_key(domain);
    // The lexer stores u32 offsets. Give oversized text a separate raw framing.
    if text.len() >= wide(u32::MAX) {
        hash.update(b"\xff\xffoversized").update(text.as_bytes());
        return hash.finalize();
    }
    let mut previous: Option<(K, core::ops::Range<usize>)> = None;
    let mut tracker = MacroTtTracker::default();
    parser::LexedStr::new(edition, text).each_input_token(
        edition, &mut parser::Joiner::new(), |word, range, _| {
            let kind = parser::word_kind(word);
            let inside = tracker.in_macro_tt();
            if !tracker.keep(kind, false) {
                return;
            }
            if let Some((prior, bytes)) = previous.take() {
                let joint = bytes.end == range.start && (inside || parser::token_key::joined(prior, kind));
                if let Some(token) = text.get(bytes) { hash_token(&mut hash, prior, token, joint); }
            }
            previous = Some((kind, range));
        },
    );
    if let Some((kind, bytes)) = previous {
        if let Some(token) = text.get(bytes) { hash_token(&mut hash, kind, token, false); }
    }
    hash.finalize()
}

// Context numbers are local to an expansion. Roots precede nodes in Ctx numbering,
// and each parent is a root or an earlier node, so a single forward pass suffices.
fn context_digests<'a>(view: ZirView<'_>) -> Guarded<'a, Vec<[u8; 32]>> using alloc: Alloc<'a> {
    use blaze_tokens::MarkOf;

    if view.item_kind.is_empty() || view.token_contexts.is_empty() {
        return crate::scratch::vector::<[u8; 32]>(alloc);
    }
    let roots = blaze_surface::Edition::ALL;
    let capacity = roots.len().saturating_add(view.hygiene.len()).min(INITIAL_ROWS);
    let mut digests = guard(Vec::<[u8; 32]>::with_capacity(capacity), alloc);
    let key = blaze_blake3::context_key("blaze ZIR expansion context 1");
    for edition in roots {
        let mut hash = Hasher::new_from_context_key(&key);
        hash.update(&[0, edition.byte()]);
        digests.push(hash.finalize());
    }
    for row in view.hygiene {
        let crate::CtxNode { parent, mark } = row.node();
        let mut hash = Hasher::new_from_context_key(&key);
        let Some(parent_digest) = digests.get(wide(parent.raw())) else { return digests };
        hash.update(&[1]).update(parent_digest);
        match mark.of {
            MarkOf::This => hash.update(&[0]),
            MarkOf::Outer(id) => hash.update(&[1]).update(&id.0),
        };
        hash.update(&[mark.transparency.byte(), mark.edition.byte(), u8::from(mark.local_inner)]);
        hash.update(&mark.site.krate.0.0);
        match mark.site.module {
            None => hash.update(&[0]),
            Some(module) => hash.update(&[1]).update(&module.0.0),
        };
        digests.push(hash.finalize());
    }
    digests
}

struct HashKeys<'a> {
    contexts: Guarded<'a, Vec<[u8; 32]>>,
    owner_generic: Guarded<'a, Vec<u8>>,
    signature: [u8; 32],
    body: [u8; 32],
}

impl<'a> HashKeys<'a> {
    fn new(view: ZirView<'_>) -> Self using alloc: Alloc<'a> {
        let mut owner_generic = guard(Vec::<u8>::with_capacity(view.item_kind.len()), alloc);
        for item in 0..view.item_kind.len() {
            let generic = matches!(kind(view, item), ItemKind::Impl | ItemKind::Trait)
                && declares_generics(view, item);
            owner_generic.push(u8::from(generic));
        }
        let (signature, body) = if view.token_contexts.is_empty() {
            (FINGERPRINT_SIG_DOMAIN, FINGERPRINT_BODY_DOMAIN)
        } else {
            (FINGERPRINT_EXPANSION_SIG_DOMAIN, FINGERPRINT_EXPANSION_BODY_DOMAIN)
        };
        Self {
            contexts: context_digests(view),
            owner_generic,
            signature: blaze_blake3::context_key(signature),
            body: blaze_blake3::context_key(body),
        }
    }
}

fn hash_item<P: FingerprintPolicy>(
    view: ZirView<'_>, item: usize, keys: &HashKeys<'_>,
) -> (ItemSigHash, ItemBodyHash) {
    let exports_body = item_exports_body_with_cache(view, item, Some(keys.owner_generic.as_slice()));
    let contexts = keys.contexts.as_slice();
    let signature = view.item_sig_tokens.get(item).copied().unwrap_or_default();
    let body = RangeU32 { start: signature.end, end: view.item_tokens.get(item).map_or(signature.end, |tokens| tokens.end) };
    let settings = [edition_byte(view.edition), view.extensions.bits(), u8::from(view.verification.is_enabled()), view.item_kind.get(item).copied().unwrap_or(u8::MAX)];
    let mut sig_hash = Hasher::new_from_context_key(&keys.signature);
    let mut body_hash = Hasher::new_from_context_key(&keys.body);
    sig_hash.update(&settings);
    body_hash.update(&settings);
    let metadata = view.item_metadata(item);
    for field in [metadata.repr.flags, metadata.repr.align, metadata.repr.packed, metadata.blaze] {
        sig_hash.update(&field.to_le_bytes());
    }
    let item_kind = kind(view, item);
    let preserve_adjacency = matches!(
        item_kind,
        ItemKind::MacroCall | ItemKind::MacroRules | ItemKind::MacroDef
    );
    // Lowering stores an opaque invocation entirely in the signature range.
    // Its input is also the body, so feed both digests on the same walk.
    if item_kind == ItemKind::MacroCall {
        hash_normalized_tokens([&mut sig_hash, &mut body_hash], view, signature, preserve_adjacency, contexts);
    } else {
        hash_normalized_tokens([&mut sig_hash], view, signature, preserve_adjacency, contexts);
    }
    let includes_body = exports_body && !P::OMIT_EXPORTED_BODY_FROM_SIG;
    sig_hash.update(&[u8::from(includes_body)]);
    if includes_body {
        hash_normalized_tokens([&mut sig_hash, &mut body_hash], view, body, preserve_adjacency, contexts);
    } else {
        hash_normalized_tokens([&mut body_hash], view, body, preserve_adjacency, contexts);
    }
    (ItemSigHash(sig_hash.finalize()), ItemBodyHash(body_hash.finalize()))
}

pub(crate) fn item_fingerprint(view: ZirView<'_>, item: usize) -> ItemFingerprint {
    ItemFingerprint {
        identity: item_identity_key(view, item),
        kind: kind(view, item),
        sig_hash: view.item_sig_hash_typed(item),
        body_hash: view.item_body_hash_typed(item),
        exports_body: item_exports_body(view, item),
    }
}

/// Populate digests and assign sibling disambiguators without reordering the item directory.
pub fn compute_file_fingerprints_with<P: FingerprintPolicy>(file: &mut ZirFile) using alloc: Alloc<'_> {
    let item_count = file.item_count();
    // Keep the previous columns intact until all fallible growth has finished.
    file.item_sig_hash.reserve(item_count.saturating_sub(file.item_sig_hash.len()));
    file.item_body_hash.reserve(item_count.saturating_sub(file.item_body_hash.len()));
    let mut order = guard(Vec::<usize>::with_capacity(item_count), alloc);
    for item in 0..item_count {
        order.push(item);
    }
    let keys = HashKeys::new(file.view());
    file.item_sig_hash.clear();
    file.item_body_hash.clear();
    for item in 0..item_count {
        let (sig, body) = hash_item::<P>(file.view(), item, &keys);
        file.item_sig_hash.push(sig.0);
        file.item_body_hash.push(body.0);
    }
    drop(keys);
    // Reopen the surface and topology once for the entire sort.
    {
        let view = file.view();
        order.sort_unstable_by(|&a, &b| sibling_key(&view, a).cmp(&sibling_key(&view, b)).then(a.cmp(&b)));
    }
    let mut previous = None;
    let mut count = 0u32;
    for &item in order.iter() {
        if previous.is_some_and(|prior| {
            let view = file.view();
            sibling_key(&view, prior) == sibling_key(&view, item)
        }) {
            count = count.saturating_add(1);
        } else {
            count = 0;
        }
        let Some(slot) = file.item_disambig.get_mut(item) else { return };
        *slot = count;
        previous = Some(item);
    }
}

#[inline]
#[blaze::max_complexity(O(1))]
fn sibling_key<'a>(view: &ZirView<'a>, item: usize) -> (u32, u8, &'a [u8], [u8; 32]) {
    let name = view.item_name_text(item).as_bytes();
    let head = if name.is_empty() { view.item_sig_hash.get(item).copied().unwrap_or_default() } else { [0; 32] };
    (view.item_parent.get(item).copied().unwrap_or(NONE), view.item_kind.get(item).copied().unwrap_or(u8::MAX), name, head)
}

/// Hash the local name (or unnamed signature) and sibling ordinal at each scope.
pub fn item_identity_key(view: ZirView<'_>, item: usize) -> ItemIdentityKey {
    let mut hash = Hasher::new_from_context_key(IDENTITY.context_key());
    let mut step = item;
    loop {
        let name = view.item_name_text(step);
        let Some(&kind) = view.item_kind.get(step) else { return ItemIdentityKey::default() };
        let Ok(len) = u32::try_from(name.len()) else { return ItemIdentityKey::default() };
        hash.update(&[kind]);
        hash.update(&len.to_le_bytes());
        if name.is_empty() {
            hash.update(&view.item_sig_hash_typed(step).0);
        } else {
            hash.update(name.as_bytes());
        }
        let Some(&ordinal) = view.item_disambig.get(step) else { return ItemIdentityKey::default() };
        hash.update(&ordinal.to_le_bytes());
        let Some(&parent) = view.item_parent.get(step) else { return ItemIdentityKey::default() };
        if parent == NONE {
            return ItemIdentityKey(hash.finalize());
        }
        let parent = wide(parent);
        if parent >= step { return ItemIdentityKey::default(); }
        step = parent;
    }
}

/// Borrowed diagnostic coordinates from a ZIR slab.
#[derive(Clone, Copy, Debug)]
pub struct SpanMapView<'a> {
    item_file_starts: &'a [u32],
    item_tokens: &'a [RangeU32],
    token_ranges: &'a [RangeU32],
    line_starts: &'a [u32],
    source_len: u32,
}

/// Owned diagnostic coordinates, independent of the lifetime of the semantic record.
#[blaze::linear]
pub struct SpanMap {
    item_file_starts: Vec<u32>,
    item_byte_ranges: Vec<RangeU32>,
    line_starts: Vec<u32>,
    source_len: u32,
}

fn resolve_span(item_range: RangeU32, rel: ItemSpan, source_len: u32) -> Option<ItemSpan> {
    let lo = item_range.start.checked_add(rel.lo)?;
    let hi = item_range.start.checked_add(rel.hi)?;
    (lo <= hi && hi <= item_range.end && hi <= source_len).then_some(ItemSpan { lo, hi })
}

fn line_column(line_starts: &[u32], source_len: u32, abs_byte: u32) -> (u32, u32) {
    let abs_byte = abs_byte.min(source_len);
    let line = line_starts.partition_point(|&start| start <= abs_byte).saturating_sub(1);
    let start = line_starts.get(line).copied().unwrap_or(0);
    (u32::try_from(line).unwrap_or(u32::MAX).saturating_add(1), abs_byte.saturating_sub(start).saturating_add(1))
}

impl<'a> SpanMapView<'a> {
    pub fn from_view(view: ZirView<'a>) -> Self {
        Self {
            item_file_starts: view.item_file_starts,
            item_tokens: view.item_tokens,
            token_ranges: view.token_ranges,
            line_starts: view.line_starts,
            source_len: view.source_len,
        }
    }

    pub fn item_file_start(&self, item: ItemIdx) -> Option<u32> {
        self.item_file_starts.get(wide(item.0)).copied()
    }

    pub fn item_byte_range(&self, item: ItemIdx) -> Option<RangeU32> {
        let start = self.item_file_start(item)?;
        let tokens = self.item_tokens.get(wide(item.0))?;
        let end = if tokens.is_empty() { start } else {
            self.token_ranges.get(tokens.as_range())?.last()?.end
        };
        Some(RangeU32 { start, end })
    }

    pub fn resolve_item_span(&self, item: ItemIdx, rel: ItemSpan) -> Option<ItemSpan> {
        resolve_span(self.item_byte_range(item)?, rel, self.source_len)
    }

    pub fn line_column(&self, abs_byte: u32) -> (u32, u32) {
        line_column(self.line_starts, self.source_len, abs_byte)
    }

    pub fn resolve_line_col(&self, item: ItemIdx, rel_byte: u32) -> Option<(u32, u32)> {
        let span = self.resolve_item_span(item, ItemSpan { lo: rel_byte, hi: rel_byte })?;
        Some(self.line_column(span.lo))
    }

    pub fn item_line_range(&self, item: ItemIdx) -> Option<(u32, u32)> {
        let range = self.item_byte_range(item)?;
        Some((self.line_column(range.start).0, self.line_column(range.end).0))
    }
}

impl SpanMap {
    pub fn from_view(view: ZirView<'_>) -> Self using alloc: Alloc<'_> {
        let spans = SpanMapView::from_view(view);
        let mut map = guard(Self {
            item_file_starts: Vec::new(),
            item_byte_ranges: Vec::new(),
            line_starts: Vec::new(),
            source_len: spans.source_len,
        }, alloc);
        let count = spans.item_file_starts.len();
        map.item_file_starts.reserve_exact(count);
        map.item_file_starts.extend_from_slice(spans.item_file_starts);
        map.item_byte_ranges.reserve_exact(count);
        map.item_byte_ranges.extend_from_iter((0..count).map(|index| {
            u32::try_from(index).ok().and_then(|i| spans.item_byte_range(ItemIdx(i))).unwrap_or_default()
        }));
        map.line_starts.reserve_exact(spans.line_starts.len());
        map.line_starts.extend_from_slice(spans.line_starts);
        map.into_inner()
    }

    pub fn item_file_starts(&self) -> &[u32] { &self.item_file_starts }
    pub fn item_byte_ranges(&self) -> &[RangeU32] { &self.item_byte_ranges }
    pub fn line_starts(&self) -> &[u32] { &self.line_starts }
    pub fn source_len(&self) -> u32 { self.source_len }

    pub fn item_file_start(&self, item: ItemIdx) -> Option<u32> {
        self.item_file_starts.get(wide(item.0)).copied()
    }

    pub fn item_byte_range(&self, item: ItemIdx) -> Option<RangeU32> {
        self.item_byte_ranges.get(wide(item.0)).copied()
    }

    pub fn resolve_item_span(&self, item: ItemIdx, rel: ItemSpan) -> Option<ItemSpan> {
        resolve_span(self.item_byte_range(item)?, rel, self.source_len)
    }

    pub fn line_column(&self, abs_byte: u32) -> (u32, u32) {
        line_column(&self.line_starts, self.source_len, abs_byte)
    }

    pub fn resolve_line_col(&self, item: ItemIdx, rel_byte: u32) -> Option<(u32, u32)> {
        let span = self.resolve_item_span(item, ItemSpan { lo: rel_byte, hi: rel_byte })?;
        Some(self.line_column(span.lo))
    }

    pub fn item_line_range(&self, item: ItemIdx) -> Option<(u32, u32)> {
        let range = self.item_byte_range(item)?;
        Some((self.line_column(range.start).0, self.line_column(range.end).0))
    }
}

impl DropWith<Alloc<'_>> for SpanMap {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.item_file_starts.drop_with(alloc);
        self.item_byte_ranges.drop_with(alloc);
        self.line_starts.drop_with(alloc);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ItemCutoff { Unchanged, BodyOnly, SignatureChanged, Added, Removed }

/// Compare one item's previous and current span-free fingerprints.
#[must_use]
pub fn classify_item_cutoff(
    old_sig: ItemSigHash, old_body: ItemBodyHash, new_sig: ItemSigHash, new_body: ItemBodyHash,
) -> ItemCutoff {
    if old_sig != new_sig {
        ItemCutoff::SignatureChanged
    } else if old_body != new_body {
        ItemCutoff::BodyOnly
    } else {
        ItemCutoff::Unchanged
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ItemDecision {
    pub identity: ItemIdentityKey,
    pub old_item: Option<ItemIdx>,
    pub new_item: Option<ItemIdx>,
    pub verdict: ItemCutoff,
    pub head_green: bool,
    pub needs_body_recheck: bool,
    pub propagates_to_dependents: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct EarlyCutoffStats {
    pub zir_cutoff_unchanged_items: u64,
    pub zir_cutoff_body_only_items: u64,
    pub zir_cutoff_sig_changed_items: u64,
    pub zir_cutoff_added_items: u64,
    pub zir_cutoff_removed_items: u64,
}

impl EarlyCutoffStats {
    pub fn merge(&mut self, other: Self) {
        self.zir_cutoff_unchanged_items = self.zir_cutoff_unchanged_items.saturating_add(other.zir_cutoff_unchanged_items);
        self.zir_cutoff_body_only_items = self.zir_cutoff_body_only_items.saturating_add(other.zir_cutoff_body_only_items);
        self.zir_cutoff_sig_changed_items = self.zir_cutoff_sig_changed_items.saturating_add(other.zir_cutoff_sig_changed_items);
        self.zir_cutoff_added_items = self.zir_cutoff_added_items.saturating_add(other.zir_cutoff_added_items);
        self.zir_cutoff_removed_items = self.zir_cutoff_removed_items.saturating_add(other.zir_cutoff_removed_items);
    }

    fn record(&mut self, verdict: ItemCutoff) {
        let count = match verdict {
            ItemCutoff::Unchanged => &mut self.zir_cutoff_unchanged_items,
            ItemCutoff::BodyOnly => &mut self.zir_cutoff_body_only_items,
            ItemCutoff::SignatureChanged => &mut self.zir_cutoff_sig_changed_items,
            ItemCutoff::Added => &mut self.zir_cutoff_added_items,
            ItemCutoff::Removed => &mut self.zir_cutoff_removed_items,
        };
        *count = count.saturating_add(1);
    }
}

impl core::fmt::Display for EarlyCutoffStats {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{} unchanged, {} body-only, {} sig-changed, {} added, {} removed",
            self.zir_cutoff_unchanged_items, self.zir_cutoff_body_only_items,
            self.zir_cutoff_sig_changed_items, self.zir_cutoff_added_items,
            self.zir_cutoff_removed_items)
    }
}

#[must_use = "early-cutoff decisions must be consumed by the caller"]
#[blaze::linear]
pub struct CutoffPlan {
    pub stats: EarlyCutoffStats,
    pub decisions: Vec<ItemDecision>,
}

impl DropWith<Alloc<'_>> for CutoffPlan {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.decisions.drop_with(alloc);
    }
}

struct CutoffRow {
    identity: ItemIdentityKey,
    idx: ItemIdx,
    sig: [u8; 32],
    body: [u8; 32],
}

fn join_cutoff(old: &mut [CutoffRow], new: &mut [CutoffRow], mut emit: impl FnMut(ItemDecision)) {
    use core::cmp::Ordering::{Equal, Greater, Less};

    old.sort_unstable_by_key(|row| (row.identity, row.idx));
    new.sort_unstable_by_key(|row| (row.identity, row.idx));
    let mut before = old.iter().peekable();
    let mut after = new.iter().peekable();
    loop {
        let (identity, old_item, new_item, verdict) = match (before.peek(), after.peek()) {
            (Some(a), Some(b)) => match a.identity.cmp(&b.identity) {
                Equal => {
                    let verdict = classify_item_cutoff(
                        ItemSigHash(a.sig), ItemBodyHash(a.body),
                        ItemSigHash(b.sig), ItemBodyHash(b.body),
                    );
                    (a.identity, Some(a.idx), Some(b.idx), verdict)
                }
                Less => (a.identity, Some(a.idx), None, ItemCutoff::Removed),
                Greater => (b.identity, None, Some(b.idx), ItemCutoff::Added),
            },
            (Some(a), None) => (a.identity, Some(a.idx), None, ItemCutoff::Removed),
            (None, Some(b)) => (b.identity, None, Some(b.idx), ItemCutoff::Added),
            (None, None) => break,
        };
        if old_item.is_some() {
            before.next();
        }
        if new_item.is_some() {
            after.next();
        }
        let head_green = matches!(verdict, ItemCutoff::Unchanged | ItemCutoff::BodyOnly);
        emit(ItemDecision {
            identity, old_item, new_item, verdict, head_green,
            needs_body_recheck: matches!(verdict, ItemCutoff::BodyOnly | ItemCutoff::SignatureChanged | ItemCutoff::Added),
            propagates_to_dependents: !head_green,
        });
    }
}

pub fn verify_early_cutoff(old: ZirView<'_>, new: ZirView<'_>) -> CutoffPlan using alloc: Alloc<'_> {
    verify_early_cutoff_with::<CanonicalPolicy>(old, new)
}

pub fn verify_early_cutoff_with<P: FingerprintPolicy>(
    old: ZirView<'_>, new: ZirView<'_>,
) -> CutoffPlan using alloc: Alloc<'_> {
    let mut before = cutoff_rows::<P>(old);
    let mut after = cutoff_rows::<P>(new);
    let mut stats = EarlyCutoffStats::default();
    let capacity = before.len().max(after.len()).min(INITIAL_ROWS);
    let mut decisions = guard(Vec::<ItemDecision>::with_capacity(capacity), alloc);
    join_cutoff(&mut before, &mut after, |mut decision| {
        // Plant the position-sensitive verdict only in the oracle. Even callers
        // selecting the planted policy cannot persist a file offset in a hash.
        if P::LEAK_ABSOLUTE_SPAN {
            if let (Some(a), Some(b)) = (decision.old_item, decision.new_item) {
                if old.item_file_starts.get(wide(a.0)) != new.item_file_starts.get(wide(b.0)) {
                    decision.verdict = ItemCutoff::SignatureChanged;
                    decision.head_green = false;
                    decision.needs_body_recheck = true;
                    decision.propagates_to_dependents = true;
                }
            }
        }
        stats.record(decision.verdict);
        with alloc = alloc { decisions.push(decision) }
    });
    CutoffPlan { stats, decisions: decisions.into_inner() }
}

fn cutoff_rows<'a, P: FingerprintPolicy>(view: ZirView<'_>) -> Guarded<'a, Vec<CutoffRow>>
    using alloc: Alloc<'a>
{
    // Only planted policies rehash. The canonical join needs no exports-body query.
    let keys = if P::OMIT_EXPORTED_BODY_FROM_SIG {
        Some(HashKeys::new(view))
    } else {
        None
    };
    let mut rows = guard(Vec::<CutoffRow>::with_capacity(view.item_kind.len()), alloc);
    for item in 0..view.item_kind.len() {
        let (sig, body) = match &keys {
            Some(keys) => {
                let (sig, body) = hash_item::<P>(view, item, keys);
                (sig.0, body.0)
            }
            None => (view.item_sig_hash_typed(item).0, view.item_body_hash_typed(item).0),
        };
        rows.push(CutoffRow { identity: item_identity_key(view, item), idx: ItemIdx(u32::try_from(item).unwrap_or(NONE)), sig, body });
    }
    rows
}

#[cfg(test)]
mod tests {
    use super::{
        Alloc, CanonicalPolicy, Edition, Hasher, ItemCutoff, OmitInlineBodyFromSigPolicy, RangeU32,
        ZirFile, ZirView, cutoff_rows, guard, hash_normalized_tokens, normalized_token_hash,
        verify_early_cutoff,
    };

    fn expansion_body(site: u8, renumber: bool) -> Result<[u8; 32], std::string::String> using alloc: Alloc<'_> {
        use blaze_expand::{Ctx, CtxNode, DefSite, Delim, Fragment, Mark, MarkOf, TokenOrigin,
            TokenStream, Transparency};
        use blaze_surface::{ContentId, CrateItemKey};

        let edition = blaze_expand::Edition::E2021;
        let root = Ctx::root(edition);
        let mark = |byte: u8| Mark {
            of: MarkOf::This, transparency: Transparency::Opaque, edition, local_inner: false,
            site: DefSite { krate: CrateItemKey(ContentId([byte; 32])), module: None },
        };
        let stream_error = |err| std::format!("build marked function: {err:?}");
        let mut stream = TokenStream::new_in(alloc);
        if renumber {
            stream.context(CtxNode { parent: root, mark: mark(9) }).map_err(stream_error)?;
        }
        let parent = stream.context(CtxNode { parent: root, mark: mark(site) }).map_err(stream_error)?;
        let marked = stream.context(CtxNode { parent, mark: mark(3) }).map_err(stream_error)?;
        stream.ident("fn", root).map_err(stream_error)?;
        stream.ident("f", root).map_err(stream_error)?;
        stream.open(Delim::Paren, root).map_err(stream_error)?;
        stream.close(Delim::Paren, root).map_err(stream_error)?;
        stream.open(Delim::Brace, root).map_err(stream_error)?;
        stream.ident("x", marked).map_err(stream_error)?;
        stream.close(Delim::Brace, root).map_err(stream_error)?;
        let count = u32::try_from(stream.len()).map_err(|err| std::format!("token count: {err}"))?;
        let origins = (0..count).map(TokenOrigin::Def);
        let expansion = crate::expand::test_expansion(stream, origins, None);
        let slab = guard(crate::ZirSlab::from_expansion(
            &expansion, Edition::Edition2021, crate::Extensions::NONE,
            crate::VerificationEnabled::Disabled, Fragment::Items,
        ).map_err(|err| std::format!("lower marked function: {err:?}"))?, alloc);
        Ok(slab.view().item_body_hash[0])
    }

    #[test]
    fn closure_parameter_in_array_length_does_not_qualify_the_function() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let file = guard(crate::lower_file(
                b"fn f(_: [u8; { let _ = |comptime x: u32| x; 1 }]) { type::make(); }",
                Edition::CURRENT, crate::Extensions::NONE,
            ).map_err(|_| "outline function with closure")?, alloc);
            let view = file.view();
            assert_eq!(super::signature_nodes(view, 0, |inst, _, _| {
                view.flags.get(inst).is_some_and(|&flags| flags & crate::inst_flags::COMPTIME != 0)
            }), Some(true));
            assert!(!super::has_comptime_qualifier(view, 0));
            assert!(!view.item_exports_body(0));
            let body = guard(file.lower_body(crate::ItemIdx(0)), alloc);
            assert!(matches!(&*body, Err(crate::ParseError::Syntax { .. })));

            for (source, comptime) in [
                ("comptime fn f() {}", true),
                ("fn f(comptime T: type) {}", true),
                ("const fn f() {}", false),
            ] {
                let file = guard(crate::lower_file(
                    source.as_bytes(), Edition::CURRENT, crate::Extensions::NONE,
                ).map_err(|_| "outline qualified function")?, alloc);
                assert_eq!(super::has_comptime_qualifier(file.view(), 0), comptime, "{source}");
                assert!(file.view().item_exports_body(0), "{source}");
            }
        }
        Ok(())
    }

    #[test]
    fn truncated_attribute_keeps_body_dependencies() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let file = guard(crate::lower_file(
                b"#[inline] fn f() {}", Edition::CURRENT, crate::Extensions::NONE,
            ).map_err(|_| "lower inline function")?, alloc);
            let view = file.view();
            assert!(view.item_exports_body(0));
            let mut short = view;
            short.token_ranges = view.token_ranges.get(..2).ok_or("missing attribute prefix")?;
            assert!(short.item_exports_body(0));
            short = view;
            short.strings = view.strings.get(..4).ok_or("missing attribute text")?;
            assert!(short.item_exports_body(0));

            let ordinary = guard(crate::lower_file(
                b"#[doc = \"text\"] fn f() {}", Edition::CURRENT, crate::Extensions::NONE,
            ).map_err(|_| "lower documented function")?, alloc);
            let mut short = ordinary.view();
            assert!(!short.item_exports_body(0));
            short.source_len = 4;
            assert!(short.item_exports_body(0));
        }
        Ok(())
    }

    #[test]
    fn missing_function_qualifier_flag_keeps_body_dependencies() -> Result<(), &'static str> {
        use crate::inst_flags;

        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for (source, flag, comptime) in [
                ("comptime fn f() {}", inst_flags::COMPTIME, true),
                ("const fn f() {}", inst_flags::CONST, false),
                ("async fn f() {}", inst_flags::ASYNC, false),
            ] {
                let mut file = guard(crate::lower_file(
                    source.as_bytes(), Edition::Edition2024, crate::Extensions::ALL_BLAZE,
                ).map_err(|_| "lower qualified function")?, alloc);
                assert_eq!(super::comptime_qualifier(file.view(), 0), Some(comptime), "{source}");
                let root = file.item_sig_range.first().ok_or("missing signature")?.start;
                let flags = file.flags.get_mut(super::wide(root)).ok_or("missing function flags")?;
                assert_ne!(*flags & flag, 0, "{source}");
                *flags &= !flag;
                assert_eq!(super::comptime_qualifier(file.view(), 0), None, "{source}");
                assert!(file.view().item_exports_body(0), "{source}");
            }
        }
        Ok(())
    }

    #[test]
    fn missing_comptime_parameter_flag_keeps_body_dependencies() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut file = guard(crate::lower_file(
                b"fn f(comptime x: u32) {}", Edition::CURRENT, crate::Extensions::NONE,
            ).map_err(|_| "lower comptime parameter")?, alloc);
            assert_eq!(super::comptime_qualifier(file.view(), 0), Some(true));
            let row = file.data.iter().position(|&data| data & 0xffff == u64::from(u16::from(super::K::PARAM)))
                .ok_or("missing parameter")?;
            *file.flags.get_mut(row).ok_or("missing parameter flags")? &= !crate::inst_flags::COMPTIME;
            assert_eq!(super::comptime_qualifier(file.view(), 0), None);
            assert!(file.view().item_exports_body(0));
        }
        Ok(())
    }

    #[test]
    fn split_payload_on_a_name_keeps_body_dependencies() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut file = guard(crate::lower_file(
                b"fn f() {}", Edition::CURRENT, crate::Extensions::NONE,
            ).map_err(|_| "lower ordinary function")?, alloc);
            assert!(!file.view().item_exports_body(0));
            let row = file.data.iter().position(|&data| data == u64::from(u16::from(super::K::IDENT)))
                .ok_or("missing name token")?;
            *file.data.get_mut(row).ok_or("missing name payload")? |= super::FLOAT_SPLIT;
            assert_eq!(super::signature_nodes(file.view(), 0, |_, _, _| false), None);
            assert!(file.view().item_exports_body(0));
        }
        Ok(())
    }

    #[test]
    fn incomplete_parameter_or_signature_walk_keeps_body_dependencies() -> Result<(), &'static str> {
        use super::K;

        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for (source, kind, qualified) in [
                ("fn f(comptime x: u32) {}", K::PARAM_LIST, true),
                ("fn f(x: u32) {}", K::PARAM, false),
                ("fn f() -> u32 { 0 }", K::RET_TYPE, false),
            ] {
                let mut file = guard(crate::lower_file(
                    source.as_bytes(), Edition::CURRENT, crate::Extensions::NONE,
                ).map_err(|_| "lower function signature")?, alloc);
                assert_eq!(super::comptime_qualifier(file.view(), 0), Some(qualified), "{source}");
                assert_eq!(file.view().item_exports_body(0), qualified, "{source}");
                let syntax = u64::from(u16::from(kind));
                let row = file.item_sig_range.first().ok_or("missing signature")?.as_range()
                    .find(|&row| file.data.get(row).is_some_and(|&data| data & 0xffff == syntax))
                    .ok_or("missing signature subtree")?;
                let packed = file.data.get_mut(row).ok_or("missing subtree size")?;
                assert!(*packed >> 32 > 1);
                *packed = syntax | (1u64 << 32);
                assert_eq!(super::comptime_qualifier(file.view(), 0), None, "{source}");
                assert!(file.view().item_exports_body(0), "{source}");
            }
        }
        Ok(())
    }

    #[test]
    fn damaged_nested_signature_rows_keep_body_dependencies() -> Result<(), &'static str> {
        use super::{K, ZirTag, signature_nodes};

        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut file = guard(crate::lower_file(
                b"fn f<T>() {}", Edition::CURRENT, crate::Extensions::NONE,
            ).map_err(|_| "lower generic function")?, alloc);
            let signature = file.item_sig_range.first().ok_or("missing signature")?;
            let row = signature.as_range().find(|&inst| file.data.get(inst)
                .is_some_and(|&data| data & 0xffff == u64::from(u16::from(K::TYPE_PARAM))))
                .ok_or("missing nested type parameter")?;
            let generic = |view: ZirView<'_>| signature_nodes(view, 0, |_, _, kind| kind == K::TYPE_PARAM);
            let damaged = |view: ZirView<'_>| {
                assert_eq!(generic(view), None);
                assert!(view.item_exports_body(0));
            };
            let view = file.view();
            assert_eq!(generic(view), Some(true));
            assert!(view.item_exports_body(0));
            let mut short = view;
            short.inst_span_delta = view.inst_span_delta.get(..row.checked_mul(2)
                .and_then(|n| n.checked_add(1)).ok_or("span offset overflow")?).ok_or("missing span")?;
            damaged(short);
            short = view;
            short.flags = view.flags.get(..row).ok_or("missing flags")?;
            damaged(short);
            short = view;
            short.data = view.data.get(..row).ok_or("missing kind")?;
            damaged(short);
            short = view;
            short.inst_tokens = view.inst_tokens.get(..row).ok_or("missing tokens")?;
            damaged(short);
            short = view;
            short.inst_item = view.inst_item.get(..row).ok_or("missing owner")?;
            damaged(short);
            short = view;
            short.tags = view.tags.get(..row).ok_or("missing tags")?;
            damaged(short);

            let packed = *file.data.get(row).ok_or("missing type parameter")?;
            for size in [0, u32::MAX] {
                *file.data.get_mut(row).ok_or("missing size")? = (packed & 0xffff) | (u64::from(size) << 32);
                damaged(file.view());
            }
            *file.data.get_mut(row).ok_or("missing size")? = packed;
            assert_eq!(ZirTag::from_byte(u8::MAX), None);
            *file.tags.get_mut(row).ok_or("missing tag")? = u8::MAX;
            damaged(file.view());
        }
        Ok(())
    }

    #[test]
    fn recovered_duplicate_qualifier_keeps_body_dependencies() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let file = guard(crate::lower_file(
                b"ghost proof fn f() {}", Edition::Edition2024, crate::Extensions::ALL_BLAZE,
            ).map_err(|_| "lower recovered function")?, alloc);
            let view = file.view();
            assert_eq!(view.item_kind, &[crate::ItemKind::Fn.byte()]);
            assert_eq!(super::generator_header(view, 0), None);
            assert!(view.item_exports_body(0));
        }
        Ok(())
    }

    #[test]
    fn header_subtrees_cannot_hide_qualifiers() -> Result<(), &'static str> {
        use super::K;

        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for (source, kind, generator) in [
                ("pub gen fn f() {}", K::VISIBILITY, true),
                ("pub(crate) gen fn f() {}", K::VISIBILITY, true),
                ("#[inline] gen fn f() {}", K::ATTR, true),
                ("extern fn f() {}", K::ABI, false),
                ("extern \"C\" fn f() {}", K::ABI, false),
            ] {
                let mut file = guard(crate::lower_file(
                    source.as_bytes(), Edition::Edition2024, crate::Extensions::NONE,
                ).map_err(|_| "lower function")?, alloc);
                assert_eq!(super::generator_header(file.view(), 0), Some(generator), "{source}");
                assert_eq!(file.view().item_exports_body(0), generator, "{source}");
                let syntax = u64::from(u16::from(kind));
                let signature = file.item_sig_range.first().ok_or("missing function")?;
                let row = signature.as_range().nth(1).ok_or("missing decoration")?;
                let packed = *file.data.get(row).ok_or("missing subtree size")?;
                assert_eq!(packed & 0xffff, syntax);
                *file.data.get_mut(row).ok_or("missing decoration")? = syntax | (1u64 << 32);
                assert_eq!(super::generator_header(file.view(), 0), None, "{source}");
                *file.data.get_mut(row).ok_or("missing decoration")? =
                    packed.checked_add(1u64 << 32).ok_or("size overflow")?;
                assert_eq!(super::generator_header(file.view(), 0), None, "{source}");
                let tokens = file.inst_tokens.get_mut(row).ok_or("missing decoration span")?;
                tokens.end = tokens.end.checked_add(1).ok_or("span overflow")?;
                assert_eq!(super::generator_header(file.view(), 0), None, "{source}");
                assert!(file.view().item_exports_body(0), "{source}");
            }
        }
        Ok(())
    }

    #[test]
    fn damaged_hazard_separator_keeps_body_dependencies() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut file = guard(crate::lower_file(
                b"unsafe(bounds | ptr) fn f() {}", Edition::CURRENT, crate::Extensions::BLAZE_2027,
            ).map_err(|_| "lower scoped function")?, alloc);
            assert_eq!(super::generator_header(file.view(), 0), Some(false));
            assert!(!file.view().item_exports_body(0));
            let pipe = file.data.iter().position(|&data| data == u64::from(u16::from(super::K::PIPE)))
                .ok_or("missing hazard separator")?;
            *file.data.get_mut(pipe).ok_or("missing separator data")? = u64::from(u16::from(super::K::COMMA));
            assert_eq!(super::generator_header(file.view(), 0), None);
            assert!(file.view().item_exports_body(0));
        }
        Ok(())
    }

    #[test]
    fn only_a_unit_fn_token_can_end_a_source_header() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut file = guard(crate::lower_file(
                b"fn f() {}", Edition::Edition2024, crate::Extensions::NONE,
            ).map_err(|_| "lower function")?, alloc);
            let keyword = file.tags.iter().position(|&tag| tag == crate::ZirTag::Token.byte())
                .ok_or("missing fn token")?;
            assert_eq!(super::generator_header(file.view(), 0), Some(false));
            assert!(!file.view().item_exports_body(0));
            let token = *file.inst_tokens.get(keyword).ok_or("missing token range")?;
            *file.inst_tokens.get_mut(keyword).ok_or("missing token range")? = RangeU32 {
                start: token.start, end: token.end.checked_add(1).ok_or("token range overflow")?,
            };
            assert_eq!(super::generator_header(file.view(), 0), None);
            *file.inst_tokens.get_mut(keyword).ok_or("missing token range")? = token;
            *file.data.get_mut(keyword).ok_or("missing fn data")? |= 1u64 << 32;
            assert_eq!(super::generator_header(file.view(), 0), None);
            *file.tags.get_mut(keyword).ok_or("missing fn tag")? = crate::ZirTag::Syntax.byte();
            *file.flags.get_mut(keyword).ok_or("missing fn flags")? = 0;
            assert_eq!(super::generator_header(file.view(), 0), None);
            assert!(file.view().item_exports_body(0));
        }
        Ok(())
    }

    #[test]
    fn truncated_source_function_header_keeps_body_dependencies() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let file = guard(crate::lower_file(
                b"impl S { fn f() {} }", Edition::Edition2024, crate::Extensions::NONE,
            ).map_err(|_| "lower associated function")?, alloc);
            let mut view = file.view();
            assert!(!view.item_exports_body(1));
            let [owner, method] = view.item_sig_range else { return Err("expected impl and method") };
            let ranges = [*owner, RangeU32 {
                start: method.start,
                end: method.start.checked_add(1).ok_or("method range overflow")?,
            }];
            view.item_sig_range = &ranges;
            assert!(view.item_exports_body(1));
        }
        Ok(())
    }

    #[test]
    fn expansion_fingerprints_distinguish_location_holes() -> Result<(), &'static str> {
        use blaze_expand::{Fragment, Hole, HoleOf, TokenOrigin};

        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for (text, left, right) in [
                ("const fn f(){0u32}", HoleOf::Line, HoleOf::Column),
                ("const fn f(){\"\"}", HoleOf::File, HoleOf::ModulePath),
            ] {
                let tokens = blaze_expand::lex(text, blaze_expand::Edition::E2021, alloc)
                    .map_err(|_| "lex location placeholder")?;
                let origins = (0..8).map(TokenOrigin::Def);
                let mut expansion = crate::expand::test_expansion(tokens, origins, None);
                let lower = |expansion: &blaze_expand::Expansion<'_>| crate::ZirSlab::from_expansion(
                    expansion, Edition::Edition2021, crate::Extensions::NONE,
                    crate::VerificationEnabled::Disabled, Fragment::Items,
                );
                let mut previous = None;
                for kind in [None, Some(left), Some(right)] {
                    expansion.holes.truncate(0);
                    if let Some(of) = kind {
                        expansion.holes.push(Hole { token: 6, of });
                    }
                    let slab = guard(lower(&expansion).map_err(|_| "lower location placeholder")?, alloc);
                    let fingerprint = slab.view().item_fingerprint(0);
                    if let Some((sig, body)) = previous {
                        assert_ne!(fingerprint.sig_hash, sig);
                        assert_ne!(fingerprint.body_hash, body);
                    }
                    previous = Some((fingerprint.sig_hash, fingerprint.body_hash));
                }
                expansion.holes.push(Hole { token: 6, of: left });
                assert!(matches!(lower(&expansion), Err(crate::ParseError::BadExpansion(_))));
            }
        }
        Ok(())
    }

    #[test]
    fn expansion_fingerprints_follow_parent_marks_and_ignore_context_numbers() -> Result<(), std::string::String> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let original = expansion_body(1, false)?;
            assert_ne!(original, expansion_body(2, false)?);
            assert_eq!(original, expansion_body(1, true)?);
        }
        Ok(())
    }

    #[test]
    fn attribute_spacing_is_inert_but_macro_input_spacing_matters() -> Result<(), crate::ParseError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let a = "#[repr(C, align(16))] fn f() {}";
            let b = "#[repr ( C , align (16) )] fn f() {}";
            let c = "#[repr(C, align(16))]fn f() {}";
            let first = guard(ZirFile::parse(a)?, alloc);
            let second = guard(ZirFile::parse(b)?, alloc);
            let adjacent = guard(ZirFile::parse(c)?, alloc);
            assert_eq!(first.item_sig_hash[0], second.item_sig_hash[0]);
            let hash = |text: &str| normalized_token_hash(text, Edition::CURRENT, "test");
            assert_eq!(hash(a), hash(b));
            assert_ne!(hash("#[doc = stringify!(a+b)]"), hash("#[doc = stringify!(a + b)]"));

            // Rendered expansions use the same Joiner as source lexing. Give
            // each parser word one input token with the same root context.
            let expanded = |mut view: ZirView<'_>, range: RangeU32| {
                const ROOTS: [u32; 32] = [0; 32];
                view.token_contexts = &ROOTS[..view.raw_tokens.len()];
                let mut hash = Hasher::new_derive_key("test");
                hash_normalized_tokens([&mut hash], view, range, false, &[[0; 32]]);
                hash.finalize()
            };
            assert_eq!(
                expanded(first.view(), first.item_sig_tokens[0]),
                expanded(second.view(), second.item_sig_tokens[0]),
            );
            assert_eq!(
                expanded(first.view(), first.item_sig_tokens[0]),
                expanded(adjacent.view(), adjacent.item_sig_tokens[0]),
            );
            let tight = guard(ZirFile::parse("fn f() { stringify!(a+b); }")?, alloc);
            let spaced = guard(ZirFile::parse("fn f() { stringify!(a + b); }")?, alloc);
            assert_ne!(tight.item_body_hash[0], spaced.item_body_hash[0]);
            assert_ne!(
                expanded(tight.view(), tight.item_tokens[0]),
                expanded(spaced.view(), spaced.item_tokens[0]),
            );
        }
        Ok(())
    }

    #[test]
    fn nested_macro_adjacency_affects_bodies_and_fragments() -> Result<(), crate::ParseError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let a = "fn f() -> &'static str { stringify!(a+b) }";
            let b = "fn f() -> &'static str { stringify!(a + b) }";
            let first = guard(ZirFile::parse(a)?, alloc);
            let second = guard(ZirFile::parse(b)?, alloc);
            assert_ne!(first.item_body_hash[0], second.item_body_hash[0]);
            assert_eq!(first.item_sig_hash[0], second.item_sig_hash[0]);
            let hash = |text: &str| normalized_token_hash(text, Edition::CURRENT, "test");
            assert_ne!(hash(a), hash(b));
            assert_eq!(hash("m!(a)+b"), hash("m!(a) + b"));
        }
        Ok(())
    }

    #[test]
    fn signature_placeholders_export_bodies_but_patterns_and_docs_do_not() -> Result<(), crate::ParseError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for (source, exports) in [
                ("fn f() -> Result<Config, _> { x }", true),
                ("fn f() -> core::result::Result<Config, _> { x }", true),
                ("fn f() -> std::result::Result<Config, _> { x }", true),
                ("fn f() -> bstd::Result<Config, _> { x }", true),
                ("fn f() -> Result<Config, _> / {io} { x }", true),
                ("fn f() -> _ { x }", true),
                ("fn f() -> [u8; _] { [0; 1] }", true),
                ("fn f() -> some_macro!() { a() }", true),
                ("fn f() -> Result<Config, ErrA | ErrB> { x }", false),
                ("pub(pkg) unsafe(bounds | ptr, ffi) fn f() {}", false),
                ("gen unsafe(ffi) fn f() { yield 0; }", true),
                ("fn f(comptime_value: u64 = 5) {}", false),
                ("fn f<comptime A: Align>() {}", true),
                ("fn f<out T>() {}", true),
                ("fn f(_: Config) -> Result<Config, ErrA | ErrB> { x }", false),
                ("fn f(x: &u8) -> &'_ u8 { x }", false),
                ("fn f() -> fn(_: u8) -> u8 { todo!() }", false),
                ("fn f() -> [u8; { let _ = 1; 2 }] { [0; 2] }", false),
                ("fn f() -> [u8; const { let _ = 1; 2 }] { [0; 2] }", false),
                ("fn f() -> [u8; match true { _ => 2 }] { [0; 2] }", false),
                ("#[doc = \"-> Result<Config, _>\"] fn f() -> Result<Config, ErrA> { x }", false),
                ("#[cfg_attr(all(), doc = \"-> Result<Config, _>\")] fn f() -> Result<Config, ErrA> { x }", false),
                ("static X: u8 = 1;", false),
            ] {
                let file = guard(crate::lower_file(
                    source.as_bytes(), Edition::CURRENT, crate::Extensions::BLAZE_2027,
                )?, alloc);
                assert_eq!(file.item_count(), 1, "{source}");
                assert_eq!(file.view().item_exports_body(0), exports, "{source}");
            }
        }
        Ok(())
    }

    #[test]
    fn signature_edits_change_the_item_digest() -> Result<(), crate::ParseError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let lower = |source: &str| crate::lower_file(
                source.as_bytes(), Edition::CURRENT, crate::Extensions::BLAZE_2027,
            );
            for (before, after) in [
                ("fn f(x: u64 = 5000) {}", "fn f(x: u64 = 6000) {}"),
                ("unsafe(ffi) fn f() {}", "unsafe(ptr) fn f() {}"),
                ("unsafe(ptr) fn f() {}", "unsafe fn f() {}"),
                ("fn f(g: fn(A) -> B / e) {}", "fn f(g: move fn(A) -> B / e) {}"),
                ("fn f(g: fn[&](A) -> B / e) {}", "fn f(g: fn[&mut](A) -> B / e) {}"),
                ("fn f(g: fn[move](A) -> B / e) {}", "fn f(g: fn[move](A) -> B / pure) {}"),
                ("fn f(g: Fn(A) -> B / {io}) {}", "fn f(g: Fn(A) -> B / e) {}"),
                ("fn f(&self.{a, b}) {}", "fn f(&mut self.{a, b}) {}"),
                ("fn f(&mut self.{a, b}) {}", "fn f(&mut self.{a, mut b}) {}"),
                ("fn f(&'a mut self.{.. - a}) {}", "fn f(&'a mut self.{.. - b}) {}"),
                ("fn f<comptime A: Align>() {}", "fn f<comptime A: usize>() {}"),
                ("fn f<comptime N: usize = 1>() {}", "fn f<comptime N: usize = 2>() {}"),
                ("struct S<out T>;", "struct S<in T>;"),
                ("struct S<in T>;", "struct S<inv T>;"),
                ("struct S<inv T>;", "struct S<T>;"),
                ("pub(pkg) fn f() {}", "pub(crate) fn f() {}"),
                ("pub(pkg) fn f() {}", "pub(in pkg) fn f() {}"),
                ("pub(pkg) fn f() {}", "pub fn f() {}"),
                ("fn f(x: A | B) -> C | D {}", "fn f(x: A | B) -> C | E {}"),
                ("fn f(x: Vec<A | B>) {}", "fn f(x: Vec<A | C>) {}"),
                ("type U = A | 1;", "type U = A | 2;"),
                ("type U = 1u8 | 2u8;", "type U = 1u16 | 2u8;"),
                ("type U = -1 | 2;", "type U = 1 | 2;"),
                ("type U = true | false;", "type U = false | true;"),
                (r#"type U = "GET" | "POST";"#, r#"type U = "GET" | "PUT";"#),
                ("type Port = u16 where p >= 1;", "type Port = u16 where p >= 2;"),
                ("type Port = u16 where |p| p >= 1;", "type Port = u16 where |p| p > 1;"),
                ("type Port = u16 is 1..=65535;", "type Port = u16 is 1..=1024;"),
            ] {
                let old = guard(lower(before)?, alloc);
                let new = guard(lower(after)?, alloc);
                assert_eq!(old.item_count(), 1, "{before}");
                assert_eq!(new.item_count(), 1, "{after}");
                assert_ne!(old.view().item_sig_hash_typed(0), new.view().item_sig_hash_typed(0), "{before}");
            }
        }
        Ok(())
    }

    #[test]
    fn inferred_and_macro_returns_propagate_body_edits() -> Result<(), crate::ParseError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let lower = |source: &str| crate::lower_file(
                source.as_bytes(), Edition::CURRENT, crate::Extensions::BLAZE_2027,
            );
            let inferred = "fn f() -> Result<Config, _> { a() }";
            let explicit = "fn f() -> Result<Config, ErrA | ErrB> { a() }";
            let a = guard(lower(inferred)?, alloc);
            let b = guard(lower(explicit)?, alloc);
            let left = a.view().item_fingerprint(0);
            let right = b.view().item_fingerprint(0);
            assert_ne!(left.sig_hash, right.sig_hash);
            assert!(left.exports_body && !right.exports_body);

            for (before, after, exports) in [
                (inferred, "fn f() -> Result<Config, _> { b() }", true),
                ("fn f() -> Result<Config, _> / {io} { a() }",
                 "fn f() -> Result<Config, _> / {io} { b() }", true),
                ("fn f() -> core::result::Result<Config, _> { a() }",
                 "fn f() -> core::result::Result<Config, _> { b() }", true),
                ("fn f() -> bstd::Result<Config, _> { a() }",
                 "fn f() -> bstd::Result<Config, _> { b() }", true),
                ("fn f() -> some_macro!() { a() }", "fn f() -> some_macro!() { b() }", true),
                (explicit, "fn f() -> Result<Config, ErrA | ErrB> { b() }", false),
                ("fn f() { x is A }", "fn f() { x is B }", false),
                ("fn f() { x is A }", "fn f() { y is A }", false),
                ("fn f<T>() { x is A }", "fn f<T>() { x is B }", true),
                ("fn f<comptime N: usize>() { x is A }", "fn f<comptime N: usize>() { y is A }", true),
                ("fn f() { unsafe(bounds) {} }", "fn f() { unsafe(ptr) {} }", false),
                ("fn f() { unsafe(ptr) {} }", "fn f() { unsafe {} }", false),
                ("fn f() { let x: A | B; }", "fn f() { let x: A | C; }", false),
                ("fn f() { let x: 1u8 | 2u8; }", "fn f() { let x: 1u8 | 3u8; }", false),
            ] {
                let old = guard(lower(before)?, alloc);
                let new = guard(lower(after)?, alloc);
                assert_ne!(old.view().item_body_hash_typed(0), new.view().item_body_hash_typed(0), "{before}");
                let old_sig = old.view().item_sig_hash_typed(0);
                let new_sig = new.view().item_sig_hash_typed(0);
                assert_eq!(old_sig != new_sig, exports, "{before}");
                let plan = guard(verify_early_cutoff(old.view(), new.view()), alloc);
                let verdict = if exports { ItemCutoff::SignatureChanged } else { ItemCutoff::BodyOnly };
                assert_eq!(plan.decisions.len(), 1, "{before}");
                for decision in plan.decisions.iter() {
                    assert_eq!(decision.verdict, verdict, "{before}");
                    assert_eq!(decision.propagates_to_dependents, exports, "{before}");
                }
            }
        }
        Ok(())
    }

    #[test]
    fn coroutine_body_changes_propagate() -> Result<(), crate::ParseError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for (before, after) in [
                ("async fn f() { a(); }", "async fn f() { b(); }"),
                ("gen fn f() -> u8 { yield 1; }", "gen fn f() -> u8 { yield 2; }"),
                ("gen unsafe fn f() -> u8 { yield 1; }", "gen unsafe fn f() -> u8 { yield 2; }"),
                ("async gen fn f() -> u8 { yield 1; }", "async gen fn f() -> u8 { yield 2; }"),
            ] {
                let old = guard(ZirFile::parse(before)?, alloc);
                let new = guard(ZirFile::parse(after)?, alloc);
                let plan = guard(verify_early_cutoff(old.view(), new.view()), alloc);
                assert_eq!(plan.decisions[0].verdict, ItemCutoff::SignatureChanged, "{before}");
                assert!(plan.decisions[0].propagates_to_dependents, "{before}");
            }
        }
        Ok(())
    }

    #[test]
    fn cutoff_reuses_generic_owner_for_sibling_methods() -> Result<(), crate::ParseError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let file = guard(ZirFile::parse("impl<T> S<T> { fn a() {} fn b() {} }")?, alloc);
            let view = file.view();
            let canonical = cutoff_rows::<CanonicalPolicy>(view);
            let omitted = cutoff_rows::<OmitInlineBodyFromSigPolicy>(view);
            for method in [1usize, 2] {
                assert_eq!(canonical[method].sig, view.item_sig_hash[method]);
                assert_ne!(canonical[method].sig, omitted[method].sig);
                assert_eq!(canonical[method].body, omitted[method].body);
            }
        }
        Ok(())
    }
}
