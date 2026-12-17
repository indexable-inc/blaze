//! Item-relative semantic fingerprints and the separate byte coordinates for diagnostics.
//! The crate's no_std and sans-IO attributes apply to this module.

use blaze_blake3::Hasher;
use blaze_own::{Alloc, DropWith, cap::Vec};
use parser::SyntaxKind as K;

use crate::file_items::INITIAL_ROWS;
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
pub const FINGERPRINT_EXPANSION_SIG_DOMAIN: &str = "blaze ZIR span-free expansion sig 2";
pub const FINGERPRINT_BODY_DOMAIN: &str = "blaze ZIR span-free item body 1";
pub const FINGERPRINT_EXPANSION_BODY_DOMAIN: &str = "blaze ZIR span-free expansion body 2";
pub const FINGERPRINT_IDENTITY_DOMAIN: &str = "blaze ZIR span-free item identity 1";

fn kind(view: ZirView<'_>, item: usize) -> ItemKind {
    // Invalid queries must not hide body dependencies from the cutoff oracle.
    view.item_kind.get(item).copied().and_then(ItemKind::from_byte).unwrap_or(ItemKind::MacroCall)
}

fn signature_nodes<'a>(view: ZirView<'a>, item: usize) -> impl Iterator<Item = usize> + 'a {
    let range = view.item_sig_range.get(item).copied().unwrap_or_default().as_range();
    let end = range.end;
    let mut pointer_end = 0;
    range.take_while(move |&inst| inst < view.tags.len()).filter(move |&inst| {
        view.inst_item.get(inst).is_some_and(|&owner| wide(owner) == item)
            && view.tags.get(inst).is_some_and(|&tag| {
                let tag = ZirTag::from_byte(tag);
                if tag != Some(ZirTag::Token) {
                    // A function pointer can qualify both itself and its own
                    // parameters. Neither qualifier belongs to the outer body.
                    if inst >= pointer_end && tag != Some(ZirTag::MacroCall) {
                        if let Some(&data) = view.data.get(inst) {
                            if data & 0xffff == u64::from(u16::from(K::FN_PTR_TYPE)) {
                                let size = usize::try_from(data >> 32).unwrap_or(usize::MAX);
                                pointer_end = inst.saturating_add(size);
                            }
                        }
                    }
                    return tag != Some(ZirTag::MacroCall);
                }
                if view.data.get(inst) == Some(&u64::from(u16::from(K::COMPTIME_KW))) {
                    return inst >= pointer_end;
                }
                // Unlike async, gen has no instruction flag. The parser emits
                // the modifier and fn as adjacent tokens, even across trivia.
                view.data.get(inst) == Some(&u64::from(u16::from(K::GEN_KW)))
                    && inst + 1 < end
                    && view.tags.get(inst + 1).copied().and_then(ZirTag::from_byte) == Some(ZirTag::Token)
                    && view.data.get(inst + 1) == Some(&u64::from(u16::from(K::FN_KW)))
                    && view.inst_item.get(inst + 1) == view.inst_item.get(inst)
            })
    })
}

/// A deferred block is parsed without the tokens that enabled its syntax.
pub(crate) fn has_comptime_qualifier(view: ZirView<'_>, item: usize) -> bool {
    signature_nodes(view, item).any(|i| view.data.get(i) == Some(&u64::from(u16::from(K::COMPTIME_KW))))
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

fn is_inline_attr(view: ZirView<'_>, inst: usize) -> bool {
    let Some(range) = view.inst_tokens.get(inst) else { return true };
    let tokens = range.as_range().take_while(|&index| index < view.raw_tokens.len());
    let mut text = tokens
        .filter(|&token| {
            let Some(&word) = view.raw_tokens.get(token) else { return false };
            if !crate::body::valid_word(word) { return false; }
            let kind = parser::word_kind(word);
            !kind.is_trivia() && !is_doc_comment(kind)
        })
        .map(|token| {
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
            // `IMPL_TRAIT_TYPE` covers both APIT generics (`fn f(_: impl T)`) and RPIT opaque
            // return types (`fn f() -> impl T`), whose hidden concrete type is inferred from the body.
            if flags & (inst_flags::CONST | inst_flags::ASYNC | inst_flags::COMPTIME) != 0
                || signature_nodes(view, item).any(|inst| {
                    [K::TYPE_PARAM, K::CONST_PARAM, K::IMPL_TRAIT_TYPE, K::GEN_KW, K::COMPTIME_KW]
                        .map(|kind| u64::from(u16::from(kind)))
                        .contains(&view.data.get(inst).map_or(0, |&data| data & 0xffff))
                        || (matches!(view.tags.get(inst).copied().and_then(ZirTag::from_byte),
                            Some(ZirTag::Attr | ZirTag::CfgGate)) && is_inline_attr(view, inst))
                })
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
    signature_nodes(view, owner).any(|inst| {
        [u64::from(u16::from(K::TYPE_PARAM)), u64::from(u16::from(K::CONST_PARAM))]
            .contains(&view.data.get(inst).map_or(0, |&data| data & 0xffff))
    })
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
    hashes: &mut [&mut Hasher; N], header: &[u8; 13], bytes: &[u8],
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
            let header = [a, b, c, d, e, f, g, h, i, j, k, l, u8::from(joint)];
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
        let mut owner_generic = guard(Vec::<u8>::with_capacity(view.item_kind.len().min(INITIAL_ROWS)), alloc);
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
    let mut order = guard(Vec::<usize>::with_capacity(item_count.min(INITIAL_ROWS)), alloc);
    for item in 0..item_count {
        order.push(item);
    }
    file.order_rendered_holes();
    let keys = HashKeys::new(file.view());
    file.item_sig_hash.clear();
    file.item_body_hash.clear();
    for item in 0..item_count {
        let (sig, body) = hash_item::<P>(file.view(), item, &keys);
        file.item_sig_hash.push(sig.0);
        file.item_body_hash.push(body.0);
    }
    drop(keys);
    order.sort_unstable_by(|&a, &b| sibling_key(file, a).cmp(&sibling_key(file, b)).then(a.cmp(&b)));
    let mut previous = None;
    let mut count = 0u32;
    for &item in order.iter() {
        if previous.is_some_and(|prior| sibling_key(file, prior) == sibling_key(file, item)) {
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
fn item_name_bytes(file: &ZirFile, item: usize) -> &[u8] {
    file.view().item_name_text(item).as_bytes()
}

#[inline]
#[blaze::max_complexity(O(1))]
fn sibling_key(file: &ZirFile, item: usize) -> (u32, u8, &[u8], [u8; 32]) {
    let name = item_name_bytes(file, item);
    let head = if name.is_empty() { file.item_sig_hash.get(item).copied().unwrap_or_default() } else { [0; 32] };
    (file.item_parent.get(item).copied().unwrap_or(NONE), file.item_kind.get(item).copied().unwrap_or(u8::MAX), name, head)
}

/// Hash the local name (or unnamed signature) and sibling ordinal at each scope.
pub fn item_identity_key(view: ZirView<'_>, item: usize) -> ItemIdentityKey {
    let mut hash = Hasher::new_derive_key(FINGERPRINT_IDENTITY_DOMAIN);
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
    let mut rows = guard(Vec::<CutoffRow>::with_capacity(view.item_kind.len().min(INITIAL_ROWS)), alloc);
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
            &expansion, Edition::Edition2021, crate::Extensions::NONE, Fragment::Items,
        ).map_err(|err| std::format!("lower marked function: {err:?}"))?, alloc);
        Ok(slab.view().item_body_hash[0])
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
    fn coroutine_body_changes_propagate() -> Result<(), crate::ParseError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for (before, after) in [
                ("async fn f() { a(); }", "async fn f() { b(); }"),
                ("gen fn f() -> u8 { yield 1; }", "gen fn f() -> u8 { yield 2; }"),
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
