//! Item-relative semantic fingerprints and the separate byte coordinates for diagnostics.
//! The crate's no_std and sans-IO attributes apply to this module.

use blaze_blake3::Hasher;
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};
use parser::SyntaxKind as K;

use crate::scratch::{Guarded, guard};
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
pub const FINGERPRINT_EXPANSION_SIG_DOMAIN: &str = "blaze ZIR span-free expansion sig 1";
pub const FINGERPRINT_BODY_DOMAIN: &str = "blaze ZIR span-free item body 1";
pub const FINGERPRINT_EXPANSION_BODY_DOMAIN: &str = "blaze ZIR span-free expansion body 1";
pub const FINGERPRINT_IDENTITY_DOMAIN: &str = "blaze ZIR span-free item identity 1";

fn kind(view: ZirView<'_>, item: usize) -> ItemKind {
    ItemKind::from_byte(view.item_kind[item]).expect("ZIR item kind")
}

fn signature_nodes<'a>(view: ZirView<'a>, item: usize) -> impl Iterator<Item = usize> + 'a {
    view.item_sig_range[item].as_range().filter(move |&inst| {
        view.inst_item[inst] == item as u32
            && view.tags[inst] != ZirTag::Token as u8
            && view.tags[inst] != ZirTag::MacroCall as u8
    })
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
        let (depth, at_attribute) = &mut frames[top - 1];
        if *at_attribute {
            if token == "inline" {
                match tokens.next() {
                    Some("," | ")") => return true,
                    Some("(") => match tokens.next() {
                        Some("always") => return true,
                        Some(")") => {}
                        _ => *depth += 1,
                    },
                    _ => {}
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
                    frames[top] = (0, false);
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
    let tokens = view.inst_tokens[inst].as_range();
    let mut text = tokens
        .filter(|&token| {
            let kind = parser::word_kind(view.raw_tokens[token]);
            !kind.is_trivia() && !is_doc_comment(kind)
        })
        .map(|token| view.raw_token_text(token));
    if text.next() != Some("#") || text.next() != Some("[") {
        return false;
    }
    match text.next() {
        Some("inline") => match text.next() {
            Some("]") => true,
            Some("(") => text.next() == Some("always")
                && matches!(text.next(), Some("," | ")")),
            _ => false,
        },
        Some("cfg_attr") => cfg_attr_contains_inline(&mut text, MAX_CFG_ATTR_DEPTH),
        _ => false,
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
            let start = view.item_sig_range[item].start as usize;
            // `IMPL_TRAIT_TYPE` covers both APIT generics (`fn f(_: impl T)`) and RPIT opaque
            // return types (`fn f() -> impl T`), whose hidden concrete type is inferred from the body.
            if view.flags[start] & inst_flags::CONST != 0
                || signature_nodes(view, item).any(|inst| {
                    ([K::TYPE_PARAM as u16, K::CONST_PARAM as u16, K::IMPL_TRAIT_TYPE as u16]
                        .contains(&(view.data[inst] as u16)))
                        || ((view.tags[inst] == ZirTag::Attr as u8
                            || view.tags[inst] == ZirTag::CfgGate as u8) && is_inline_attr(view, inst))
                })
            {
                return true;
            }
            let parent = view.item_parent[item];
            if parent == NONE {
                return false;
            }
            let owner = parent as usize;
            let owner_kind = kind(view, owner);
            if owner_kind == ItemKind::Trait && !view.item_body_range[item].is_empty() {
                return true;
            }
            // Only methods directly owned by a generic `impl` or `trait` inherit its type/const
            // parameters; local functions inside a method body do not inherit enclosing generics.
            if !matches!(owner_kind, ItemKind::Impl | ItemKind::Trait) {
                return false;
            }
            if let Some(cached) = owner_generic {
                cached[owner] != 0
            } else {
                signature_nodes(view, owner).any(|inst| {
                    [K::TYPE_PARAM as u16, K::CONST_PARAM as u16]
                        .contains(&(view.data[inst] as u16))
                })
            }
        }
        ItemKind::Trait | ItemKind::Impl | ItemKind::Mod | ItemKind::Use | ItemKind::Static
        | ItemKind::ExternCrate | ItemKind::Variant | ItemKind::Field | ItemKind::Machine => false,
    }
}

fn is_doc_comment(kind: K) -> bool {
    matches!(kind, K::OUTER_DOC_COMMENT | K::INNER_DOC_COMMENT)
}

/// Doc comments become attributes in macro and attribute input. Once inside a
/// macro call, macro definition, or attribute token tree, only delimiter depth
/// matters, including groups nested inside other groups.
#[derive(Default)]
struct MacroTtTracker {
    path_end: bool,
    after_bang: bool,
    after_pound: bool,
    depth: usize,
}

impl MacroTtTracker {
    fn keep(&mut self, kind: K, macro_item: bool) -> bool {
        if kind.is_trivia() {
            return false;
        }
        if macro_item {
            return true;
        }
        if is_doc_comment(kind) {
            return self.depth != 0;
        }
        let opens_attr = self.after_pound && kind == K::L_BRACK;
        if kind.is_l_delimiter() && (self.depth != 0 || self.after_bang || opens_attr) {
            self.depth += 1;
        } else if self.depth != 0 && kind.is_r_delimiter() {
            self.depth -= 1;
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
    let mut header = [0u8; 6];
    header[..2].copy_from_slice(&(kind as u16).to_le_bytes());
    header[2..6].copy_from_slice(&(bytes.len() as u32).to_le_bytes());
    if bytes.len() <= 57 {
        let mut buf = [0u8; 64];
        buf[..6].copy_from_slice(&header);
        buf[6..6 + bytes.len()].copy_from_slice(bytes);
        buf[6 + bytes.len()] = joint as u8;
        hash.update(&buf[..7 + bytes.len()]);
    } else {
        hash.update(&header);
        hash.update(bytes);
        hash.update(&[joint as u8]);
    }
}

fn hash_token(hash: &mut Hasher, kind: K, text: &str, joint: bool) {
    hash_token_bytes(hash, kind, text.as_bytes(), joint);
}

#[blaze::max_complexity(O(N))]
fn hash_normalized_tokens<const N: usize>(
    mut hashes: [&mut Hasher; N], view: ZirView<'_>, range: RangeU32, preserve_adjacency: bool,
) {
    let mut tracker = MacroTtTracker::default();
    let mut tokens = range.as_range().filter_map(|index| {
        let word = view.raw_tokens[index];
        let kind = parser::word_kind(word);
        tracker.keep(kind, preserve_adjacency).then_some((index, word, kind))
    }).peekable();
    let has_ctx = !view.token_contexts.is_empty();
    while let Some((index, word, kind)) = tokens.next() {
        let bytes = &view.strings[view.token_ranges[index].as_range()];
        if !has_ctx {
            let joint = tokens.peek().is_some_and(|&(next, _, next_kind)| {
                view.token_ranges[index].end == view.token_ranges[next].start
                    && (preserve_adjacency || parser::token_key::joined(kind, next_kind))
            });
            for hash in &mut hashes {
                hash_token_bytes(hash, kind, bytes, joint);
            }
        } else {
            let mut header = [0u8; 8];
            header[..4].copy_from_slice(&word.to_le_bytes());
            header[4..8].copy_from_slice(&(bytes.len() as u32).to_le_bytes());
            for hash in &mut hashes {
                hash.update(&header);
                hash.update(bytes);
            }
        }
    }
}

/// Hash a standalone text fragment with the same token framing as source ZIR.
pub fn normalized_token_hash(text: &str, edition: Edition, domain: &str) -> [u8; 32] {
    let mut hash = Hasher::new_derive_key(domain);
    let mut previous: Option<(K, core::ops::Range<usize>)> = None;
    let mut tracker = MacroTtTracker::default();
    parser::LexedStr::new(edition, text).each_input_token(
        edition, &mut parser::Joiner::new(), |word, range, _| {
            let kind = parser::word_kind(word);
            if !tracker.keep(kind, false) {
                return;
            }
            if let Some((prior, bytes)) = previous.take() {
                let joint = bytes.end == range.start && parser::token_key::joined(prior, kind);
                hash_token(&mut hash, prior, &text[bytes], joint);
            }
            previous = Some((kind, range));
        },
    );
    if let Some((kind, bytes)) = previous {
        hash_token(&mut hash, kind, &text[bytes], false);
    }
    hash.finalize()
}

struct HashKeys {
    signature: [u8; 32],
    body: [u8; 32],
}

impl HashKeys {
    fn new(view: ZirView<'_>) -> Self {
        let (signature, body) = if view.token_contexts.is_empty() {
            (FINGERPRINT_SIG_DOMAIN, FINGERPRINT_BODY_DOMAIN)
        } else {
            (FINGERPRINT_EXPANSION_SIG_DOMAIN, FINGERPRINT_EXPANSION_BODY_DOMAIN)
        };
        Self {
            signature: blaze_blake3::context_key(signature),
            body: blaze_blake3::context_key(body),
        }
    }
}

fn hash_item<P: FingerprintPolicy>(
    view: ZirView<'_>, item: usize, exports_body: bool, keys: &HashKeys,
) -> (ItemSigHash, ItemBodyHash) {
    let signature = view.item_sig_tokens[item];
    let body = RangeU32 { start: signature.end, end: view.item_tokens[item].end };
    let settings = [view.edition as u8, view.extensions.bits(), u8::from(view.verification.is_enabled()), view.item_kind[item]];
    let mut sig_hash = Hasher::new_from_context_key(&keys.signature);
    let mut body_hash = Hasher::new_from_context_key(&keys.body);
    sig_hash.update(&settings);
    body_hash.update(&settings);
    let metadata = view.item_metadata[item];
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
        hash_normalized_tokens([&mut sig_hash, &mut body_hash], view, signature, preserve_adjacency);
    } else {
        hash_normalized_tokens([&mut sig_hash], view, signature, preserve_adjacency);
    }
    let includes_body = exports_body && !P::OMIT_EXPORTED_BODY_FROM_SIG;
    sig_hash.update(&[includes_body as u8]);
    if includes_body {
        hash_normalized_tokens([&mut sig_hash, &mut body_hash], view, body, preserve_adjacency);
    } else {
        hash_normalized_tokens([&mut body_hash], view, body, preserve_adjacency);
    }
    if P::LEAK_ABSOLUTE_SPAN {
        let absolute = view.item_file_starts[item].to_le_bytes();
        sig_hash.update(&absolute);
        body_hash.update(&absolute);
    }
    (ItemSigHash(sig_hash.finalize()), ItemBodyHash(body_hash.finalize()))
}

fn fingerprint_item_with<P: FingerprintPolicy>(
    view: ZirView<'_>, item: usize, keys: &HashKeys,
) -> ItemFingerprint {
    let exports_body = item_exports_body(view, item);
    let (sig_hash, body_hash) = if P::LEAK_ABSOLUTE_SPAN || P::OMIT_EXPORTED_BODY_FROM_SIG {
        hash_item::<P>(view, item, exports_body, keys)
    } else {
        (ItemSigHash(view.item_sig_hash[item]), ItemBodyHash(view.item_body_hash[item]))
    };
    ItemFingerprint { identity: item_identity_key(view, item), kind: kind(view, item),
        sig_hash, body_hash, exports_body }
}

pub(crate) fn item_fingerprint(view: ZirView<'_>, item: usize) -> ItemFingerprint {
    fingerprint_item_with::<CanonicalPolicy>(view, item, &HashKeys { signature: [0; 32], body: [0; 32] })
}

/// Populate digests and assign sibling disambiguators without reordering the item directory.
pub fn compute_file_fingerprints_with<P: FingerprintPolicy>(file: &mut ZirFile) using alloc: Alloc<'_> {
    let item_count = file.item_count();
    // Keep the previous columns intact until all fallible growth has finished.
    file.item_sig_hash.reserve(item_count.saturating_sub(file.item_sig_hash.len()));
    file.item_body_hash.reserve(item_count.saturating_sub(file.item_body_hash.len()));
    let mut order = guard(Vec::<usize>::with_capacity(item_count), alloc);
    // Precompute once per `impl`/`trait` whether it declares type/const generics so methods inside
    // large generic `impl` blocks check in O(1) instead of re-scanning the owner signature O(M*S).
    let mut owner_generic = guard(Vec::<u8>::with_capacity(item_count), alloc);
    file.item_sig_hash.clear();
    file.item_body_hash.clear();
    let keys = {
        let view = file.view();
        for item in 0..item_count {
            let has_generics = matches!(kind(view, item), ItemKind::Impl | ItemKind::Trait)
                && signature_nodes(view, item).any(|inst| {
                    [K::TYPE_PARAM as u16, K::CONST_PARAM as u16]
                        .contains(&(view.data[inst] as u16))
                });
            owner_generic.push(has_generics as u8);
        }
        HashKeys::new(view)
    };
    for item in 0..item_count {
        let view = file.view();
        let exports = item_exports_body_with_cache(view, item, Some(owner_generic.as_slice()));
        let (sig, body) = hash_item::<P>(view, item, exports, &keys);
        file.item_sig_hash.push(sig.0);
        file.item_body_hash.push(body.0);
    }
    drop(owner_generic);
    order.extend_from_iter(0..item_count);
    order.sort_unstable_by(|&a, &b| sibling_key(file, a).cmp(&sibling_key(file, b)).then(a.cmp(&b)));
    let mut previous = None;
    let mut count = 0;
    for &item in order.iter() {
        if previous.is_some_and(|prior| sibling_key(file, prior) == sibling_key(file, item)) {
            count += 1;
        } else {
            count = 0;
        }
        file.item_disambig[item] = count;
        previous = Some(item);
    }
}

#[inline]
#[blaze::max_complexity(O(1))]
fn item_name_bytes(file: &ZirFile, item: usize) -> &[u8] {
    let p = file.item_name[item] as usize;
    let start = file.extra[p] as usize;
    let len = file.extra[p + 1] as usize;
    &file.strings[start..start + len]
}

#[inline]
#[blaze::max_complexity(O(1))]
fn sibling_key(file: &ZirFile, item: usize) -> (u32, u8, &[u8], [u8; 32]) {
    let name = item_name_bytes(file, item);
    let head = if name.is_empty() { file.item_sig_hash[item] } else { [0; 32] };
    (file.item_parent[item], file.item_kind[item], name, head)
}

/// Hash the local name (or unnamed signature) and sibling ordinal at each scope.
pub fn item_identity_key(view: ZirView<'_>, item: usize) -> ItemIdentityKey {
    let mut hash = Hasher::new_derive_key(FINGERPRINT_IDENTITY_DOMAIN);
    let mut step = item;
    loop {
        let name = view.item_name_text(step);
        hash.update(&[view.item_kind[step]]);
        hash.update(&(name.len() as u32).to_le_bytes());
        if name.is_empty() {
            hash.update(&view.item_sig_hash[step]);
        } else {
            hash.update(name.as_bytes());
        }
        hash.update(&view.item_disambig[step].to_le_bytes());
        let parent = view.item_parent[step];
        if parent == NONE {
            return ItemIdentityKey(hash.finalize());
        }
        step = parent as usize;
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
    assert!(abs_byte <= source_len && !line_starts.is_empty());
    let line = line_starts.partition_point(|&start| start <= abs_byte).saturating_sub(1);
    (line as u32 + 1, abs_byte - line_starts[line] + 1)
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
        self.item_file_starts.get(item.0 as usize).copied()
    }

    pub fn item_byte_range(&self, item: ItemIdx) -> Option<RangeU32> {
        let start = self.item_file_start(item)?;
        let tokens = self.item_tokens[item.0 as usize];
        let end = if tokens.is_empty() { start } else {
            self.token_ranges[(tokens.end - 1) as usize].end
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
        let mut map = LinearGuard::new(Self {
            item_file_starts: Vec::new(),
            item_byte_ranges: Vec::new(),
            line_starts: Vec::new(),
            source_len: spans.source_len,
        }, move |map: Self| map.drop_with(alloc));
        let count = spans.item_file_starts.len();
        map.item_file_starts.reserve_exact(count);
        map.item_file_starts.extend_from_slice(spans.item_file_starts);
        map.item_byte_ranges.reserve_exact(count);
        map.item_byte_ranges.extend_from_iter((0..count).map(|index| {
            spans.item_byte_range(ItemIdx(index as u32)).expect("ZIR item range")
        }));
        map.line_starts.reserve_exact(spans.line_starts.len());
        map.line_starts.extend_from_slice(spans.line_starts);
        LinearGuard::dismiss(map)
    }

    pub fn item_file_starts(&self) -> &[u32] { &self.item_file_starts }
    pub fn item_byte_ranges(&self) -> &[RangeU32] { &self.item_byte_ranges }
    pub fn line_starts(&self) -> &[u32] { &self.line_starts }
    pub fn source_len(&self) -> u32 { self.source_len }

    pub fn item_file_start(&self, item: ItemIdx) -> Option<u32> {
        self.item_file_starts.get(item.0 as usize).copied()
    }

    pub fn item_byte_range(&self, item: ItemIdx) -> Option<RangeU32> {
        self.item_byte_ranges.get(item.0 as usize).copied()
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
        self.zir_cutoff_unchanged_items += other.zir_cutoff_unchanged_items;
        self.zir_cutoff_body_only_items += other.zir_cutoff_body_only_items;
        self.zir_cutoff_sig_changed_items += other.zir_cutoff_sig_changed_items;
        self.zir_cutoff_added_items += other.zir_cutoff_added_items;
        self.zir_cutoff_removed_items += other.zir_cutoff_removed_items;
    }

    fn record(&mut self, verdict: ItemCutoff) {
        *match verdict {
            ItemCutoff::Unchanged => &mut self.zir_cutoff_unchanged_items,
            ItemCutoff::BodyOnly => &mut self.zir_cutoff_body_only_items,
            ItemCutoff::SignatureChanged => &mut self.zir_cutoff_sig_changed_items,
            ItemCutoff::Added => &mut self.zir_cutoff_added_items,
            ItemCutoff::Removed => &mut self.zir_cutoff_removed_items,
        } += 1;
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
    let mut decisions = LinearGuard::new(
        Vec::<ItemDecision>::with_capacity(before.len().max(after.len())),
        move |rows: Vec<ItemDecision>| rows.drop_with(alloc),
    );
    join_cutoff(&mut before, &mut after, |decision| {
        stats.record(decision.verdict);
        with alloc = alloc { decisions.push(decision) }
    });
    CutoffPlan { stats, decisions: LinearGuard::dismiss(decisions) }
}

fn cutoff_rows<'a, P: FingerprintPolicy>(view: ZirView<'_>) -> Guarded<'a, Vec<CutoffRow>>
    using alloc: Alloc<'a>
{
    let keys = HashKeys::new(view);
    let mut rows = guard(Vec::<CutoffRow>::with_capacity(view.item_kind.len()), alloc);
    for item in 0..view.item_kind.len() {
        let fingerprint = fingerprint_item_with::<P>(view, item, &keys);
        rows.push(CutoffRow {
            identity: fingerprint.identity,
            idx: ItemIdx(item as u32),
            sig: fingerprint.sig_hash.0,
            body: fingerprint.body_hash.0,
        });
    }
    rows
}
