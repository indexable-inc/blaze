//! Borrowed item outlines over BZZIR01's directory and token spans.

use blaze_ids::ContentId;
use blaze_own::{Alloc, cap::Vec};
use crate::scratch::{Guarded, vector};
use crate::syntax::wide;
use blaze_surface::{Attr, ErrorOrigin, FileItem, FileItemsView, Item, ItemIndex, Range, SyntaxError, WrittenVis};
use parser::{OutlineStep, Step, SyntaxKind as K, Tokens, TopEntryPoint};

use crate::{
    detect_verification_enabled, BpTreeView, ByTokens, Compress, Edition, Extensions, Feed,
    ItemFingerprint, ItemIdx, ItemKind, ItemMetadata, ParseError, RangeU32, SideBySide, ZirFile,
    ZirTag, ZirView,
};

pub use crate::lower::OutlineScratch;

/// File-item Merkle hash over the signature digest, remaining runs and child digests.
pub const ITEM_DOMAIN: &str = "blaze v2 file item merkle 4";

/// File-item keyed signature hash over syntax settings, header runs and child digests.
pub const SIGNATURE_DOMAIN: &str = "blaze v2 file item signature 3";

/// What name resolution can observe from one declaration without its types.
pub const NAMES_DOMAIN: &str = "blaze v2 file item names 3";

/// The ordered file surface, including inner attributes and names digests.
pub const SURFACE_DOMAIN: &str = "blaze-cli surface v3";

/// Whether to parse function bodies now or retain their tokens for on-demand lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bodies {
    Parsed,
    Skipped,
}

/// A file's source and preorder items, borrowed from a built or mapped ZIR record.
#[derive(Clone, Copy)]
pub struct Outline<'a> {
    view: ZirView<'a>,
    topology: BpTreeView<'a>,
    file_items: Option<FileItemsView<'a>>,
}

impl<'a> Outline<'a> {
    pub fn view(self) -> ZirView<'a> { self.view }

    pub fn source(self) -> &'a str {
        core::str::from_utf8(self.view.strings.get(..wide(self.view.source_len)).unwrap_or_default())
            .unwrap_or_default()
    }

    pub fn topology(self) -> BpTreeView<'a> { self.topology }

    pub fn edition(self) -> Edition { self.view.edition }

    pub fn extensions(self) -> Extensions { self.view.extensions }

    pub fn verification(self) -> parser::VerificationEnabled { self.view.verification }

    /// Exact declaration rows used by name resolution and incremental keys.
    pub fn file_items(self) -> Option<FileItemsView<'a>> { self.file_items }

    pub fn surface(self) -> Option<ContentId> {
        self.file_items.map(|_| ContentId(self.view.surface_digest))
    }

    pub fn names_digest(self, item: ItemIndex) -> Option<ContentId> {
        self.view.surface_names.get(item.at()).copied().map(ContentId)
    }

    pub fn surface_items(self) -> impl Iterator<Item = FileItem<'a>> + 'a {
        let iter = match self.file_items {
            Some(file) => Some(file.items()),
            None => None,
        };
        iter.into_iter().flatten()
    }

    pub fn attrs(self, item: &Item) -> impl Iterator<Item = Attr> + 'a {
        let item = *item;
        // A foreign attribute span must never reach FileItemsView::attrs. The
        // last descendant leads back to this item along its parent chain.
        let owner = self.file_items.filter(|file| {
            let mut index = item.end.0.checked_sub(1).map(ItemIndex);
            while let Some(at) = index {
                let Some(row) = file.item(at) else { return false };
                if row.attrs == item.attrs { return true; }
                index = row.parent.filter(|parent| parent.0 < at.0);
            }
            false
        });
        let iter = match owner {
            Some(file) => Some(file.attrs(&item)),
            None => None,
        };
        iter.into_iter().flatten()
    }

    pub fn file_attrs(self) -> impl Iterator<Item = Attr> + 'a {
        let iter = match self.file_items {
            Some(file) => Some(file.file_attrs()),
            None => None,
        };
        iter.into_iter().flatten()
    }

    pub fn errors(self) -> impl Iterator<Item = SyntaxError> + 'a {
        let iter = match self.file_items {
            Some(file) => Some(file.errors()),
            None => None,
        };
        iter.into_iter().flatten()
    }

    pub fn errors_exact(self) -> Option<impl ExactSizeIterator<Item = SyntaxError> + 'a> {
        let errors = self.file_items?.errors();
        (errors.len() != 0).then_some(errors)
    }

    pub fn message(self, error: &SyntaxError) -> Option<&'a str> {
        let file = self.file_items?;
        file.errors().find(|row| row.message == error.message).map(|row| file.message(&row))
    }

    /// Parse each deferred body directly from its recorded token words. File lexing and
    /// top-level parsing are already complete, and the original outline stays immutable.
    pub fn errors_with_bodies<'b>(self, alloc: Alloc<'b>) -> OutlineErrors<'b> {
        with alloc = alloc { self.collect_errors() }
    }

    fn collect_errors<'b>(self) -> OutlineErrors<'b> using alloc: Alloc<'b> {
        let mut errors = OutlineErrors { rows: vector(alloc), messages: vector(alloc) };
        let mut existing = self.errors().peekable();
        let mut words = vector::<u32>(alloc);
        for (i, &tag) in self.view.tags.iter().enumerate() {
            if ZirTag::from_byte(tag) != Some(ZirTag::LazyBody) {
                continue;
            }
            let Some(range) = self.view.inst_tokens.get(i) else { break };
            let Some(rows) = self.view.token_ranges.get(range.as_range()) else { break };
            let Some(first) = rows.first() else { break };
            let start = first.start;
            let Some(raw) = self.view.raw_tokens.get(range.as_range()) else { break };
            if raw.iter().any(|&word| !crate::body::valid_word(word)
                || parser::word_kind(word).is_trivia())
            {
                errors.push(Range::new(start, start), ErrorOrigin::Parser, "invalid deferred body tokens");
                break;
            }
            while existing.peek().is_some_and(|error| error.origin == ErrorOrigin::Parser && error.range.start <= start) {
                let Some(error) = existing.next() else { break };
                if let Some(file) = self.file_items {
                    errors.push(error.range, error.origin, file.message(&error));
                }
            }
            words.clear();
            words.extend_from_slice(raw);
            words.extend_from_slice(&[Tokens::EOF_WORD; Tokens::PAD]);
            let input = Tokens::new(&words, true).with_extensions(self.extensions())
                .with_verification(self.verification());
            let output = TopEntryPoint::Expr.parse(input);
            let mut at = range.start;
            let mut steps = crate::lower::BindingStream::default();
            while let Some(step) = steps.next(&output) {
                match step {
                    OutlineStep::Step(Step::Error { msg }) => {
                        let byte = if at == range.start { start } else {
                            self.view.token_ranges.get(wide(at.saturating_sub(1))).map_or(start, |row| row.end)
                        };
                        errors.push(Range::new(byte, byte), ErrorOrigin::Parser, msg);
                    }
                    OutlineStep::Step(Step::Token { n_input_tokens, .. }) => at = at.saturating_add(u32::from(n_input_tokens)).min(range.end),
                    OutlineStep::Step(Step::FloatSplit { .. }) => at = at.saturating_add(1).min(range.end),
                    OutlineStep::Step(Step::Enter { .. } | Step::Exit) | OutlineStep::Lazy { .. } => {}
                }
            }
        }
        for error in existing {
            if let Some(file) = self.file_items {
                errors.push(error.range, error.origin, file.message(&error));
            }
        }
        errors
    }

    pub fn errors_with_bodies_exact<'b>(self) -> Option<OutlineErrors<'b>> using alloc: Alloc<'b> {
        let errors = self.collect_errors();
        (!errors.rows.is_empty()).then_some(errors)
    }

    /// The FileItems wire record, already keyed by its source bytes.
    pub fn to_file_items(self) -> Option<&'a [u8]> {
        self.file_items.map(|_| self.view.surface_bytes())
    }

    pub fn len(self) -> usize { self.view.item_kind.len() }

    pub fn is_empty(self) -> bool { self.len() == 0 }

    pub fn item(self, idx: ItemIdx) -> Option<OutlineItem<'a>> {
        (wide(idx.0) < self.len()).then_some(OutlineItem { outline: self, idx })
    }

    pub fn items(self) -> impl ExactSizeIterator<Item = OutlineItem<'a>> + 'a {
        (0..u32::try_from(self.len()).unwrap_or(u32::MAX)).map(move |idx| OutlineItem { outline: self, idx: ItemIdx(idx) })
    }

    pub fn children(self, parent: Option<ItemIdx>) -> impl Iterator<Item = OutlineItem<'a>> + 'a {
        let topology = self.topology();
        let first = match parent {
            Some(parent) if parent.0 < topology.len() => topology.first_child(parent.0),
            Some(_) => None,
            None => (!topology.is_empty()).then_some(0),
        };
        core::iter::successors(first, move |&item| topology.next_sibling(item))
            .map(move |idx| OutlineItem { outline: self, idx: ItemIdx(idx) })
    }
}

impl ZirFile {
    /// The function's capability bindings in ABI declaration order. A function
    /// without a clause yields an empty iterator. Non-functions return None.
    pub fn using_capabilities(&self, item: ItemIdx) -> Option<impl Iterator<Item = &str>> {
        let view = self.view();
        let item = view.outline().item(item)?;
        if item.kind() != ItemKind::Fn { return None; }
        Some(item.direct_nodes().filter_map(move |inst| {
            if view.tags.get(inst) != Some(&ZirTag::UsingClause.byte()) { return None; }
            let Ok(start) = u32::try_from(inst) else { return None };
            let Ok(size) = u32::try_from(*view.data.get(inst)? >> 32) else { return None };
            Some(RangeU32 { start, end: start.checked_add(size)? })
        }).flat_map(move |range| OutlineItem::child_nodes(view, range)).filter_map(move |inst| {
            if view.tags.get(inst) != Some(&ZirTag::Capability.byte()) { return None; }
            let mut tokens = view.inst_tokens.get(inst)?.as_range();
            let first = tokens.next()?;
            let index = if view.raw_token_text(first) == "mut" { tokens.next()? } else { first };
            let name = view.raw_token_text(index);
            Some(name.strip_prefix("r#").unwrap_or(name))
        }))
    }

    /// Only an outer attribute directly on the function selects the native harness.
    pub fn is_blaze_test(&self, item: ItemIdx) -> bool {
        let view = self.view();
        let Some(item) = view.outline().item(item) else { return false };
        item.kind() == ItemKind::Fn && item.direct_nodes().any(|inst| {
            view.tags.get(inst) == Some(&ZirTag::Attr.byte())
                && view.inst_tokens.get(inst).is_some_and(|tokens| {
                    let Some(start) = tokens.start.checked_add(2) else { return false };
                    let Some(member) = crate::lower::blaze_member(self, start) else { return false };
                    member.checked_add(2) == Some(tokens.end)
                        && tokens.as_range().take(2).map(|i| view.raw_token_text(i)).eq(["#", "["])
                        && crate::lower::token_text(self, member) == "test"
                        && tokens.as_range().next_back().is_some_and(|i| view.raw_token_text(i) == "]")
                })
        })
    }
}

impl<'a> ZirView<'a> {
    /// Borrow the outline without rebuilding a tree or materializing items as rows.
    pub fn outline(self) -> Outline<'a> {
        Outline { view: self, topology: self.item_bp_tree(), file_items: self.file_items() }
    }
}

/// Diagnostics and their message bytes, in the caller's allocator.
pub struct OutlineErrors<'a> {
    rows: Guarded<'a, Vec<SyntaxError>>,
    messages: Guarded<'a, Vec<u8>>,
}

impl OutlineErrors<'_> {
    fn push(&mut self, range: Range, origin: ErrorOrigin, message: &str) using alloc: Alloc<'_> {
        let Ok(start) = u32::try_from(self.messages.len()) else { return };
        // Retain the diagnostic location even when its message cannot fit.
        let end = if let Ok(len) = u32::try_from(message.len()) {
            if let Some(end) = start.checked_add(len) {
                self.messages.extend_from_slice(message.as_bytes());
                end
            } else { start }
        } else { start };
        self.rows.push(SyntaxError { range, origin, message: Range::new(start, end) });
    }

    pub fn errors(&self) -> &[SyntaxError] { &self.rows }

    pub fn message(&self, error: &SyntaxError) -> &str {
        core::str::from_utf8(self.messages.get(error.message.to_usize()).unwrap_or_default()).unwrap_or_default()
    }
}

/// An item in the record's preorder. All range methods return file byte ranges.
#[derive(Clone, Copy)]
pub struct OutlineItem<'a> {
    outline: Outline<'a>,
    idx: ItemIdx,
}

impl<'a> OutlineItem<'a> {
    pub fn idx(self) -> ItemIdx { self.idx }

    pub fn kind(self) -> ItemKind {
        self.outline.view.item_kind.get(wide(self.idx.0)).copied()
            .and_then(ItemKind::from_byte).unwrap_or(ItemKind::Field)
    }

    pub fn flags(self) -> u16 { self.outline.view.item_flags.get(wide(self.idx.0)).copied().unwrap_or_default() }

    pub fn metadata(self) -> ItemMetadata { self.outline.view.item_metadata(wide(self.idx.0)) }

    pub fn name(self) -> Option<&'a str> {
        let name = self.outline.view.item_name_text(wide(self.idx.0));
        (!name.is_empty()).then_some(name)
    }

    pub fn parent(self) -> Option<ItemIdx> { self.outline.topology.parent(self.idx.0).map(ItemIdx) }

    /// The preorder index immediately following this item's descendants.
    pub fn end(self) -> ItemIdx {
        ItemIdx(self.idx.0.saturating_add(self.outline.topology.subtree_size(self.idx.0)))
    }

    pub fn disambiguator(self) -> u32 { self.outline.view.item_disambig.get(wide(self.idx.0)).copied().unwrap_or_default() }

    pub fn token_range(self) -> RangeU32 { self.outline.view.item_tokens.get(wide(self.idx.0)).copied().unwrap_or_default() }

    pub fn range(self) -> RangeU32 {
        let view = self.outline.view;
        let tokens = self.token_range();
        token_bytes(view, tokens).unwrap_or_else(|| {
            let start = view.token_ranges.get(wide(tokens.start)).map_or(view.source_len, |r| r.start);
            RangeU32 { start, end: start }
        })
    }

    pub fn signature(self) -> RangeU32 {
        let start = self.range().start;
        let view = self.outline.view;
        let mut tokens = view.item_sig_tokens.get(wide(self.idx.0)).copied().unwrap_or_default();
        if self.kind() == ItemKind::MacroCall {
            if let Some(input) = self.macro_input() {
                tokens.end = input.start;
            }
        } else if let Some(body) = self.adt_body() {
            if let Some(row) = view.inst_tokens.get(body) { tokens.end = row.start; }
        } else if tokens.end > tokens.start
            && view.raw_tokens.get(wide(tokens.end.saturating_sub(1)))
                .is_some_and(|&word| crate::body::valid_word(word) && parser::word_kind(word) == K::SEMICOLON)
        {
            tokens.end -= 1;
        }
        token_bytes(view, tokens)
            .unwrap_or(RangeU32 { start, end: start })
    }

    pub fn body(self) -> Option<RangeU32> {
        let view = self.outline.view;
        if self.kind() == ItemKind::MacroCall {
            return token_bytes(view, self.macro_input()?);
        }
        if let Some(body) = self.adt_body() {
            return token_bytes(view, *view.inst_tokens.get(body)?);
        }
        let range = *view.item_body_range.get(wide(self.idx.0))?;
        if range.is_empty() {
            return None;
        }
        // The instruction partition assigns the initializer's `=` to the body.
        // Its first expression is the following parser node; the `where` and `;`
        // that may follow it are outside the written initializer.
        let node = if matches!(self.kind(), ItemKind::Const | ItemKind::Static) {
            range.start.checked_add(1).filter(|&at| at < range.end)?
        } else {
            range.start
        };
        token_bytes(view, *view.inst_tokens.get(wide(node))?)
    }

    fn macro_input(self) -> Option<RangeU32> {
        let view = self.outline.view;
        let inst = crate::ZirInst(view.item_sig_range.get(wide(self.idx.0))?.start);
        let call = view.macro_call(inst)?;
        (call.delim != 0).then_some(RangeU32 { start: call.tok_start, end: call.tok_start.checked_add(call.tok_len)? })
    }

    fn adt_body(self) -> Option<usize> {
        let view = self.outline.view;
        match self.kind() {
            ItemKind::Enum | ItemKind::Struct | ItemKind::Union | ItemKind::Variant => {
                self.direct_nodes().find(|&inst| {
                    let Some(&data) = view.data.get(inst) else { return false };
                    let kind = data & u64::from(u16::MAX);
                    kind == u64::from(u16::from(K::VARIANT_LIST)) || kind == u64::from(u16::from(K::RECORD_FIELD_LIST))
                        || kind == u64::from(u16::from(K::TUPLE_FIELD_LIST))
                })
            }
            ItemKind::Fn | ItemKind::Trait | ItemKind::Impl | ItemKind::Mod | ItemKind::Use
            | ItemKind::Const | ItemKind::Static | ItemKind::Type | ItemKind::MacroDef
            | ItemKind::MacroCall | ItemKind::ExternBlock | ItemKind::ExternCrate | ItemKind::Field
            | ItemKind::MacroRules | ItemKind::TraitAlias | ItemKind::Machine => None,
        }
    }

    fn direct_nodes(self) -> impl Iterator<Item = usize> + 'a {
        let view = self.outline.view;
        let nodes = view.item_sig_range.get(wide(self.idx.0)).copied().unwrap_or_default();
        Self::child_nodes(view, nodes)
    }

    fn child_nodes(view: ZirView<'a>, nodes: RangeU32) -> impl Iterator<Item = usize> + 'a {
        let first = nodes.start.saturating_add(1);
        core::iter::successors((first < nodes.end).then_some(first), move |&at| {
            let tag = *view.tags.get(wide(at))?;
            let size = if matches!(ZirTag::from_byte(tag), Some(ZirTag::MacroCall | ZirTag::Token)) {
                1
            } else {
                u32::try_from(*view.data.get(wide(at))? >> 32).ok()?
            };
            if size == 0 { return None; }
            let next = at.checked_add(size)?;
            (next < nodes.end).then_some(next)
        }).map(wide).filter(move |&inst| {
            let Some(&tag) = view.tags.get(inst) else { return false };
            !matches!(ZirTag::from_byte(tag), Some(ZirTag::MacroCall | ZirTag::Token))
        })
    }

    /// ZIR's normalized token hash, used for slab identity.
    pub fn signature_hash(self) -> &'a [u8; 32] {
        self.outline.view.item_sig_hash.get(wide(self.idx.0)).unwrap_or(&[0; 32])
    }

    /// ZIR's normalized token hash of the instructions' body input.
    pub fn body_hash(self) -> &'a [u8; 32] {
        self.outline.view.item_body_hash.get(wide(self.idx.0)).unwrap_or(&[0; 32])
    }

    /// Whether callers can observe this item's body through its signature fingerprint.
    pub fn exports_body(self) -> bool {
        self.outline.view.item_exports_body(wide(self.idx.0))
    }

    /// Span-free item-relative fingerprint for early-cutoff verification.
    pub fn fingerprint(self) -> ItemFingerprint {
        self.outline.view.item_fingerprint(wide(self.idx.0))
    }

    /// The visibility written on the declaration, including the path of a restriction.
    pub fn visibility(self) -> WrittenVis<Range> {
        self.visibility_parts().0
    }

    /// True only for `pub(pkg)`, which projects to the existing crate visibility.
    pub fn vis_is_pkg(self) -> bool {
        self.visibility_parts().1
    }

    fn visibility_parts(self) -> (WrittenVis<Range>, bool) {
        let view = self.outline.view;
        let private = (WrittenVis::Private, false);
        let Some(inst) = self.direct_nodes().find(|&inst| view.data.get(inst)
            .is_some_and(|&data| data & u64::from(u16::MAX) == u64::from(u16::from(K::VISIBILITY)))) else {
            return private;
        };
        let Some(tokens) = view.inst_tokens.get(inst) else { return private };
        let Some(words) = view.raw_tokens.get(tokens.as_range()) else { return private };
        let Some(ranges) = view.token_ranges.get(tokens.as_range()) else { return private };
        let Some(source) = view.strings.get(..wide(view.source_len)) else { return private };
        visibility_from_words(source, view.extensions, words, ranges).unwrap_or(private)
    }

    /// The source slice occupied by the item, including its outer attributes.
    pub fn text(self) -> &'a str { self.outline.source().get(self.range().as_range()).unwrap_or_default() }
}

/// The same token columns drive both the surface row and borrowed item view.
pub(crate) fn visibility_from_words(
    source: &[u8], extensions: Extensions, words: &[u32], ranges: &[RangeU32],
) -> Option<(WrittenVis<Range>, bool)> {
    if words.len() != ranges.len() || words.iter().any(|&word| !crate::body::valid_word(word)) {
        return None;
    }
    let effective = if let Some(&word) = words.get(2) {
        extensions.with(crate::body::word_extensions(word)?)
    } else {
        extensions
    };
    Some(visibility_with_source(source, effective, words.len(), |i| {
        let Some((&word, range)) = words.get(i).zip(ranges.get(i)) else {
            return (K::ERROR, Range::new(0, 0));
        };
        (parser::word_kind(word), Range::new(range.start, range.end))
    }))
}

/// Read a visibility node using token ranges relative to `source` and the
/// effective extensions of the path's first token after `pub(`. The second
/// result distinguishes `pub(pkg)` from `pub(crate)` even though both project
/// to [`WrittenVis::Crate`]. Only the exact, unescaped identifier qualifies.
pub fn visibility_with_source(
    source: &[u8], extensions: Extensions, len: usize, token: impl Fn(usize) -> (K, Range),
) -> (WrittenVis<Range>, bool) {
    if !extensions.is_none() && len == 4 && token(0).0 == K::PUB_KW
        && token(1).0 == K::L_PAREN && token(3).0 == K::R_PAREN
    {
        let (kind, name) = token(2);
        if kind == K::IDENT && source.get(name.to_usize()) == Some(b"pkg") {
            return (WrittenVis::Crate, true);
        }
    }
    (written_visibility(len, token), false)
}

/// Interpret an already parsed visibility node's tokens. The input ranges can be
/// either item-relative or file-relative; the returned path uses the same base.
/// Token kinds alone cannot distinguish `pkg` from `r#pkg` or any other identifier,
/// so `pub(IDENT)` returns [`WrittenVis::WithoutIn`]. Use [`visibility_with_source`]
/// when the source bytes are available.
pub fn written_visibility(
    len: usize, token: impl Fn(usize) -> (K, Range),
) -> WrittenVis<Range> {
    if len == 0 {
        return WrittenVis::Private;
    }
    let first = token(0).0;
    if len == 1 && first == K::CRATE_KW {
        return WrittenVis::Crate;
    }
    if first != K::PUB_KW {
        return WrittenVis::Private;
    }
    if len == 1 {
        return WrittenVis::Pub;
    }
    let (paren_kind, paren) = token(1);
    if paren_kind != K::L_PAREN {
        return WrittenVis::Private;
    }
    let end = if token(len - 1).0 == K::R_PAREN { len - 1 } else { len };
    let span = |from: usize| {
        if from < end {
            Range::new(token(from).1.start, token(end - 1).1.end)
        } else {
            Range::new(paren.end, paren.end)
        }
    };
    if end <= 2 {
        return WrittenVis::WithoutIn(span(2));
    }
    let kind = token(2).0;
    if end == 3 && kind == K::CRATE_KW {
        WrittenVis::Crate
    } else if end == 3 && kind == K::SUPER_KW {
        WrittenVis::Super
    } else if end == 3 && kind == K::SELF_KW {
        WrittenVis::SelfOnly
    } else if kind == K::IN_KW {
        WrittenVis::In(span(3))
    } else {
        WrittenVis::WithoutIn(span(2))
    }
}

fn token_bytes(view: ZirView<'_>, range: RangeU32) -> Option<RangeU32> {
    if range.is_empty() {
        return None;
    }
    let rows = view.token_ranges.get(range.as_range())?;
    let start = rows.first()?.start;
    let end = rows.last()?.end;
    (start <= end && end <= view.source_len).then_some(RangeU32 { start, end })
}

/// Parse a file's outline. Borrow the directory with [`ZirView::outline`].
pub fn outline(text: &str, edition: Edition) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
    outline_with(text, edition, Bodies::Skipped)
}

/// Parse a source part with byte and item indices local to that part.
pub fn outline_item(text: &str, edition: Edition) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
    outline(text, edition)
}

pub fn outline_with(
    text: &str, edition: Edition, bodies: Bodies,
) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
    outline_with_extensions(text, edition, bodies, Extensions::NONE, alloc)
}

pub fn outline_auto_extensions(
    text: &str, edition: Edition, bodies: Bodies, alloc: Alloc<'_>,
) -> Result<ZirFile, ParseError> {
    with alloc = alloc { OutlineScratch::new_in(alloc).outline_auto_extensions(text, edition, bodies) }
}

pub fn outline_with_extensions(
    text: &str, edition: Edition, bodies: Bodies, extensions: Extensions, alloc: Alloc<'_>,
) -> Result<ZirFile, ParseError> {
    with alloc = alloc { OutlineScratch::new_in(alloc).outline_with_extensions(text, edition, bodies, extensions) }
}

impl OutlineScratch<'_> {
    pub fn outline(&mut self, text: &str, edition: Edition) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
        self.outline_with(text, edition, Bodies::Skipped)
    }

    pub fn outline_with(
        &mut self, text: &str, edition: Edition, bodies: Bodies,
    ) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
        self.outline_with_extensions(text, edition, bodies, Extensions::NONE)
    }

    pub fn outline_auto_extensions(
        &mut self, text: &str, edition: Edition, bodies: Bodies,
    ) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
        let (extensions, verification) = crate::syntax_settings(text);
        self.parse::<SideBySide, ByTokens>(text, edition, bodies, extensions, verification)
    }

    /// Reuse the parser stack and span workspace across source files.
    pub fn outline_with_extensions(
        &mut self, text: &str, edition: Edition, bodies: Bodies, extensions: Extensions,
    ) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
        self.parse::<SideBySide, ByTokens>(text, edition, bodies, extensions, detect_verification_enabled(text))
    }

    pub fn outline_fed_by<F: Feed>(
        &mut self, text: &str, edition: Edition,
    ) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
        self.parse::<SideBySide, F>(text, edition, Bodies::Skipped, Extensions::NONE, detect_verification_enabled(text))
    }

    pub fn outline_hashed_by<C: Compress>(
        &mut self, text: &str, edition: Edition, bodies: Bodies,
    ) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
        self.parse::<C, ByTokens>(text, edition, bodies, Extensions::NONE, detect_verification_enabled(text))
    }

    fn parse<C: Compress, F: Feed>(
        &mut self, text: &str, edition: Edition, bodies: Bodies, extensions: Extensions,
        verification: parser::VerificationEnabled,
    ) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
        crate::lower::parse_entry_in::<C, F>(
            text, edition, extensions, verification,
            TopEntryPoint::SourceFile, bodies == Bodies::Skipped, true, self,
        )
    }
}

pub fn outline_fed_by<F: Feed>(text: &str, edition: Edition) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
    OutlineScratch::new_in(alloc).outline_fed_by::<F>(text, edition)
}

pub fn outline_hashed_by<C: Compress>(
    text: &str, edition: Edition, bodies: Bodies,
) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
    OutlineScratch::new_in(alloc).outline_hashed_by::<C>(text, edition, bodies)
}

/// A supplied token column cannot be used with the given source.
#[derive(Debug)]
pub enum TokensRefused {
    TooLarge,
    UnequalColumns,
    Range { token: usize, range: RangeU32 },
    Word { token: usize, word: u32 },
    Parse(ParseError),
}

/// Outlines pretokenized source without running the lexer. The supplied words carry
/// their own editions and joint markers; token ranges must be ordered UTF-8 slices.
pub fn outline_tokens(
    text: &str, words: &[u32], ranges: &[RangeU32], edition: Edition, extensions: Extensions,
) -> Result<ZirFile, TokensRefused> using alloc: Alloc<'_> {
    OutlineScratch::new_in(alloc).outline_tokens(text, words, ranges, edition, extensions)
}

impl OutlineScratch<'_> {
    /// Reuse the parser workspace for already packed source tokens.
    pub fn outline_tokens(
        &mut self, text: &str, words: &[u32], ranges: &[RangeU32], edition: Edition,
        extensions: Extensions,
    ) -> Result<ZirFile, TokensRefused> using alloc: Alloc<'_> {
        let Ok(source_len) = u32::try_from(text.len()) else {
            return Err(TokensRefused::TooLarge);
        };
        if words.len() > wide(u32::MAX) {
            return Err(TokensRefused::TooLarge);
        }
        if words.len() != ranges.len() {
            return Err(TokensRefused::UnequalColumns);
        }
        let mut previous_end = 0;
        for (token, (&word, &range)) in words.iter().zip(ranges).enumerate() {
            if range.start < previous_end || range.start >= range.end
                || text.get(range.as_range()).is_none()
            {
                return Err(TokensRefused::Range { token, range });
            }
            if !crate::body::valid_word(word) {
                return Err(TokensRefused::Word { token, word });
            }
            let kind = parser::word_kind(word);
            if kind.is_trivia() {
                return Err(TokensRefused::Word { token, word });
            }
            previous_end = range.end;
        }
        let verification = detect_verification_enabled(text);
        let file = crate::lower::fill_file(ZirFile::empty(edition, extensions, verification), |file| {
            file.source_len = source_len;
            file.strings.try_extend_from_slice(text.as_bytes()).map_err(ParseError::allocation)?;
            file.raw_tokens.try_extend_from_slice(words).map_err(ParseError::allocation)?;
            file.token_ranges.try_extend_from_slice(ranges).map_err(ParseError::allocation)
        }).map_err(TokensRefused::Parse)?;
        crate::lower::lower_tokens_in::<SideBySide, ByTokens>(
            file, TopEntryPoint::SourceFile, true, true, None, false, self,
        ).map_err(TokensRefused::Parse)
    }
}

#[cfg(test)]
mod tests {
    use crate::scratch::guard;

    use super::{Edition, ItemIdx, ItemKind, RangeU32, WrittenVis, outline, outline_tokens};

    #[test]
    fn package_visibility_needs_source_text() {
        use super::{Extensions, K, Range, visibility_with_source, written_visibility};

        let name = Range::new(4, 7);
        let tokens = [
            (K::PUB_KW, Range::new(0, 3)),
            (K::L_PAREN, Range::new(3, 4)),
            (K::IDENT, name),
            (K::R_PAREN, Range::new(7, 8)),
        ];
        let token = |i: usize| tokens.get(i).copied().unwrap_or((K::EOF, Range::new(0, 0)));
        assert_eq!(written_visibility(tokens.len(), token), WrittenVis::WithoutIn(name));
        let read = |source: &[u8], ext| visibility_with_source(source, ext, tokens.len(), token);
        assert_eq!(read(b"pub(pkg)", Extensions::ALL_BLAZE), (WrittenVis::Crate, true));
        assert_eq!(read(b"pub(pkg)", Extensions::NONE), (WrittenVis::WithoutIn(name), false));
        assert_eq!(read(b"pub(foo)", Extensions::ALL_BLAZE), (WrittenVis::WithoutIn(name), false));
    }

    #[test]
    fn visibility_spelling_agrees_across_outline_rows_and_signatures() -> Result<(), &'static str> {
        use crate::body::{self, Field, TestCfg, Vis, head, lower_signature_with_extensions};
        use super::{Bodies, Extensions, outline_with_extensions};

        let alloc = blaze_own::testing::heap().alloc();
        let ext = Extensions::ALL_BLAZE;
        for (ext, text, expected, package) in [
            (ext, "pub(pkg) struct S(pub(pkg) u8);", WrittenVis::Crate, true),
            (Extensions::NONE, "pub(pkg) struct S { pub(pkg) a: u8 }", WrittenVis::WithoutIn("pkg"), false),
            (ext, "pub(crate) struct S(pub(crate) u8);", WrittenVis::Crate, false),
            (ext, "pub(in pkg) struct S(pub(in pkg) u8);", WrittenVis::In("pkg"), false),
            (ext, "pub(r#pkg) struct S(pub(r#pkg) u8);", WrittenVis::WithoutIn("r#pkg"), false),
        ] {
            let file = guard(outline_with_extensions(text, Edition::CURRENT, Bodies::Skipped, ext, alloc)
                .map_err(|_| "outline visibility")?, alloc);
            let outline = file.view().outline();
            let item = outline.item(ItemIdx(0)).ok_or("missing struct")?;
            let row = outline.surface_items().next().ok_or("missing surface row")?;
            assert_eq!(row.visibility.map(|path| path.of(text)), expected);
            assert_eq!(item.visibility().map(|path| path.of(text)), expected);
            assert_eq!(item.vis_is_pkg(), package);

            let sig = lower_signature_with_extensions(text, body::Edition::E2024, ext, &mut TestCfg, alloc)
                .map_err(|_| "lower visibility")?;
            let view = sig.view();
            let &[field] = view.rows(view.list(head::FIELDS)).map_err(|_| "field rows")?
                else { return Err("expected one field") };
            assert_eq!(view.vis_is_pkg(), Some(package));
            assert_eq!(view.field_vis_is_pkg(field), Some(package));
            // The compact body stores both path spellings in Vis::In. Only
            // the source-aware outline retains the missing `in` diagnostic.
            for vis in [view.vis(), Field::decode(field).map_err(|_| "decode field")?.vis] {
                if expected == WrittenVis::Crate {
                    assert_eq!(vis, Vis::Crate);
                } else {
                    assert!(matches!(vis, Vis::In(_)));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn package_visibility_uses_the_identifiers_own_mark() -> Result<(), &'static str> {
        use crate::body::{self, ItemWords, TestCfg, Vis};
        use super::Extensions;

        let alloc = blaze_own::testing::heap().alloc();
        let text = "pub(pkg) struct S;";
        let lexed = parser::LexedStr::new(Edition::CURRENT, text);
        let (_, ranges) = with alloc = alloc { body::input_columns(&lexed, Edition::CURRENT) };
        let base = guard(with alloc = alloc { outline(text, Edition::CURRENT) }
            .map_err(|_| "plain outline")?, alloc);
        for (start, package) in [(2, true), (3, false)] {
            let mut input = lexed.to_input(Edition::CURRENT);
            input.mark_extensions(start, Extensions::ALL_BLAZE);
            let words = input.words();
            let unpadded = words.get(..ranges.len()).ok_or("short input")?;
            let file = guard(with alloc = alloc {
                outline_tokens(text, unpadded, base.view().token_ranges, Edition::CURRENT, Extensions::NONE)
            }.map_err(|_| "marked outline")?, alloc);
            let outline = file.view().outline();
            let item = outline.item(ItemIdx(0)).ok_or("missing item")?;
            let row = outline.surface_items().next().ok_or("missing row")?;
            assert_eq!(item.vis_is_pkg(), package);
            assert_eq!(row.visibility, item.visibility());
            let sig = body::lower_signature_words(
                text, ItemWords { words, ranges: &ranges }, body::Edition::E2024, &mut TestCfg, alloc,
            ).map_err(|_| "marked signature")?;
            assert_eq!(sig.view().vis_is_pkg(), Some(package));
            assert_eq!(sig.view().vis() == Vis::Crate, package);
        }
        Ok(())
    }

    #[test]
    fn outline_extents_survive_pretokenized_input() -> Result<(), std::string::String> {
        let text = "struct Packet(u8);\nconst TOTAL: usize = { 1 };\n\
            macro_rules! make { () => {} }\nmake!();\ntrait Alias = Sized;\n\
            mod children { pub(in crate::children) fn member() {} }";
        let alloc = blaze_own::testing::heap().alloc();
        let file = with alloc = alloc {
            let source = outline(text, Edition::CURRENT)
                .map_err(|err| std::format!("source outline: {err:?}"))?;
            guard(source, alloc)
        };
        let view = file.view();
        let outline = view.outline();
        let mut roots = outline.children(None);
        let bytes = |range: RangeU32| &text[range.as_range()];

        let packet = roots.next().ok_or("missing packet")?;
        assert_eq!(bytes(packet.signature()), "struct Packet");
        assert_eq!(packet.body().map(bytes), Some("(u8)"));
        assert_eq!(packet.end(), ItemIdx(2));

        let total = roots.next().ok_or("missing total")?;
        assert_eq!(bytes(total.signature()), "const TOTAL: usize");
        assert_eq!(total.body().map(bytes), Some("{ 1 }"));

        let definition = roots.next().ok_or("missing definition")?;
        assert_eq!(definition.kind(), ItemKind::MacroRules);
        assert_eq!(definition.name(), Some("make"));
        assert_eq!(definition.body().map(bytes), Some("{ () => {} }"));

        let call = roots.next().ok_or("missing call")?;
        assert_eq!(bytes(call.signature()), "make!");
        assert_eq!(call.body().map(bytes), Some("()"));

        let alias = roots.next().ok_or("missing alias")?;
        assert_eq!(alias.kind(), ItemKind::TraitAlias);
        assert_eq!(bytes(alias.signature()), "trait Alias = Sized");

        let module = roots.next().ok_or("missing module")?;
        let member = outline.children(Some(module.idx())).next().ok_or("missing member")?;
        assert!(matches!(member.visibility(), WrittenVis::In(path) if path.of(text) == "crate::children"));
        assert!(roots.next().is_none());

        let replay = with alloc = alloc {
            let result = outline_tokens(text, view.raw_tokens, view.token_ranges, view.edition, view.extensions);
            guard(result.map_err(|err| std::format!("token outline: {err:?}"))?, alloc)
        };
        assert!(view == replay.view());
        Ok(())
    }
}
