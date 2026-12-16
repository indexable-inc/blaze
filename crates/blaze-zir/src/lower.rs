#![blaze::spelling_table = "builtin attribute names and repr arguments read directly from tokens"]

use blaze_memchr::simd::for_each_newline;
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};
use parser::{LexedStr, OutlineStep, Step, SyntaxKind as K, Tokens, TopEntryPoint};

use crate::record::opaque::{ENDS_IN_DOT, FLOAT_SPLIT, OpaqueEvent, PARSE_ERROR};
use crate::scratch::{Guarded, vector};
use crate::{
    ByTokens, Compress, Edition, Extensions, Feed, ItemKind, ItemMetadata, ItemSpan, MacroPlace, NONE,
    ParseError, RangeU32, ReprMetadata, SideBySide, ZirFile, ZirTag, blaze_flags, repr_flags,
    inst_flags as flags, item_flags as item_flags,
};

#[derive(Clone, Copy)]
struct Frame {
    kind: K,
    inst: u32,
    token: u32,
    item: u32,
    previous_item: u32,
    own_item: bool,
    opaque: bool,
    macro_input: Option<RangeU32>,
}

/// Parser lowering's reusable temporary storage. The resulting file owns its own columns.
pub struct OutlineScratch<'a> {
    stack: Guarded<'a, Vec<Frame>>,
    spans: Guarded<'a, Vec<ItemSpan>>,
    opaque_events: Guarded<'a, Vec<u32>>,
    pub(crate) surface: crate::file_items::OutlineScratch<'a>,
}

impl<'a> OutlineScratch<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            stack: vector(alloc),
            spans: vector(alloc),
            opaque_events: vector(alloc),
            surface: crate::file_items::OutlineScratch::new_in(alloc),
        }
    }

    /// Copy the projected declaration rows of the successful item outline made in this scratch.
    pub fn copy_surface_outline<'out>(&self, alloc: Alloc<'out>) -> crate::file_items::Outline<'out> {
        self.surface.out.copy_in(alloc)
    }

    /// Whether the projected declaration rows contain a syntax error.
    pub fn has_surface_errors(&self) -> bool {
        !self.surface.out.errors().is_empty()
    }
}

pub(crate) fn parse(text: &str, edition: Edition, ext: Extensions, verification: parser::VerificationEnabled, outline: bool)
    -> Result<ZirFile, ParseError> using alloc: Alloc<'_>
{
    parse_entry_in::<SideBySide, ByTokens>(text, edition, ext, verification, TopEntryPoint::SourceFile,
        outline, outline, &mut OutlineScratch::new_in(alloc))
}

pub(crate) fn parse_entry_in<C: Compress, F: Feed>(
    text: &str, edition: Edition, ext: Extensions, verification: parser::VerificationEnabled,
    entry: TopEntryPoint, outline: bool, recover: bool,
    scratch: &mut OutlineScratch<'_>,
) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
    if text.len() > u32::MAX as usize { return Err(ParseError::TooLarge); }
    let lexed = LexedStr::new(edition, text);
    if !recover {
        if let Some((token, message)) = lexed.errors().next() {
            return Err(ParseError::Syntax { byte: lexed.text_start(token) as u32,
                message: parser::Message::Owned(message.into()) });
        }
    }
    let mut file = LinearGuard::new(ZirFile::empty(edition, ext), move |f: ZirFile| f.drop_with(alloc));
    file.verification = verification;
    file.source_len = text.len() as u32;
    file.strings.extend_from_slice(text.as_bytes());
    // The string pool begins with the original source. Every token range points into it:
    // macros retain exact source spelling while normalized hashes read lexemes only.
    append_lexed_tokens(&mut file, &lexed);
    lower_tokens_in::<C, F>(LinearGuard::dismiss(file), entry, outline, recover, Some(&lexed), scratch)
}

pub(crate) fn append_lexed_tokens(file: &mut ZirFile, lexed: &LexedStr<'_>) using alloc: Alloc<'_> {
    // Upper bound on non-trivia tokens (+ 4 EOF pad words for parsing): avoids interleaved
    // bump-arena doubling reallocations on `raw_tokens` and `token_ranges`.
    let est = lexed.len();
    file.raw_tokens.reserve(est.saturating_add(Tokens::PAD));
    file.token_ranges.reserve(est);
    lexed.each_input_token(file.edition, &mut parser::Joiner::new(), |word, range, joint| {
        if joint {
            if let Some(last) = file.raw_tokens.last_mut() { *last |= parser::JOINT; }
        }
        file.raw_tokens.push(word);
        file.token_ranges.push(RangeU32 { start: range.start as u32, end: range.end as u32 });
    });
}

/// Lower a slab holding spellings and parser words, before any parser events are consumed.
pub(crate) fn lower_tokens(
    #[blaze::consumes] file: ZirFile, entry: TopEntryPoint, outline: bool,
) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
    lower_tokens_in::<SideBySide, ByTokens>(
        file, entry, outline, entry == TopEntryPoint::MacroItems, None, &mut OutlineScratch::new_in(alloc),
    )
}

pub(crate) fn lower_tokens_in<C: Compress, F: Feed>(
    #[blaze::consumes] file: ZirFile, entry: TopEntryPoint, outline: bool, recover: bool,
    lexed: Option<&LexedStr<'_>>,
    scratch: &mut OutlineScratch<'_>,
) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
    let mut owner = LinearGuard::new(file, move |f: ZirFile| f.drop_with(alloc));
    let file = &mut *owner;
    if !file.verification.is_enabled() && (file.rendered_expansion || entry == TopEntryPoint::MacroItems) {
        let text = core::str::from_utf8(&file.strings[..file.source_len as usize])
            .expect("ZIR source spellings are UTF-8");
        file.verification = crate::detect_verification_enabled(text);
    }
    let line_starts = &mut file.line_starts;
    line_starts.reserve((file.source_len as usize / 32).max(16));
    line_starts.push(0);
    for_each_newline(&file.strings[..file.source_len as usize], |newline| {
        line_starts.push((newline + 1) as u32);
    });
    let token_count = file.raw_tokens.len();
    file.raw_tokens.extend_from_slice(&[Tokens::EOF_WORD; Tokens::PAD]);
    let (output, surface) = if matches!(entry, TopEntryPoint::SourceFile | TopEntryPoint::MacroItems) {
        let bodies = if outline { crate::Bodies::Skipped } else { crate::Bodies::Parsed };
        let (output, surface) = crate::file_items::project::<C, F>(file, entry, bodies, lexed, &mut scratch.surface);
        (output, Some(surface))
    } else {
        // A direct expansion is one parser stream. A block sliced out of a source
        // or rendered item keeps the fragment boundaries of its enclosing parse.
        let fragments = file.rendered_expansion || file.token_contexts.is_empty();
        let tokens = Tokens::new(&file.raw_tokens, fragments).with_extensions(file.extensions)
            .with_verification(file.verification);
        let output = if outline { entry.parse_outline(tokens) } else { entry.parse(tokens) };
        (output, None)
    };
    file.raw_tokens.truncate(token_count);
    let stack = &mut scratch.stack;
    let spans = &mut scratch.spans;
    let opaque_events = &mut scratch.opaque_events;
    stack.clear();
    spans.clear();
    opaque_events.clear();
    // Reserve instruction columns up front. A block or expansion can have no items.
    let est_insts = if outline {
        token_count.saturating_add(token_count / 2).saturating_add(16)
    } else {
        token_count.saturating_mul(2).saturating_add(16)
    };
    file.tags.reserve(est_insts);
    file.flags.reserve(est_insts);
    file.data.reserve(est_insts);
    file.inst_tokens.reserve(est_insts);
    file.inst_item.reserve(est_insts);
    // Scratch can be reused with a different output allocator.
    let scratch_alloc = spans.alloc();
    with alloc = scratch_alloc { spans.reserve(est_insts) }
    let mut at = 0u32;
    let mut current_item = NONE;
    let mut record_opaque = false;
    // BPT1 encodes a forest. Node zero is the first actual item, if any.
    let mut topology = crate::BpTreeBuilder::new();
    {
        for step in output.steps() {
            // Opaque macro/attribute roots stay one instruction. Remember their exact
            // inner parser events for body lowering, including composite tokens.
            if record_opaque && stack.last().is_some_and(|frame| frame.opaque) {
                if let OutlineStep::Step(event) = &step {
                    let root_exit = matches!(event, Step::Exit) && stack.last().is_some_and(|frame| frame.inst != NONE);
                    if !root_exit {
                        with alloc = scratch_alloc {
                            OpaqueEvent::push(opaque_events, event, file.raw_tokens.get(at as usize).copied());
                        }
                    }
                }
            }
            match step {
                OutlineStep::Step(Step::Error { msg }) => {
                    if !recover {
                        return Err(ParseError::Syntax { byte: token_start(file, at),
                            message: parser::Message::Owned(msg.into()) });
                    }
                    if !stack.last().is_some_and(|frame| frame.opaque) {
                        push_inst(file, spans, ZirTag::Syntax, 0,
                            K::ERROR as u64 | (1 << 32) | PARSE_ERROR,
                            RangeU32 { start: at, end: at }, current_item);
                    }
                }
                OutlineStep::Step(Step::Enter { kind }) => {
                    let suppressed = stack.last().is_some_and(|p| p.opaque);
                    let parent = stack.last().map(|p| p.kind);
                    let own_kind = if suppressed { None } else { item_kind(kind, parent) };
                    let previous_item = current_item;
                    let own_item = own_kind.is_some();
                    if let Some(item_kind) = own_kind {
                        let node = topology.open().map_err(|_| ParseError::TooLarge)?;
                        if node == 0 {
                            let count = surface.as_ref().map_or_else(|| (token_count / 32).max(8), |s| s.len());
                            reserve_items(file, count);
                        }
                        current_item = add_item(file, item_kind, current_item, at);
                        debug_assert_eq!(node, current_item);
                        if previous_item != NONE {
                            file.item_flags[previous_item as usize] |= item_flags::HAS_INNER_ITEMS;
                        }
                    }
                    let start = file.tags.len() as u32;
                    if !suppressed && current_item != NONE && is_body(kind, parent, file, at) {
                        set_body(file, current_item, start, at);
                    }
                    let mut tag = tag(kind, own_kind);
                    let mut opaque = suppressed || kind == K::MACRO_CALL
                        || (kind == K::TOKEN_TREE && matches!(parent, Some(K::MACRO_RULES | K::MACRO_DEF)));
                    if kind == K::ATTR && !suppressed {
                        let attr = attribute(file, at);
                        tag = attr.0;
                        opaque |= tag == ZirTag::MacroCall;
                        if current_item != NONE {
                            file.item_flags[current_item as usize] |= attr.1;
                        }
                    }
                    if opaque && !suppressed {
                        opaque_events.clear();
                        record_opaque = tag == ZirTag::MacroCall;
                    }
                    let inst = if suppressed { NONE } else {
                        push_inst(file, spans, tag, 0, kind as u64,
                            RangeU32 { start: at, end: at }, current_item)
                    };
                    if kind == K::MACRO_CALL && !suppressed && current_item != NONE {
                        file.item_flags[current_item as usize] |= item_flags::HAS_MACRO_CALL;
                    }
                    with alloc = scratch_alloc {
                        stack.push(Frame {
                            kind, inst, token: at, item: current_item, previous_item, own_item, opaque,
                            macro_input: None,
                        });
                    }
                }
                OutlineStep::Step(Step::Exit) => {
                    let Some(frame) = stack.pop() else {
                        return Err(ParseError::BadExpansion("unbalanced parser events"));
                    };
                    if frame.kind == K::TOKEN_TREE {
                        if let Some(parent) = stack.last_mut().filter(|p| p.kind == K::MACRO_CALL) {
                            parent.macro_input = Some(RangeU32 { start: frame.token, end: at });
                        }
                    }
                    if frame.inst != NONE {
                        finish_node(file, spans, &frame, stack, at, opaque_events);
                    }
                    if frame.own_item {
                        topology.close().map_err(|_| ParseError::BadExpansion("unbalanced item events"))?;
                        finish_item(file, frame.item, at);
                        current_item = frame.previous_item;
                    }
                }
                OutlineStep::Step(Step::Token { kind, n_input_tokens }) => {
                    let end = at + n_input_tokens as u32;
                    if !stack.last().is_some_and(|f| f.opaque) {
                        if let Some(frame) = stack.last() {
                            let modifier = if kind == K::MOVE_KW
                                && matches!(frame.kind, K::CLOSURE_EXPR | K::BLOCK_EXPR)
                            {
                                flags::MOVE
                            } else if kind == K::UNSAFE_KW
                                && matches!(frame.kind, K::FN | K::BLOCK_EXPR | K::TRAIT
                                    | K::IMPL | K::EXTERN_BLOCK | K::STATIC)
                            {
                                flags::UNSAFE
                            } else if kind == K::CONST_KW
                                && matches!(frame.kind, K::FN | K::CLOSURE_EXPR | K::BLOCK_EXPR | K::CONST)
                            {
                                flags::CONST
                            } else if kind == K::ASYNC_KW
                                && matches!(frame.kind, K::FN | K::CLOSURE_EXPR | K::BLOCK_EXPR)
                            {
                                flags::ASYNC
                            } else {
                                0
                            };
                            file.flags[frame.inst as usize] |= modifier;
                            if frame.kind == K::VISIBILITY && kind == K::PUB_KW {
                                if let [.., item, _] = stack.as_slice() {
                                    if item.own_item {
                                        file.flags[item.inst as usize] |= flags::PUBLIC;
                                    }
                                }
                            }
                        }
                        if kind == K::EQ && stack.last().is_some_and(|f| matches!(f.kind, K::CONST | K::STATIC)) {
                            let inst = file.tags.len() as u32;
                            set_body(file, current_item, inst, at);
                        }
                        if kind == K::EQ && stack.last().is_some_and(|f| f.kind == K::TRAIT && f.own_item) {
                            file.item_kind[current_item as usize] = ItemKind::TraitAlias as u8;
                        }
                        push_inst(file, spans, ZirTag::Token, flags::TOKEN, kind as u64,
                            RangeU32 { start: at, end }, current_item);
                    }
                    at = end;
                }
                OutlineStep::Lazy { kind, n_input_tokens } => {
                    if n_input_tokens < 2 {
                        return Err(ParseError::BadExpansion("a deferred body needs its raw parser words"));
                    }
                    let end = at + n_input_tokens;
                    if stack.last().is_some_and(|frame| frame.opaque) {
                        // Only an attribute value can have parsed Rust syntax inside
                        // an opaque root. The machine skips that value as a unit.
                        if record_opaque {
                            with alloc = scratch_alloc {
                                OpaqueEvent::push(opaque_events, &Step::Enter { kind }, None);
                                for t in at..end {
                                    let raw = file.raw_tokens[t as usize];
                                    let token = Step::Token { kind: parser::word_kind(raw), n_input_tokens: 1 };
                                    OpaqueEvent::push(opaque_events, &token, Some(raw));
                                }
                                OpaqueEvent::push(opaque_events, &Step::Exit, None);
                            }
                        }
                        at = end;
                        continue;
                    }
                    let start = file.tags.len() as u32;
                    set_body(file, current_item, start, at);
                    let mut lazy_flags = item_flags::LAZY_BODY;
                    let lazy = push_inst(file, spans, ZirTag::LazyBody, 0, kind as u64,
                        RangeU32 { start: at, end }, current_item);
                    // Raw token rows make AIR/token lint traversal useful before a body is
                    // requested. No expression syntax is parsed, and no placeholder semantics
                    // are invented. The deferred body is visibly marked by LazyBody.
                    for t in at..end {
                        let kind = parser::word_kind(file.raw_tokens[t as usize]);
                        // Derive conservative outline flags from the same raw token.
                        if current_item != NONE {
                            if matches!(kind, K::FN_KW | K::STRUCT_KW | K::ENUM_KW | K::IMPL_KW
                                | K::MOD_KW | K::TRAIT_KW | K::CONST_KW | K::STATIC_KW | K::TYPE_KW)
                            {
                                lazy_flags |= item_flags::HAS_INNER_ITEMS;
                            } else if kind == K::BANG {
                                lazy_flags |= item_flags::HAS_MACRO_CALL;
                            }
                        }
                        push_inst(file, spans, ZirTag::Token, flags::TOKEN,
                            kind as u64,
                            RangeU32 { start: t, end: t + 1 }, current_item);
                    }
                    file.data[lazy as usize] |= ((file.tags.len() as u64 - lazy as u64) << 32);
                    if current_item != NONE {
                        file.item_flags[current_item as usize] |= lazy_flags;
                        file.item_body_range[current_item as usize].end = file.tags.len() as u32;
                    }
                    at = end;
                }
                OutlineStep::Step(Step::FloatSplit { ends_in_dot }) => {
                    // The parser consumes one lexical float for x.0.1. Preserve it exactly
                    // once; FIELD_EXPR rows retain its structural interpretation.
                    if !stack.last().is_some_and(|f| f.opaque) {
                        push_inst(file, spans, ZirTag::Token, flags::TOKEN,
                            K::FLOAT_NUMBER as u64 | FLOAT_SPLIT | if ends_in_dot { ENDS_IN_DOT } else { 0 },
                            RangeU32 { start: at, end: at + 1 }, current_item);
                    }
                    at += 1;
                    // FloatSplit implicitly closes one or two nodes, as Output's contract
                    // specifies. Their end is the split token's end, not the next token.
                    for _ in 0..if ends_in_dot { 1 } else { 2 } {
                        let Some(frame) = stack.pop().filter(|frame| frame.kind == K::FIELD_EXPR) else {
                            return Err(ParseError::BadExpansion("a float split must close its field nodes"));
                        };
                        if frame.inst != NONE {
                            finish_node(file, spans, &frame, stack, at, opaque_events);
                        }
                    }
                }
            }
        }
        if at as usize != token_count || !stack.is_empty() {
            return Err(ParseError::BadExpansion("parser did not consume the complete token stream"));
        }
        let tree = topology.finish().map_err(|_| ParseError::BadExpansion("invalid item topology"))?;
        file.item_bp_bytes.extend_from_slice(tree.as_bytes());
    }
    // Rendered expansions hand the projected rows from this scratch directly to their
    // consumer. Persisting a second copy of those same rows would do no work for that path.
    if let Some(surface) = surface.filter(|_| !file.rendered_expansion) {
        let text = core::str::from_utf8(&file.strings[..file.source_len as usize]).expect("source UTF-8");
        let id = blaze_ids::ContentId::of(crate::FILE_ITEMS_DOMAIN, text.as_bytes());
        let encoded = surface.to_file_items(text, id, alloc).map_err(ParseError::Surface)?;
        file.surface_digest = surface.surface().0;
        file.surface_names.reserve(surface.len());
        file.surface_names.extend_from_iter((0..surface.len()).map(|index| {
            surface.names_digest(blaze_surface::ItemIndex(index as u32)).0
        }));
        let record = blaze_surface::OwnedFileItems::copy_from(&encoded).map_err(ParseError::SurfaceRecord)?;
        blaze_own::replace_linear(&mut file.surface_record, Some(record)).drop_with(alloc);
    }
    finish_spans(file, spans);
    crate::fingerprint::compute_file_fingerprints_with::<crate::fingerprint::CanonicalPolicy>(file);
    Ok(LinearGuard::dismiss(owner))
}

fn token_start(file: &ZirFile, token: u32) -> u32 {
    file.token_ranges.get(token as usize).map_or(file.source_len, |r| r.start)
}
fn token_end(file: &ZirFile, token: u32) -> u32 {
    if token == 0 { 0 } else { file.token_ranges[(token - 1) as usize].end }
}
/// Attribute matching reads identifier names. The underlying token spelling
/// stays intact for macro inputs, diagnostics and fingerprints.
fn token_text(file: &ZirFile, token: u32) -> &str {
    let range = file.token_ranges[token as usize];
    // Source was validated before the lexer supplied UTF-8 token boundaries.
    let text = core::str::from_utf8(&file.strings[range.as_range()]).expect("lexer UTF-8 boundary");
    if parser::word_kind(file.raw_tokens[token as usize]) == K::IDENT {
        text.strip_prefix("r#").unwrap_or(text)
    } else {
        text
    }
}

#[blaze::max_complexity(O(1))]
fn push_inst(file: &mut ZirFile, spans: &mut Guarded<'_, Vec<ItemSpan>>, tag: ZirTag, flag: u8,
    data: u64, tokens: RangeU32, item: u32) -> u32 using alloc: Alloc<'_> {
    let inst = file.tags.len() as u32;
    file.tags.push(tag as u8); file.flags.push(flag); file.data.push(data);
    file.inst_tokens.push(tokens); file.inst_item.push(item);
    with alloc = spans.alloc() {
        spans.push(ItemSpan { lo: token_start(file, tokens.start),
            hi: if tokens.is_empty() { token_start(file, tokens.start) } else { token_end(file, tokens.end) } });
    }
    inst
}

fn reserve_items(file: &mut ZirFile, count: usize) using alloc: Alloc<'_> {
    file.item_kind.reserve(count);
    file.item_flags.reserve(count);
    file.item_parent.reserve(count);
    file.item_metadata.reserve(count);
    file.item_name.reserve(count);
    file.item_disambig.reserve(count);
    file.item_sig_range.reserve(count);
    file.item_body_range.reserve(count);
    file.item_tokens.reserve(count);
    file.item_sig_tokens.reserve(count);
    file.item_file_starts.reserve(count);
    file.extra.reserve(count.saturating_mul(2));
}

#[blaze::max_complexity(O(1))]
fn add_item(file: &mut ZirFile, kind: ItemKind, parent: u32, token: u32) -> u32 using alloc: Alloc<'_> {
    let item = file.item_kind.len() as u32;
    let start = file.tags.len() as u32;
    let name = file.extra.len() as u32;
    // item_name is an index of an offset+length pair in the shared extra pool.
    file.extra.extend_from_slice(&[0, 0]);
    file.item_kind.push(kind as u8); file.item_flags.push(0); file.item_parent.push(parent);
    file.item_metadata.push(ItemMetadata::default());
    file.item_name.push(name); file.item_disambig.push(0);
    file.item_sig_range.push(RangeU32 { start, end: NONE });
    file.item_body_range.push(RangeU32 { start: NONE, end: NONE });
    file.item_tokens.push(RangeU32 { start: token, end: token });
    file.item_sig_tokens.push(RangeU32 { start: token, end: NONE });
    file.item_file_starts.push(token_start(file, token));
    item
}

fn set_body(file: &mut ZirFile, item: u32, inst: u32, token: u32) {
    if item == NONE { return; }
    let i = item as usize;
    if file.item_body_range[i].start == NONE {
        file.item_body_range[i].start = inst;
        file.item_sig_range[i].end = inst;
        file.item_sig_tokens[i].end = token;
    }
}

fn finish_item(file: &mut ZirFile, item: u32, token: u32) {
    let i = item as usize;
    let end = file.tags.len() as u32;
    file.item_tokens[i].end = token;
    if file.item_body_range[i].end == NONE {
        file.item_body_range[i].end = end;
    }
    if file.item_sig_range[i].end == NONE {
        file.item_sig_range[i].end = end;
        file.item_body_range[i].start = end;
        file.item_sig_tokens[i].end = token;
    }
}

fn finish_node(file: &mut ZirFile, spans: &mut [ItemSpan], frame: &Frame,
    parents: &[Frame], at: u32, opaque_events: &[u32]) using alloc: Alloc<'_> {
    let i = frame.inst as usize;
    file.inst_tokens[i].end = at;
    spans[i].hi = token_end(file, at).max(spans[i].lo);
    let tag = ZirTag::from_byte(file.tags[i]).expect("builder tag");
    if frame.item != NONE && file.item_body_range[frame.item as usize].start == frame.inst {
        file.item_body_range[frame.item as usize].end = file.tags.len() as u32;
    }
    if frame.kind == K::ATTR && frame.item != NONE
        && parents.last().is_some_and(|p| p.own_item || p.kind == K::ITEM_LIST)
    {
        let metadata = attribute_metadata(file, frame.token, at, file.item_metadata[frame.item as usize]);
        file.item_metadata[frame.item as usize] = metadata;
        if metadata.blaze & blaze_flags::PURE != 0 {
            let item_inst = file.item_sig_range[frame.item as usize].start as usize;
            file.flags[item_inst] |= flags::PURE;
        }
    }
    if tag == ZirTag::MacroCall {
        let input = frame.macro_input.unwrap_or(RangeU32 { start: frame.token, end: at });
        let delimiter = (input.start..input.end).find_map(|t| {
            let kind = parser::word_kind(file.raw_tokens[t as usize]);
            let code = if kind == K::L_PAREN {
                1
            } else if kind == K::L_BRACK {
                2
            } else if kind == K::L_CURLY {
                3
            } else {
                return None;
            };
            Some((t, code))
        });
        let parent = parents.last().map(|f| f.kind);
        let (place, context_token) = if frame.kind == K::ATTR {
            let name = delimiter.map_or(frame.token, |(open, _)| open + 1);
            let place = if name < at && token_text(file, name) == "derive" && !qualified_attribute(file, name) {
                MacroPlace::Derive
            } else {
                MacroPlace::Attribute
            };
            (place, name)
        } else {
            let place = if parent == Some(K::MACRO_TYPE) {
                MacroPlace::Type
            } else if parent == Some(K::MACRO_PAT) {
                MacroPlace::Pattern
            } else if parent == Some(K::MACRO_EXPR) {
                MacroPlace::Expression
            } else if matches!(parent, Some(K::EXPR_STMT | K::STMT_LIST)) {
                MacroPlace::Statement
            } else {
                MacroPlace::Item
            };
            (place, frame.token)
        };
        let extra = file.extra.len() as u32;
        let ctx = file.view().token_context(context_token)
            .and_then(blaze_tokens::Ctx::node)
            .unwrap_or(NONE);
        let delim = delimiter.map_or(0, |(_, code)| code);
        file.extra.extend_from_slice(&[frame.inst, place as u32, delim,
            input.start, input.len(), ctx]);
        file.extra.extend_from_slice(opaque_events);
        file.data[i] = u64::from(extra) | ((opaque_events.len() as u64) << 32);
    } else {
        // A structural row packs exact syntax kind and its subtree's instruction count.
        // Token rows pack the exact parser token kind; variable operands live in extra.
        file.data[i] = frame.kind as u64 | ((file.tags.len() as u64 - frame.inst as u64) << 32);
    }
    if frame.kind == K::NAME && frame.item != NONE && parents.last().is_some_and(|p| p.own_item) && at > frame.token {
        let ptr = file.item_name[frame.item as usize] as usize;
        let start = file.token_ranges[frame.token as usize].start;
        let end = file.token_ranges[(at - 1) as usize].end;
        file.extra[ptr] = start; file.extra[ptr + 1] = end - start;
    }
}

#[blaze::max_complexity(O(N))]
fn finish_spans(file: &mut ZirFile, spans: &[ItemSpan]) using alloc: Alloc<'_> {
    file.inst_span_delta.reserve(spans.len().saturating_mul(2));
    for (i, span) in spans.iter().enumerate() {
        let item = file.inst_item[i];
        let base = if item == NONE { 0 } else { file.item_file_starts[item as usize] };
        let lo = span.lo.saturating_sub(base);
        let len = span.hi.saturating_sub(span.lo);
        if lo < u16::MAX as u32 && len < u16::MAX as u32 {
            file.inst_span_delta.extend_from_slice(&[lo as u16, len as u16]);
        } else {
            file.inst_span_delta.extend_from_slice(&[u16::MAX, u16::MAX]);
            file.span_overflow_inst.push(i as u32);
            file.span_overflow.push(ItemSpan { lo, hi: lo + len });
        }
    }
}

pub(crate) fn item_kind(kind: K, parent: Option<K>) -> Option<ItemKind> {
    static ITEM_KIND: [Option<ItemKind>; K::__LAST as usize + 1] = {
        let mut table = [None; K::__LAST as usize + 1];
        table[K::FN as usize] = Some(ItemKind::Fn);
        table[K::STRUCT as usize] = Some(ItemKind::Struct);
        table[K::ENUM as usize] = Some(ItemKind::Enum);
        table[K::UNION as usize] = Some(ItemKind::Union);
        table[K::TRAIT as usize] = Some(ItemKind::Trait);
        table[K::IMPL as usize] = Some(ItemKind::Impl);
        table[K::MODULE as usize] = Some(ItemKind::Mod);
        table[K::USE as usize] = Some(ItemKind::Use);
        table[K::CONST as usize] = Some(ItemKind::Const);
        table[K::STATIC as usize] = Some(ItemKind::Static);
        table[K::TYPE_ALIAS as usize] = Some(ItemKind::Type);
        table[K::MACRO_DEF as usize] = Some(ItemKind::MacroDef);
        table[K::MACRO_RULES as usize] = Some(ItemKind::MacroRules);
        table[K::EXTERN_BLOCK as usize] = Some(ItemKind::ExternBlock);
        table[K::EXTERN_CRATE as usize] = Some(ItemKind::ExternCrate);
        table[K::MACHINE_DEF as usize] = Some(ItemKind::Machine);
        table[K::VARIANT as usize] = Some(ItemKind::Variant);
        table[K::RECORD_FIELD as usize] = Some(ItemKind::Field);
        table[K::TUPLE_FIELD as usize] = Some(ItemKind::Field);
        table
    };
    if kind == K::MACRO_CALL {
        return matches!(parent, Some(K::SOURCE_FILE | K::ITEM_LIST | K::ASSOC_ITEM_LIST
            | K::EXTERN_ITEM_LIST | K::MACRO_ITEMS)).then_some(ItemKind::MacroCall);
    }
    ITEM_KIND[kind as usize]
}

fn is_body(kind: K, parent: Option<K>, file: &ZirFile, at: u32) -> bool {
    matches!((kind, parent), (K::BLOCK_EXPR, Some(K::FN)) |
        (K::ITEM_LIST, Some(K::MODULE)) | (K::ASSOC_ITEM_LIST, Some(K::TRAIT | K::IMPL)) |
        (K::EXTERN_ITEM_LIST, Some(K::EXTERN_BLOCK)) |
        (K::TOKEN_TREE, Some(K::MACRO_RULES)))
        || (kind == K::TOKEN_TREE && parent == Some(K::MACRO_DEF)
            && file.raw_tokens.get(at as usize).is_some_and(|&word| parser::word_kind(word) == K::L_CURLY))
}

fn tag(kind: K, item: Option<ItemKind>) -> ZirTag {
    if let Some(item) = item {
        return match item {
            ItemKind::Fn => ZirTag::FnSig,
            ItemKind::Struct | ItemKind::Enum | ItemKind::Union => ZirTag::AdtSig,
            ItemKind::Trait | ItemKind::TraitAlias => ZirTag::TraitSig,
            ItemKind::Impl => ZirTag::ImplHead,
            ItemKind::Mod => ZirTag::Mod,
            ItemKind::Use => ZirTag::Use,
            ItemKind::Machine => ZirTag::Machine,
            ItemKind::MacroCall => ZirTag::MacroCall,
            ItemKind::Const | ItemKind::Static | ItemKind::Type | ItemKind::ExternBlock
            | ItemKind::ExternCrate | ItemKind::MacroDef | ItemKind::MacroRules
            | ItemKind::Variant | ItemKind::Field => ZirTag::Item,
        };
    }
    static TAG: [ZirTag; K::__LAST as usize + 1] = {
        let mut table = [ZirTag::Syntax; K::__LAST as usize + 1];
        table[K::MACRO_CALL as usize] = ZirTag::MacroCall;
        table[K::ATTR as usize] = ZirTag::Attr;
        table[K::BLOCK_EXPR as usize] = ZirTag::Block;
        table[K::MATCH_ARM as usize] = ZirTag::MatchArm;
        table[K::MATCH_GUARD as usize] = ZirTag::MatchGuard;
        table[K::CLOSURE_EXPR as usize] = ZirTag::Closure;
        table[K::USING_CLAUSE as usize] = ZirTag::UsingClause;
        table[K::REFINED_TYPE as usize] = ZirTag::Refine;
        table[K::PATTERN_TYPE as usize] = ZirTag::Refine;
        table[K::IDENT_PAT as usize] = ZirTag::Bind;
        table[K::LET_STMT as usize] = ZirTag::Bind;
        table[K::LET_EXPR as usize] = ZirTag::Bind;
        table[K::NAME as usize] = ZirTag::Name;
        table[K::NAME_REF as usize] = ZirTag::Name;
        table[K::LITERAL as usize] = ZirTag::Literal;
        table[K::CALL_EXPR as usize] = ZirTag::Call;
        table[K::METHOD_CALL_EXPR as usize] = ZirTag::MethodCall;
        table[K::SELF_PARAM as usize] = ZirTag::Receiver;
        table[K::BIN_EXPR as usize] = ZirTag::Binary;
        table[K::PREFIX_EXPR as usize] = ZirTag::Unary;
        table[K::RETURN_EXPR as usize] = ZirTag::Return;
        table[K::IF_EXPR as usize] = ZirTag::If;
        table[K::LOOP_EXPR as usize] = ZirTag::Loop;
        table[K::WHILE_EXPR as usize] = ZirTag::Loop;
        table[K::FOR_EXPR as usize] = ZirTag::Loop;
        table[K::MATCH_EXPR as usize] = ZirTag::Match;
        table[K::REF_EXPR as usize] = ZirTag::Borrow;
        table[K::FIELD_EXPR as usize] = ZirTag::Field;
        table[K::INDEX_EXPR as usize] = ZirTag::Index;
        table[K::AWAIT_EXPR as usize] = ZirTag::Await;
        table[K::ARRAY_EXPR as usize] = ZirTag::Array;
        table[K::ARRAY_TYPE as usize] = ZirTag::Array;
        table[K::SLICE_TYPE as usize] = ZirTag::Slice;
        table[K::TUPLE_EXPR as usize] = ZirTag::Tuple;
        table[K::TUPLE_TYPE as usize] = ZirTag::Tuple;
        table[K::RECORD_EXPR as usize] = ZirTag::Record;
        table[K::RECORD_EXPR_FIELD as usize] = ZirTag::RecordField;
        table[K::RECORD_PAT_FIELD as usize] = ZirTag::PatternField;
        table[K::RANGE_EXPR as usize] = ZirTag::Range;
        table[K::TRY_EXPR as usize] = ZirTag::Try;
        table[K::PTR_TYPE as usize] = ZirTag::PointerType;
        table[K::CAST_EXPR as usize] = ZirTag::Cast;
        table[K::WITH_EXPR as usize] = ZirTag::Capability;
        table[K::USING_PARAM as usize] = ZirTag::Capability;
        table[K::GENERIC_PARAM_LIST as usize] = ZirTag::Generic;
        table[K::GENERIC_ARG_LIST as usize] = ZirTag::Generic;
        table[K::WHERE_CLAUSE as usize] = ZirTag::Where;
        table[K::TUPLE_PAT as usize] = ZirTag::Pattern;
        table[K::TUPLE_STRUCT_PAT as usize] = ZirTag::Pattern;
        table[K::RECORD_PAT as usize] = ZirTag::Pattern;
        table[K::SLICE_PAT as usize] = ZirTag::Pattern;
        table[K::OR_PAT as usize] = ZirTag::Pattern;
        table[K::REF_PAT as usize] = ZirTag::Pattern;
        table[K::WILDCARD_PAT as usize] = ZirTag::Pattern;
        table[K::REST_PAT as usize] = ZirTag::Pattern;
        table[K::PATH_PAT as usize] = ZirTag::Pattern;
        table[K::RANGE_PAT as usize] = ZirTag::Pattern;
        table[K::LITERAL_PAT as usize] = ZirTag::Pattern;
        table[K::REGEX_PAT as usize] = ZirTag::Pattern;
        table[K::PAREN_PAT as usize] = ZirTag::Pattern;
        table
    };
    TAG[kind as usize]
}

fn attribute(file: &ZirFile, at: u32) -> (ZirTag, u16) {
    // Built-ins and the compiler-owned blaze namespace are inert. Other unknown
    // or qualified attributes stay opaque macro nodes.
    let mut t = at;
    while (t as usize) < file.raw_tokens.len() {
        let k = parser::word_kind(file.raw_tokens[t as usize]);
        if !matches!(k, K::POUND | K::BANG | K::L_BRACK) { break; }
        t += 1;
    }
    if t as usize >= file.raw_tokens.len() { return (ZirTag::Attr, 0); }
    if qualified_attribute(file, t) {
        return if token_text(file, t) == "blaze" { (ZirTag::Attr, 0) }
            else { (ZirTag::MacroCall, item_flags::HAS_NON_INERT_ATTR | item_flags::HAS_MACRO_CALL) };
    }
    match token_text(file, t) {
        "cfg" | "cfg_attr" => (ZirTag::CfgGate, item_flags::CFG_GATED),
        "doc" | "allow" | "warn" | "deny" | "forbid" | "expect" | "repr" | "inline" |
        "cold" | "must_use" | "no_mangle" | "export_name" | "link_name" | "link" |
        "path" | "test" | "ignore" | "should_panic" | "deprecated" | "non_exhaustive" |
        "target_feature" | "track_caller" | "feature" | "no_std" | "no_main" | "no_auto" |
        "recursion_limit" | "type_length_limit" => (ZirTag::Attr, 0),
        _ => (ZirTag::MacroCall, item_flags::HAS_NON_INERT_ATTR | item_flags::HAS_MACRO_CALL),
    }
}

#[blaze::max_complexity(O(1))]
fn qualified_attribute(file: &ZirFile, name: u32) -> bool {
    let idx = name as usize;
    idx + 2 < file.raw_tokens.len()
        && parser::word_kind(file.raw_tokens[idx + 1]) == K::COLON
        && parser::word_kind(file.raw_tokens[idx + 2]) == K::COLON
}

/// Interpret only the attribute's own path and top-level repr arguments. Tokens
/// inside cfg_attr, other argument lists, fields and bodies never supply hints.
fn attribute_metadata(file: &ZirFile, start: u32, end: u32, mut metadata: ItemMetadata) -> ItemMetadata {
    let mut name = start + 1; // '#'
    if name < end && parser::word_kind(file.raw_tokens[name as usize]) == K::BANG { name += 1; }
    name += 1; // '['
    if name >= end { return metadata; }
    if qualified_attribute(file, name) {
        if token_text(file, name) == "blaze" && name + 3 < end {
            // A longer path is preserved, but is not one of the known attributes.
            metadata.blaze |= if qualified_attribute(file, name + 3) { blaze_flags::OTHER }
                else { match token_text(file, name + 3) {
                    "pure" => blaze_flags::PURE,
                    "linear" => blaze_flags::LINEAR,
                    "sans_io" => blaze_flags::SANS_IO,
                    "consumes" => blaze_flags::CONSUMES,
                    "capability" => blaze_flags::CAPABILITY,
                    "noalloc" => blaze_flags::NOALLOC,
                    "nopanic" => blaze_flags::NOPANIC,
                    "nonblocking" => blaze_flags::NONBLOCKING,
                    "hot_loop" => blaze_flags::HOT_LOOP,
                    "reflect" => blaze_flags::REFLECT,
                    "args" => blaze_flags::ARGS,
                    _ => blaze_flags::OTHER,
                } };
        }
        return metadata;
    }
    if token_text(file, name) != "repr" { return metadata; }
    if name + 3 >= end
        || parser::word_kind(file.raw_tokens[(name + 1) as usize]) != K::L_PAREN
        || parser::word_kind(file.raw_tokens[(end - 2) as usize]) != K::R_PAREN
    {
        metadata.repr.flags |= repr_flags::OTHER;
        return metadata;
    }
    let mut argument = name + 2;
    let mut depth = 0u32;
    for t in argument..end - 2 {
        let kind = parser::word_kind(file.raw_tokens[t as usize]);
        if kind.is_l_delimiter() {
            depth += 1;
        } else if kind.is_r_delimiter() {
            depth = depth.saturating_sub(1);
        } else if kind == K::COMMA && depth == 0 {
            repr_argument(file, argument, t, &mut metadata.repr);
            argument = t + 1;
        }
    }
    if argument < end - 2 { repr_argument(file, argument, end - 2, &mut metadata.repr); }
    metadata
}

fn repr_argument(file: &ZirFile, start: u32, end: u32, repr: &mut ReprMetadata) {
    if start == end { repr.flags |= repr_flags::OTHER; return; }
    let name = token_text(file, start);
    if name == "align" || name == "packed" {
        let value = if name == "packed" && end == start + 1 { Some(1) }
            else if end == start + 4 && token_text(file, start + 1) == "(" && token_text(file, start + 3) == ")" {
                repr_number(token_text(file, start + 2)).filter(|n| n.is_power_of_two())
            } else { None };
        if let Some(value) = value {
            let slot = if name == "align" { &mut repr.align } else { &mut repr.packed };
            if *slot != 0 && *slot != value { repr.flags |= repr_flags::OTHER; }
            *slot = (*slot).max(value);
        } else { repr.flags |= repr_flags::OTHER; }
        return;
    }
    repr.flags |= if end != start + 1 { repr_flags::OTHER } else { match name {
        "C" => repr_flags::C, "Rust" => repr_flags::RUST,
        "transparent" => repr_flags::TRANSPARENT, "simd" => repr_flags::SIMD,
        "soa" => repr_flags::SOA, "wire" => repr_flags::WIRE,
        "u8" => repr_flags::U8, "u16" => repr_flags::U16, "u32" => repr_flags::U32,
        "u64" => repr_flags::U64, "u128" => repr_flags::U128, "usize" => repr_flags::USIZE,
        "i8" => repr_flags::I8, "i16" => repr_flags::I16, "i32" => repr_flags::I32,
        "i64" => repr_flags::I64, "i128" => repr_flags::I128, "isize" => repr_flags::ISIZE,
        _ => repr_flags::OTHER,
    } };
}

fn repr_number(text: &str) -> Option<u32> {
    let (radix, digits) = if let Some(s) = text.strip_prefix("0x") { (16, s) }
        else if let Some(s) = text.strip_prefix("0o") { (8, s) }
        else if let Some(s) = text.strip_prefix("0b") { (2, s) }
        else { (10, text) };
    let mut value = 0u32;
    let mut any = false;
    for c in digits.chars().filter(|&c| c != '_') {
        value = value.checked_mul(radix)?.checked_add(c.to_digit(radix)?)?;
        any = true;
    }
    any.then_some(value)
}
