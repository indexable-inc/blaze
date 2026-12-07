#![blaze::spelling_table = "builtin attribute names and repr arguments read directly from tokens"]

use blaze_own::{AVec, Alloc, DropWith, cap::Vec};
use parser::{LexedStr, OutlineStep, Step, SyntaxKind as K, Tokens, TopEntryPoint};

use crate::record::opaque::{ENDS_IN_DOT, FLOAT_SPLIT, OpaqueEvent, PARSE_ERROR};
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
    stack: AVec<'a, Frame>,
    spans: AVec<'a, ItemSpan>,
    opaque_events: AVec<'a, u32>,
    pub(crate) surface: crate::file_items::OutlineScratch<'a>,
}

impl<'a> OutlineScratch<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            stack: AVec::new_in(alloc),
            spans: AVec::new_in(alloc),
            opaque_events: AVec::new_in(alloc),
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

pub(crate) fn parse(text: &str, edition: Edition, ext: Extensions, outline: bool)
    -> Result<ZirFile, ParseError> using alloc: Alloc<'_>
{
    parse_entry_in::<SideBySide, ByTokens>(text, edition, ext, TopEntryPoint::SourceFile,
        outline, outline, &mut OutlineScratch::new_in(alloc))
}

pub(crate) fn parse_entry_in<C: Compress, F: Feed>(
    text: &str, edition: Edition, ext: Extensions, entry: TopEntryPoint, outline: bool, recover: bool,
    scratch: &mut OutlineScratch<'_>,
) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
    if text.len() > u32::MAX as usize { return Err(ParseError::TooLarge); }
    let lexed = LexedStr::new(edition, text);
    if !recover && let Some((token, message)) = lexed.errors().next() {
        return Err(ParseError::Syntax { byte: lexed.text_start(token) as u32,
            message: parser::Message::Owned(message.into()) });
    }
    let mut file = ZirFile::empty(edition, ext);
    file.source_len = text.len() as u32;
    file.strings.extend_from_slice(text.as_bytes());
    // The string pool begins with the original source. Every token range points into it:
    // macros retain exact source spelling while normalized hashes read lexemes only.
    append_lexed_tokens(&mut file, &lexed);
    lower_tokens_in::<C, F>(file, entry, outline, recover, Some(&lexed), scratch)
}

pub(crate) fn append_lexed_tokens(file: &mut ZirFile, lexed: &LexedStr<'_>) using alloc: Alloc<'_> {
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
    file: ZirFile, entry: TopEntryPoint, outline: bool,
) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
    lower_tokens_in::<SideBySide, ByTokens>(
        file, entry, outline, entry == TopEntryPoint::MacroItems, None, &mut OutlineScratch::new_in(alloc),
    )
}

pub(crate) fn lower_tokens_in<C: Compress, F: Feed>(
    mut file: ZirFile, entry: TopEntryPoint, outline: bool, recover: bool,
    lexed: Option<&LexedStr<'_>>,
    scratch: &mut OutlineScratch<'_>,
) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
    file.line_starts.push(0);
    file.line_starts.extend_from_iter(file.strings[..file.source_len as usize].iter()
        .enumerate().filter_map(|(i, &b)| (b == b'\n').then_some((i + 1) as u32)));
    let token_count = file.raw_tokens.len();
    file.raw_tokens.extend_from_slice(&[Tokens::EOF_WORD; Tokens::PAD]);
    let (output, surface) = if matches!(entry, TopEntryPoint::SourceFile | TopEntryPoint::MacroItems) {
        let bodies = if outline { crate::Bodies::Skipped } else { crate::Bodies::Parsed };
        let (output, surface) = crate::file_items::project::<C, F>(&file, entry, bodies, lexed, &mut scratch.surface);
        (output, Some(surface))
    } else {
        // A direct expansion is one parser stream. A block sliced out of a source
        // or rendered item keeps the fragment boundaries of its enclosing parse.
        let fragments = file.rendered_expansion || file.token_contexts.is_empty();
        let tokens = Tokens::new(&file.raw_tokens, fragments).with_extensions(file.extensions);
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
    let mut at = 0u32;
    let mut current_item = NONE;
    let mut record_opaque = false;
    // BPT1 encodes a forest. Node zero is the first actual item, if any.
    let mut topology = crate::BpTreeBuilder::new_in(alloc);
    let result = (|| -> Result<(), ParseError> {
        for step in output.steps() {
            // Opaque macro/attribute roots stay one instruction. Remember their exact
            // inner parser events for body lowering, including composite tokens.
            if record_opaque
                && let OutlineStep::Step(event) = &step
                && stack.last().is_some_and(|frame| frame.opaque)
                && !(matches!(event, Step::Exit) && stack.last().is_some_and(|frame| frame.inst != NONE))
            {
                OpaqueEvent::push(opaque_events, event, file.raw_tokens.get(at as usize).copied());
            }
            match step {
                OutlineStep::Step(Step::Error { msg }) => {
                    if !recover {
                        return Err(ParseError::Syntax { byte: token_start(&file, at),
                            message: parser::Message::Owned(msg.into()) });
                    }
                    if !stack.last().is_some_and(|frame| frame.opaque) {
                        push_inst(&mut file, spans, ZirTag::Syntax, 0,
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
                        current_item = add_item(&mut file, item_kind, current_item, at);
                        debug_assert_eq!(node, current_item);
                        if previous_item != NONE {
                            file.item_flags[previous_item as usize] |= item_flags::HAS_INNER_ITEMS;
                        }
                    }
                    let start = file.tags.len() as u32;
                    if !suppressed && current_item != NONE && is_body(kind, parent, &file, at) {
                        set_body(&mut file, current_item, start, at);
                    }
                    let mut tag = tag(kind);
                    let mut opaque = suppressed || kind == K::MACRO_CALL
                        || (kind == K::TOKEN_TREE && matches!(parent, Some(K::MACRO_RULES | K::MACRO_DEF)));
                    if kind == K::ATTR && !suppressed {
                        let attr = attribute(&file, at);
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
                        push_inst(&mut file, spans, tag, 0, kind as u64,
                            RangeU32 { start: at, end: at }, current_item)
                    };
                    if kind == K::MACRO_CALL && !suppressed && current_item != NONE {
                        file.item_flags[current_item as usize] |= item_flags::HAS_MACRO_CALL;
                    }
                    stack.push(Frame {
                        kind, inst, token: at, item: current_item, previous_item, own_item, opaque,
                        macro_input: None,
                    });
                }
                OutlineStep::Step(Step::Exit) => {
                    let Some(frame) = stack.pop() else {
                        return Err(ParseError::BadExpansion("unbalanced parser events"));
                    };
                    if frame.kind == K::TOKEN_TREE
                        && let Some(parent) = stack.last_mut().filter(|p| p.kind == K::MACRO_CALL)
                    {
                        parent.macro_input = Some(RangeU32 { start: frame.token, end: at });
                    }
                    if frame.inst != NONE {
                        finish_node(&mut file, spans, &frame, stack, at, opaque_events);
                    }
                    if frame.own_item {
                        topology.close().map_err(|_| ParseError::BadExpansion("unbalanced item events"))?;
                        finish_item(&mut file, frame.item, at);
                        current_item = frame.previous_item;
                    }
                }
                OutlineStep::Step(Step::Token { kind, n_input_tokens }) => {
                    let end = at + n_input_tokens as u32;
                    if !stack.last().is_some_and(|f| f.opaque) {
                        if let Some(frame) = stack.last() {
                            let modifier = match (frame.kind, kind) {
                                (K::CLOSURE_EXPR | K::BLOCK_EXPR, K::MOVE_KW) => flags::MOVE,
                                (K::FN | K::BLOCK_EXPR | K::TRAIT | K::IMPL | K::EXTERN_BLOCK | K::STATIC, K::UNSAFE_KW) => flags::UNSAFE,
                                (K::FN | K::CLOSURE_EXPR | K::BLOCK_EXPR | K::CONST, K::CONST_KW) => flags::CONST,
                                (K::FN | K::CLOSURE_EXPR | K::BLOCK_EXPR, K::ASYNC_KW) => flags::ASYNC,
                                _ => 0,
                            };
                            file.flags[frame.inst as usize] |= modifier;
                            if frame.kind == K::VISIBILITY && kind == K::PUB_KW
                                && let [.., item, _] = stack.as_slice()
                                && item.own_item
                            {
                                file.flags[item.inst as usize] |= flags::PUBLIC;
                            }
                        }
                        if kind == K::EQ && stack.last().is_some_and(|f| matches!(f.kind, K::CONST | K::STATIC)) {
                            let inst = file.tags.len() as u32;
                            set_body(&mut file, current_item, inst, at);
                        }
                        if kind == K::EQ && stack.last().is_some_and(|f| f.kind == K::TRAIT && f.own_item) {
                            file.item_kind[current_item as usize] = ItemKind::TraitAlias as u8;
                        }
                        push_inst(&mut file, spans, ZirTag::Token, flags::TOKEN, kind as u64,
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
                            OpaqueEvent::push(opaque_events, &Step::Enter { kind }, None);
                            for t in at..end {
                                let raw = file.raw_tokens[t as usize];
                                let token = Step::Token { kind: parser::word_kind(raw), n_input_tokens: 1 };
                                OpaqueEvent::push(opaque_events, &token, Some(raw));
                            }
                            OpaqueEvent::push(opaque_events, &Step::Exit, None);
                        }
                        at = end;
                        continue;
                    }
                    let start = file.tags.len() as u32;
                    set_body(&mut file, current_item, start, at);
                    if current_item != NONE {
                        file.item_flags[current_item as usize] |= item_flags::LAZY_BODY;
                        // The outline deliberately has no body syntax. Conservative flags are
                        // derived from raw tokens, never from name resolution or cfg evaluation.
                        for t in at..end {
                            match parser::word_kind(file.raw_tokens[t as usize]) {
                                K::FN_KW | K::STRUCT_KW | K::ENUM_KW | K::IMPL_KW | K::MOD_KW |
                                K::TRAIT_KW | K::CONST_KW | K::STATIC_KW | K::TYPE_KW =>
                                    file.item_flags[current_item as usize] |= item_flags::HAS_INNER_ITEMS,
                                K::BANG => file.item_flags[current_item as usize] |= item_flags::HAS_MACRO_CALL,
                                _ => (),
                            }
                        }
                    }
                    let lazy = push_inst(&mut file, spans, ZirTag::LazyBody, 0, kind as u64,
                        RangeU32 { start: at, end }, current_item);
                    // Raw token rows make AIR/token lint traversal useful before a body is
                    // requested. No expression syntax is parsed, and no placeholder semantics
                    // are invented. The deferred body is visibly marked by LazyBody.
                    for t in at..end {
                        let kind = parser::word_kind(file.raw_tokens[t as usize]);
                        push_inst(&mut file, spans, ZirTag::Token, flags::TOKEN,
                            kind as u64,
                            RangeU32 { start: t, end: t + 1 }, current_item);
                    }
                    file.data[lazy as usize] |= ((file.tags.len() as u64 - lazy as u64) << 32);
                    if current_item != NONE {
                        file.item_body_range[current_item as usize].end = file.tags.len() as u32;
                    }
                    at = end;
                }
                OutlineStep::Step(Step::FloatSplit { ends_in_dot }) => {
                    // The parser consumes one lexical float for x.0.1. Preserve it exactly
                    // once; FIELD_EXPR rows retain its structural interpretation.
                    if !stack.last().is_some_and(|f| f.opaque) {
                        push_inst(&mut file, spans, ZirTag::Token, flags::TOKEN,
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
                            finish_node(&mut file, spans, &frame, stack, at, opaque_events);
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
        Ok(())
    })();
    if let Err(error) = result {
        file.drop_with(alloc);
        return Err(error);
    }
    // Rendered expansions hand the projected rows from this scratch directly to their
    // consumer. Persisting a second copy of those same rows would do no work for that path.
    if let Some(surface) = surface && !file.rendered_expansion {
        let text = core::str::from_utf8(&file.strings[..file.source_len as usize]).expect("source UTF-8");
        let id = blaze_ids::ContentId::of(crate::FILE_ITEMS_DOMAIN, text.as_bytes());
        let encoded = match surface.to_file_items(text, id, alloc) {
            Ok(encoded) => encoded,
            Err(error) => {
                file.drop_with(alloc);
                return Err(ParseError::Surface(error));
            }
        };
        file.surface_digest = surface.surface().0;
        file.surface_names.extend_from_iter((0..surface.len()).map(|index| {
            surface.names_digest(blaze_surface::ItemIndex(index as u32)).0
        }));
        match blaze_surface::OwnedFileItems::copy_from(&encoded) {
            Ok(encoded) => file.surface_record = Some(encoded),
            Err(error) => {
                file.drop_with(alloc);
                return Err(ParseError::SurfaceRecord(error));
            }
        }
    }
    finish_spans(&mut file, spans);
    finish_hashes(&mut file);
    Ok(file)
}

fn token_start(file: &ZirFile, token: u32) -> u32 {
    file.token_ranges.get(token as usize).map_or(file.source_len, |r| r.start)
}
fn token_end(file: &ZirFile, token: u32) -> u32 {
    if token == 0 { 0 } else { file.token_ranges[(token - 1) as usize].end }
}
fn token_text(file: &ZirFile, token: u32) -> &str {
    let range = file.token_ranges[token as usize];
    // Source was validated before the lexer supplied UTF-8 token boundaries.
    core::str::from_utf8(&file.strings[range.as_range()]).expect("lexer UTF-8 boundary")
}

fn push_inst(file: &mut ZirFile, spans: &mut AVec<'_, ItemSpan>, tag: ZirTag, flag: u8,
    data: u64, tokens: RangeU32, item: u32) -> u32 using alloc: Alloc<'_> {
    let inst = file.tags.len() as u32;
    file.tags.push(tag as u8); file.flags.push(flag); file.data.push(data);
    file.inst_tokens.push(tokens); file.inst_item.push(item);
    spans.push(ItemSpan { lo: token_start(file, tokens.start),
        hi: if tokens.is_empty() { token_start(file, tokens.start) } else { token_end(file, tokens.end) } });
    inst
}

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
        let delim_token = (input.start..input.end).find(|&t| parser::word_kind(file.raw_tokens[t as usize]).is_l_delimiter());
        let parent = parents.last().map(|f| f.kind);
        let (place, context_token) = if frame.kind == K::ATTR {
            let name = delim_token.map_or(frame.token, |open| open + 1);
            let place = if name < at && token_text(file, name) == "derive" && !qualified_attribute(file, name) {
                MacroPlace::Derive
            } else {
                MacroPlace::Attribute
            };
            (place, name)
        } else {
            let place = match parent {
                Some(K::MACRO_TYPE) => MacroPlace::Type,
                Some(K::MACRO_PAT) => MacroPlace::Pattern,
                Some(K::MACRO_EXPR) => MacroPlace::Expression,
                Some(K::EXPR_STMT | K::STMT_LIST) => MacroPlace::Statement,
                _ => MacroPlace::Item,
            };
            (place, frame.token)
        };
        let delim = delim_token.map_or(0, |t| match parser::word_kind(file.raw_tokens[t as usize]) {
            K::L_PAREN => 1, K::L_BRACK => 2, K::L_CURLY => 3, _ => 0,
        });
        let extra = file.extra.len() as u32;
        let ctx = file.view().token_context(context_token)
            .and_then(blaze_tokens::Ctx::node)
            .unwrap_or(NONE);
        file.extra.extend_from_slice(&[frame.inst, place as u32, delim as u32,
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
        let r = file.token_ranges[frame.token as usize];
        file.extra[ptr] = r.start; file.extra[ptr + 1] = r.len();
    }
}

fn finish_spans(file: &mut ZirFile, spans: &[ItemSpan]) using alloc: Alloc<'_> {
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

/// Hash normalized token grammar, not absolute instruction/string/pool indices. Binding
/// references are lexical spellings here; the structural rows carry lexical scope. Resolution
/// and alpha-renaming are later semantic work and never inputs to per-file lowering.
fn digest(file: &ZirFile, range: RangeU32, context_key: &[u8; 32]) -> [u8; 32] {
    let mut h = blaze_blake3::Hasher::new_from_context_key(context_key);
    h.update(&[file.edition as u8, file.extensions.bits()]);
    for t in range.start..range.end {
        let word = file.raw_tokens[t as usize];
        let text = token_text(file, t);
        if !file.token_contexts.is_empty() {
            // Expansion input can mix editions. Its parser words carry their own
            // contextual kinds and spacing independently of the presentation pool.
            h.update(&word.to_le_bytes());
            h.update(&(text.len() as u32).to_le_bytes());
            h.update(text.as_bytes());
            continue;
        }
        let kind = parser::word_kind(word);
        // Whitespace-sensitive token joining is normalized to the parser's actual meaning:
        // only punctuation/lifetimes can be joint. A token at an item boundary is not joined
        // to an unrelated sibling even when source bytes happen to touch.
        let joint = t + 1 < range.end
            && file.token_ranges[t as usize].end == file.token_ranges[(t + 1) as usize].start
            && parser::token_key::joined(kind, parser::word_kind(file.raw_tokens[(t + 1) as usize]));
        h.update(&(kind as u16).to_le_bytes());
        h.update(&(text.len() as u32).to_le_bytes());
        h.update(text.as_bytes()); h.update(&[joint as u8]);
    }
    h.finalize()
}

fn finish_hashes(file: &mut ZirFile) using alloc: Alloc<'_> {
    let (signature_domain, body_domain) = if file.token_contexts.is_empty() {
        ("blaze ZIR normalized signature 1", "blaze ZIR normalized body 1")
    } else {
        ("blaze ZIR normalized expansion signature 1", "blaze ZIR normalized expansion body 1")
    };
    let signature_key = blaze_blake3::context_key(signature_domain);
    let body_key = blaze_blake3::context_key(body_domain);
    for i in 0..file.item_count() {
        let signature = file.item_sig_tokens[i];
        let all = file.item_tokens[i];
        let sig_hash = digest(file, signature, &signature_key);
        let body_hash = digest(file, RangeU32 { start: signature.end, end: all.end },
            &body_key);
        file.item_sig_hash.push(sig_hash);
        file.item_body_hash.push(body_hash);
    }
    // Sort only a scratch permutation, never the source-ordered directory. Counts depend on
    // equal siblings, not the order or number of unrelated items before them. O(n log n).
    let mut order = Vec::with_capacity(file.item_count());
    order.extend_from_iter(0..file.item_count());
    order.sort_unstable_by(|&a, &b| sibling_key(file, a).cmp(&sibling_key(file, b)).then(a.cmp(&b)));
    let mut previous = None;
    let mut count = 0;
    for &i in order.iter() {
        if previous.is_some_and(|p| sibling_key(file, p) == sibling_key(file, i)) { count += 1; } else { count = 0; }
        file.item_disambig[i] = count;
        previous = Some(i);
    }
    order.drop_with(alloc);
}

fn sibling_key(file: &ZirFile, i: usize) -> (u32, u8, &str, [u8; 32]) {
    let name = file.item_name_text(i);
    (file.item_parent[i], file.item_kind[i], name,
        if name.is_empty() { file.item_sig_hash[i] } else { [0; 32] })
}

pub(crate) fn item_kind(kind: K, parent: Option<K>) -> Option<ItemKind> {
    Some(match kind {
        K::FN => ItemKind::Fn, K::STRUCT => ItemKind::Struct, K::ENUM => ItemKind::Enum,
        K::UNION => ItemKind::Union, K::TRAIT => ItemKind::Trait, K::IMPL => ItemKind::Impl,
        K::MODULE => ItemKind::Mod, K::USE => ItemKind::Use, K::CONST => ItemKind::Const,
        K::STATIC => ItemKind::Static, K::TYPE_ALIAS => ItemKind::Type,
        K::MACRO_DEF => ItemKind::MacroDef, K::MACRO_RULES => ItemKind::MacroRules,
        K::MACRO_CALL if matches!(parent, Some(K::SOURCE_FILE | K::ITEM_LIST | K::ASSOC_ITEM_LIST | K::EXTERN_ITEM_LIST | K::MACRO_ITEMS)) => ItemKind::MacroCall,
        K::EXTERN_BLOCK => ItemKind::ExternBlock, K::EXTERN_CRATE => ItemKind::ExternCrate,
        K::MACHINE_DEF => ItemKind::Machine,
        K::VARIANT => ItemKind::Variant, K::RECORD_FIELD | K::TUPLE_FIELD => ItemKind::Field,
        _ => return None,
    })
}

fn is_body(kind: K, parent: Option<K>, file: &ZirFile, at: u32) -> bool {
    matches!((kind, parent), (K::BLOCK_EXPR, Some(K::FN)) |
        (K::ITEM_LIST, Some(K::MODULE)) | (K::ASSOC_ITEM_LIST, Some(K::TRAIT | K::IMPL)) |
        (K::EXTERN_ITEM_LIST, Some(K::EXTERN_BLOCK)) |
        (K::TOKEN_TREE, Some(K::MACRO_RULES)))
        || (kind == K::TOKEN_TREE && parent == Some(K::MACRO_DEF)
            && file.raw_tokens.get(at as usize).is_some_and(|&word| parser::word_kind(word) == K::L_CURLY))
}

fn tag(kind: K) -> ZirTag {
    match kind {
        K::FN => ZirTag::FnSig, K::STRUCT | K::ENUM | K::UNION => ZirTag::AdtSig,
        K::TRAIT => ZirTag::TraitSig, K::IMPL => ZirTag::ImplHead,
        K::MODULE => ZirTag::Mod, K::USE => ZirTag::Use,
        K::MACRO_CALL => ZirTag::MacroCall, K::ATTR => ZirTag::Attr,
        K::BLOCK_EXPR => ZirTag::Block, K::MATCH_ARM => ZirTag::MatchArm,
        K::MATCH_GUARD => ZirTag::MatchGuard,
        K::CLOSURE_EXPR => ZirTag::Closure, K::USING_CLAUSE => ZirTag::UsingClause,
        K::REFINED_TYPE | K::PATTERN_TYPE => ZirTag::Refine, K::MACHINE_DEF => ZirTag::Machine,
        K::IDENT_PAT | K::LET_STMT | K::LET_EXPR => ZirTag::Bind, K::NAME | K::NAME_REF => ZirTag::Name,
        K::LITERAL => ZirTag::Literal, K::CALL_EXPR => ZirTag::Call,
        K::METHOD_CALL_EXPR => ZirTag::MethodCall, K::SELF_PARAM => ZirTag::Receiver,
        K::BIN_EXPR => ZirTag::Binary, K::PREFIX_EXPR => ZirTag::Unary,
        K::RETURN_EXPR => ZirTag::Return, K::IF_EXPR => ZirTag::If,
        K::LOOP_EXPR | K::WHILE_EXPR | K::FOR_EXPR => ZirTag::Loop, K::MATCH_EXPR => ZirTag::Match,
        K::REF_EXPR => ZirTag::Borrow, K::FIELD_EXPR => ZirTag::Field,
        K::INDEX_EXPR => ZirTag::Index, K::AWAIT_EXPR => ZirTag::Await,
        K::ARRAY_EXPR | K::ARRAY_TYPE => ZirTag::Array, K::SLICE_TYPE => ZirTag::Slice,
        K::TUPLE_EXPR | K::TUPLE_TYPE => ZirTag::Tuple,
        K::RECORD_EXPR => ZirTag::Record, K::RECORD_EXPR_FIELD => ZirTag::RecordField,
        K::RECORD_PAT_FIELD => ZirTag::PatternField,
        K::RANGE_EXPR => ZirTag::Range, K::TRY_EXPR => ZirTag::Try,
        K::PTR_TYPE => ZirTag::PointerType, K::CAST_EXPR => ZirTag::Cast,
        K::WITH_EXPR | K::USING_PARAM => ZirTag::Capability,
        K::GENERIC_PARAM_LIST | K::GENERIC_ARG_LIST => ZirTag::Generic,
        K::WHERE_CLAUSE => ZirTag::Where,
        K::TUPLE_PAT | K::TUPLE_STRUCT_PAT | K::RECORD_PAT | K::SLICE_PAT | K::OR_PAT |
        K::REF_PAT | K::WILDCARD_PAT | K::REST_PAT | K::PATH_PAT | K::RANGE_PAT |
        K::LITERAL_PAT | K::PAREN_PAT => ZirTag::Pattern,
        K::CONST | K::STATIC | K::TYPE_ALIAS | K::EXTERN_BLOCK | K::EXTERN_CRATE |
        K::MACRO_DEF | K::MACRO_RULES | K::VARIANT | K::RECORD_FIELD | K::TUPLE_FIELD => ZirTag::Item,
        _ => ZirTag::Syntax,
    }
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
        "target_feature" | "track_caller" | "feature" | "no_std" | "no_main" |
        "recursion_limit" | "type_length_limit" => (ZirTag::Attr, 0),
        _ => (ZirTag::MacroCall, item_flags::HAS_NON_INERT_ATTR | item_flags::HAS_MACRO_CALL),
    }
}

fn qualified_attribute(file: &ZirFile, name: u32) -> bool {
    file.raw_tokens.get(name as usize + 2).is_some()
        && token_text(file, name + 1) == ":" && token_text(file, name + 2) == ":"
}

/// Interpret only the attribute's own path and top-level repr arguments. Tokens
/// inside cfg_attr, other argument lists, fields and bodies never supply hints.
fn attribute_metadata(file: &ZirFile, start: u32, end: u32, mut metadata: ItemMetadata) -> ItemMetadata {
    let mut name = start + 1; // '#'
    if name < end && token_text(file, name) == "!" { name += 1; }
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
    if name + 3 >= end || token_text(file, name + 1) != "(" || token_text(file, end - 2) != ")" {
        metadata.repr.flags |= repr_flags::OTHER;
        return metadata;
    }
    let mut argument = name + 2;
    let mut depth = 0u32;
    for t in argument..end - 2 {
        match parser::word_kind(file.raw_tokens[t as usize]) {
            K::L_PAREN | K::L_BRACK | K::L_CURLY => depth += 1,
            K::R_PAREN | K::R_BRACK | K::R_CURLY => depth = depth.saturating_sub(1),
            K::COMMA if depth == 0 => {
                repr_argument(file, argument, t, &mut metadata.repr);
                argument = t + 1;
            }
            _ => (),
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
