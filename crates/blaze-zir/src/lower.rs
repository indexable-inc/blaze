#![blaze::spelling_table = "builtin attribute names read directly from tokens"]

use crate::syntax::wide;
use blaze_memchr::simd::for_each_newline;
use blaze_own::{Alloc, DropWith, cap::Vec};
use parser::{LexedStr, OutlineStep, Step, SyntaxKind as K, Tokens, TopEntryPoint};

use crate::record::opaque::{ENDS_IN_DOT, FLOAT_SPLIT, OpaqueEvent, PARSE_ERROR};
use crate::scratch::{Guarded, vector};
use crate::{
    ByTokens, Compress, Edition, Extensions, Feed, ItemKind, ItemMetadata, ItemSpan, MacroPlace, NONE,
    ParseError, RangeU32, SideBySide, ZirFile, ZirTag, blaze_flags, repr_flags,
    inst_flags as flags, item_flags as item_flags,
};

const INVALID_ROW: ParseError = ParseError::BadExpansion("invalid lowering column index");

impl ParseError {
    pub(super) fn size_limit(_: core::num::TryFromIntError) -> Self {
        Self::TooLarge
    }

    pub(super) fn allocation(error: blaze_own::AllocFailure) -> Self {
        match error {
            blaze_own::AllocFailure::CapacityOverflow { .. } => Self::TooLarge,
            blaze_own::AllocFailure::Refused { .. } => Self::BadExpansion("allocator refused ZIR storage"),
        }
    }

    pub(super) fn refused<T: Copy>(error: blaze_own::Refused<T>) -> Self {
        Self::allocation(error.why)
    }

    pub(super) fn topology(error: crate::BpTreeError) -> Self {
        match error {
            crate::BpTreeError::TooManyNodes => Self::TooLarge,
            crate::BpTreeError::Unbalanced => Self::BadExpansion("unbalanced item events"),
            crate::BpTreeError::InvalidEncoding => Self::BadExpansion("invalid item topology"),
        }
    }

    pub(super) fn record(error: crate::ZirRecordError) -> Self {
        match error {
            crate::ZirRecordError::Format(error) => Self::SurfaceRecord(error),
            crate::ZirRecordError::Invalid(detail) => Self::BadExpansion(detail),
        }
    }
}

// The grammar limits recursive descent separately. Iterative constructs such
// as token trees and postfix chains can still leave many parser nodes open.
pub(crate) const MAX_OPEN_NODES: usize = 65_536;

pub(crate) fn fn_modifier_flag(q: parser::FnQualifier) -> u8 {
    use parser::FnQualifier;
    match q {
        FnQualifier::Unsafe => flags::UNSAFE,
        FnQualifier::Comptime => flags::COMPTIME,
        FnQualifier::Pure => flags::PURE,
        FnQualifier::Const => flags::CONST,
        FnQualifier::Async => flags::ASYNC,
        FnQualifier::Default | FnQualifier::Final | FnQualifier::Safe | FnQualifier::Gen
        | FnQualifier::Extern | FnQualifier::Proof | FnQualifier::Spec | FnQualifier::Ghost => 0,
    }
}

fn offset(n: usize) -> Result<u32, ParseError> {
    u32::try_from(n).map_err(ParseError::size_limit)
}

fn source_text(file: &ZirFile) -> Result<&str, ParseError> {
    let bytes = file.strings.get(..wide(file.source_len)).ok_or(INVALID_ROW)?;
    core::str::from_utf8(bytes).map_err(ParseError::Utf8)
}

#[derive(Clone, Copy)]
struct Frame {
    kind: K,
    inst: u32,
    token: u32,
    item: u32,
    previous_item: u32,
    own_item: bool,
    opaque: bool,
    in_fn_header: bool,
    macro_input: Option<RangeU32>,
}

/// The typed grammar already delimits USING_PARAM at commas and the closing
/// parenthesis. Recognize only a single bare binding there, preserving all
/// original tokens and source coordinates, including the contextual name `in`.
pub(crate) fn shorthand_param(words: &[u32], clause: u32, start: u32, end: u32) -> bool {
    let kind = |at| words.get(wide(at)).copied().map(parser::word_kind);
    clause.checked_add(1).is_some_and(|open| open < start && kind(open) == Some(K::L_PAREN))
        && start.checked_add(1) == Some(end)
        && matches!(kind(start), Some(K::IDENT | K::IN_KW))
        && matches!(kind(end), Some(K::COMMA | K::R_PAREN))
}

/// Source lowering, direct signature/body parsing and macro replay must see
/// the same events. The parser currently requires an explicit type. Recognize
/// its complete recovery sequence for a parenthesized shorthand binding,
/// leaving every other diagnostic and all token coordinates untouched.
pub(crate) struct BindingStream {
    at: usize,
    depth: usize,
    // PARSER_DEPTH_LIMIT bounds nested clauses. Iterative postfix chains can
    // still put a clause at an arbitrarily large event depth.
    clause_depths: [usize; 256],
    clause_paren: [u64; 4],
    clause_len: usize,
    pending: BindingStep,
}

impl Default for BindingStream {
    fn default() -> Self {
        Self {
            at: 0,
            depth: 0,
            clause_depths: [0; 256],
            clause_paren: [0; 4],
            clause_len: 0,
            pending: BindingStep::default(),
        }
    }
}

#[derive(Default)]
enum BindingStep {
    #[default]
    Parser,
    Name,
    Ident,
    Exit,
}

impl BindingStream {
    fn current_clause_parenthesized(&self) -> bool {
        let Some(top) = self.clause_len.checked_sub(1) else { return false };
        self.clause_depths.get(top) == Some(&(self.depth - 1))
            && self.clause_paren.get(top / 64)
                .is_some_and(|&word| word & (1u64 << (top % 64)) != 0)
    }

    pub(crate) fn next<'a>(&mut self, output: &'a parser::Output) -> Option<OutlineStep<'a>> {
        match self.pending {
            BindingStep::Name => {
                self.pending = BindingStep::Ident;
                return Some(OutlineStep::Step(Step::Enter { kind: K::NAME }));
            }
            BindingStep::Ident => {
                self.pending = BindingStep::Exit;
                return Some(OutlineStep::Step(Step::Token { kind: K::IDENT, n_input_tokens: 1 }));
            }
            BindingStep::Exit => {
                self.pending = BindingStep::Parser;
                return Some(OutlineStep::Step(Step::Exit));
            }
            BindingStep::Parser => {}
        }
        let (step, next) = output.step(self.at)?;
        self.at = next;
        match &step {
            OutlineStep::Step(Step::Enter { kind }) => {
                self.depth += 1;
                if *kind == K::USING_CLAUSE {
                    if let (Some(depth), Some(paren)) = (
                        self.clause_depths.get_mut(self.clause_len),
                        self.clause_paren.get_mut(self.clause_len / 64),
                    ) {
                        *depth = self.depth;
                        let mask = 1u64 << (self.clause_len % 64);
                        if parenthesized_clause(output, next) {
                            *paren |= mask;
                        } else {
                            *paren &= !mask;
                        }
                        self.clause_len += 1;
                    }
                } else if *kind == K::USING_PARAM && self.current_clause_parenthesized() {
                    if let Some(exit) = shorthand_exit(output, next) {
                        self.at = exit;
                        self.pending = BindingStep::Name;
                    }
                }
                return Some(step);
            }
            OutlineStep::Step(Step::Exit) => {
                self.depth = self.depth.saturating_sub(1);
            }
            OutlineStep::Step(Step::FloatSplit { ends_in_dot }) => {
                self.depth = self.depth.saturating_sub(if *ends_in_dot { 1 } else { 2 });
            }
            OutlineStep::Step(Step::Token { .. } | Step::Error { .. }) | OutlineStep::Lazy { .. } => {
                return Some(step);
            }
        }
        while let Some(top) = self.clause_len.checked_sub(1) {
            if self.clause_depths.get(top).is_some_and(|&d| d > self.depth) {
                self.clause_len = top;
            } else {
                break;
            }
        }
        Some(step)
    }
}

fn parenthesized_clause(output: &parser::Output, next: usize) -> bool {
    output.step(next).and_then(|(_, after)| output.step(after))
        .is_some_and(|(open, _)| matches!(open, OutlineStep::Step(Step::Token { kind: K::L_PAREN, .. })))
}

fn shorthand_exit(output: &parser::Output, mut at: usize) -> Option<usize> {
    let mut take = || {
        let (OutlineStep::Step(step), next) = output.step(at)? else { return None };
        at = next;
        Some(step)
    };
    let Step::Enter { kind } = take()? else { return None };
    if kind == K::NAME {
        if take()? != (Step::Token { kind: K::IDENT, n_input_tokens: 1 }) { return None; }
    } else if kind != K::ERROR || take()? != (Step::Error { msg: "expected a name" })
        || take()? != (Step::Token { kind: K::IN_KW, n_input_tokens: 1 })
    {
        return None;
    }
    if take()? != Step::Exit || take()? != (Step::Error { msg: "expected `:`" })
        || take()? != (Step::Error { msg: "expected type" }) { return None; }
    let (OutlineStep::Step(Step::Exit), after) = output.step(at)? else { return None };
    matches!(output.step(after)?.0, OutlineStep::Step(Step::Token { kind: K::COMMA | K::R_PAREN, .. }))
        .then_some(at)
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

/// Return ownership only once every requested column has been filled.
pub(crate) fn fill_file(
    #[blaze::consumes] file: ZirFile, fill: impl FnOnce(&mut ZirFile) -> Result<(), ParseError>,
) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
    let mut file = crate::scratch::guard(file, alloc);
    fill(&mut file)?;
    Ok(file.into_inner())
}

pub(crate) fn parse_entry_in<C: Compress, F: Feed>(
    text: &str, edition: Edition, ext: Extensions, verification: parser::VerificationEnabled,
    entry: TopEntryPoint, outline: bool, recover: bool,
    scratch: &mut OutlineScratch<'_>,
) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
    let source_len = offset(text.len())?;
    let lexed = LexedStr::new(edition, text);
    if !recover {
        if let Some((token, message)) = lexed.errors().next() {
            return Err(ParseError::Syntax { byte: offset(lexed.text_start(token))?,
                message: parser::Message::Owned(message.into()) });
        }
    }
    let file = fill_file(ZirFile::empty(edition, ext), |file| {
        file.verification = verification;
        file.source_len = source_len;
        // Keep original spellings at the start of the pool for macro token ranges.
        file.strings.try_extend_from_slice(text.as_bytes()).map_err(ParseError::allocation)?;
        append_lexed_tokens(file, &lexed)
    })?;
    lower_tokens_in::<C, F>(file, entry, outline, recover, Some(&lexed), false, scratch)
}

pub(crate) fn append_lexed_tokens(
    file: &mut ZirFile, lexed: &LexedStr<'_>,
) -> Result<(), ParseError> using alloc: Alloc<'_> {
    // Upper bound on non-trivia tokens (+ 4 EOF pad words for parsing): avoids interleaved
    // bump-arena doubling reallocations on `raw_tokens` and `token_ranges`.
    let est = lexed.len();
    file.raw_tokens.try_reserve(est.saturating_add(Tokens::PAD)).map_err(ParseError::allocation)?;
    file.token_ranges.try_reserve(est).map_err(ParseError::allocation)?;
    lexed.each_input_token(file.edition, &mut parser::Joiner::new(), |word, range, joint| {
        // LexedStr guarantees every endpoint fits in its u32 source coordinate space.
        let (Ok(start), Ok(end)) = (u32::try_from(range.start), u32::try_from(range.end)) else {
            // Preserve column alignment and let the checked range walk reject this row.
            file.raw_tokens.push(word);
            file.token_ranges.push(RangeU32 { start: NONE, end: 0 });
            return;
        };
        if joint {
            if let Some(last) = file.raw_tokens.last_mut() { *last |= parser::JOINT; }
        }
        file.raw_tokens.push(word);
        file.token_ranges.push(RangeU32 { start, end });
    });
    Ok(())
}

/// Lower a slab holding spellings and parser words, before any parser events are consumed.
pub(crate) fn lower_tokens(
    #[blaze::consumes] file: ZirFile, entry: TopEntryPoint, in_comptime: bool,
) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
    lower_tokens_in::<SideBySide, ByTokens>(
        file, entry, false, entry == TopEntryPoint::MacroItems, None, in_comptime, &mut OutlineScratch::new_in(alloc),
    )
}

pub(crate) fn lower_tokens_in<C: Compress, F: Feed>(
    #[blaze::consumes] file: ZirFile, entry: TopEntryPoint, outline: bool, recover: bool,
    lexed: Option<&LexedStr<'_>>,
    in_comptime: bool,
    scratch: &mut OutlineScratch<'_>,
) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
    fill_file(file, |file| {
        lower_columns::<C, F>(file, entry, outline, recover, lexed, in_comptime, scratch)
    })
}

fn lower_columns<C: Compress, F: Feed>(
    file: &mut ZirFile, entry: TopEntryPoint, outline: bool, recover: bool,
    lexed: Option<&LexedStr<'_>>,
    in_comptime: bool,
    scratch: &mut OutlineScratch<'_>,
) -> Result<(), ParseError> using alloc: Alloc<'_> {
    let token_count = file.raw_tokens.len();
    let token_limit = offset(token_count)?;
    if token_count != file.token_ranges.len() {
        return Err(ParseError::BadExpansion("inconsistent token columns"));
    }
    if file.raw_tokens.iter().any(|&word| !crate::body::valid_word(word) || parser::word_kind(word).is_trivia()) {
        return Err(ParseError::BadExpansion("invalid parser token word"));
    }
    let text = source_text(file)?;
    if file.token_ranges.iter().any(|range| text.get(range.as_range()).is_none()) {
        return Err(ParseError::BadExpansion("invalid token byte range"));
    }
    let verification = if !file.verification.is_enabled()
        && (file.rendered_expansion || entry == TopEntryPoint::MacroItems)
    {
        crate::detect_verification_enabled(text)
    } else {
        file.verification
    };
    file.verification = verification;
    let source = file.strings.get(..wide(file.source_len)).ok_or(INVALID_ROW)?;
    let line_starts = &mut file.line_starts;
    line_starts.try_reserve((source.len() / 32).max(16)).map_err(ParseError::allocation)?;
    line_starts.push(0);
    let mut lines: Result<(), ParseError> = Ok(());
    for_each_newline(source, |newline| {
        match offset(newline.saturating_add(1)) {
            Ok(start) => {
                if lines.is_ok() {
                    lines = line_starts.try_push(start).map_err(ParseError::refused);
                }
            }
            Err(err) => lines = Err(err),
        }
    });
    lines?;
    let advance = |at: u32, count: u32| {
        at.checked_add(count).filter(|&end| end <= token_limit)
            .ok_or(ParseError::BadExpansion("parser event exceeds token stream"))
    };
    file.raw_tokens.try_extend_from_slice(&[Tokens::EOF_WORD; Tokens::PAD]).map_err(ParseError::allocation)?;
    let (output, surface) = if matches!(entry, TopEntryPoint::SourceFile | TopEntryPoint::MacroItems) {
        let bodies = if outline { crate::Bodies::Skipped } else { crate::Bodies::Parsed };
        let (output, surface) = crate::file_items::project::<C, F>(file, entry, bodies, lexed, &mut scratch.surface);
        (output, Some(surface))
    } else {
        // A direct expansion is one parser stream. A block sliced out of a source
        // or rendered item keeps the fragment boundaries of its enclosing parse.
        let fragments = file.rendered_expansion || file.token_contexts.is_empty();
        let mut adapted = crate::scratch::vector::<u32>(scratch.spans.alloc());
        let tokens = crate::syntax::metatype_tokens(
            Tokens::new(&file.raw_tokens, fragments), &file.raw_tokens, fragments,
            file.extensions, in_comptime, &mut adapted,
        ).with_verification(file.verification);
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
    file.tags.try_reserve(est_insts).map_err(ParseError::allocation)?;
    file.flags.try_reserve(est_insts).map_err(ParseError::allocation)?;
    file.data.try_reserve(est_insts).map_err(ParseError::allocation)?;
    file.inst_tokens.try_reserve(est_insts).map_err(ParseError::allocation)?;
    file.inst_item.try_reserve(est_insts).map_err(ParseError::allocation)?;
    // Scratch can be reused with a different output allocator.
    let scratch_alloc = spans.alloc();
    let reserved = with alloc = scratch_alloc { spans.try_reserve(est_insts) };
    reserved.map_err(ParseError::allocation)?;
    let mut at = 0u32;
    let mut current_item = NONE;
    let mut record_opaque = false;
    // BPT1 encodes a forest. Node zero is the first actual item, if any.
    let mut topology = crate::BpTreeBuilder::new();
    {
        let mut steps = BindingStream::default();
        while let Some(step) = steps.next(&output) {
            // Opaque macro/attribute roots stay one instruction. Remember their exact
            // inner parser events for body lowering, including composite tokens.
            if record_opaque && stack.last().is_some_and(|frame| frame.opaque) {
                if let OutlineStep::Step(event) = &step {
                    let root_exit = matches!(event, Step::Exit) && stack.last().is_some_and(|frame| frame.inst != NONE);
                    if !root_exit {
                        with alloc = scratch_alloc {
                            OpaqueEvent::push(opaque_events, event, file.raw_tokens.get(wide(at)).copied()).map_err(ParseError::allocation)?;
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
                            u64::from(u16::from(K::ERROR)) | (1 << 32) | PARSE_ERROR,
                            RangeU32 { start: at, end: at }, current_item)?;
                    }
                }
                OutlineStep::Step(Step::Enter { kind }) => {
                    if stack.len() >= MAX_OPEN_NODES {
                        return Err(ParseError::TooLarge);
                    }
                    let suppressed = stack.last().is_some_and(|p| p.opaque);
                    let parent = stack.last().map(|p| p.kind);
                    let own_kind = if suppressed { None } else { item_kind(kind, parent) };
                    let previous_item = current_item;
                    let own_item = own_kind.is_some();
                    if let Some(item_kind) = own_kind {
                        let node = topology.open().map_err(ParseError::topology)?;
                        if node == 0 {
                            let count = surface.as_ref().map_or_else(|| (token_count / 32).max(8), |s| s.len());
                            reserve_items(file, count)?;
                        }
                        current_item = add_item(file, item_kind, current_item, at)?;
                        if node != current_item {
                            return Err(ParseError::BadExpansion("inconsistent item topology"));
                        }
                        if previous_item != NONE {
                            *file.item_flags.get_mut(wide(previous_item)).ok_or(INVALID_ROW)? |= item_flags::HAS_INNER_ITEMS;
                        }
                    }
                    let start = offset(file.tags.len())?;
                    if !suppressed && current_item != NONE && is_body(kind, parent, file, at) {
                        set_body(file, current_item, start, at)?;
                    }
                    let mut tag = tag(kind, own_kind);
                    let mut opaque = suppressed || kind == K::MACRO_CALL
                        || (kind == K::TOKEN_TREE && matches!(parent, Some(K::MACRO_RULES | K::MACRO_DEF)));
                    if kind == K::ATTR && !suppressed {
                        let attr = attribute(file, at);
                        tag = attr.0;
                        opaque |= tag == ZirTag::MacroCall;
                        if current_item != NONE {
                            *file.item_flags.get_mut(wide(current_item)).ok_or(INVALID_ROW)? |= attr.1;
                        }
                    }
                    if opaque && !suppressed {
                        opaque_events.clear();
                        record_opaque = tag == ZirTag::MacroCall;
                    }
                    let inst = if suppressed { NONE } else {
                        push_inst(file, spans, tag, 0, u64::from(u16::from(kind)),
                            RangeU32 { start: at, end: at }, current_item)?
                    };
                    if kind == K::MACRO_CALL && !suppressed && current_item != NONE {
                        *file.item_flags.get_mut(wide(current_item)).ok_or(INVALID_ROW)? |= item_flags::HAS_MACRO_CALL;
                    }
                    let pushed = with alloc = scratch_alloc {
                        stack.try_push(Frame {
                            kind, inst, token: at, item: current_item, previous_item, own_item, opaque,
                            in_fn_header: kind == K::FN, macro_input: None,
                        })
                    };
                    pushed.map_err(ParseError::refused)?;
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
                        finish_node(file, spans, &frame, stack, at, opaque_events)?;
                    }
                    if frame.own_item {
                        topology.close().map_err(ParseError::topology)?;
                        finish_item(file, frame.item, at)?;
                        current_item = frame.previous_item;
                    }
                }
                OutlineStep::Step(Step::Token { kind, n_input_tokens }) => {
                    let end = advance(at, u32::from(n_input_tokens))?;
                    if !stack.last().is_some_and(|f| f.opaque) {
                        if let Some(frame) = stack.last_mut() {
                            let modifier = if frame.in_fn_header && kind == K::FN_KW {
                                frame.in_fn_header = false;
                                0
                            } else if frame.in_fn_header {
                                parser::FnQualifier::from_kind(kind).map_or(0, fn_modifier_flag)
                            } else if kind == K::MOVE_KW
                                && matches!(frame.kind, K::CLOSURE_EXPR | K::BLOCK_EXPR)
                            {
                                flags::MOVE
                            } else if kind == K::UNSAFE_KW
                                && matches!(frame.kind, K::BLOCK_EXPR | K::TRAIT
                                    | K::IMPL | K::EXTERN_BLOCK | K::STATIC)
                            {
                                flags::UNSAFE
                            } else if kind == K::COMPTIME_KW && frame.kind == K::PARAM {
                                flags::COMPTIME
                            } else if kind == K::CONST_KW
                                && matches!(frame.kind, K::CLOSURE_EXPR | K::BLOCK_EXPR | K::CONST)
                            {
                                flags::CONST
                            } else if kind == K::ASYNC_KW
                                && matches!(frame.kind, K::CLOSURE_EXPR | K::BLOCK_EXPR)
                            {
                                flags::ASYNC
                            } else {
                                0
                            };
                            *file.flags.get_mut(wide(frame.inst)).ok_or(INVALID_ROW)? |= modifier;
                        }
                        if kind == K::EQ && stack.last().is_some_and(|f| matches!(f.kind, K::CONST | K::STATIC)) {
                            let inst = offset(file.tags.len())?;
                            set_body(file, current_item, inst, at)?;
                        }
                        if kind == K::EQ && stack.last().is_some_and(|f| f.kind == K::TRAIT && f.own_item) {
                            *file.item_kind.get_mut(wide(current_item)).ok_or(INVALID_ROW)? = ItemKind::TraitAlias.byte();
                        }
                        push_inst(file, spans, ZirTag::Token, flags::TOKEN, u64::from(u16::from(kind)),
                            RangeU32 { start: at, end }, current_item)?;
                    }
                    at = end;
                }
                OutlineStep::Lazy { kind, n_input_tokens } => {
                    if n_input_tokens < 2 {
                        return Err(ParseError::BadExpansion("a deferred body needs its raw parser words"));
                    }
                    let end = advance(at, n_input_tokens)?;
                    if stack.last().is_some_and(|frame| frame.opaque) {
                        // Only an attribute value can have parsed Rust syntax inside
                        // an opaque root. The machine skips that value as a unit.
                        if record_opaque {
                            with alloc = scratch_alloc {
                                OpaqueEvent::push(opaque_events, &Step::Enter { kind }, None).map_err(ParseError::allocation)?;
                                for t in at..end {
                                    let raw = *file.raw_tokens.get(wide(t)).ok_or(INVALID_ROW)?;
                                    let token = Step::Token { kind: parser::word_kind(raw), n_input_tokens: 1 };
                                    OpaqueEvent::push(opaque_events, &token, Some(raw)).map_err(ParseError::allocation)?;
                                }
                                OpaqueEvent::push(opaque_events, &Step::Exit, None).map_err(ParseError::allocation)?;
                            }
                        }
                        at = end;
                        continue;
                    }
                    let start = offset(file.tags.len())?;
                    set_body(file, current_item, start, at)?;
                    let mut lazy_flags = item_flags::LAZY_BODY;
                    let lazy = push_inst(file, spans, ZirTag::LazyBody, 0, u64::from(u16::from(kind)),
                        RangeU32 { start: at, end }, current_item)?;
                    // Raw token rows make AIR/token lint traversal useful before a body is
                    // requested. No expression syntax is parsed, and no placeholder semantics
                    // are invented. The deferred body is visibly marked by LazyBody.
                    for t in at..end {
                        let kind = parser::word_kind(*file.raw_tokens.get(wide(t)).ok_or(INVALID_ROW)?);
                        // Derive conservative outline flags from the same raw token.
                        if current_item != NONE {
                            // A metatype path or tail value starts no local declaration.
                            let alias = kind == K::TYPE_KW && file.raw_tokens.get(wide(t + 1))
                                .is_some_and(|&next| matches!(parser::word_kind(next), K::IDENT | K::CONST_KW));
                            if alias || matches!(kind, K::FN_KW | K::STRUCT_KW | K::ENUM_KW | K::IMPL_KW
                                | K::MOD_KW | K::TRAIT_KW | K::CONST_KW | K::STATIC_KW)
                            {
                                lazy_flags |= item_flags::HAS_INNER_ITEMS;
                            } else if kind == K::BANG {
                                lazy_flags |= item_flags::HAS_MACRO_CALL;
                            }
                        }
                        push_inst(file, spans, ZirTag::Token, flags::TOKEN,
                            u64::from(u16::from(kind)),
                            RangeU32 { start: t, end: t + 1 }, current_item)?;
                    }
                    let count = offset(file.tags.len())?.checked_sub(lazy).ok_or(INVALID_ROW)?;
                    *file.data.get_mut(wide(lazy)).ok_or(INVALID_ROW)? |= u64::from(count) << 32;
                    if current_item != NONE {
                        *file.item_flags.get_mut(wide(current_item)).ok_or(INVALID_ROW)? |= lazy_flags;
                        file.item_body_range.get_mut(wide(current_item)).ok_or(INVALID_ROW)?.end = offset(file.tags.len())?;
                    }
                    at = end;
                }
                OutlineStep::Step(Step::FloatSplit { ends_in_dot }) => {
                    let end = advance(at, 1)?;
                    // The parser consumes one lexical float for x.0.1. Preserve it exactly
                    // once; FIELD_EXPR rows retain its structural interpretation.
                    if !stack.last().is_some_and(|f| f.opaque) {
                        push_inst(file, spans, ZirTag::Token, flags::TOKEN,
                            u64::from(u16::from(K::FLOAT_NUMBER)) | FLOAT_SPLIT | if ends_in_dot { ENDS_IN_DOT } else { 0 },
                            RangeU32 { start: at, end }, current_item)?;
                    }
                    at = end;
                    // FloatSplit implicitly closes one or two nodes, as Output's contract
                    // specifies. Their end is the split token's end, not the next token.
                    for _ in 0..if ends_in_dot { 1 } else { 2 } {
                        let Some(frame) = stack.pop().filter(|frame| frame.kind == K::FIELD_EXPR) else {
                            return Err(ParseError::BadExpansion("a float split must close its field nodes"));
                        };
                        if frame.inst != NONE {
                            finish_node(file, spans, &frame, stack, at, opaque_events)?;
                        }
                    }
                }
            }
        }
        if wide(at) != token_count || !stack.is_empty() {
            return Err(ParseError::BadExpansion("parser did not consume the complete token stream"));
        }
        let tree = topology.finish().map_err(ParseError::topology)?;
        file.item_bp_bytes.try_extend_from_slice(tree.as_bytes()).map_err(ParseError::allocation)?;
    }
    // Rendered expansions hand the projected rows from this scratch directly to their
    // consumer. Persisting a second copy of those same rows would do no work for that path.
    if let Some(surface) = surface.filter(|_| !file.rendered_expansion) {
        let text = source_text(file)?;
        let id = blaze_ids::ContentId::of(crate::FILE_ITEMS_DOMAIN, text.as_bytes());
        let encoded = surface.to_file_items(text, id, alloc).map_err(ParseError::Surface)?;
        file.surface_digest = surface.surface().0;
        file.surface_names.try_reserve(surface.len()).map_err(ParseError::allocation)?;
        for index in 0..offset(surface.len())? {
            file.surface_names.push(surface.names_digest(blaze_surface::ItemIndex(index)).0);
        }
        let record = blaze_surface::OwnedFileItems::copy_from(&encoded).map_err(ParseError::SurfaceRecord)?;
        blaze_own::replace_linear(&mut file.surface_record, Some(record)).drop_with(alloc);
    }
    finish_spans(file, spans)?;
    crate::fingerprint::compute_file_fingerprints_with::<crate::fingerprint::CanonicalPolicy>(file);
    Ok(())
}

fn token_start(file: &ZirFile, token: u32) -> u32 {
    file.token_ranges.get(wide(token)).map_or(file.source_len, |r| r.start)
}
fn token_end(file: &ZirFile, token: u32) -> u32 {
    token.checked_sub(1).and_then(|i| file.token_ranges.get(wide(i))).map_or(0, |r| r.end)
}
/// Attribute matching reads identifier names. The underlying token spelling
/// stays intact for macro inputs, diagnostics and fingerprints.
pub(crate) fn token_text(file: &ZirFile, token: u32) -> &str {
    let Some(range) = file.token_ranges.get(wide(token)) else { return ""; };
    let Some(bytes) = file.strings.get(range.as_range()) else { return ""; };
    let Ok(text) = core::str::from_utf8(bytes) else { return ""; };
    if file.raw_tokens.get(wide(token)).is_some_and(|&raw| parser::word_kind(raw) == K::IDENT) {
        text.strip_prefix("r#").unwrap_or(text)
    } else {
        text
    }
}

#[blaze::max_complexity(O(1))]
fn push_inst(file: &mut ZirFile, spans: &mut Guarded<'_, Vec<ItemSpan>>, tag: ZirTag, flag: u8,
    data: u64, tokens: RangeU32, item: u32) -> Result<u32, ParseError> using alloc: Alloc<'_> {
    let inst = offset(file.tags.len())?;
    if inst == NONE { return Err(ParseError::TooLarge); }
    file.tags.try_push(tag.byte()).map_err(ParseError::refused)?;
    file.flags.try_push(flag).map_err(ParseError::refused)?;
    file.data.try_push(data).map_err(ParseError::refused)?;
    file.inst_tokens.try_push(tokens).map_err(ParseError::refused)?;
    file.inst_item.try_push(item).map_err(ParseError::refused)?;
    with alloc = spans.alloc() {
        spans.try_push(ItemSpan { lo: token_start(file, tokens.start),
            hi: if tokens.is_empty() { token_start(file, tokens.start) } else { token_end(file, tokens.end) } })
            .map_err(ParseError::refused)?;
    }
    Ok(inst)
}

fn reserve_items(file: &mut ZirFile, count: usize) -> Result<(), ParseError> using alloc: Alloc<'_> {
    file.item_kind.try_reserve(count).map_err(ParseError::allocation)?;
    file.item_flags.try_reserve(count).map_err(ParseError::allocation)?;
    file.item_parent.try_reserve(count).map_err(ParseError::allocation)?;
    file.item_metadata.try_reserve(count).map_err(ParseError::allocation)?;
    file.item_name.try_reserve(count).map_err(ParseError::allocation)?;
    file.item_disambig.try_reserve(count).map_err(ParseError::allocation)?;
    file.item_sig_range.try_reserve(count).map_err(ParseError::allocation)?;
    file.item_body_range.try_reserve(count).map_err(ParseError::allocation)?;
    file.item_tokens.try_reserve(count).map_err(ParseError::allocation)?;
    file.item_sig_tokens.try_reserve(count).map_err(ParseError::allocation)?;
    file.item_file_starts.try_reserve(count).map_err(ParseError::allocation)?;
    let words = count.checked_mul(2).ok_or(ParseError::TooLarge)?;
    file.extra.try_reserve(words).map_err(ParseError::allocation)
}

#[blaze::max_complexity(O(1))]
fn add_item(file: &mut ZirFile, kind: ItemKind, parent: u32, token: u32) -> Result<u32, ParseError> using alloc: Alloc<'_> {
    let item = offset(file.item_kind.len())?;
    if item == NONE { return Err(ParseError::TooLarge); }
    let start = offset(file.tags.len())?;
    let name = offset(file.extra.len())?;
    name.checked_add(2).ok_or(ParseError::TooLarge)?;
    // item_name is an index of an offset+length pair in the shared extra pool.
    reserve_items(file, 1)?;
    file.extra.extend_from_slice(&[0, 0]);
    file.item_kind.push(kind.byte()); file.item_flags.push(0); file.item_parent.push(parent);
    file.item_metadata.push(ItemMetadata::default());
    file.item_name.push(name); file.item_disambig.push(0);
    file.item_sig_range.push(RangeU32 { start, end: NONE });
    file.item_body_range.push(RangeU32 { start: NONE, end: NONE });
    file.item_tokens.push(RangeU32 { start: token, end: token });
    file.item_sig_tokens.push(RangeU32 { start: token, end: NONE });
    file.item_file_starts.push(token_start(file, token));
    Ok(item)
}

fn set_body(file: &mut ZirFile, item: u32, inst: u32, token: u32) -> Result<(), ParseError> {
    if item == NONE { return Ok(()); }
    let i = wide(item);
    let body = file.item_body_range.get_mut(i).ok_or(INVALID_ROW)?;
    if body.start == NONE {
        body.start = inst;
        file.item_sig_range.get_mut(i).ok_or(INVALID_ROW)?.end = inst;
        file.item_sig_tokens.get_mut(i).ok_or(INVALID_ROW)?.end = token;
    }
    Ok(())
}

fn finish_item(file: &mut ZirFile, item: u32, token: u32) -> Result<(), ParseError> {
    let i = wide(item);
    let end = offset(file.tags.len())?;
    file.item_tokens.get_mut(i).ok_or(INVALID_ROW)?.end = token;
    let body = file.item_body_range.get_mut(i).ok_or(INVALID_ROW)?;
    if body.end == NONE { body.end = end; }
    let signature = file.item_sig_range.get_mut(i).ok_or(INVALID_ROW)?;
    if signature.end == NONE {
        signature.end = end;
        body.start = end;
        file.item_sig_tokens.get_mut(i).ok_or(INVALID_ROW)?.end = token;
    }
    Ok(())
}

fn finish_node(file: &mut ZirFile, spans: &mut [ItemSpan], frame: &Frame,
    parents: &[Frame], at: u32, opaque_events: &[u32]) -> Result<(), ParseError> using alloc: Alloc<'_> {
    let i = wide(frame.inst);
    file.inst_tokens.get_mut(i).ok_or(INVALID_ROW)?.end = at;
    let span = spans.get_mut(i).ok_or(INVALID_ROW)?;
    span.hi = token_end(file, at).max(span.lo);
    let tag = ZirTag::from_byte(*file.tags.get(i).ok_or(INVALID_ROW)?).ok_or(INVALID_ROW)?;
    // Only bare pub is public. Wait for the complete visibility node so a
    // parenthesized tuple field type cannot be mistaken for a restriction.
    if frame.kind == K::VISIBILITY && frame.token.checked_add(1) == Some(at)
        && file.raw_tokens.get(wide(frame.token)).is_some_and(|&word| parser::word_kind(word) == K::PUB_KW)
    {
        if let Some(item) = parents.last().filter(|p| p.own_item) {
            *file.flags.get_mut(wide(item.inst)).ok_or(INVALID_ROW)? |= flags::PUBLIC;
        }
    }
    if frame.item != NONE {
        let body = file.item_body_range.get_mut(wide(frame.item)).ok_or(INVALID_ROW)?;
        if body.start == frame.inst {
            body.end = offset(file.tags.len())?;
        }
    }
    if frame.kind == K::ATTR && frame.item != NONE
        && parents.last().is_some_and(|p| p.own_item
            || matches!(p.kind, K::ITEM_LIST | K::ASSOC_ITEM_LIST | K::EXTERN_ITEM_LIST))
    {
        let metadata = attribute_metadata(file, frame.token, at, *file.item_metadata.get(wide(frame.item)).ok_or(INVALID_ROW)?);
        *file.item_metadata.get_mut(wide(frame.item)).ok_or(INVALID_ROW)? = metadata;
        if metadata.blaze & blaze_flags::PURE != 0 {
            let item_inst = wide(file.item_sig_range.get(wide(frame.item)).ok_or(INVALID_ROW)?.start);
            *file.flags.get_mut(item_inst).ok_or(INVALID_ROW)? |= flags::PURE;
        }
    }
    if tag == ZirTag::MacroCall {
        let input = frame.macro_input.unwrap_or(RangeU32 { start: frame.token, end: at });
        let delimiter = (input.start..input.end).find_map(|t| {
            let kind = parser::word_kind(*file.raw_tokens.get(wide(t))?);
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
        let extra = offset(file.extra.len())?;
        let event_count = offset(opaque_events.len())?;
        extra.checked_add(6).and_then(|n| n.checked_add(event_count)).ok_or(ParseError::TooLarge)?;
        let ctx = file.view().token_context(context_token)
            .and_then(blaze_tokens::Ctx::node)
            .unwrap_or(NONE);
        let delim = delimiter.map_or(0, |(_, code)| code);
        let place = match place {
            MacroPlace::Item => 0, MacroPlace::Statement => 1, MacroPlace::Expression => 2,
            MacroPlace::Pattern => 3, MacroPlace::Type => 4, MacroPlace::Attribute => 5,
            MacroPlace::Derive => 6,
        };
        file.extra.try_extend_from_slice(&[frame.inst, place, delim, input.start, input.len(), ctx])
            .map_err(ParseError::allocation)?;
        file.extra.try_extend_from_slice(opaque_events).map_err(ParseError::allocation)?;
        *file.data.get_mut(i).ok_or(INVALID_ROW)? = u64::from(extra) | (u64::from(event_count) << 32);
    } else {
        // A structural row packs exact syntax kind and its subtree's instruction count.
        // Token rows pack the exact parser token kind; variable operands live in extra.
        let count = offset(file.tags.len())?.checked_sub(frame.inst).ok_or(INVALID_ROW)?;
        *file.data.get_mut(i).ok_or(INVALID_ROW)? = u64::from(u16::from(frame.kind)) | (u64::from(count) << 32);
    }
    if frame.kind == K::NAME && frame.item != NONE && parents.last().is_some_and(|p| p.own_item) && at > frame.token {
        let ptr = wide(*file.item_name.get(wide(frame.item)).ok_or(INVALID_ROW)?);
        let start = file.token_ranges.get(wide(frame.token)).ok_or(INVALID_ROW)?.start;
        let end = token_end(file, at);
        let Some([lo, len, ..]) = file.extra.get_mut(ptr..) else { return Err(INVALID_ROW); };
        *lo = start;
        *len = end.checked_sub(start).ok_or(INVALID_ROW)?;
    }
    Ok(())
}

#[blaze::max_complexity(O(N))]
fn finish_spans(file: &mut ZirFile, spans: &[ItemSpan]) -> Result<(), ParseError> using alloc: Alloc<'_> {
    let words = spans.len().checked_mul(2).ok_or(ParseError::TooLarge)?;
    file.inst_span_delta.try_reserve(words).map_err(ParseError::allocation)?;
    for (i, span) in spans.iter().enumerate() {
        let item = *file.inst_item.get(i).ok_or(INVALID_ROW)?;
        let base = if item == NONE { 0 } else { *file.item_file_starts.get(wide(item)).ok_or(INVALID_ROW)? };
        let lo = span.lo.checked_sub(base).ok_or(INVALID_ROW)?;
        let len = span.hi.checked_sub(span.lo).ok_or(INVALID_ROW)?;
        if lo < u32::from(u16::MAX) && len < u32::from(u16::MAX) {
            file.inst_span_delta.extend_from_slice(&[
                u16::try_from(lo).map_err(ParseError::size_limit)?,
                u16::try_from(len).map_err(ParseError::size_limit)?,
            ]);
        } else {
            file.inst_span_delta.extend_from_slice(&[u16::MAX, u16::MAX]);
            file.span_overflow_inst.try_push(offset(i)?).map_err(ParseError::refused)?;
            file.span_overflow.try_push(ItemSpan { lo, hi: lo.checked_add(len).ok_or(ParseError::TooLarge)? })
                .map_err(ParseError::refused)?;
        }
    }
    Ok(())
}

pub(crate) fn item_kind(kind: K, parent: Option<K>) -> Option<ItemKind> {
    static ITEM_KIND: [Option<ItemKind>; crate::SYNTAX_KINDS] = crate::syntax_table(None, &[
        (K::FN, Some(ItemKind::Fn)),
        (K::STRUCT, Some(ItemKind::Struct)),
        (K::ENUM, Some(ItemKind::Enum)),
        (K::UNION, Some(ItemKind::Union)),
        (K::TRAIT, Some(ItemKind::Trait)),
        (K::IMPL, Some(ItemKind::Impl)),
        (K::MODULE, Some(ItemKind::Mod)),
        (K::USE, Some(ItemKind::Use)),
        (K::CONST, Some(ItemKind::Const)),
        (K::STATIC, Some(ItemKind::Static)),
        (K::TYPE_ALIAS, Some(ItemKind::Type)),
        (K::MACRO_DEF, Some(ItemKind::MacroDef)),
        (K::MACRO_RULES, Some(ItemKind::MacroRules)),
        (K::EXTERN_BLOCK, Some(ItemKind::ExternBlock)),
        (K::EXTERN_CRATE, Some(ItemKind::ExternCrate)),
        (K::MACHINE_DEF, Some(ItemKind::Machine)),
        (K::VARIANT, Some(ItemKind::Variant)),
        (K::RECORD_FIELD, Some(ItemKind::Field)),
        (K::TUPLE_FIELD, Some(ItemKind::Field)),
    ]);
    if kind == K::MACRO_CALL {
        return matches!(parent, Some(K::SOURCE_FILE | K::ITEM_LIST | K::ASSOC_ITEM_LIST
            | K::EXTERN_ITEM_LIST | K::MACRO_ITEMS)).then_some(ItemKind::MacroCall);
    }
    ITEM_KIND.get(crate::syntax_index(kind)).copied().flatten()
}

fn is_body(kind: K, parent: Option<K>, file: &ZirFile, at: u32) -> bool {
    matches!((kind, parent), (K::BLOCK_EXPR, Some(K::FN)) |
        (K::ITEM_LIST, Some(K::MODULE)) | (K::ASSOC_ITEM_LIST, Some(K::TRAIT | K::IMPL)) |
        (K::EXTERN_ITEM_LIST, Some(K::EXTERN_BLOCK)) |
        (K::TOKEN_TREE, Some(K::MACRO_RULES)))
        || (kind == K::TOKEN_TREE && parent == Some(K::MACRO_DEF)
            && file.raw_tokens.get(wide(at)).is_some_and(|&word| parser::word_kind(word) == K::L_CURLY))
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
    static TAG: [ZirTag; crate::SYNTAX_KINDS] = crate::syntax_table(ZirTag::Syntax, &[
        (K::MACRO_CALL, ZirTag::MacroCall),
        (K::ATTR, ZirTag::Attr),
        (K::BLOCK_EXPR, ZirTag::Block),
        (K::MATCH_ARM, ZirTag::MatchArm),
        (K::MATCH_GUARD, ZirTag::MatchGuard),
        (K::CLOSURE_EXPR, ZirTag::Closure),
        (K::USING_CLAUSE, ZirTag::UsingClause),
        (K::REFINED_TYPE, ZirTag::Refine),
        (K::PATTERN_TYPE, ZirTag::Refine),
        (K::IDENT_PAT, ZirTag::Bind),
        (K::LET_STMT, ZirTag::Bind),
        (K::LET_EXPR, ZirTag::Bind),
        (K::NAME, ZirTag::Name),
        (K::NAME_REF, ZirTag::Name),
        (K::LITERAL, ZirTag::Literal),
        (K::CALL_EXPR, ZirTag::Call),
        (K::METHOD_CALL_EXPR, ZirTag::MethodCall),
        (K::SELF_PARAM, ZirTag::Receiver),
        (K::BIN_EXPR, ZirTag::Binary),
        (K::PREFIX_EXPR, ZirTag::Unary),
        (K::RETURN_EXPR, ZirTag::Return),
        (K::IF_EXPR, ZirTag::If),
        (K::LOOP_EXPR, ZirTag::Loop),
        (K::WHILE_EXPR, ZirTag::Loop),
        (K::FOR_EXPR, ZirTag::Loop),
        (K::MATCH_EXPR, ZirTag::Match),
        (K::REF_EXPR, ZirTag::Borrow),
        (K::FIELD_EXPR, ZirTag::Field),
        (K::INDEX_EXPR, ZirTag::Index),
        (K::AWAIT_EXPR, ZirTag::Await),
        (K::ARRAY_EXPR, ZirTag::Array),
        (K::ARRAY_TYPE, ZirTag::Array),
        (K::SLICE_TYPE, ZirTag::Slice),
        (K::TUPLE_EXPR, ZirTag::Tuple),
        (K::TUPLE_TYPE, ZirTag::Tuple),
        (K::RECORD_EXPR, ZirTag::Record),
        (K::RECORD_EXPR_FIELD, ZirTag::RecordField),
        (K::RECORD_PAT_FIELD, ZirTag::PatternField),
        (K::RANGE_EXPR, ZirTag::Range),
        (K::TRY_EXPR, ZirTag::Try),
        (K::PTR_TYPE, ZirTag::PointerType),
        (K::CAST_EXPR, ZirTag::Cast),
        (K::WITH_EXPR, ZirTag::Capability),
        (K::USING_PARAM, ZirTag::Capability),
        (K::GENERIC_PARAM_LIST, ZirTag::Generic),
        (K::GENERIC_ARG_LIST, ZirTag::Generic),
        (K::WHERE_CLAUSE, ZirTag::Where),
        (K::TUPLE_PAT, ZirTag::Pattern),
        (K::TUPLE_STRUCT_PAT, ZirTag::Pattern),
        (K::RECORD_PAT, ZirTag::Pattern),
        (K::SLICE_PAT, ZirTag::Pattern),
        (K::OR_PAT, ZirTag::Pattern),
        (K::REF_PAT, ZirTag::Pattern),
        (K::WILDCARD_PAT, ZirTag::Pattern),
        (K::REST_PAT, ZirTag::Pattern),
        (K::PATH_PAT, ZirTag::Pattern),
        (K::RANGE_PAT, ZirTag::Pattern),
        (K::LITERAL_PAT, ZirTag::Pattern),
        (K::REGEX_PAT, ZirTag::Pattern),
        (K::PAREN_PAT, ZirTag::Pattern),
    ]);
    TAG.get(crate::syntax_index(kind)).copied().unwrap_or(ZirTag::Syntax)
}

fn attribute(file: &ZirFile, at: u32) -> (ZirTag, u16) {
    // Built-ins and the compiler-owned blaze namespace are inert. Other unknown
    // or qualified attributes stay opaque macro nodes.
    let mut t = at;
    while let Some(&raw) = file.raw_tokens.get(wide(t)) {
        let k = parser::word_kind(raw);
        if !matches!(k, K::POUND | K::BANG | K::L_BRACK) { break; }
        let Some(next) = t.checked_add(1) else { return (ZirTag::Attr, 0); };
        t = next;
    }
    if wide(t) >= file.raw_tokens.len() { return (ZirTag::Attr, 0); }
    if blaze_member(file, t).is_some() { return (ZirTag::Attr, 0); }
    if qualified_attribute(file, t) {
        return (ZirTag::MacroCall, item_flags::HAS_NON_INERT_ATTR | item_flags::HAS_MACRO_CALL);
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
    name.checked_add(1).is_some_and(|at| path_separator(file, at))
}

fn path_separator(file: &ZirFile, at: u32) -> bool {
    let Some([a, b, ..]) = file.raw_tokens.get(wide(at)..) else { return false; };
    parser::word_kind(*a) == K::COLON && parser::word_kind(*b) == K::COLON
}

/// Parser words exclude whitespace and comments. Consume one optional leading
/// `::` only for the compiler-owned namespace, leaving other absolute paths opaque.
pub(crate) fn blaze_member(file: &ZirFile, start: u32) -> Option<u32> {
    let name = if path_separator(file, start) { start.checked_add(2)? } else { start };
    if token_text(file, name) != "blaze" || !qualified_attribute(file, name) { return None; }
    name.checked_add(3)
}

/// Interpret only the attribute's own path and top-level repr arguments. Tokens
/// inside cfg_attr, other argument lists, fields and bodies never supply hints.
fn attribute_metadata(file: &ZirFile, start: u32, end: u32, mut metadata: ItemMetadata) -> ItemMetadata {
    let Some(words) = file.raw_tokens.get(wide(start)..wide(end)) else { return metadata; };
    let inner = words.get(1).is_some_and(|&word| parser::word_kind(word) == K::BANG);
    let Some(name) = start.checked_add(if inner { 3 } else { 2 }) else { return metadata; };
    if name >= end { return metadata; }
    if let Some(member) = blaze_member(file, name).filter(|&index| index < end) {
        // A longer path is preserved, but is not one of the known attributes.
        metadata.blaze |= if qualified_attribute(file, member) { blaze_flags::OTHER }
            else { match token_text(file, member) {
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
                _unknown => blaze_flags::OTHER,
            } };
        return metadata;
    }
    if token_text(file, name) != "repr" || qualified_attribute(file, name) { return metadata; }
    let Some([_, open, .., close, bracket]) = file.raw_tokens.get(wide(name)..wide(end)) else {
        metadata.repr.flags |= repr_flags::OTHER;
        return metadata;
    };
    if parser::word_kind(*open) != K::L_PAREN || parser::word_kind(*close) != K::R_PAREN
        || parser::word_kind(*bracket) != K::R_BRACK
    {
        metadata.repr.flags |= repr_flags::OTHER;
        return metadata;
    }
    // The four-word pattern above proves both bounds.
    let tokens = (name + 1..end - 1).map(|t| token_text(file, t));
    crate::repr::merge_zir_repr_tokens(&mut metadata.repr, tokens);
    metadata
}
