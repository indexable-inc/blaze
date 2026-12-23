//! Lexing, bridging to parser (which does the actual parsing) and
//! incremental reparsing.

mod reparsing;

use std::sync::Arc;

use parser::{Edition, Extensions, Message, TreeSink, VerificationEnabled};
use syntax_tree::{FlatTree, FlatTreeSink, Language, Text, TextRange, TextSize};

use crate::{SyntaxError, SyntaxKind, Tree, syntax_node::RustLanguage};

pub(crate) use crate::parsing::reparsing::{
    braced, edit_between, incremental_reparse, incremental_reparse_onto, reparse_all,
};

/// Direct [`parser::TreeSink`] writing straight into [`FlatTreeSink`]'s SoA columns with zero
/// intermediate `parser::Output` buffer.
struct DirectSink {
    sink: FlatTreeSink,
    errors: Vec<SyntaxError>,
    range: TextRange,
    /// Optional single-root validation state for incremental reparsing (`expected_root.is_some()`).
    expected_root: Option<SyntaxKind>,
    depth: usize,
    roots: usize,
    stray: bool,
    remaining: u32,
}

impl DirectSink {
    #[inline]
    fn new(source: Text, range: TextRange, expected_root: Option<SyntaxKind>) -> DirectSink {
        DirectSink {
            sink: FlatTreeSink::new(source, range),
            errors: Vec::new(), // alloc: empty until the first syntax error
            range,
            expected_root,
            depth: 0,
            roots: 0,
            stray: false,
            // Reserve the flat tree's NO_PARENT sentinel even for its end.
            remaining: u32::MAX - 1,
        }
    }

    #[inline(always)]
    fn take_element(&mut self) -> bool {
        if self.stray || self.remaining == 0 {
            self.stray = true;
            return false;
        }
        self.remaining -= 1;
        true
    }

    #[inline]
    fn finish(
        mut self,
        edition: Edition,
        extensions: Extensions,
        verification: VerificationEnabled,
    ) -> (FlatTree, Vec<SyntaxError>) {
        if self.sink.has_lazy() {
            let data = lazy_data(edition, extensions, verification);
            self.sink.expand_with(expand_lazy, data);
        }
        (self.sink.finish(), self.errors)
    }

    #[inline]
    fn abort(self) {
        self.sink.abort();
    }
}

impl TreeSink for DirectSink {
    #[inline(always)]
    fn start_node(&mut self, kind: SyntaxKind) {
        if !self.take_element() {
            return;
        }
        if let Some(expected) = self.expected_root {
            if self.depth == 0 {
                self.roots += 1;
                self.stray |= kind != expected;
            }
            self.depth += 1;
            if self.stray || self.roots > 1 {
                return;
            }
        }
        self.sink.start_node(RustLanguage::kind_to_raw(kind));
    }

    #[inline(always)]
    fn finish_node(&mut self) {
        if self.stray {
            return;
        }
        if self.expected_root.is_some() {
            let Some(depth) = self.depth.checked_sub(1) else {
                self.stray = true;
                return;
            };
            self.depth = depth;
            if self.stray || self.roots > 1 {
                return;
            }
        }
        self.sink.finish_node();
    }

    #[inline(always)]
    fn token(&mut self, kind: SyntaxKind, _offset: usize, len: usize) {
        if !self.take_element() {
            return;
        }
        if self.expected_root.is_some() {
            self.stray |= self.depth == 0;
            if self.stray || self.roots > 1 {
                return;
            }
        }
        // A lexer token is a slice of the checked source range.
        let Ok(len) = u32::try_from(len) else {
            self.stray = true;
            return;
        };
        self.sink.token(RustLanguage::kind_to_raw(kind), len);
    }

    #[inline(always)]
    fn lazy(&mut self, kind: SyntaxKind, _offset: usize, len: usize) {
        if !self.take_element() {
            return;
        }
        if self.expected_root.is_some() {
            self.stray |= self.depth == 0;
            if self.stray || self.roots > 1 {
                return;
            }
        }
        let Ok(len) = u32::try_from(len) else {
            self.stray = true;
            return;
        };
        self.sink.lazy(RustLanguage::kind_to_raw(kind), len);
    }

    #[inline]
    fn error(&mut self, msg: Message, pos: usize) {
        let offset = match TextSize::try_from(pos) {
            Ok(relative) if relative <= self.range.len() => self.range.start().checked_add(relative),
            Ok(_) | Err(_) => None,
        };
        self.errors.push(SyntaxError::new_at_offset(
            msg.into_owned(),
            offset.unwrap_or(self.range.end()),
        ));
    }
}

/// A source file's tree under `extensions` (its crate's syntax extensions): in full, or as an
/// outline whose `fn` bodies are lazy nodes.
pub(crate) fn parse_text(
    text: &Text,
    edition: Edition,
    extensions: Extensions,
    verification: VerificationEnabled,
    outline: bool,
) -> (Tree, Vec<SyntaxError>) {
    let _p = blaze_trace::info_span!(target: "blaze", "parse_text", outline).entered();
    let Ok(len) = TextSize::try_from(text.len()) else {
        return oversized_source(SyntaxKind::SOURCE_FILE);
    };
    let lexed = parser::LexedStr::new(edition, text);
    let parser_input = lexed.to_input(edition);
    let tokens = parser_input.tokens().with_extensions(extensions).with_verification(verification);
    let range = TextRange::up_to(len);
    let mut sink = DirectSink::new(text.clone(), range, None);
    let _is_eof = parser::TopEntryPoint::SourceFile.parse_into_tree(tokens, &lexed, outline, &mut sink);
    if sink.stray {
        sink.abort();
        return oversized_source(SyntaxKind::SOURCE_FILE);
    }
    let (tree, mut errors) = sink.finish(edition, extensions, verification);
    errors.extend(lexer_errors(&lexed, TextSize::new(0)));
    (Tree::new(Arc::new(tree)), errors)
}

/// The tree of `text` read at `entry` under `extensions`, those of the crate that wrote it.
pub(crate) fn parse_text_at(
    text: &str,
    entry: parser::TopEntryPoint,
    edition: Edition,
    extensions: Extensions,
    verification: VerificationEnabled,
) -> (Tree, Vec<SyntaxError>) {
    let _p = blaze_trace::info_span!(target: "blaze", "parse_text_at").entered();
    let error_root = if entry == parser::TopEntryPoint::MacroStmts {
        SyntaxKind::MACRO_STMTS
    } else {
        SyntaxKind::ERROR
    };
    let Ok(len) = TextSize::try_from(text.len()) else {
        return oversized_source(error_root);
    };
    let lexed = parser::LexedStr::new(edition, text);
    let parser_input = lexed.to_input(edition);
    let tokens = parser_input.tokens().with_extensions(extensions).with_verification(verification);
    let range = TextRange::up_to(len);
    let mut sink = DirectSink::new(Text::from(text), range, None);
    let _is_eof = entry.parse_into_tree(tokens, &lexed, false, &mut sink);
    if sink.stray {
        sink.abort();
        return oversized_source(error_root);
    }
    let (tree, mut errors) = sink.finish(edition, extensions, verification);
    errors.extend(lexer_errors(&lexed, TextSize::new(0)));
    (Tree::new(Arc::new(tree)), errors)
}

/// No byte of a truncated file should be mistaken for a complete input.
pub(crate) fn oversized_source(kind: SyntaxKind) -> (Tree, Vec<SyntaxError>) {
    let mut builder = syntax_tree::FlatTreeBuilder::new();
    builder.start_node(RustLanguage::kind_to_raw(kind));
    builder.finish_node();
    let error = SyntaxError::new_at_offset("source exceeds 32-bit syntax tree limits", TextSize::new(0));
    (Tree::new(Arc::new(builder.finish())), vec![error])
}

/// Re-parses a single node of `kind` over `range` of `source` directly into [`FlatTreeSink`]
/// without an intermediate `parser::Output` buffer: `None` unless the parse took every token into
/// one node of `kind`, its root.
pub(crate) fn reparse_node(
    source: Text,
    range: TextRange,
    lexed: &parser::LexedStr<'_>,
    reparser: parser::Reparser,
    tokens: parser::Tokens<'_>,
    outline: bool,
    edition: Edition,
    extensions: Extensions,
    kind: SyntaxKind,
) -> Option<(FlatTree, Vec<SyntaxError>)> {
    let mut sink = DirectSink::new(source, range, Some(kind));
    let verification = tokens.verification();
    let is_eof = reparser.parse_into_tree(tokens, lexed, outline, &mut sink);
    if !is_eof || sink.stray || sink.roots != 1 || sink.depth != 0 {
        sink.abort();
        return None;
    }
    let (tree, errors) = sink.finish(edition, extensions, verification);
    let start = range.start();
    let mut errors: Vec<SyntaxError> = errors
        .into_iter()
        .map(|it| {
            let range = it.range() - start;
            it.with_range(range)
        })
        .collect(); // alloc: none, collected in place (and none without errors)
    errors.extend(lexer_errors(lexed, TextSize::new(0)));
    Some((tree, errors))
}

/// Builds a node of `kind` from a pre-sliced [`parser::Output`] (such as after
/// [`parser::Output::into_first_node`]) directly into [`FlatTreeSink`] in one pass: `None` unless
/// the output took every token into one node of `kind`, its root.
pub(crate) fn build_node(
    source: Text,
    range: TextRange,
    lexed: &parser::LexedStr<'_>,
    parser_output: &parser::Output,
    edition: Edition,
    extensions: Extensions,
    verification: VerificationEnabled,
    kind: SyntaxKind,
) -> Option<(FlatTree, Vec<SyntaxError>)> {
    let mut sink = DirectSink::new(source, range, Some(kind));
    let is_eof = lexed.intersperse_output_into(parser_output, &mut sink);
    if !is_eof || sink.stray || sink.roots != 1 || sink.depth != 0 {
        sink.abort();
        return None;
    }
    let (tree, errors) = sink.finish(edition, extensions, verification);
    let start = range.start();
    // A parser error is at its offset in `source`; the node's are given from its start.
    let mut errors: Vec<SyntaxError> = errors
        .into_iter()
        .map(|it| {
            let range = it.range() - start;
            it.with_range(range)
        })
        .collect(); // alloc: none, collected in place (and none without errors)
    errors.extend(lexer_errors(lexed, TextSize::new(0)));
    Some((tree, errors))
}

/// The errors of `lexed`'s tokens, their ranges moved by `offset`.
pub(crate) fn lexer_errors<'a>(
    lexed: &'a parser::LexedStr<'_>,
    offset: TextSize,
) -> impl Iterator<Item = SyntaxError> + 'a {
    lexed.errors().map(move |(i, err)| {
        let text_range = lexed.text_range(i);
        let range = match (TextSize::try_from(text_range.start), TextSize::try_from(text_range.end)) {
            (Ok(start), Ok(end)) => TextRange::checked_new(start, end)
                .and_then(|range| range.checked_add(offset)),
            (Err(_), _) | (Ok(_), Err(_)) => None,
        };
        SyntaxError::new(err, range.unwrap_or(TextRange::empty(offset)))
    })
}

fn edition_code(edition: Edition) -> u32 {
    match edition {
        Edition::Edition2015 => 0,
        Edition::Edition2018 => 1,
        Edition::Edition2021 => 2,
        Edition::Edition2024 => 3,
    }
}

/// The `data` of an outline's lazy nodes ([`expand_lazy`]): the file's edition in the low
/// byte, its syntax extensions in the next and verification in bit 16.
pub(crate) fn lazy_data(
    edition: Edition,
    extensions: Extensions,
    verification: VerificationEnabled,
) -> u32 {
    edition_code(edition) | u32::from(extensions.bits()) << 8
        | u32::from(verification.is_enabled()) << 16
}

/// What parses an outline's lazy node: the body block of a `fn`, its text parsed alone as a
/// block in the file's edition and under its syntax extensions (`data`, [`lazy_data`]), which
/// is exactly the subtree a full parse of the file makes there (`parser`'s outline module says
/// why), with that parse's parser errors in the text ([`body_errors`] reads them). Its lexer
/// errors are the outline's, which lexed it.
pub(crate) fn expand_lazy(
    kind: syntax_tree::SyntaxKind,
    source: &Text,
    range: TextRange,
    data: u32,
) -> (FlatTree, Vec<(TextRange, Box<str>)>) {
    // Preserve the exact source and root required by the lazy slot, even when
    // the parser cannot produce one complete block for this body.
    let rejected = |message: &'static str| {
        let mut sink = FlatTreeSink::new(source.clone(), range);
        sink.start_node(kind);
        if !range.is_empty() {
            sink.token(RustLanguage::kind_to_raw(SyntaxKind::ERROR), range.len().into());
        }
        sink.finish_node();
        (sink.finish(), vec![(range, Box::<str>::from(message))])
    };
    if kind != RustLanguage::kind_to_raw(SyntaxKind::BLOCK_EXPR) {
        return rejected("expected a lazy block");
    }
    let kind = SyntaxKind::BLOCK_EXPR;
    if data & 0xff > edition_code(Edition::LATEST) {
        return rejected("invalid lazy block edition");
    }
    let edition = Edition::from_u32(data & 0xFF);
    let verification = VerificationEnabled::from_bool(data & (1 << 16) != 0);
    let Ok(bits) = u8::try_from((data & !(1 << 16)) >> 8) else {
        return rejected("invalid lazy parse flags");
    };
    let Some(extensions) = Extensions::from_bits(bits) else {
        return rejected("unknown lazy block syntax extensions");
    };
    let Some(reparser) = parser::Reparser::for_node(kind, None, None) else {
        return rejected("missing block reparser");
    };
    // FlatTree validates the range and both UTF-8 boundaries before expansion.
    let lexed = parser::LexedStr::new(edition, &source[range]);
    let input = lexed.to_input(edition);
    let tokens = input.tokens().with_extensions(extensions).with_verification(verification);
    // clone: one count of the file's text, which the part shares
    let mut sink = DirectSink::new(source.clone(), range, Some(kind));
    let is_eof = reparser.parse_into_tree(tokens, &lexed, false, &mut sink);
    if !is_eof || sink.stray || sink.roots != 1 || sink.depth != 0 {
        sink.abort();
        return rejected("incomplete lazy block parse");
    }
    let (tree, errors) = sink.finish(edition, extensions, verification);
    let errors = errors
        .into_iter()
        .map(|it| {
            let (msg, range) = it.into_parts();
            (range, msg.into_boxed_str())
        })
        .collect();
    (tree, errors)
}

/// The parser's errors in lazy node `at` of `tree`, an outline, parsing it if it was not yet:
/// the errors a full parse of the file reports there, from the one parse of the body
/// ([`FlatTree::part_errors`]).
pub(crate) fn body_errors(tree: &FlatTree, at: u32) -> impl Iterator<Item = SyntaxError> + '_ {
    tree.part_errors(at).iter().map(|(range, msg)| SyntaxError::new(&**msg, *range))
}
