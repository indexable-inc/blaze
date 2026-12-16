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
    start: TextSize,
    /// Optional single-root validation state for incremental reparsing (`expected_root.is_some()`).
    expected_root: Option<SyntaxKind>,
    depth: usize,
    roots: usize,
    stray: bool,
}

impl DirectSink {
    #[inline]
    fn new(source: Text, range: TextRange, expected_root: Option<SyntaxKind>) -> DirectSink {
        DirectSink {
            sink: FlatTreeSink::new(source, range),
            errors: Vec::new(), // alloc: empty until the first syntax error
            start: range.start(),
            expected_root,
            depth: 0,
            roots: 0,
            stray: false,
        }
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
        if self.expected_root.is_some() {
            self.stray |= self.depth == 0;
            if self.stray || self.roots > 1 {
                return;
            }
        }
        self.sink.token(RustLanguage::kind_to_raw(kind), len as u32);
    }

    #[inline(always)]
    fn lazy(&mut self, kind: SyntaxKind, _offset: usize, len: usize) {
        if self.expected_root.is_some() {
            self.stray |= self.depth == 0;
            if self.stray || self.roots > 1 {
                return;
            }
        }
        self.sink.lazy(RustLanguage::kind_to_raw(kind), len as u32);
    }

    #[inline]
    fn error(&mut self, msg: Message, pos: usize) {
        self.errors
            .push(SyntaxError::new_at_offset(msg.into_owned(), TextSize::try_from(pos).unwrap() + self.start));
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
    let lexed = parser::LexedStr::new(edition, text);
    let parser_input = lexed.to_input(edition);
    let tokens = parser_input.tokens().with_extensions(extensions).with_verification(verification);
    let range = TextRange::up_to(TextSize::of(&**text));
    let mut sink = DirectSink::new(text.clone(), range, None);
    let _is_eof = parser::TopEntryPoint::SourceFile.parse_into_tree(tokens, &lexed, outline, &mut sink);
    let (tree, mut errors) = sink.finish(edition, extensions, verification);
    errors.extend(lexer_errors(&lexed, TextSize::new(0)));
    (Tree::new(Arc::new(tree)), errors)
}

/// The tree of `text` read at `entry` under `extensions`, those of the crate that wrote it.
pub(crate) fn parse_text_at(
    text: &Text,
    entry: parser::TopEntryPoint,
    edition: Edition,
    extensions: Extensions,
    verification: VerificationEnabled,
) -> (Tree, Vec<SyntaxError>) {
    let _p = blaze_trace::info_span!(target: "blaze", "parse_text_at").entered();
    let lexed = parser::LexedStr::new(edition, text);
    let parser_input = lexed.to_input(edition);
    let tokens = parser_input.tokens().with_extensions(extensions).with_verification(verification);
    let range = TextRange::up_to(TextSize::of(&**text));
    let mut sink = DirectSink::new(text.clone(), range, None);
    let _is_eof = entry.parse_into_tree(tokens, &lexed, false, &mut sink);
    let (tree, mut errors) = sink.finish(edition, extensions, verification);
    errors.extend(lexer_errors(&lexed, TextSize::new(0)));
    (Tree::new(Arc::new(tree)), errors)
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
        let text_range = TextRange::new(
            text_range.start.try_into().unwrap(),
            text_range.end.try_into().unwrap(),
        );
        SyntaxError::new(err, text_range + offset)
    })
}

/// The `data` of an outline's lazy nodes ([`expand_lazy`]): the file's edition in the low
/// byte, its syntax extensions in the next and verification in bit 16.
pub(crate) fn lazy_data(
    edition: Edition,
    extensions: Extensions,
    verification: VerificationEnabled,
) -> u32 {
    edition as u32 | u32::from(extensions.bits()) << 8 | u32::from(verification.is_enabled()) << 16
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
    let kind = <RustLanguage as syntax_tree::Language>::kind_from_raw(kind);
    let edition = Edition::from_u32(data & 0xFF);
    let verification = VerificationEnabled::from_bool(data & (1 << 16) != 0);
    let bits = u8::try_from((data & !(1 << 16)) >> 8).expect("invalid lazy parse flags");
    let extensions = Extensions::from_bits(bits)
        .unwrap_or_else(|| panic!("a lazy {kind:?} under unknown syntax extensions {data:#x}"));
    let reparser = parser::Reparser::for_node(kind, None, None)
        .unwrap_or_else(|| panic!("a lazy {kind:?}: only blocks are left unparsed"));
    let lexed = parser::LexedStr::new(edition, &source[range]);
    let input = lexed.to_input(edition);
    let tokens = input.tokens().with_extensions(extensions).with_verification(verification);
    // clone: one count of the file's text, which the part shares
    let mut sink = DirectSink::new(source.clone(), range, None);
    let is_eof = reparser.parse_into_tree(tokens, &lexed, false, &mut sink);
    assert!(is_eof, "a lazy {kind:?} of {} bytes parsed short of its end", u32::from(range.len()));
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
