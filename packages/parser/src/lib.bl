//! The Rust parser.
//!
//! The grammar reads borrowed [`Tokens`] and produces [`Output`] or drives a
//! [`TreeSink`] with trivia from [`LexedStr`].

#![deny(unsafe_code)]
// `#[expect(blaze::..)]` names blaze's own lints; inert under rustc.
#![feature(register_tool)]
#![register_tool(blaze)]

extern crate rustc_lexer;

pub mod cook;
mod event;
mod frontmatter;
mod grammar;
mod input;
mod lexed_str;
pub mod line_break;
mod outline;
mod output;
mod parser;
#[cfg(feature = "mem")]
pub(crate) use blaze_mem::scratch;
#[cfg(not(feature = "mem"))]
pub(crate) mod scratch;
mod shortcuts;
mod sink;
pub mod split;
mod syntax_kind;
mod token_set;
pub mod token_key;
pub mod unescape;

#[cfg(test)]
mod tests;

pub(crate) use token_set::TokenSet;

pub use edition::{
    UnsafeHazard, UnsafeHazardSet,
    BlazeEdition, Edition, Extensions, UnknownBlazeEdition, VerificationEnabled, default_extensions_for_path,
    is_bl_file, is_blaze_source_ext, is_source_path,
};

pub use crate::{
    grammar::valid_fn_decoration,
    input::{FRAGMENT, Input, JOINT, MissingToken, Tokens, WordRefused, token_word, word, word_kind},
    lexed_str::LexedStr,
    outline::lazy_block_len,
    output::{FnQualifier, OutlineStep, Output, Step},
    shortcuts::{Joiner, Joins, OutlineStrStep, StrStep, TreeSink, has_blank_line},
    sink::{Done, Message, Sink},
    split::{ChunkPar, SerialChunkPar, split_top_level_chunks},
    syntax_kind::SyntaxKind,
};

/// Expand a token offset or bit count, including in const tables.
#[inline]
const fn wide(n: u32) -> usize {
    let [a, b, c, d] = n.to_le_bytes();
    #[cfg(target_pointer_width = "64")]
    { usize::from_le_bytes([a, b, c, d, 0, 0, 0, 0]) }
    #[cfg(target_pointer_width = "32")]
    { usize::from_le_bytes([a, b, c, d]) }
    #[cfg(target_pointer_width = "16")]
    { usize::from_le_bytes([a, b]) }
}

/// Extract a kind from a masked word.
#[inline]
fn low_u16(word: u32) -> u16 {
    let [lo, hi, ..] = word.to_le_bytes();
    u16::from_le_bytes([lo, hi])
}

/// Borrow a complete fixed-width prefix, leaving short input to the scalar path.
#[inline(always)]
fn byte_prefix<const N: usize>(bytes: &[u8]) -> Option<&[u8; N]> {
    match bytes[..bytes.len().min(N)].try_into() {
        Ok(block) => Some(block),
        Err(_) => None, // The prefix is shorter than N.
    }
}

/// True if `c` is whitespace in Rust source (Unicode Pattern_White_Space as in the language reference).
///
/// See <https://doc.rust-lang.org/reference/whitespace.html>.
pub fn is_rust_whitespace(c: char) -> bool {
    rustc_lexer::is_whitespace(c)
}

/// Parse the whole of the input as a given syntactic construct.
///
/// This covers two main use-cases:
///
///   * Parsing a Rust file.
///   * Parsing a result of macro expansion.
///
/// That is, for something like
///
/// ```ignore
/// quick_check! {
///    fn prop() {}
/// }
/// ```
///
/// the input to the macro will be parsed with [`PrefixEntryPoint::Item`], and
/// the result will be [`TopEntryPoint::MacroItems`].
///
/// [`TopEntryPoint::parse`] makes a guarantee that
///   * all input is consumed
///   * the result is a valid tree (there's one root node)
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TopEntryPoint {
    SourceFile,
    MacroStmts,
    MacroItems,
    Pattern,
    Type,
    Expr,
    /// Edge case -- macros generally don't expand to attributes, with the
    /// exception of `cfg_attr` which does!
    MetaItem,
}

impl TopEntryPoint {
    pub fn parse<'t>(&self, input: impl Into<Tokens<'t>>) -> Output {
        self.parse_with(input.into(), false, split::TARGET, None::<&SerialChunkPar>)
    }

    /// Parse a source file in batches of roughly `target_tokens` non-trivia tokens.
    /// A goal of zero or one tries every candidate. Other entries parse directly.
    pub fn parse_chunked<'t>(
        &self,
        input: impl Into<Tokens<'t>>,
        target_tokens: usize,
        par: &impl ChunkPar,
    ) -> Output {
        self.parse_with(input.into(), false, target_tokens, Some(par))
    }

    /// As [`TopEntryPoint::parse`], as an outline: each `fn` item's body a lazy node
    /// ([`OutlineStep::Lazy`], [`lazy_block_len`]) when it can be one, else parsed in full.
    pub fn parse_outline<'t>(&self, input: impl Into<Tokens<'t>>) -> Output {
        self.parse_with(input.into(), true, split::TARGET, None::<&SerialChunkPar>)
    }

    /// Run one grammar invocation to produce both resolved [`Output`] and a caller's projection.
    /// The caller's sink sees every grammar callback and controls early satisfaction.
    pub fn parse_with_sink<'t, S: Sink>(
        &self, input: impl Into<Tokens<'t>>, outline: bool, sink: S,
    ) -> (Output, S) {
        let input = input.into();
        let mirror = sink::EventMirror::new(input.len(), sink);
        let mut parser = parser::Parser::with_sink(input, outline, mirror);
        self.entry_fn()(&mut parser);
        parser.into_sink().finish()
    }

    /// Parses `input` and streams resolved CST steps with trivia from `lexed` directly into
    /// `sink` without encoding or decoding an intermediate [`Output`] `u32` stream. Returns
    /// whether every token of `lexed` was consumed.
    pub fn parse_into_tree<'t, S: TreeSink>(
        &self,
        input: impl Into<Tokens<'t>>,
        lexed: &LexedStr<'_>,
        outline: bool,
        sink: &mut S,
    ) -> bool {
        #[cfg(feature = "trace")]
        let _p = blaze_trace::info_span!(target: "blaze", "TopEntryPoint::parse_into_tree", ?self, outline).entered();
        let input = input.into();
        if *self == Self::SourceFile && input.len() >= split::TARGET {
            return drive_tree(lexed, sink, |drive| {
                split::source(input, outline, split::TARGET, None::<&SerialChunkPar>, drive);
            });
        }
        Reparser(self.entry_fn()).parse_into_tree(input, lexed, outline, sink)
    }

    /// Like [`Self::parse_into_tree`], with the indexed execution policy of
    /// [`Self::parse_chunked`]. Only the caller's thread touches the sink.
    pub fn parse_into_tree_chunked<'t, S: TreeSink>(
        &self,
        input: impl Into<Tokens<'t>>,
        lexed: &LexedStr<'_>,
        outline: bool,
        sink: &mut S,
        target_tokens: usize,
        par: &impl ChunkPar,
    ) -> bool {
        if *self != Self::SourceFile {
            return self.parse_into_tree(input, lexed, outline, sink);
        }
        let input = input.into();
        drive_tree(lexed, sink, |drive| {
            split::source(input, outline, target_tokens, Some(par), drive);
        })
    }

    fn entry_fn<S: Sink>(&self) -> fn(&'_ mut parser::Parser<'_, S>) {
        match self {
            TopEntryPoint::SourceFile => grammar::entry::top::source_file,
            TopEntryPoint::MacroStmts => grammar::entry::top::macro_stmts,
            TopEntryPoint::MacroItems => grammar::entry::top::macro_items,
            TopEntryPoint::Pattern => grammar::entry::top::pattern,
            TopEntryPoint::Type => grammar::entry::top::type_,
            TopEntryPoint::Expr => grammar::entry::top::expr,
            TopEntryPoint::MetaItem => grammar::entry::top::meta_item,
        }
    }

    fn parse_with<P: ChunkPar>(
        &self,
        input: Tokens<'_>,
        outline: bool,
        target: usize,
        par: Option<&P>,
    ) -> Output {
        #[cfg(feature = "trace")]
        let _p =
            blaze_trace::info_span!(target: "blaze", "TopEntryPoint::parse", ?self, outline).entered();
        let res = if *self == Self::SourceFile && (par.is_some() || input.len() >= target) {
            let mut output = Output::with_event_capacity(input.len().saturating_mul(3));
            split::source(input, outline, target, par, &mut output);
            output
        } else {
            let entry = Reparser(self.entry_fn());
            if outline { entry.parse_outline(input) } else { entry.parse(input) }
        };

        if cfg!(debug_assertions) {
            let mut depth = 0;
            let mut first = true;
            for step in res.steps() {
                assert!(depth > 0 || first);
                first = false;
                match step {
                    OutlineStep::Step(Step::Enter { .. }) => depth += 1,
                    OutlineStep::Step(Step::Exit) => depth -= 1,
                    OutlineStep::Step(Step::FloatSplit { ends_in_dot: has_pseudo_dot }) => {
                        depth -= 1 + usize::from(!has_pseudo_dot)
                    }
                    OutlineStep::Step(Step::Token { .. } | Step::Error { .. })
                    | OutlineStep::Lazy { .. } => (),
                }
            }
            assert!(!first, "no tree at all");
            assert_eq!(depth, 0, "unbalanced tree");
        }

        res
    }
}

/// A source file's parse told to `sink` step by step ([`Sink`]), with no list of events and no
/// [`Output`] made: what [`TopEntryPoint::SourceFile`] parses, by the same grammar. `outline`
/// is whether each `fn` item's body is left a lazy node ([`Sink::lazy`], [`lazy_block_len`])
/// when it can be one.
pub fn source_file_into<'t, S: Sink>(input: impl Into<Tokens<'t>>, outline: bool, sink: S) -> S {
    let mut p = parser::Parser::with_sink(input.into(), outline, sink);
    grammar::entry::top::source_file(&mut p);
    p.into_sink()
}

/// A `{ .. }` block's parse told to `sink`, every body in it parsed: what
/// `Reparser::for_node(BLOCK_EXPR, None, None)` parses, by the same grammar. The tokens start
/// with `{`, end with `}` and form a valid brace sequence.
pub fn block_into<'t, S: Sink>(tokens: impl Into<Tokens<'t>>, sink: S) -> S {
    let mut p = parser::Parser::with_sink(tokens.into(), false, sink);
    grammar::block(&mut p);
    p.into_sink()
}

/// Parse a prefix of the input as a given syntactic construct.
///
/// This is used by macro-by-example parser to implement things like `$i:item`
/// and the naming of variants follows the naming of macro fragments.
///
/// Note that this is generally non-optional -- the result is intentionally not
/// `Option<Output>`. The way MBE work, by the time we *try* to parse `$e:expr`
/// we already commit to expression. In other words, this API by design can't be
/// used to implement "rollback and try another alternative" logic.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrefixEntryPoint {
    Vis,
    Block,
    Stmt,
    Pat,
    PatTop,
    Ty,
    Expr,
    Path,
    Item,
    MetaItem,
}

impl PrefixEntryPoint {
    pub fn parse<'t>(&self, input: impl Into<Tokens<'t>>) -> Output {
        let entry_point: fn(&'_ mut parser::Parser<'_>) = match self {
            PrefixEntryPoint::Vis => grammar::entry::prefix::vis,
            PrefixEntryPoint::Block => grammar::entry::prefix::block,
            PrefixEntryPoint::Stmt => grammar::entry::prefix::stmt,
            PrefixEntryPoint::Pat => grammar::entry::prefix::pat,
            PrefixEntryPoint::PatTop => grammar::entry::prefix::pat_top,
            PrefixEntryPoint::Ty => grammar::entry::prefix::ty,
            PrefixEntryPoint::Expr => grammar::entry::prefix::expr,
            PrefixEntryPoint::Path => grammar::entry::prefix::path,
            PrefixEntryPoint::Item => grammar::entry::prefix::item,
            PrefixEntryPoint::MetaItem => grammar::entry::prefix::meta_item,
        };
        // A fragment never takes a bare `T is PAT`, so `$t:ty` matches what it matched before
        // `#![blaze::pattern_types]` existed.
        let mut p = parser::Parser::new_fragment(input);
        entry_point(&mut p);
        let (events, errors) = p.finish();
        event::process(events, errors)
    }
}

/// A parsing function for a specific braced-block, or for one item of a source file.
#[derive(Clone, Copy)]
pub struct Reparser(fn(&mut parser::Parser<'_>));

impl Reparser {
    /// If the node is a braced block, return the corresponding `Reparser`.
    pub fn for_node(
        node: SyntaxKind,
        first_child: Option<SyntaxKind>,
        parent: Option<SyntaxKind>,
    ) -> Option<Reparser> {
        grammar::reparser(node, first_child, parent).map(Reparser)
    }

    /// One item of a source file's top level, parsed as that level parses it. The parse goes
    /// on past the item when the tokens do (an error node for a `;` after it): take the item
    /// alone with [`Output::into_first_node`].
    pub fn top_level_item() -> Reparser {
        Reparser(grammar::top_level_item)
    }

    /// One associated item inside an impl's `comptime for` block.
    pub fn comptime_for_item() -> Reparser {
        Reparser(grammar::comptime_for_item)
    }

    /// One associated item of a `trait` block, parsed as `trait_item_list` parses it (so Rust
    /// 2015 trait methods may omit parameter names). As [`Reparser::top_level_item`], take the
    /// item alone with [`Output::into_first_node`].
    pub fn trait_item() -> Reparser {
        Reparser(grammar::trait_item)
    }

    /// Re-parse given tokens using this `Reparser`.
    ///
    /// For a block, tokens must start with `{`, end with `}` and form a valid brace
    /// sequence.
    pub fn parse<'t>(self, tokens: impl Into<Tokens<'t>>) -> Output {
        self.parse_with(parser::Parser::new(tokens))
    }

    /// As [`Reparser::parse`], as an outline ([`TopEntryPoint::parse_outline`]).
    pub fn parse_outline<'t>(self, tokens: impl Into<Tokens<'t>>) -> Output {
        self.parse_with(parser::Parser::new_outline(tokens))
    }

    /// Re-parses `tokens` and streams resolved CST steps with trivia from `lexed` directly into
    /// `sink` without an intermediate [`Output`] buffer. Returns whether every token of `lexed`
    /// was consumed.
    pub fn parse_into_tree<'t, S: TreeSink>(
        self,
        tokens: impl Into<Tokens<'t>>,
        lexed: &LexedStr<'_>,
        outline: bool,
        sink: &mut S,
    ) -> bool {
        let Reparser(r) = self;
        let mut p = match outline {
            true => parser::Parser::new_outline(tokens),
            false => parser::Parser::new(tokens),
        };
        r(&mut p);
        let (mut events, errors) = p.finish();
        drive_tree(lexed, sink, |drive| event::process_into(&mut events, errors, drive))
    }

    fn parse_with(self, mut p: parser::Parser<'_>) -> Output {
        let Reparser(r) = self;
        r(&mut p);
        let (events, errors) = p.finish();
        event::process(events, errors)
    }
}

fn drive_tree<S: TreeSink>(
    lexed: &LexedStr<'_>,
    sink: &mut S,
    emit: impl FnOnce(&mut shortcuts::TriviaDrive<'_, '_, S>),
) -> bool {
    let mut drive = shortcuts::TriviaDrive::new(lexed, sink);
    emit(&mut drive);
    drive.finish()
}
