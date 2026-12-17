//! THE ONE READING of where a syntactic element ends in this crate (end-state.md D167(d): one
//! walk per syntax). An element's extent is what the parser (crates/parser, the grammar every
//! fragment matcher here already parses with) takes for it, never a count of commas, `<` or `>`
//! over tokens: `<` and `>` delimit no token tree, and a comma sits inside `f::<A, B>()`,
//! `|a, b| a`, `HashMap<K, V>` and `T = HashMap<K, V>` without ending the element it is in.
//! Two hand walks that did count them gave today's two bugs (item.rs `element_end` on reth's
//! `ChainHardforks`, t1545; builtin.rs `cfg_select!` on a turbofish, t1800).
//!
//! Two readings, both from one parse:
//!
//! - [`Words::extent`]: where the element a parser entry point reads from a token ends (an
//!   argument expression, an attribute's meta), as a token index of the stream.
//! - [`item`]: the item parsed once into a [`Tree`], each node with its token range: what a
//!   derive's item is read from (adt.rs) and how its input is cfg-stripped, by removing whole
//!   parsed elements (item.rs `derive_input`).
//!
//! A parse that refuses is a typed [`ExtentError`] naming the innermost element it was in
//! (rule 3, 19): never an element cut short or quietly kept.
//!
//! The guard (rule 54, 73): astlog's `expand-hand-extent` (tools/astlog/rules) refuses a `','`,
//! `'<'` or `'>'` character literal in this crate's sources outside this file; a site that
//! matches one for another reason (the macro language's own separators, a delimiter it writes)
//! says why on an `astlog-ignore` line.

use core::{fmt, ops::Range};

use blaze_own::Alloc;
use blaze_own::cap::Vec;
use crate::atoms::wide;
use crate::guarded::{Guarded, guard};
use parser::{PrefixEntryPoint, Step, SyntaxKind};

use crate::{
    body::emit_words,
    tokens::{Delim, Token, TokenKind, TokenStream, index},
};

/// A syntactic element: what an extent is of, or what a refusal names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Extent {
    Item,
    Expr,
    /// An attribute's meta: `path`, `path(..)`, `path = expr`, `cfg(..)`, `cfg_attr(..)`.
    Meta,
    /// A record or tuple field, its attributes, visibility, type and default with it.
    Field,
    Variant,
    /// A lifetime, type or const parameter, its attributes, bounds and default with it.
    GenericParam,
    WherePredicate,
    Attr,
    Arm,
    Stmt,
}

impl Extent {
    /// Its name in a message.
    pub fn name(self) -> &'static str {
        match self {
            Extent::Item => "an item",
            Extent::Expr => "an expression",
            Extent::Meta => "an attribute's meta",
            Extent::Field => "a field",
            Extent::Variant => "a variant",
            Extent::GenericParam => "a generic parameter",
            Extent::WherePredicate => "a `where` predicate",
            Extent::Attr => "an attribute",
            Extent::Arm => "a match arm",
            Extent::Stmt => "a statement",
        }
    }

    /// A refusal of it, whole, for a writer that takes a static message (derive.rs `refuse`).
    pub fn refused(self) -> &'static str {
        match self {
            Extent::Item => "the item does not parse",
            Extent::Expr => "an expression of the item does not parse",
            Extent::Meta => "an attribute's meta does not parse",
            Extent::Field => "a field of the item does not parse",
            Extent::Variant => "a variant of the item does not parse",
            Extent::GenericParam => "a generic parameter of the item does not parse",
            Extent::WherePredicate => "a `where` predicate of the item does not parse",
            Extent::Attr => "an attribute of the item does not parse",
            Extent::Arm => "a match arm of the item does not parse",
            Extent::Stmt => "a statement of the item does not parse",
        }
    }

    /// The element a parser node is, when it is one a refusal names.
    fn of(kind: SyntaxKind) -> Option<Extent> {
        if matches!(kind, SyntaxKind::RECORD_FIELD | SyntaxKind::TUPLE_FIELD) {
            Some(Extent::Field)
        } else if kind == SyntaxKind::VARIANT {
            Some(Extent::Variant)
        } else if matches!(kind, SyntaxKind::TYPE_PARAM | SyntaxKind::LIFETIME_PARAM | SyntaxKind::CONST_PARAM) {
            Some(Extent::GenericParam)
        } else if kind == SyntaxKind::WHERE_PRED {
            Some(Extent::WherePredicate)
        } else if kind == SyntaxKind::ATTR {
            Some(Extent::Attr)
        } else if kind == SyntaxKind::MATCH_ARM {
            Some(Extent::Arm)
        } else if matches!(kind, SyntaxKind::LET_STMT | SyntaxKind::EXPR_STMT) {
            Some(Extent::Stmt)
        } else {
            None
        }
    }
}

/// A parser entry point an extent is read with: the elements that start a reading.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Prefix {
    Item,
    Expr,
    Meta,
}

impl Prefix {
    fn entry(self) -> PrefixEntryPoint {
        match self {
            Prefix::Item => PrefixEntryPoint::Item,
            Prefix::Expr => PrefixEntryPoint::Expr,
            Prefix::Meta => PrefixEntryPoint::MetaItem,
        }
    }

    fn extent(self) -> Extent {
        match self {
            Prefix::Item => Extent::Item,
            Prefix::Expr => Extent::Expr,
            Prefix::Meta => Extent::Meta,
        }
    }
}

/// Why an element has no extent.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExtentWhy {
    /// The parser refuses the tokens there (nothing of the element is there, or it is not
    /// Rust's syntax).
    Refused,
    /// The element ends before the tokens it is to take all of: tokens left after an item, or
    /// after an attribute's meta before its `]`.
    Trailing,
    /// Two elements of a list with no `,` between them.
    Unseparated,
    /// The element starts or ends inside an invisible group (a `macro_rules!` fragment) that it
    /// does not take whole.
    Unbalanced,
}

/// An element with no extent: which, why, and the token of the stream read where it stops.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ExtentError {
    pub what: Extent,
    pub why: ExtentWhy,
    pub token: u32,
}

impl fmt::Display for ExtentError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let why = match self.why {
            ExtentWhy::Refused => "the parser refuses it",
            ExtentWhy::Trailing => "tokens are left after it",
            ExtentWhy::Unseparated => "no `,` follows it",
            ExtentWhy::Unbalanced => "it cuts an invisible group",
        };
        write!(f, "{} does not parse: {why}, at token {}", self.what.name(), self.token)
    }
}

/// What follows an element ([`Words::after`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum After {
    End,
    Comma,
    Other,
}

/// No parent: the root's.
const ROOT: u32 = u32::MAX;

/// One node or token of a [`Tree`], in preorder.
#[derive(Clone, Copy, Debug)]
struct Node {
    kind: SyntaxKind,
    /// The node's tokens of the stream read: a node's balanced, an invisible group's
    /// delimiters taken only when it holds the whole group ([`Words::node_range`]); a token's
    /// without the invisible delimiters around it.
    start: u32,
    end: u32,
    parent: u32,
    /// The index past the node's subtree: the next sibling's, or the parent's next.
    past: u32,
    /// A token, not a node.
    leaf: bool,
}

/// An element parsed once, its nodes and tokens in preorder: what the readers of a derive's
/// item take ranges from.
pub(crate) struct Tree<'a> {
    nodes: Guarded<'a, Vec<Node>>,
    /// The token past the element.
    end: usize,
}

impl Tree<'_> {
    pub(crate) fn len(&self) -> usize {
        self.nodes.0.len()
    }

    pub(crate) fn kind(&self, node: usize) -> SyntaxKind {
        self.nodes.0.get(node).map_or(SyntaxKind::ERROR, |n| n.kind)
    }

    /// The node's tokens.
    pub(crate) fn range(&self, node: usize) -> Range<usize> {
        self.nodes.0.get(node).map_or(self.end..self.end, |n| wide(n.start)..wide(n.end))
    }

    pub(crate) fn parent(&self, node: usize) -> Option<usize> {
        let parent = self.nodes.0.get(node)?.parent;
        (parent != ROOT).then_some(wide(parent))
    }

    /// The index past the node's subtree.
    pub(crate) fn past(&self, node: usize) -> usize {
        self.nodes.0.get(node).map_or(self.len(), |n| wide(n.past))
    }

    /// The token past the element.
    pub(crate) fn end(&self) -> usize {
        self.end
    }

    /// The node's children, nodes and tokens, in order.
    pub(crate) fn children(&self, node: usize) -> impl Iterator<Item = usize> + '_ {
        let past = self.past(node);
        let mut at = node.saturating_add(1);
        core::iter::from_fn(move || {
            (at < past).then(|| {
                let child = at;
                at = self.past(child);
                child
            })
        })
    }

    /// Whether the entry is a token, not a node.
    pub(crate) fn is_token(&self, node: usize) -> bool {
        matches!(self.nodes.0.get(node), Some(n) if n.leaf)
    }

    /// The node's first child of `kind`.
    pub(crate) fn child(&self, node: usize, kind: SyntaxKind) -> Option<usize> {
        self.children(node).find(|&child| self.kind(child) == kind)
    }

    /// The node's descendants, nodes and tokens, in preorder.
    pub(crate) fn descendants(&self, node: usize) -> Range<usize> {
        node.saturating_add(1)..self.past(node)
    }

    /// The first token of the node's first token: a name's, a lifetime's `'`; never an
    /// invisible delimiter of a fragment the node is all of (a leaf's range has none).
    pub(crate) fn token(&self, node: usize) -> usize {
        let first = (node..self.past(node)).find(|&n| self.is_token(n)).unwrap_or(node);
        self.range(first).start
    }

    /// The tokens that removing the node from its list removes: the node, and the `,` that
    /// ends it when one does (the last element of a list without a trailing comma keeps the
    /// comma before it, as rustc's cfg-stripping leaves it).
    pub(crate) fn removal(&self, node: usize) -> Range<usize> {
        let range = self.range(node);
        let next = self.past(node);
        match self.nodes.0.get(next) {
            Some(after) if after.kind == SyntaxKind::COMMA && self.parent(next) == self.parent(node) => {
                range.start..wide(after.end)
            }
            Some(_) | None => range,
        }
    }
}

/// Invisible delimiters at one token boundary. The prefix depth is signed
/// so a malformed stream with extra closes still gives a typed refusal.
#[derive(Clone, Copy)]
struct Boundary {
    depth: i64,
    parent: u32,
    /// Consecutive opens to the left and closes to the right.
    opens: u32,
    closes: u32,
    /// First visible token at or after this boundary.
    visible: u32,
}

fn boundaries<'a>(tokens: &[Token]) -> Guarded<'a, Vec<Boundary>> using alloc: Alloc<'a> {
    let count = tokens.len().min(crate::limit::OUTPUT_BYTES / core::mem::size_of::<Boundary>());
    let mut storage = guard(Vec::<Boundary>::with_capacity(count + 1), alloc);
    let rows = &mut storage.0;
    let mut row = Boundary { depth: 0, parent: ROOT, opens: 0, closes: 0, visible: 0 };
    for (at, t) in tokens.iter().enumerate() {
        rows.push(row);
        match t.kind {
            TokenKind::Open(Delim::Invisible) => {
                row.depth += 1;
                row.parent = index(at);
                row.opens += 1;
            }
            TokenKind::Close(Delim::Invisible) => {
                row.depth -= 1;
                if row.parent != ROOT {
                    row.parent = rows.get(wide(row.parent)).map_or(ROOT, |open| open.parent);
                }
                row.opens = 0;
            }
            TokenKind::Ident { .. }
            | TokenKind::Literal { .. }
            | TokenKind::Punct { .. }
            | TokenKind::Open(Delim::Paren | Delim::Bracket | Delim::Brace)
            | TokenKind::Close(Delim::Paren | Delim::Bracket | Delim::Brace) => row.opens = 0,
        }
    }
    row.visible = index(tokens.len());
    rows.push(row);
    let mut next = row;
    for (at, (token, current)) in tokens.iter().zip(rows.iter_mut()).enumerate().rev() {
        match token.kind {
            TokenKind::Open(Delim::Invisible) => current.visible = next.visible,
            TokenKind::Close(Delim::Invisible) => {
                current.visible = next.visible;
                current.closes = next.closes + 1;
            }
            TokenKind::Ident { .. }
            | TokenKind::Literal { .. }
            | TokenKind::Punct { .. }
            | TokenKind::Open(Delim::Paren | Delim::Bracket | Delim::Brace)
            | TokenKind::Close(Delim::Paren | Delim::Bracket | Delim::Brace) => current.visible = index(at),
        }
        next = *current;
    }
    storage
}

/// A stream's parser words: what every extent of it is read from, converted once.
pub struct Words<'s, 'a> {
    tokens: &'s [Token],
    words: Guarded<'a, Vec<u32>>,
    word_at: Guarded<'a, Vec<u32>>,
    /// Inverse of word_at, empty for the identity mapping.
    first: Guarded<'a, Vec<u32>>,
    /// No boundary storage or range adjustment for ordinary streams.
    invisible: Option<Guarded<'a, Vec<Boundary>>>,
}

impl<'s, 'a> Words<'s, 'a> {
    /// Prepare a token stream for repeated syntax extent reads.
    pub fn new(stream: &'s TokenStream<'_>, alloc: Alloc<'a>) -> Words<'s, 'a> {
        with alloc = alloc {
            Self::read(stream)
        }
    }

    fn read(stream: &'s TokenStream<'_>) -> Self using alloc: Alloc<'a> {
        let tokens = stream.tokens();
        let capacity = tokens.len().min(crate::limit::OUTPUT_BYTES / core::mem::size_of::<u32>());
        let mut words = guard(Vec::<u32>::with_capacity(capacity + parser::Tokens::PAD), alloc);
        let mut word_at = guard(Vec::<u32>::with_capacity(capacity + 1), alloc);
        let count = emit_words(stream, |word| words.0.push(word), |at| word_at.0.push(at));
        let mut first = guard(Vec::<u32>::new(), alloc);
        if count != tokens.len() {
            first.0.reserve(count + 1);
            for (at, &word) in word_at.0.iter().enumerate() {
                if first.0.len() == wide(word) {
                    first.0.push(index(at));
                }
            }
        }
        // Each token starts at most one word. Invisible groups and joined
        // lifetimes are the only reasons this mapping can be shorter.
        let invisible = if count != tokens.len()
            && tokens.iter().any(|t| matches!(t.kind, TokenKind::Open(Delim::Invisible) | TokenKind::Close(Delim::Invisible)))
        {
            Some(boundaries(tokens))
        } else {
            None
        };
        Words { tokens, words, word_at, first, invisible }
    }

    /// The word the token `at` starts (the next one, for an invisible delimiter).
    fn word_of(&self, at: usize, prefix: Prefix) -> Result<usize, ExtentError> {
        self.word_at.0.get(at).map(|&word| wide(word))
            .ok_or(ExtentError { what: prefix.extent(), why: ExtentWhy::Refused, token: index(at) })
    }

    /// The first token whose word is `word` or later.
    fn token_at(&self, word: usize) -> usize {
        if self.first.0.is_empty() {
            word.min(self.tokens.len())
        } else {
            self.first.0.get(word).map_or(self.tokens.len(), |&at| wide(at))
        }
    }

    fn visible(&self, start: usize, end: usize) -> Option<usize> {
        match &self.invisible {
            Some(rows) => Some(wide(rows.0.get(start)?.visible).min(end)),
            None => Some(start),
        }
    }

    /// Extend both endpoints through adjacent delimiters to the shallowest
    /// depth reachable from both. Equal depths alone could be siblings:
    /// the enclosing opener must also be identical. This proves balance
    /// without revisiting the interior of each left-associated expression.
    fn balanced(&self, start: usize, end: usize, from: usize) -> Option<Range<usize>> {
        let Some(rows) = &self.invisible else { return Some(start..end) };
        let rows = &rows.0;
        let left = rows.get(start)?;
        let right = rows.get(end)?;
        let opens = wide(left.opens).min(start.checked_sub(from)?);
        let Ok(opens) = i64::try_from(opens) else { return None };
        let depth = (left.depth - opens).max(right.depth - i64::from(right.closes));
        if depth > left.depth || depth > right.depth {
            return None;
        }
        let Ok(before) = usize::try_from(left.depth - depth) else { return None };
        let Ok(after) = usize::try_from(right.depth - depth) else { return None };
        let s = start.checked_sub(before)?;
        let e = end.checked_add(after)?;
        (rows.get(s)?.parent == rows.get(e)?.parent).then_some(s..e)
    }

    /// Where the element `prefix` reads from the token `from` ends: the token past it, the
    /// invisible groups it opens closed.
    pub(crate) fn extent(&self, prefix: Prefix, from: usize, alloc: Alloc<'_>) -> Result<usize, ExtentError> {
        Ok(self.tree(prefix, from, alloc)?.end)
    }

    /// The token immediately after the Rust expression starting at `from`.
    pub fn expression_end(&self, from: usize, alloc: Alloc<'_>) -> Result<usize, ExtentError> {
        self.extent(Prefix::Expr, from, alloc)
    }

    /// What follows an element that ends at `end`: the stream's end, the `,` of a list, or
    /// another token.
    pub(crate) fn after(&self, end: usize) -> After {
        match self.tokens.get(end).map(|t| t.kind) {
            None => After::End,
            Some(TokenKind::Punct { char: ',', .. }) => After::Comma,
            Some(_) => After::Other,
        }
    }

    /// The elements `prefix` of the `,`-separated list that is all of `range`, a trailing comma
    /// taken: each one's tokens, its invisible groups whole.
    pub(crate) fn list<'b>(
        &self,
        prefix: Prefix,
        range: Range<usize>,
    ) -> Result<Guarded<'b, Vec<Range<usize>>>, ExtentError> using alloc: Alloc<'b> {
        let mut out = guard(Vec::<Range<usize>>::new(), alloc);
        self.visit_list(prefix, range, |piece, _| with alloc = alloc { out.0.push(piece) })?;
        Ok(out)
    }

    /// Visit each parse before dropping its tree, so readers needing child nodes
    /// don't have to parse the expression a second time.
    pub(crate) fn visit_list(
        &self,
        prefix: Prefix,
        range: Range<usize>,
        mut visit: impl FnMut(Range<usize>, &Tree<'_>),
    ) -> Result<(), ExtentError> using alloc: Alloc<'_> {
        if range.start > range.end || range.end > self.tokens.len() {
            return Err(ExtentError { what: prefix.extent(), why: ExtentWhy::Refused, token: index(self.tokens.len()) });
        }
        let mut at = range.start;
        let mut window = guard(Vec::<u32>::new(), alloc);
        while at < range.end {
            // Tokens::new validates every word. Charge that scan to this element
            // alone, using the same forward-only lookahead bound as parse_fragment.
            // Geometric growth bounds total words parsed by O(element length).
            let refused = ExtentError { what: prefix.extent(), why: ExtentWhy::Refused, token: index(at) };
            let suffix = self.words.0.get(self.word_of(at, prefix)?..).ok_or(refused)?;
            let available = suffix.len().checked_sub(parser::Tokens::PAD).ok_or(refused)?;
            let mut size = 16usize;
            let output = loop {
                if size >= available {
                    break prefix.entry().parse(parser::Tokens::new(suffix, true));
                }
                window.0.clear();
                window.0.extend_from_slice(suffix.get(..size).ok_or(refused)?);
                window.0.extend_from_slice(&[parser::Tokens::EOF_WORD; parser::Tokens::PAD]);
                let parsed = prefix.entry().parse(parser::Tokens::new(&window.0, true));
                if crate::rules::consumed(&parsed) + crate::rules::LOOKAHEAD <= size {
                    break parsed;
                }
                size = size.saturating_mul(2);
            };
            let tree = self.tree_in(prefix, at, output)?;
            let end = tree.end();
            if end > range.end {
                return Err(ExtentError { what: prefix.extent(), why: ExtentWhy::Trailing, token: index(range.end) });
            }
            visit(at..end, &tree);
            if end == range.end {
                break;
            }
            if !matches!(self.tokens.get(end).map(|t| t.kind), Some(TokenKind::Punct { char: ',', .. })) {
                return Err(ExtentError { what: prefix.extent(), why: ExtentWhy::Unseparated, token: index(end) });
            }
            at = end + 1;
        }
        Ok(())
    }

    /// The element `prefix` reads from the token `from`, parsed into a [`Tree`] in `alloc`.
    pub(crate) fn tree<'b>(&self, prefix: Prefix, from: usize, alloc: Alloc<'b>) -> Result<Tree<'b>, ExtentError> {
        if from >= self.tokens.len() {
            return Err(ExtentError { what: prefix.extent(), why: ExtentWhy::Refused, token: index(self.tokens.len()) });
        }
        let suffix = self.words.0.get(self.word_of(from, prefix)?..)
            .filter(|words| words.len() >= parser::Tokens::PAD)
            .ok_or(ExtentError { what: prefix.extent(), why: ExtentWhy::Refused, token: index(from) })?;
        let output = prefix.entry().parse(parser::Tokens::new(suffix, true));
        with alloc = alloc {
            self.tree_in(prefix, from, output)
        }
    }

    fn tree_in<'b>(
        &self,
        prefix: Prefix,
        from: usize,
        output: parser::Output,
    ) -> Result<Tree<'b>, ExtentError> using alloc: Alloc<'b> {
        let base = self.word_of(from, prefix)?;
        let mut node_storage = guard(Vec::<Node>::new(), alloc);
        let mut open_storage = guard(Vec::<u32>::new(), alloc);
        let nodes = &mut node_storage.0;
        let open = &mut open_storage.0;
        let mut word = base;
        // Word ranges first; tokens once the parse is whole.
        fn leaf(nodes: &mut Vec<Node>, parent: u32, kind: SyntaxKind, word: usize, n: usize) using alloc: Alloc<'_> {
            let past = index(nodes.len() + 1);
            nodes.push(Node { kind, start: index(word), end: index(word + n), parent, past, leaf: true });
        }
        for step in output.iter() {
            // Nodes include nonterminals, so the stream's u32 bound alone does
            // not prove that the next node and its one-past index fit.
            if nodes.len() >= crate::limit::OUTPUT_BYTES / core::mem::size_of::<Node>() {
                return Err(ExtentError { what: prefix.extent(), why: ExtentWhy::Refused, token: index(self.token_at(word)) });
            }
            match step {
                Step::Enter { kind } => {
                    let parent = open.last().copied().unwrap_or(ROOT);
                    open.push(index(nodes.len()));
                    nodes.push(Node { kind, start: index(word), end: index(word), parent, past: 0, leaf: false });
                }
                Step::Exit => {
                    let Some(node) = open.pop() else {
                        return Err(ExtentError { what: prefix.extent(), why: ExtentWhy::Refused, token: index(self.token_at(word)) });
                    };
                    let past = index(nodes.len());
                    let Some(node) = nodes.get_mut(wide(node)) else {
                        return Err(ExtentError { what: prefix.extent(), why: ExtentWhy::Refused, token: index(self.token_at(word)) });
                    };
                    (node.end, node.past) = (index(word), past);
                }
                Step::Token { kind, n_input_tokens } => {
                    let parent = open.last().copied().unwrap_or(ROOT);
                    leaf(nodes, parent, kind, word, usize::from(n_input_tokens));
                    word += usize::from(n_input_tokens);
                }
                Step::FloatSplit { ends_in_dot } => {
                    let parent = open.last().copied().unwrap_or(ROOT);
                    leaf(nodes, parent, SyntaxKind::FLOAT_NUMBER, word, 1);
                    word += 1;
                    // `parser::Output` tombstones one `Event::Finish` after `FloatSplitHack` and
                    // expects the consumer to close the open `FIELD_EXPR` node(s) (1 when
                    // `ends_in_dot`, 2 otherwise — see `parser::shortcuts::do_float_split`).
                    let exits = if ends_in_dot { 1 } else { 2 };
                    for _ in 0..exits {
                        let Some(node) = open.pop() else {
                            return Err(ExtentError { what: prefix.extent(), why: ExtentWhy::Refused, token: index(self.token_at(word)) });
                        };
                        let past = index(nodes.len());
                        let Some(node) = nodes.get_mut(wide(node)) else {
                            return Err(ExtentError { what: prefix.extent(), why: ExtentWhy::Refused, token: index(self.token_at(word)) });
                        };
                        (node.end, node.past) = (index(word), past);
                    }
                }
                Step::Error { .. } => {
                    let what = open.iter().rev().find_map(|&n| Extent::of(nodes.get(wide(n))?.kind)).unwrap_or(prefix.extent());
                    return Err(ExtentError { what, why: ExtentWhy::Refused, token: index(self.token_at(word).max(from)) });
                }
            }
        }
        if word == base || !open.is_empty() {
            return Err(ExtentError { what: prefix.extent(), why: ExtentWhy::Refused, token: index(from) });
        }
        for at in 0..nodes.len() {
            let refused = ExtentError { what: prefix.extent(), why: ExtentWhy::Refused, token: index(from) };
            let node = *nodes.get(at).ok_or(refused)?;
            let range = match node.leaf {
                // A token: without the invisible delimiters before it (a lifetime from its `'`).
                true => {
                    let start = self.token_at(wide(node.start)).max(from);
                    let end = self.token_at(wide(node.end)).max(start);
                    self.visible(start, end).map(|visible| visible..end)
                }
                false => self.node_range(wide(node.start), wide(node.end), from),
            };
            let Some(range) = range else {
                // The innermost element the node is part of, itself included.
                let mut owner = Some(at);
                let what = loop {
                    let Some(n) = owner else { break prefix.extent() };
                    let ancestor = nodes.get(n).ok_or(refused)?;
                    if let Some(what) = Extent::of(ancestor.kind) {
                        break what;
                    }
                    owner = (ancestor.parent != ROOT).then_some(wide(ancestor.parent));
                };
                let token = self.token_at(wide(node.start)).max(from);
                return Err(ExtentError { what, why: ExtentWhy::Unbalanced, token: index(token) });
            };
            let entry = nodes.get_mut(at).ok_or(refused)?;
            (entry.start, entry.end) = (index(range.start), index(range.end));
        }
        let start = from;
        let end = self.token_at(word).max(start);
        let end = self
            .balanced(start, end, start)
            .map(|range| range.end)
            .ok_or(ExtentError { what: prefix.extent(), why: ExtentWhy::Unbalanced, token: index(start) })?;
        Ok(Tree { nodes: node_storage, end })
    }

    /// The tokens of the node whose words are `start..end`, none before `from`. An invisible
    /// group (a fragment a macro transcribed, which rustc reads as one parsed unit) is the
    /// node's whole or not at all: the range runs from the node's first token to its last, and
    /// takes a group's delimiters only when it holds every token of that group. So a node
    /// within a fragment (the path `concat` of the expression `concat!(..)` that is all of a
    /// `$msg:expr`) stays within it, and one that is all of it, or goes on past it, takes it
    /// whole. `None` when the node cuts a group: it starts inside one and ends past it with
    /// other tokens of the group before its own (or the reverse). The ranges are over the
    /// stream's own tokens, never a flattened copy: each keeps its marks, and an output cut
    /// from them keeps the groups that make a fragment one operand.
    fn node_range(&self, start: usize, end: usize, from: usize) -> Option<Range<usize>> {
        let s = self.token_at(start).max(from);
        let e = self.token_at(end).max(s);
        self.balanced(self.visible(s, e)?, e, from)
    }
}

/// The meta of the attribute node `attr` of `tree`, a parse of `stream` (`cfg(x)` of
/// `#[cfg(x)]`): its tokens without the invisible groups that are all of it, as `#[$attr]`
/// writes a `$attr:meta` fragment; empty at the attribute's end when it holds no meta.
pub(crate) fn meta_of(stream: &TokenStream<'_>, tree: &Tree<'_>, attr: usize) -> Range<usize> {
    let Some(meta) = tree.children(attr).find(|&c| !tree.is_token(c)) else {
        let end = tree.range(attr).end;
        return end..end;
    };
    stream.peel_invisible(tree.range(meta))
}

/// The item that is all of `stream`, parsed once into a [`Tree`] in `alloc`: its root is node
/// 0, and tokens left after it are refused.
pub(crate) fn item<'b>(stream: &TokenStream<'_>, alloc: Alloc<'b>) -> Result<Tree<'b>, ExtentError> {
    let words = Words::new(stream, alloc);
    let tree = words.tree(Prefix::Item, 0, alloc)?;
    if tree.end != stream.len() {
        return Err(ExtentError { what: Extent::Item, why: ExtentWhy::Trailing, token: index(tree.end) });
    }
    Ok(tree)
}

#[cfg(test)]
mod tests {
    use super::{Delim, Prefix, SyntaxKind, TokenStream, Words};
    use crate::tokens::{Ctx, Edition, Spacing};

    #[test]
    fn left_associated_nodes_keep_exact_token_ranges() {
        let alloc = blaze_own::testing::heap().alloc();
        let ctx = Ctx::root(Edition::E2021);
        for wrapped in [false, true] {
            let mut stream = TokenStream::new_in(alloc);
            let terms = 4096;
            for i in 0..terms {
                if i != 0 {
                    crate::ok(stream.punct('+', Spacing::Alone, ctx));
                }
                if wrapped {
                    crate::ok(stream.open(Delim::Invisible, ctx));
                }
                crate::ok(stream.ident("x", ctx));
                if wrapped {
                    crate::ok(stream.close(Delim::Invisible, ctx));
                }
            }
            let words = Words::new(&stream, alloc);
            assert_eq!(words.invisible.is_some(), wrapped);
            let tree = crate::ok(words.tree(Prefix::Expr, 0, alloc));
            assert_eq!(tree.end(), stream.len());
            let mut n = terms;
            for node in 0..tree.len() {
                if tree.kind(node) == SyntaxKind::BIN_EXPR {
                    assert_eq!(tree.range(node), 0..n * (if wrapped { 4 } else { 2 }) - 1);
                    n -= 1;
                }
            }
            assert_eq!(n, 1);
        }
    }

    #[test]
    fn adjacent_fragments_at_equal_depth_have_distinct_parents() {
        let alloc = blaze_own::testing::heap().alloc();
        let ctx = Ctx::root(Edition::E2021);
        let mut stream = TokenStream::new_in(alloc);
        let depth = 4096;
        for _ in 0..depth {
            crate::ok(stream.open(Delim::Invisible, ctx));
        }
        for _ in 0..2 {
            crate::ok(stream.open(Delim::Invisible, ctx));
            crate::ok(stream.ident("x", ctx));
            crate::ok(stream.ident("y", ctx));
            crate::ok(stream.close(Delim::Invisible, ctx));
        }
        for _ in 0..depth {
            crate::ok(stream.close(Delim::Invisible, ctx));
        }
        let words = Words::new(&stream, alloc);
        assert_eq!(stream.peel_invisible(0..stream.len()), depth..depth + 8);
        assert_eq!(words.node_range(0, 4, 0), Some(0..stream.len()));
        assert_eq!(words.node_range(0, 2, 0), Some(depth..depth + 4));
        assert_eq!(words.node_range(1, 3, 0), None);
        assert_eq!(words.node_range(0, 4, depth + 1), None);
    }
}
