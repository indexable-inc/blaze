//! [`TokensBuilder`]: what an expander writes its output with, one token at a time, then
//! [`TokensBuilder::finish`] writes the record's bytes once. Everything [`crate::Tokens::open`]
//! checks is checked here first, by the same functions, so a finished record always opens.
//!
//! The builder's columns live in the arena its caller borrows for `'b` and do not carry it:
//! each method that may grow one takes the [`Arena`] first, and nothing is freed (the arena's
//! reset frees it all). The record's bytes are written once, by [`Writer`] over the arena's
//! [`Bump`](blaze_own::Bump) handle, and handed back as a slice of the arena, so they are the
//! bytes the allocator-carrying builder wrote.

use core::fmt;
use core::hash::BuildHasher;
use core::mem::size_of_val;

use blaze_format_core::{Own, Placed, Slice, Unfit, Writer, WriterOpts};
use blaze_hash::{FixedState, FrameMap};
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, Arena, LinearGuard, replace_linear};

use crate::form::{
    Ctx, CtxNode, MAX_TOKENS, NO_LEXEME, NodeRow, Origin, PAD, TOKENS_SCHEMA, TokenRange,
    TokensRoot, check_word, lexeme_span, needs_lexeme, wide,
};

/// One token as the writer hands it over.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NewToken<'t> {
    /// The parser's word for it, exactly as `parser::Tokens` takes it: kind, contextual kind,
    /// edition, and the [`parser::JOINT`], [`parser::FRAGMENT`] and syntax-extension bits the
    /// writer's conversion sets (blaze-expand `rules::words_of`).
    pub word: u32,
    /// Its text as a lexer reads it from source: an identifier with its `r#`, a lifetime with
    /// its `'`, a literal with its quotes, prefix and suffix. `None`, or the kind's own text,
    /// for a kind whose text is fixed (a punctuation, a delimiter, a keyword).
    pub lexeme: Option<&'t str>,
    /// Whether the stream records `Spacing::Joint`. A source-only `JointHidden`
    /// is omitted by blaze-expand, independently of the parser's JOINT flag.
    pub joined: bool,
    /// Its hygiene context: a root, or one [`TokensBuilder::context`] gave.
    /// Its innermost edition must match the parser word.
    pub ctx: Ctx,
    pub origin: Origin,
}

/// Why the builder refused a token, a context or a group.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BuildError {
    /// Token `token`'s word is none the parser takes: `what` says why.
    Word { token: u32, what: &'static str },
    /// Token `token` has no lexeme where its kind needs one, or one its kind's text is not.
    Lexeme { token: u32, what: &'static str },
    /// Token `token` names a context the builder has not made.
    Context { token: u32 },
    /// A context whose parent the builder has not made.
    Parent,
    /// Group `row` (in the order given): `what` says why.
    Group { row: u32, what: &'static str },
    /// A record size or nesting limit was exceeded.
    TooLarge { what: &'static str },
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BuildError::Word { token, what } => write!(f, "token record, token {token}: {what}"),
            BuildError::Lexeme { token, what } => write!(f, "token record, token {token}: {what}"),
            BuildError::Context { token } => {
                write!(f, "token record, token {token}: a context the builder has not made")
            }
            BuildError::Parent => {
                f.write_str("token record: a context whose parent the builder has not made")
            }
            BuildError::Group { row, what } => write!(f, "token record, group {row}: {what}"),
            BuildError::TooLarge { what } => {
                write!(f, "token record exceeds the limit for {what}")
            }
        }
    }
}

impl core::error::Error for BuildError {}

/// The writer of one token record, every column in the arena borrowed for `'b` (passed to each
/// method that may grow one): 11 columns of 16 bytes and two 24-byte tables, 224 bytes.
pub struct TokensBuilder<'b> {
    words: CompactVec<u32>,
    lexeme_of: CompactVec<u32>,
    ctxs: CompactVec<u32>,
    origin_values: CompactVec<u32>,
    origin_tags: CompactVec<u8>,
    joined: CompactVec<u64>,
    lexeme_ends: CompactVec<u32>,
    lexeme_bytes: CompactVec<u8>,
    /// A lexeme's hash to the last lexeme of that hash; `chain[k]` the one before `k`. Only
    /// looked up and inserted, never walked: its order reaches no byte of the record.
    lexeme_heads: FrameMap<'b, u64, u32>,
    chain: CompactVec<u32>,
    nodes: CompactVec<NodeRow>,
    node_indexes: FrameMap<'b, CtxNode, u32>,
    groups: CompactVec<TokenRange>,
}

// The public builder can be abandoned before finish, including on a failed expansion.
// All columns are arena-backed and Copy. Consume them just as DropWith<Arena> does.
impl Drop for TokensBuilder<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.words, CompactVec::new()).drop_in_bump();
        replace_linear(&mut self.lexeme_of, CompactVec::new()).drop_in_bump();
        replace_linear(&mut self.ctxs, CompactVec::new()).drop_in_bump();
        replace_linear(&mut self.origin_values, CompactVec::new()).drop_in_bump();
        replace_linear(&mut self.origin_tags, CompactVec::new()).drop_in_bump();
        replace_linear(&mut self.joined, CompactVec::new()).drop_in_bump();
        replace_linear(&mut self.lexeme_ends, CompactVec::new()).drop_in_bump();
        replace_linear(&mut self.lexeme_bytes, CompactVec::new()).drop_in_bump();
        replace_linear(&mut self.chain, CompactVec::new()).drop_in_bump();
        replace_linear(&mut self.nodes, CompactVec::new()).drop_in_bump();
        replace_linear(&mut self.groups, CompactVec::new()).drop_in_bump();
    }
}

// Each call may supply a different live arena. Never pass an old block to the new
// allocator's grow hook. Copy into a fresh, geometrically sized block on overflow.
#[inline]
fn append_column<T: Copy>(
    column: &mut CompactVec<T>,
    values: &[T],
) -> Result<(), BuildError> using alloc: Alloc<'_> {
    let capacity = column.capacity();
    if capacity != 0 && values.len() > capacity - column.len() {
        let required = column.len().checked_add(values.len())
            .ok_or(BuildError::TooLarge { what: "token column length" })?;
        let doubled = capacity.saturating_mul(2).min(crate::form::at(u32::MAX));
        let mut next = LinearGuard::new(
            CompactVec::with_capacity(required.max(doubled)),
            |v: CompactVec<T>| v.drop_in_bump(),
        );
        next.extend_from_slice(column.as_slice());
        replace_linear(column, LinearGuard::dismiss(next)).drop_in_bump();
    }
    column.extend_from_slice(values);
    Ok(())
}

impl<'b> TokensBuilder<'b> {
    /// An empty builder: nothing allocated until the first token, context or group.
    pub const fn new() -> TokensBuilder<'b> {
        TokensBuilder {
            words: CompactVec::new(),
            lexeme_of: CompactVec::new(),
            ctxs: CompactVec::new(),
            origin_values: CompactVec::new(),
            origin_tags: CompactVec::new(),
            joined: CompactVec::new(),
            lexeme_ends: CompactVec::new(),
            lexeme_bytes: CompactVec::new(),
            lexeme_heads: FrameMap::new(),
            chain: CompactVec::new(),
            nodes: CompactVec::new(),
            node_indexes: FrameMap::new(),
            groups: CompactVec::new(),
        }
    }

    /// How many tokens are pushed.
    pub fn len(&self) -> usize {
        self.lexeme_of.len()
    }

    /// The context of `node`: the one made before for an equal node, else a new one after
    /// every earlier one, so the table is a function of the order contexts are first asked
    /// for. A chain may contain at most 1024 marks above its root.
    pub fn context(&mut self, arena: Arena<'b>, node: CtxNode) -> Result<Ctx, BuildError> {
        if !Ctx::is_in(node.parent.raw(), self.nodes.len()) {
            return Err(BuildError::Parent);
        }
        if let Some(&index) = self.node_indexes.get(&node) {
            return Ok(Ctx::of_node(index));
        }
        if !crate::form::fits_mark_depth(node.parent, &self.nodes) {
            return Err(BuildError::TooLarge { what: "hygiene depth (1024 marks)" });
        }
        let index = u32::try_from(self.nodes.len())
            .ok()
            .filter(|&index| index < MAX_TOKENS)
            .ok_or(BuildError::TooLarge { what: "contexts" })?;
        with alloc = arena.alloc() { append_column(&mut self.nodes, &[NodeRow::of(node)])? };
        let previous = self.node_indexes.insert(&arena, node, index);
        debug_assert!(previous.is_none());
        Ok(Ctx::of_node(index))
    }

    /// Appends `token`, giving its index.
    pub fn push(&mut self, arena: Arena<'b>, token: NewToken<'_>) -> Result<u32, BuildError> {
        let index = u32::try_from(self.len())
            .ok()
            // Tokens::open checks the count after this push against the exclusive limit.
            .filter(|&index| index < MAX_TOKENS - 1)
            .ok_or(BuildError::TooLarge { what: "tokens" })?;
        // Interning changes first-seen order. A rejected token must leave it intact.
        let edition = token.ctx.edition(&self.nodes).ok_or(BuildError::Context { token: index })?;
        let kind = check_word(token.word, edition)
            .map_err(|what| BuildError::Word { token: index, what })?;
        let lexeme = match (needs_lexeme(kind), token.lexeme) {
            (true, Some(text)) if !text.is_empty() || kind == parser::SyntaxKind::ERROR => {
                self.lexeme(arena, text)?
            }
            (true, None | Some(_)) => {
                return Err(BuildError::Lexeme {
                    token: index,
                    what: "missing lexeme or empty spelling for a non-error token",
                });
            }
            (false, None) => NO_LEXEME,
            (false, Some(text)) if kind.fixed_text() == Some(text) => NO_LEXEME,
            (false, Some(_)) => {
                return Err(BuildError::Lexeme {
                    token: index,
                    what: "a lexeme other than the fixed text of the token's kind",
                });
            }
        };
        let (tag, value) = token.origin.parts();
        let bit = self.len();
        with alloc = arena.alloc() {
            append_column(&mut self.words, &[token.word])?;
            append_column(&mut self.lexeme_of, &[lexeme])?;
            append_column(&mut self.ctxs, &[token.ctx.raw()])?;
            append_column(&mut self.origin_values, &[value])?;
            append_column(&mut self.origin_tags, &[tag])?;
            if bit % 64 == 0 {
                append_column(&mut self.joined, &[u64::from(token.joined)])?;
            } else if token.joined {
                let Some(word) = self.joined.last_mut() else {
                    unreachable!("the first token of every 64 starts a joined word");
                };
                *word |= 1u64 << (bit % 64);
            }
        };
        Ok(index)
    }

    /// An invisible group over `range`: a `macro_rules!` fragment the expansion passes on,
    /// which a nested call's matcher takes as one. Groups come sorted by start, a group before
    /// those inside it; their ends are checked against the tokens at [`TokensBuilder::finish`].
    pub fn group(&mut self, arena: Arena<'b>, range: TokenRange) -> Result<(), BuildError> {
        let row = u32::try_from(self.groups.len())
            .ok()
            .filter(|&row| row < u32::MAX)
            .ok_or(BuildError::TooLarge { what: "groups" })?;
        if range.end < range.start {
            return Err(BuildError::Group { row, what: "a range that ends before it starts" });
        }
        if matches!(self.groups.last(), Some(last) if !in_order(*last, range)) {
            return Err(BuildError::Group {
                row,
                what: "a group before one it follows: groups are sorted by start, outer first",
            });
        }
        with alloc = arena.alloc() { append_column(&mut self.groups, &[range])? };
        Ok(())
    }

    /// The record's bytes, in the arena for `'b`: equal tokens, contexts and groups pushed in
    /// the same order give equal bytes (rule 25). Mutable, so a test can break one field.
    /// Visible delimiters and invisible groups must nest together.
    /// Each may nest up to 1024 levels independently.
    pub fn finish(mut self, arena: Arena<'b>) -> Result<&'b mut [u8], BuildError> {
        let tokens = self.len();
        for (row, group) in self.groups.iter().enumerate() {
            if crate::form::at(group.end) > tokens {
                let Ok(row) = u32::try_from(row) else {
                    return Err(BuildError::TooLarge { what: "groups" });
                };
                return Err(BuildError::Group { row, what: "a group past the last token" });
            }
        }
        crate::form::check_delimiters(&self.words, &self.groups)
            .map_err(|(token, what)| BuildError::Word { token, what })?;
        crate::form::check_groups(&self.words, &self.groups)
            .map_err(|(row, what)| BuildError::Group { row, what })?;
        with alloc = arena.alloc() {
            append_column(&mut self.words, &[parser::Tokens::EOF_WORD; PAD])?;
        };
        // The first root field must reach back over every column with an i32.
        // Reject impossible records before allocating a second copy in the arena.
        // slice_as below checks the exact distances, including alignment padding.
        let columns = [
            size_of_val(self.words.as_slice()),
            size_of_val(self.lexeme_of.as_slice()),
            size_of_val(self.ctxs.as_slice()),
            size_of_val(self.origin_values.as_slice()),
            size_of_val(self.origin_tags.as_slice()),
            size_of_val(self.joined.as_slice()),
            size_of_val(self.lexeme_ends.as_slice()),
            size_of_val(self.lexeme_bytes.as_slice()),
            size_of_val(self.nodes.as_slice()),
            size_of_val(self.groups.as_slice()),
        ];
        let mut payload = 0usize;
        for &bytes in &columns {
            payload = payload.saturating_add(bytes);
        }
        let overhead = blaze_format_core::HEADER_LEN + size_of::<TokensRoot>()
            + (columns.len() + 1) * (blaze_format_core::ALIGN - 1);
        if payload > crate::form::at(i32::MIN.unsigned_abs())
            || isize::try_from(payload.saturating_add(overhead)).is_err()
        {
            return Err(BuildError::TooLarge { what: "bytes in a relative column offset" });
        }
        // `Writer` grows its buffer across calls, so it holds an allocator (unmanaged-conversion
        // step 9): the arena's `Bump` handle, whose buffer `into_bump_slice` hands back for `'b`.
        let mut out = Writer::new(WriterOpts { schema: TOKENS_SCHEMA, alloc: Own(arena.bump()), capacity: None });
        let words = Placed::push(&mut out, &self.words);
        let lexeme_of = Placed::push(&mut out, &self.lexeme_of);
        let ctxs = Placed::push(&mut out, &self.ctxs);
        let origin_values = Placed::push(&mut out, &self.origin_values);
        let origin_tags = Placed::push(&mut out, &self.origin_tags);
        let joined = Placed::push(&mut out, &self.joined);
        let lexeme_ends = Placed::push(&mut out, &self.lexeme_ends);
        let lexeme_bytes = Placed::push(&mut out, &self.lexeme_bytes);
        let nodes = Placed::push(&mut out, &self.nodes);
        let groups = Placed::push(&mut out, &self.groups);
        let at = out.next::<TokensRoot>();
        // TokensRoot is repr(C) with padding ruled out by assert_declared. Each Slice<T> has the same
        // offset and length words. Advance in TokensRoot declaration order.
        let mut next = at;
        let mut field = || {
            let here = next;
            next += wide(size_of::<Slice<u8>>());
            here
        };
        let too_far = |cause| BuildError::TooLarge {
            what: match cause {
                Unfit::Far { .. } => "bytes in a relative column offset",
                Unfit::Long { .. } => "entries in a column",
                Unfit::Forward { .. } => "a backward column reference",
            },
        };
        let root = TokensRoot {
            words: words.slice_as(field()).map_err(too_far)?,
            lexeme_of: lexeme_of.slice_as(field()).map_err(too_far)?,
            ctxs: ctxs.slice_as(field()).map_err(too_far)?,
            origin_values: origin_values.slice_as(field()).map_err(too_far)?,
            origin_tags: origin_tags.slice_as(field()).map_err(too_far)?,
            joined: joined.slice_as(field()).map_err(too_far)?,
            lexeme_ends: lexeme_ends.slice_as(field()).map_err(too_far)?,
            lexeme_bytes: lexeme_bytes.slice_as(field()).map_err(too_far)?,
            nodes: nodes.slice_as(field()).map_err(too_far)?,
            groups: groups.slice_as(field()).map_err(too_far)?,
        };
        debug_assert_eq!(next, at + wide(size_of::<TokensRoot>()));
        let written = out.push(&root);
        debug_assert_eq!(written, at);
        Ok(out.finish(at).into_bump_slice())
    }

    /// The number of lexeme `text`: the one it was given when first seen, else the next.
    fn lexeme(&mut self, arena: Arena<'b>, text: &str) -> Result<u32, BuildError> {
        let hash = FixedState.hash_one(text.as_bytes());
        let mut seen = self.lexeme_heads.get(&hash).copied();
        while let Some(index) = seen {
            let k = crate::form::at(index);
            let Some(bytes) = lexeme_span(&self.lexeme_ends, k)
                .and_then(|span| self.lexeme_bytes.as_slice().get(span)) else {
                unreachable!("the lexeme table contains only complete byte ranges");
            };
            if bytes == text.as_bytes() {
                return Ok(index);
            }
            let Some(&previous) = self.chain.as_slice().get(k) else {
                unreachable!("every interned lexeme has a chain entry");
            };
            seen = match previous {
                NO_LEXEME => None,
                before => Some(before),
            };
        }
        let k = u32::try_from(self.lexeme_ends.len())
            .ok()
            .filter(|&k| k < NO_LEXEME)
            .ok_or(BuildError::TooLarge { what: "lexemes" })?;
        let end = self
            .lexeme_bytes
            .len()
            .checked_add(text.len())
            .and_then(|end| u32::try_from(end).ok())
            // The first column always contains at least the parser pad.
            .filter(|&end| end < i32::MIN.unsigned_abs())
            .ok_or(BuildError::TooLarge { what: "lexeme bytes" })?;
        with alloc = arena.alloc() {
            append_column(&mut self.lexeme_bytes, text.as_bytes())?;
            append_column(&mut self.lexeme_ends, &[end])?;
        };
        let before = self.lexeme_heads.insert(&arena, hash, k);
        with alloc = arena.alloc() { append_column(&mut self.chain, &[before.unwrap_or(NO_LEXEME)])? };
        Ok(k)
    }
}

impl Default for TokensBuilder<'_> {
    fn default() -> Self {
        TokensBuilder::new()
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<TokensBuilder<'static>>() == 224);

/// Whether group `next` may follow group `last`: a later start, or the same start and an end
/// no later (the outer group first).
pub(crate) fn in_order(last: TokenRange, next: TokenRange) -> bool {
    last.start < next.start || (last.start == next.start && next.end <= last.end)
}
