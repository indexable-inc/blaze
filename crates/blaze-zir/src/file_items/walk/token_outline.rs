//! The outline of a token record (drive.md D122 rule 3, "`outline_tokens` from tokens"): the
//! items an expansion declares, read from its token record with no text, no lexer and no byte.
//!
//! The record's words go to the item grammar as they are ([`Tokens::parser_tokens`]: the
//! parser's words with their pad, each with the `JOINT` bit its writer set, so which tokens are
//! joined is the record's own fact and nothing is re-joined from where tokens stand in a text).
//! As in [`crate::file_items::outline`], a stack tracks the nodes open at each step. Every grammar node
//! directly in the file or in an entry's list ([`is_list`]) gets an entry, including item
//! forms the text outline marks unhandled, except for attributes and error nodes.
//!
//! Every position is a [`TokenRange`] of the record: an entry's extent from its first token
//! (an attribute's, a doc comment's `#`) to its last, each outer attribute's, its name as one
//! token. A name is that token's lexeme ([`Tokens::text`]); an entry's digest is
//! [`Tokens::digest`] of its extent under the supplied verification gate. Within a gate it changes
//! when one of its tokens does (its text, its
//! word, its join, its context's marks) and not when a token of another entry or a space or a
//! comment of the text the tokens came from does.
//!
//! Source file outlines use byte ranges.
//! This path is for a record that has no text.

use blaze_ids::ContentId;
use blaze_own::{Alloc, cap::Vec};
use crate::scratch::{Guarded, vector};
use blaze_tokens::{TokenRange, Tokens};
use parser::{
    Step,
    SyntaxKind::{self, ATTR, FIELD_EXPR, SOURCE_FILE},
    TopEntryPoint,
};

use super::{is_error_entry, is_list, is_name_child};

/// One entry of a token outline.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TokenEntry {
    pub kind: SyntaxKind,
    /// The entry it is written directly in; `None` for one in the record's top level.
    pub parent: Option<u32>,
    /// One past its last descendant: its descendants are the entries after it up to here.
    pub end: u32,
    /// Its tokens, its outer attributes and doc comments first.
    pub extent: TokenRange,
    /// Its outer attributes, a range of [`TokenOutline::attrs`].
    pub attrs: TokenRange,
    /// The token that is its name, for a named entry.
    pub name: Option<u32>,
    /// Token digest of `extent`, qualified by the parse-wide verification gate.
    pub digest: ContentId,
}

/// What [`outline_token_record`] gives, in the allocator its caller names.
pub struct TokenOutline<'a> {
    entries: Guarded<'a, Vec<TokenEntry>>,
    attrs: Guarded<'a, Vec<TokenRange>>,
    errors: Guarded<'a, Vec<u32>>,
}

impl<'a> TokenOutline<'a> {
    /// Every entry, in token order: an entry before the entries written inside it.
    pub fn entries(&self) -> &[TokenEntry] {
        &self.entries
    }

    /// Every entry's outer attributes, each entry's together ([`TokenEntry::attrs`]).
    pub fn attrs(&self, entry: &TokenEntry) -> &[TokenRange] {
        let (Ok(start), Ok(end)) = (usize::try_from(entry.attrs.start), usize::try_from(entry.attrs.end)) else {
            return &[];
        };
        self.attrs.get(start..end).unwrap_or_default()
    }

    /// `entry`'s name in `tokens`, the record it is the outline of.
    pub fn name<'t>(&self, entry: &TokenEntry, tokens: Tokens<'t>) -> Option<&'t str> {
        let Ok(at) = usize::try_from(entry.name?) else { return None };
        (at < tokens.len()).then(|| tokens.text(at))
    }

    /// The token before which each syntax error of the parse was found, in the order found.
    pub fn errors(&self) -> &[u32] {
        &self.errors
    }
}

/// Why a token record has no outline.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TokenOutlineRefused {
    /// The view does not reach its record's end, so its words carry no pad for the parser: an
    /// outline is of a whole record.
    NotWhole { offset: u32, tokens: u32 },
    /// The parse's steps did not consume the record with balanced nodes.
    Steps { read: u32, tokens: u32 },
}

impl core::fmt::Display for TokenOutlineRefused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            TokenOutlineRefused::NotWhole { offset, tokens } => write!(
                f,
                "a token outline of {tokens} tokens from token {offset}: a view that does not reach its record's end"
            ),
            TokenOutlineRefused::Steps { read, tokens } => {
                write!(f, "incomplete token outline or unbalanced nodes after {read} of {tokens} tokens")
            }
        }
    }
}

impl core::error::Error for TokenOutlineRefused {}

/// An open node of the walk.
#[derive(Clone, Copy)]
struct Open {
    kind: SyntaxKind,
    start: u32,
    /// The entry it is, if it is one.
    entry: Option<u32>,
    /// The nodes directly in it are entries: the file, or an entry's list.
    list: bool,
}

/// The outline of `tokens`, a whole token record, in `alloc` (see the module's doc).
pub fn outline_token_record<'a>(
    tokens: Tokens<'_>,
    verification: parser::VerificationEnabled,
) -> Result<TokenOutline<'a>, TokenOutlineRefused> using alloc: Alloc<'a> {
    let Ok(count) = u32::try_from(tokens.len()) else {
        return Err(TokenOutlineRefused::Steps { read: 0, tokens: u32::MAX });
    };
    let input = tokens
        .parser_tokens()
        .ok_or(TokenOutlineRefused::NotWhole { offset: tokens.offset(), tokens: count })?;
    let words = tokens.words(TokenRange::new(0, count))
        .map_err(|range| TokenOutlineRefused::Steps { read: range.start, tokens: count })?;
    let mut adapted = vector::<u32>(alloc);
    let input = crate::syntax::metatype_tokens(
        input, words, true, parser::Extensions::NONE, false, &mut adapted,
    );
    let output = TopEntryPoint::SourceFile.parse(input.with_verification(verification));
    let mut out = TokenOutline {
        entries: vector::<TokenEntry>(alloc),
        attrs: vector::<TokenRange>(alloc),
        errors: vector::<u32>(alloc),
    };
    let mut open = vector::<Open>(alloc);
    let mut at = 0u32;
    let mut steps = crate::lower::BindingStream::default();
    while let Some(event) = steps.next(&output) {
        let refused = TokenOutlineRefused::Steps { read: at, tokens: count };
        let parser::OutlineStep::Step(step) = event else { return Err(refused) };
        let exits = match step {
            Step::Enter { kind } => {
                if open.len() >= super::MAX_OPEN_NODES {
                    return Err(refused);
                }
                let parent = open.last().copied();
                let entry = match parent.is_some_and(|p| p.list) && !is_error_entry(kind) {
                    true => {
                        let Ok(index) = u32::try_from(out.entries.len()) else { return Err(refused) };
                        let Ok(attrs) = u32::try_from(out.attrs.len()) else { return Err(refused) };
                        out.entries.push(TokenEntry {
                            kind,
                            // An entry's direct parent is the source file or its owner's list.
                            parent: open.len().checked_sub(2).and_then(|i| open.get(i).and_then(|node| node.entry)),
                            end: index.checked_add(1).ok_or(refused)?,
                            extent: TokenRange::new(at, at),
                            attrs: TokenRange::new(attrs, attrs),
                            name: None,
                            digest: ContentId([0; 32]),
                        });
                        Some(index)
                    }
                    false => None,
                };
                let list = kind == SOURCE_FILE
                    || (is_list(kind) && parent.is_some_and(|p| p.entry.is_some()));
                open.push(Open { kind, start: at, entry, list });
                0
            }
            Step::Exit => 1,
            Step::Token { n_input_tokens, .. } => {
                at = at.checked_add(u32::from(n_input_tokens)).filter(|&n| n <= count).ok_or(refused)?;
                0
            }
            // One record token ends one field in `x.0. y` and two in `x.0.1`.
            Step::FloatSplit { ends_in_dot } => {
                at = at.checked_add(1).filter(|&n| n <= count).ok_or(refused)?;
                if ends_in_dot { 1 } else { 2 }
            }
            Step::Error { .. } => {
                out.errors.push(at);
                0
            }
        };
        for _ in 0..exits {
            let Some(node) = open.pop() else {
                return Err(TokenOutlineRefused::Steps { read: at, tokens: count });
            };
            if matches!(step, Step::FloatSplit { .. }) && node.kind != FIELD_EXPR {
                return Err(TokenOutlineRefused::Steps { read: at, tokens: count });
            }
            let range = TokenRange::new(node.start, at);
            if let Some(index) = node.entry {
                let Ok(ends) = u32::try_from(out.entries.len()) else { return Err(refused) };
                let Ok(index) = usize::try_from(index) else { return Err(refused) };
                let entry = out.entries.get_mut(index).ok_or(refused)?;
                entry.extent = range;
                entry.end = ends;
            }
            // A node directly in an entry: its outer attribute, or its name.
            if let Some(owner) = open.last().and_then(|o| o.entry) {
                let Ok(owner) = usize::try_from(owner) else { return Err(refused) };
                let entry = out.entries.get_mut(owner).ok_or(refused)?;
                if node.kind == ATTR {
                    out.attrs.push(range);
                    let Ok(end) = u32::try_from(out.attrs.len()) else { return Err(refused) };
                    entry.attrs.end = end;
                } else if is_name_child(entry.kind, node.kind) && !range.is_empty() {
                    entry.name.get_or_insert(range.start);
                }
            }
        }
    }
    if at != count || !open.is_empty() {
        return Err(TokenOutlineRefused::Steps { read: at, tokens: count });
    }
    for entry in out.entries.iter_mut() {
        let digest = tokens.digest(entry.extent);
        entry.digest = blaze_ids::Hasher::new("blaze ZIR token outline 1")
            .part(&[u8::from(verification.is_enabled())]).id(&digest).finish();
    }
    Ok(out)
}

#[cfg(test)]
#[test]
fn split_fields_and_metatypes_preserve_following_siblings_and_item_extents() -> Result<(), std::string::String> {
    use blaze_expand::{OriginMaps, TokenOrigin, Transparency, lex, token_record};
    use blaze_own::testing::{TestArena, TestArenaOpts};

    for text in [
        "fn first() { x.0.1 } fn next() {}",
        "fn first() { x.0. field } fn next() {}",
        "fn first() using (alloc, in) {} fn next() {}",
        "comptime fn first(T: type) -> type { T } fn next() {}",
    ] {
        let storage = TestArena::new(TestArenaOpts { .. });
        let arena = storage.arena();
        let alloc = arena.alloc();
        let stream = lex(text, blaze_expand::Edition::E2024, alloc)
            .map_err(|err| std::format!("fixture lexes: {err:?}"))?;
        let mut origins = vector::<TokenOrigin>(alloc);
        with alloc = alloc {
            origins.resize(stream.len(), TokenOrigin::Made(Transparency::Transparent));
            let record = token_record(arena, &stream, &origins, &OriginMaps::NONE)
                .map_err(|err| std::format!("fixture token record: {err:?}"))?;
            let tokens = Tokens::open(record).map_err(|err| std::format!("record opens: {err:?}"))?;
            let outline = outline_token_record(tokens, crate::detect_verification_enabled(text))
                .map_err(|err| std::format!("balanced item events: {err:?}"))?;
            assert!(outline.errors().is_empty(), "{text}");
            let entries = outline.entries();
            assert_eq!(entries.len(), 2, "{text}");
            assert_eq!(outline.name(&entries[0], tokens), Some("first"));
            assert_eq!(outline.name(&entries[1], tokens), Some("next"));
            assert_eq!(entries[0].extent.end, entries[1].extent.start);
            assert_eq!(usize::try_from(entries[1].extent.end), Ok(tokens.len()));
            assert_eq!(entries[1].parent, None);
        }
    }
    Ok(())
}
