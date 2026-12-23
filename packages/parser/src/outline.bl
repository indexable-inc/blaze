//! Outlines: a parse that leaves every `fn` body unparsed.
//!
//! In an outline ([`crate::TopEntryPoint::parse_outline`]) a `fn` item's body block is skipped
//! as the balanced `{ ... }` of its tokens and emitted as one lazy node
//! ([`crate::OutlineStep::Lazy`]) of kind `BLOCK_EXPR`. Parsing the block's text alone with
//! [`crate::Reparser::for_node`] of `BLOCK_EXPR` then gives exactly the subtree a full parse
//! makes there, because the grammar takes each `{` and `}` in a block as the delimiters they
//! match, as rustc's token trees do. A few error recoveries take a brace as a plain token
//! instead, all of them in code rustc rejects; [`lazy_block_len`] refuses a body holding one
//! it can see from the tokens, and that `fn` is parsed in full in the outline, which makes the
//! same tree. The one it cannot see, a brace where a generic parameter list expects a
//! parameter (`fn f<T, {>()`) in a `fn` nested in a body, makes the body's part fail its check
//! when parsed; outlines are for the files of dependency crates, which rustc builds.

use crate::{
    SyntaxKind::{self, EOF, IDENT, OUTER_DOC_COMMENT},
    Tokens,
};

/// The kinds [`lazy_block_len`] watches. Every other token, most of a body,
/// only moves the scan on, unless it is the one right after an attribute.
const WATCHED: [bool; SyntaxKind::__LAST.index() + 1] = {
    let mut watched = [false; SyntaxKind::__LAST.index() + 1];
    let kinds = [
        EOF,
        SyntaxKind::L_CURLY,
        SyntaxKind::R_CURLY,
        SyntaxKind::L_BRACK,
        SyntaxKind::R_BRACK,
        SyntaxKind::POUND,
        SyntaxKind::L_ANGLE,
        OUTER_DOC_COMMENT,
        IDENT
    ];
    let mut i = 0;
    while i < kinds.len() {
        watched[kinds[i].index()] = true;
        i += 1;
    }
    watched
};

/// The number of tokens of the balanced `{ ... }` starting at token `start` of `input`, when an
/// outline may leave it unparsed: its braces balance before the input ends, and it holds none
/// of the tokens whose error recovery takes a brace as a plain token: an outer attribute or a
/// doc comment right before a `}` (the statement expected after it takes the `}`), a `#` or a
/// `<` right before a brace (the expression or generic parameter expected there takes it) and
/// `builtin #` (whose `asm` operands' recovery takes any token).
///
/// A lexer's [`SyntaxKind::LAZY_BODY`] (an outline lexer's, [`crate::LexedStr::new_outline`]),
/// which the input has as a `{` of that contextual kind, is such a block already, found and
/// checked by the same rules from the bytes: one token.
pub fn lazy_block_len<'t>(input: impl Into<Tokens<'t>>, start: usize) -> Option<u32> {
    let input = input.into();
    if start >= input.len() || input.kind(start) != SyntaxKind::L_CURLY {
        return None;
    }
    if input.contextual_kind(start) == SyntaxKind::LAZY_BODY {
        return Some(1);
    }
    let mut depth = 0usize;
    let mut brackets = 0usize;
    // The bracket depths at which the outer attributes being read started, bit `d` for depth
    // `d`: a stack, as each starts deeper than the one open around it (each entry is below
    // `brackets`, and a `]` lowers `brackets` by one, so it meets the top entry before any
    // other), held in a word so a warm outline allocates nothing. An attribute opened 64 or
    // more brackets deep makes the body one to parse in full (`None`).
    let mut attributes: u64 = 0;
    let mut after_attribute = false;
    let mut at = start;
    loop {
        let kind = input.kind(at);
        if !after_attribute && !WATCHED[kind.index()] {
            at += 1;
            continue;
        }
        let next = input.kind(at + 1);
        let attribute_before = core::mem::replace(&mut after_attribute, false);
        if kind == EOF {
            return None;
        }
        if kind == SyntaxKind::L_CURLY {
            // A nested outline token already includes its matching close.
            if input.contextual_kind(at) != SyntaxKind::LAZY_BODY {
                depth += 1;
            }
        } else if kind == SyntaxKind::R_CURLY {
            if attribute_before {
                return None;
            }
            depth -= 1;
            if depth == 0 {
                return u32::try_from(at + 1 - start).ok();
            }
        } else if kind == SyntaxKind::L_BRACK {
            brackets += 1;
        } else if kind == SyntaxKind::R_BRACK {
            brackets = brackets.saturating_sub(1);
            let top = if brackets < 64 { 1u64 << brackets } else { 0 };
            if attributes & top != 0 {
                attributes &= !top;
                after_attribute = true;
            }
        } else if kind == SyntaxKind::POUND && next == SyntaxKind::L_BRACK {
            if brackets >= 64 {
                return None;
            }
            attributes |= 1 << brackets;
        } else if matches!(kind, SyntaxKind::POUND | SyntaxKind::L_ANGLE)
            && matches!(next, SyntaxKind::L_CURLY | SyntaxKind::R_CURLY)
        {
            return None;
        } else if kind == OUTER_DOC_COMMENT {
            after_attribute = true;
        } else if kind == IDENT
            && input.contextual_kind(at) == SyntaxKind::BUILTIN_KW
            && next == SyntaxKind::POUND
        {
            return None;
        }
        at += 1;
    }
}

#[cfg(test)]
mod tests {
    use blaze_ids::rng::SplitMix64;

    use super::lazy_block_len;
    use crate::{
        Edition, Input,
        SyntaxKind::{self, EOF, IDENT, OUTER_DOC_COMMENT},
        Tokens,
    };

    #[test]
    fn a_nested_lazy_body_does_not_take_its_parents_close() {
        let mut input = Input::with_capacity(4);
        input.push(SyntaxKind::L_CURLY, Edition::CURRENT);
        input.push_word(
            crate::word(SyntaxKind::L_CURLY, SyntaxKind::LAZY_BODY, Edition::CURRENT),
            false
        );
        input.push(SyntaxKind::R_CURLY, Edition::CURRENT);
        input.push(SyntaxKind::R_CURLY, Edition::CURRENT);
        assert_eq!(lazy_block_len(&input, 1), Some(1));
        assert_eq!(lazy_block_len(&input, 0), Some(3));
        assert_eq!(lazy_block_len(&input, usize::MAX), None);
    }

    /// Reference scan without [`super::WATCHED`], using an unbounded attribute stack.
    fn reference(input: &Input, start: usize) -> Option<u32> {
        let input = Tokens::from(input);
        if input.kind(start) != SyntaxKind::L_CURLY {
            return None;
        }
        let (mut depth, mut brackets) = (0usize, 0usize);
        let mut attributes: Vec<usize> = Vec::new();
        let mut after_attribute = false;
        let mut at = start;
        loop {
            let (kind, next) = (input.kind(at), input.kind(at + 1));
            let attribute_before = core::mem::replace(&mut after_attribute, false);
            if kind == EOF {
                return None;
            } else if kind == SyntaxKind::L_CURLY {
                depth += 1;
            } else if kind == SyntaxKind::R_CURLY {
                if attribute_before {
                    return None;
                }
                depth -= 1;
                if depth == 0 {
                    return u32::try_from(at + 1 - start).ok();
                }
            } else if kind == SyntaxKind::L_BRACK {
                brackets += 1;
            } else if kind == SyntaxKind::R_BRACK {
                brackets = brackets.saturating_sub(1);
                if attributes.last() == Some(&brackets) {
                    attributes.pop();
                    after_attribute = true;
                }
            } else if kind == SyntaxKind::POUND && next == SyntaxKind::L_BRACK {
                attributes.push(brackets);
            } else if matches!(kind, SyntaxKind::POUND | SyntaxKind::L_ANGLE)
                && matches!(next, SyntaxKind::L_CURLY | SyntaxKind::R_CURLY)
            {
                return None;
            } else if kind == OUTER_DOC_COMMENT {
                after_attribute = true;
            } else if kind == IDENT
                && input.contextual_kind(at) == SyntaxKind::BUILTIN_KW
                && next == SyntaxKind::POUND
            {
                return None;
            }
            at += 1;
        }
    }

    /// An attribute opened 64 brackets deep is past the word that holds the attribute stack:
    /// the body is one to parse in full; one bracket shallower it is still left unparsed.
    #[test]
    fn an_attribute_past_the_stack_word_parses_the_body() {
        for (deep, expect_lazy) in [(63, true), (64, false)] {
            let mut input = Input::with_capacity(2 * deep + 8);
            input.push(SyntaxKind::L_CURLY, Edition::CURRENT);
            (0..deep).for_each(|_| input.push(SyntaxKind::L_BRACK, Edition::CURRENT));
            input.push(SyntaxKind::POUND, Edition::CURRENT);
            input.push(SyntaxKind::L_BRACK, Edition::CURRENT);
            input.push(SyntaxKind::R_BRACK, Edition::CURRENT);
            (0..deep).for_each(|_| input.push(SyntaxKind::R_BRACK, Edition::CURRENT));
            input.push(SyntaxKind::R_CURLY, Edition::CURRENT);
            assert_eq!(lazy_block_len(&input, 0).is_some(), expect_lazy, "{deep} deep");
            assert!(reference(&input, 0).is_some(), "the reference keeps a stack of any depth");
        }
    }

    /// Skipping the tokens no arm watches, and holding the attribute stack in a word, changes
    /// nothing: random token sequences heavy in braces, brackets, attributes, doc comments, `<`,
    /// `builtin #` and tokens of no interest, from every start.
    #[test]
    fn skipping_unwatched_tokens_keeps_every_answer() {
        let mut rng = SplitMix64::new(17);
        let kinds = [
            SyntaxKind::L_CURLY,
            SyntaxKind::R_CURLY,
            SyntaxKind::L_BRACK,
            SyntaxKind::R_BRACK,
            SyntaxKind::POUND,
            SyntaxKind::L_ANGLE,
            OUTER_DOC_COMMENT,
            IDENT,
            SyntaxKind::SEMICOLON,
            SyntaxKind::FN_KW,
            SyntaxKind::INT_NUMBER,
            SyntaxKind::COMMA,
            SyntaxKind::R_ANGLE,
        ];
        for _ in 0..4000 {
            let mut input = Input::with_capacity(40);
            for _ in 0..rng.index(40) {
                match kinds[rng.index(kinds.len())] {
                    IDENT if rng.index(4) == 0 =>
                        input.push_ident(SyntaxKind::BUILTIN_KW, Edition::CURRENT),
                    IDENT => input.push_ident(IDENT, Edition::CURRENT),
                    kind => input.push(kind, Edition::CURRENT),
                }
            }
            for start in 0..input.len() {
                assert_eq!(lazy_block_len(&input, start), reference(&input, start), "from {start}");
            }
        }
    }
}
