//! Where an outline's lexer is among the members of the item it lexes
//! ([`super::LexedStr::new_outline`]): which `{` opens a `fn` body, read from the tokens lexed
//! so far, so the lexer can make the whole body one [`SyntaxKind::LAZY_BODY`] token.
//!
//! A member is an item at brace depth 0, or a member of an `impl` or `trait` at depth 1 (the
//! member level). A member's tokens move it from attributes, doc comments, visibility and
//! qualifiers ([`State::Start`]) to `fn` ([`State::Fn`]), to `impl` or `trait`
//! ([`State::Container`]), or to anything else ([`State::Other`]). A `fn`'s body is the first
//! `{` at member level with no delimiter and no `<` open in its head: angles are counted at
//! member level only, `->` is an arrow and not a close. A head braces in no other way: a const
//! argument or block is inside `[..]`, `(..)` or `<..>` (`[u8; { N + 1 }]`, `Tr<{ N }>`), an
//! attribute's braces are inside `#[..]`. A head this cannot read for certain is refused, its
//! body lexed as any text is ([`State::Other`]): a `<` closed past zero, a contract clause
//! (`requires`, `ensures`, `recommends`, `decreases`: blaze_verify's, which may hold a `<`
//! that no `>` closes), a macro call (`-> m!{..}`), an effect row (`/ {..}`, `! {..}`), an `=`
//! (`const F: fn() = { .. };` is no `fn` item), and a `{` right after `->`. A `fn` met past a
//! member's start (`impl Tr for fn() -> u8 { .. }`, `type F = fn();`) is no `fn` item.
//!
//! Wrong only costs: a `{` this takes for a body is made a [`SyntaxKind::LAZY_BODY`] only when
//! [`super::scan::body_len`] also finds its close and none of the outline's refusals, and the
//! parser takes that token exactly where it would have taken the `{` (`crate::outline`); a `{`
//! this does not take is lexed as before. A close that does not match its open, or nesting
//! deeper than [`MAX_DEPTH`], stops it: the rest of the text is lexed as before.

use super::LexedStr;
use crate::{
    Edition,
    SyntaxKind::{
        self, ASYNC_KW, AUTO_KW, BANG, COMPTIME_KW, CONST_KW, DECREASES_KW, DEFAULT_KW,
        ENSURES_KW, EQ, EXTERN_KW, FINAL_KW, FN_KW, FRONTMATTER, GEN_KW, GHOST_KW, IDENT, IMPL_KW,
        INNER_DOC_COMMENT, LAZY_BODY, L_ANGLE, L_BRACK, L_CURLY, L_PAREN, MINUS, OUTER_DOC_COMMENT,
        POUND, PROOF_KW, PUB_KW, PURE_KW, RECOMMENDS_KW, REQUIRES_KW, R_ANGLE, R_BRACK, R_CURLY,
        R_PAREN, SAFE_KW, SEMICOLON, SHEBANG, SLASH, SPEC_KW, STRING, TRAIT_KW, UNSAFE_KW,
        USING_KW,
    },
};

/// What the member being lexed is, as far as its tokens so far say.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    /// Before a member's item keyword: attributes, doc comments, visibility, qualifiers.
    Start,
    /// A `fn`'s head: its body is the first `{` at member level with no `<` open.
    Fn,
    /// An `impl`'s or `trait`'s head: its first `{` at member level with no `<` open opens its
    /// members, one level deeper.
    Container,
    /// Any other member, or a head refused: it ends at a `;` at member level or at the `}`
    /// that closes back to member level.
    Other,
    /// A mismatched close or excessive nesting disables body recognition for the rest of the file.
    Off,
}

/// Only a minus must be adjacent. Trivia preserves an arrow or macro name.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Previous {
    Minus,
    Arrow,
    Ident,
    Other,
}

/// The open delimiters' codes on [`Members::stack`].
const PAREN: u64 = 1;
const BRACKET: u64 = 2;
const BRACE: u64 = 3;
/// The deepest nesting [`Members::stack`] holds, 2 bits a delimiter.
const MAX_DEPTH: u32 = u64::BITS / 2;

/// The member machine of one outline lex.
pub(super) struct Members {
    /// The tokens of the column read so far, and where the next one starts in the text.
    seen: usize,
    offset: usize,
    /// The open delimiters, 2 bits each, the innermost in the low bits.
    stack: u64,
    /// The `<`s open at member level in a head.
    angles: u32,
    edition: Edition,
    state: State,
    previous: Previous,
    /// Inside an `impl` or `trait`, the outer brace alone is member level.
    in_container: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Members>() == 32);

impl Members {
    pub(super) fn new(edition: Edition) -> Members {
        Members {
            edition,
            seen: 0,
            offset: 0,
            stack: 0,
            state: State::Start,
            angles: 0,
            previous: Previous::Other,
            in_container: false,
        }
    }

    /// Reads the tokens `res` holds past those read before.
    pub(super) fn read(&mut self, res: &LexedStr<'_>) {
        let text = res.text;
        while self.state != State::Off && self.seen < res.tokens.len() {
            let (kind, len) = (res.raw_kind(self.seen), res.raw_len(self.seen));
            let start = self.offset;
            self.seen += 1;
            self.offset += len;
            self.token(kind, text, start..start + len);
        }
    }

    /// Whether a `{` lexed next opens a `fn` body: a `fn` member's head is read to its end,
    /// with no delimiter and no `<` open in it, and it does not end in `->`.
    pub(super) fn at_body(&self) -> bool {
        self.state == State::Fn
            && self.at_member_level()
            && self.angles == 0
            && self.previous != Previous::Arrow
    }

    fn at_member_level(&self) -> bool {
        self.stack == if self.in_container { BRACE } else { 0 }
    }

    /// One token of `kind` at `range` of `text`.
    fn token(&mut self, kind: SyntaxKind, text: &str, range: core::ops::Range<usize>) {
        if kind.is_trivia() {
            if self.previous == Previous::Minus {
                self.previous = Previous::Other;
            }
            return;
        }
        let previous = self.previous;
        self.previous = if kind == MINUS {
            Previous::Minus
        } else if kind == R_ANGLE && previous == Previous::Minus {
            Previous::Arrow
        } else if kind == IDENT {
            Previous::Ident
        } else {
            Previous::Other
        };
        let at_member = self.at_member_level();
        if kind == L_PAREN {
            self.open(PAREN);
        } else if kind == L_BRACK {
            self.open(BRACKET);
        } else if kind == R_PAREN {
            self.close(PAREN);
        } else if kind == R_BRACK {
            self.close(BRACKET);
        } else if kind == L_CURLY {
            self.open_curly(at_member);
        } else if kind == R_CURLY {
            self.close_curly();
        } else if kind == LAZY_BODY {
            if at_member && self.state == State::Fn {
                self.state = State::Start;
            } else {
                self.state = State::Off;
            }
        } else if kind == IDENT && self.state == State::Fn && self.is_clause(&text[range.clone()]) {
            self.state = State::Other;
        } else if at_member {
            self.state = if kind == SEMICOLON {
                State::Start
            } else {
                self.at_member(kind, &text[range], previous)
            };
        }
    }

    /// Whether `word`, an identifier's text, starts a function clause (`requires`, `ensures`,
    /// `recommends`, `decreases`, or `using`).
    fn is_clause(&self, word: &str) -> bool {
        matches!(
            SyntaxKind::from_contextual_keyword(word, self.edition),
            Some(REQUIRES_KW | ENSURES_KW | RECOMMENDS_KW | DECREASES_KW | USING_KW)
        )
    }

    /// The state after a token at member level that opens, closes and ends nothing.
    fn at_member(&mut self, kind: SyntaxKind, word: &str, previous: Previous) -> State {
        match self.state {
            State::Start => {
                if matches!(
                    kind,
                    POUND | BANG | OUTER_DOC_COMMENT | INNER_DOC_COMMENT | PUB_KW | CONST_KW
                        | ASYNC_KW | GEN_KW | UNSAFE_KW | EXTERN_KW | FINAL_KW | STRING
                        | SHEBANG | FRONTMATTER
                ) || (kind == IDENT && matches!(
                    SyntaxKind::from_contextual_keyword(word, self.edition),
                    Some(
                        DEFAULT_KW | AUTO_KW | SAFE_KW | PURE_KW | COMPTIME_KW | GHOST_KW
                            | SPEC_KW | PROOF_KW
                    )
                )) {
                    State::Start
                } else if kind == FN_KW {
                    self.angles = 0;
                    State::Fn
                } else if matches!(kind, IMPL_KW | TRAIT_KW) && !self.in_container {
                    self.angles = 0;
                    State::Container
                } else {
                    State::Other
                }
            }
            State::Fn | State::Container => {
                if kind == L_ANGLE {
                    self.angles += 1;
                } else if kind == R_ANGLE && previous != Previous::Minus {
                    // An arrow does not close an angle pair.
                    if self.angles == 0 {
                        return State::Other;
                    }
                    self.angles -= 1;
                } else if (matches!(kind, EQ | SLASH) && self.state == State::Fn && self.angles == 0)
                    || (kind == BANG && (previous == Previous::Ident
                        || (self.state == State::Fn && previous != Previous::Arrow && self.angles == 0)))
                {
                    return State::Other;
                }
                self.state
            }
            State::Other | State::Off => self.state,
        }
    }

    /// A `{`: at member level it opens a `fn` body lexed in full (its `fn` ends where it
    /// closes), an `impl`'s or `trait`'s members, or a brace of another member.
    fn open_curly(&mut self, at_member: bool) {
        let mut members = false;
        let next = match self.state {
            State::Start | State::Fn | State::Container | State::Other if !at_member => self.state,
            State::Fn | State::Container if self.angles > 0 => self.state,
            State::Container if !self.in_container => {
                members = true;
                State::Start
            }
            State::Start | State::Fn | State::Container | State::Other => State::Other,
            State::Off => return,
        };
        self.open(BRACE);
        if self.state == State::Off {
            return;
        }
        if members {
            self.in_container = true;
        }
        self.state = next;
    }

    /// A `}`: the one that closes an `impl`'s or `trait`'s members leaves the item's level;
    /// one that closes back to member level ends the member it is in.
    fn close_curly(&mut self) {
        self.close(BRACE);
        if self.state == State::Off {
            return;
        }
        if self.in_container && self.stack == 0 {
            // The `impl` or `trait` ends with its members.
            self.in_container = false;
            self.state = State::Start;
        } else if self.at_member_level() && self.state == State::Other {
            self.state = State::Start;
        }
    }

    fn open(&mut self, code: u64) {
        // Every delimiter has a nonzero code. A full stack occupies the top pair.
        if self.stack >> (2 * (MAX_DEPTH - 1)) != 0 {
            self.state = State::Off;
            return;
        }
        self.stack = self.stack << 2 | code;
    }

    fn close(&mut self, code: u64) {
        if self.stack & 3 != code {
            self.state = State::Off;
            return;
        }
        self.stack >>= 2;
    }
}

#[test]
fn delimiter_stack_uses_the_last_pair_before_refusing_a_push() {
    let mut members = Members::new(Edition::CURRENT);
    for _ in 0..MAX_DEPTH {
        members.open(PAREN);
    }
    assert_eq!(members.state, State::Start);
    for _ in 0..MAX_DEPTH {
        members.close(PAREN);
    }
    assert!(members.at_member_level());
    for _ in 0..MAX_DEPTH {
        members.open(PAREN);
    }
    members.open(BRACE);
    assert_eq!(members.state, State::Off);
}
