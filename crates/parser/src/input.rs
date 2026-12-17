//! See [`Input`].

use edition::{Edition, Extensions, VerificationEnabled};

use crate::{SyntaxKind, event::InputWords};

/// Input for the parser -- a sequence of tokens.
///
/// As of now, parser doesn't have access to the *text* of the tokens, and makes
/// decisions based solely on their classification. Unlike `LexerToken`, the
/// `Tokens` doesn't include whitespace and comments. Main input to the parser.
///
/// One `u32` word a token, the lexer's word family ([`crate::LexedStr`], the flat tree): the
/// kind in the low `KIND_BITS` bits, then the contextual kind, the edition, whether the token
/// is joint to the next and whether it starts a fragment a macro transcribed. 4 bytes a token
/// against the 5.25 of five columns, and every question about a token is one load.
///
/// `words` ends in [`Tokens::PAD`] words of an `EOF` token past the last real one, as every
/// [`Tokens`] does. Every word is made by [`word`] from `SyntaxKind`s or appended by
/// [`Input::extend_from_words`] with its kinds checked, and only the flag bits [`JOINT`] and
/// [`FRAGMENT`], above both kinds, are set after.
///
/// A word also holds the syntax extensions its token is parsed under, in the seven bits above
/// [`FRAGMENT`] ([`Input::mark_extensions`]): the extensions of the crate whose source wrote
/// the token, which a token tree's tokens carry one by one, as they carry their editions. A
/// whole file's tokens hold none there: its parse names the file's crate's once
/// ([`Tokens::with_extensions`]).
///
/// The words are the thread's `InputWords`, back on its shelf when the input is dropped, so a
/// warm input allocates nothing.
pub struct Input {
    words: crate::scratch::Lent<InputWords>,
    /// Every extension some word is marked with ([`Tokens::marked`]).
    marked: Extensions,
}

/// Edition discriminants used by both packed words and token keys.
pub(crate) const fn edition_byte(edition: Edition) -> u8 {
    match edition {
        Edition::Edition2015 => 0,
        Edition::Edition2018 => 1,
        Edition::Edition2021 => 2,
        Edition::Edition2024 => 3,
    }
}

const fn edition_bits(edition: Edition) -> u32 {
    u32::from_le_bytes([edition_byte(edition), 0, 0, 0])
}

/// The `EOF` words at the end of every [`Tokens`]: the parser looks at most 3 tokens past a
/// position no further than the end.
const PAD: usize = 4;

const KIND_BITS: u32 = 10;
const KIND_MASK: u32 = (1 << KIND_BITS) - 1;
const CONTEXTUAL_SHIFT: u32 = KIND_BITS;
const EDITION_SHIFT: u32 = 2 * KIND_BITS;
const EDITION_MASK: u32 = 0b111;
/// The bit of a word saying its token is joint to the next.
pub const JOINT: u32 = 1 << (EDITION_SHIFT + 3);
/// The bit of a word saying its token is the first of a fragment a macro transcribed.
pub const FRAGMENT: u32 = JOINT << 1;
/// Where a word holds its token's syntax extensions ([`Extensions::bits`]), above [`FRAGMENT`].
const EXTENSIONS_SHIFT: u32 = EDITION_SHIFT + 5;
const EXTENSIONS_MASK: u32 = 0b111_1111;

const _: () = assert!(SyntaxKind::__LAST.bits() <= KIND_MASK, "a kind fits in KIND_BITS");
const _: () = assert!(edition_bits(Edition::LATEST) <= EDITION_MASK, "an edition fits in 3 bits");
const _: () = assert!(FRAGMENT << 1 == 1 << EXTENSIONS_SHIFT, "the extensions are above FRAGMENT");
const _: () = assert!(
    EXTENSIONS_SHIFT + EXTENSIONS_MASK.count_ones() <= 32,
    "the syntax extensions fit inside the u32 token word"
);
const _: () = assert!(
    Extensions::BITS <= EXTENSIONS_MASK.count_ones(),
    "the syntax extensions fit in a word's 7 bits"
);

/// The extensions a word is marked with, if all its bits are known.
#[inline]
fn extensions_of(word: u32) -> Option<Extensions> {
    let bits = ((word >> EXTENSIONS_SHIFT) & EXTENSIONS_MASK).to_le_bytes()[0];
    Extensions::from_bits(bits)
}

/// Validate the fields of every word while collecting extension marks in one pass.
#[inline]
#[blaze::max_complexity(O(N))]
fn validate_words(words: &[u32]) -> Result<Extensions, WordRefused> {
    let (kinds, editions, all) = words.iter().fold(
        (true, true, 0u32),
        |(kinds, editions, all), &word| {
            (kinds & has_valid_kinds(word), editions & has_valid_edition(word), all | word)
        },
    );
    if !kinds {
        return Err(WordRefused::Kind);
    }
    if !editions {
        return Err(WordRefused::Edition);
    }
    extensions_of(all).ok_or(WordRefused::Extensions)
}

/// The word of a token of `kind` and `contextual_kind` in `edition`, neither joint nor a
/// fragment's start.
#[inline]
pub const fn word(kind: SyntaxKind, contextual_kind: SyntaxKind, edition: Edition) -> u32 {
    kind.bits()
        | contextual_kind.bits() << CONTEXTUAL_SHIFT
        | edition_bits(edition) << EDITION_SHIFT
}

/// The kind of the token `word` is the word of ([`word`]). Panics on a word whose kind field is
/// no `SyntaxKind`, which [`word`] never makes.
#[inline]
pub fn word_kind(word: u32) -> SyntaxKind {
    kind_of(word)
}

/// Why a word made outside this crate is no token's word ([`token_word`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WordRefused {
    /// One of its two kind fields holds no `SyntaxKind`.
    Kind,
    /// Its edition field holds no `Edition`.
    Edition,
    /// The extension bits are unknown or the reader accepts only unmarked words.
    Extensions,
}

/// A token mark would land outside the input, including in its EOF padding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MissingToken {
    Previous,
    At { index: usize, len: usize },
}

/// What `word` says of its token alone: the word [`word`] makes of its kind, contextual kind
/// and edition. [`JOINT`] and [`FRAGMENT`] say where a token stands among others, which is its
/// reader's to say, and are left out. For a reader handed words it did not make (a rendered
/// expansion's, ZIR's `outline_tokens`): every word this returns is one
/// [`Tokens::new`] takes.
#[inline]
pub const fn token_word(word: u32) -> Result<u32, WordRefused> {
    if !has_valid_kinds(word) {
        return Err(WordRefused::Kind);
    }
    if !has_valid_edition(word) {
        return Err(WordRefused::Edition);
    }
    if (word >> EXTENSIONS_SHIFT) & EXTENSIONS_MASK != 0 {
        return Err(WordRefused::Extensions);
    }
    Ok(word & (KIND_MASK | KIND_MASK << CONTEXTUAL_SHIFT | EDITION_MASK << EDITION_SHIFT))
}

/// The word of the `EOF` tokens past the end.
const EOF_WORD: u32 = word(SyntaxKind::EOF, SyntaxKind::EOF, Edition::LATEST);

#[inline]
const fn has_valid_edition(word: u32) -> bool {
    ((word >> EDITION_SHIFT) & EDITION_MASK) <= edition_bits(Edition::LATEST)
}

/// Whether both kind fields of `word` are a `SyntaxKind`.
#[inline]
const fn has_valid_kinds(word: u32) -> bool {
    let last = SyntaxKind::__LAST.bits();
    (word & KIND_MASK) <= last && ((word >> CONTEXTUAL_SHIFT) & KIND_MASK) <= last
}

/// The kind in the low [`KIND_BITS`] of `bits`, a kind field of a word of a [`Tokens`].
///
/// Checked: one compare, never taken, as every word of a `Tokens` holds two kinds (made by
/// `word`, or checked by `has_valid_kinds` in `Input::extend_from_words` and `Tokens::new`);
/// an unchecked transmute here would save that compare and rest on all of those.
#[inline]
fn kind_of(bits: u32) -> SyntaxKind {
    SyntaxKind::from(crate::low_u16(bits & KIND_MASK))
}

/// `pub` impl used by callers to create `Tokens`.
impl Input {
    #[inline]
    pub fn with_capacity(capacity: usize) -> Self {
        let mut words = crate::scratch::lend::<InputWords>();
        crate::event::reserve_hint::<u32>(&mut **words, capacity.saturating_add(PAD));
        words.extend([EOF_WORD; PAD]);
        Self { words, marked: Extensions::NONE }
    }

    /// Borrow the input's words including the padding required by [`Tokens::new`].
    #[inline]
    pub fn words(&self) -> &[u32] {
        &self.words
    }

    /// Empties the input, keeping its buffer for the next one.
    #[inline]
    pub fn clear(&mut self) {
        self.words.truncate(PAD);
        self.words.fill(EOF_WORD);
        self.marked = Extensions::NONE;
    }

    /// Makes room for `additional` more tokens.
    #[inline]
    pub fn reserve(&mut self, additional: usize) {
        self.words.reserve(additional);
    }

    /// Appends unpadded words from a token tree view. An invalid word leaves the input intact.
    #[inline]
    pub fn extend_from_words(&mut self, words: &[u32]) -> Result<(), WordRefused> {
        self.marked = self.marked.with(validate_words(words)?);
        let len = self.len();
        self.words.truncate(len);
        self.words.extend_from_slice(words);
        self.words.extend([EOF_WORD; PAD]);
        Ok(())
    }

    /// Replace the first pad word and restore the padding. With no gap, mark the
    /// preceding token (if any) as joint to this one.
    #[inline]
    pub(crate) fn push_word(&mut self, word: u32, joins_previous: bool) {
        let at = self.len();
        if joins_previous {
            if let Some(previous) = self.words[..at].last_mut() {
                *previous |= JOINT;
            }
        }
        self.words[at] = word;
        self.words.push(EOF_WORD);
    }

    #[inline]
    pub fn push(&mut self, kind: SyntaxKind, edition: Edition) {
        self.push_word(word(kind, SyntaxKind::EOF, edition), false);
    }
    #[inline]
    pub fn push_ident(&mut self, contextual_kind: SyntaxKind, edition: Edition) {
        self.push_word(word(SyntaxKind::IDENT, contextual_kind, edition), false);
    }
    /// Mark the last pushed token as joint. The lexer learns this from the next token,
    /// while a macro expansion can set it as soon as the token is pushed.
    #[inline]
    pub fn was_joint(&mut self) -> Result<(), MissingToken> {
        let len = self.len();
        *self.words[..len].last_mut().ok_or(MissingToken::Previous)? |= JOINT;
        Ok(())
    }
    /// Marks token `n` as the first of a fragment that a macro transcribed (an `$e:expr`): as
    /// to rustc, the fragment is one operand, which nothing before it takes as its operator,
    /// call or index.
    #[inline]
    pub fn mark_fragment_start(&mut self, n: usize) -> Result<(), MissingToken> {
        let len = self.len();
        *self.words[..len].get_mut(n).ok_or(MissingToken::At { index: n, len })? |= FRAGMENT;
        Ok(())
    }
    /// Marks every token from `from` on as parsed under `extensions` too: the tokens just
    /// pushed for a token of a crate that turned them on (`#![blaze::uniq]`,
    /// `#![blaze::error_unions]`), wherever a macro carried it
    /// (`Tokens::extensions_at`).
    #[inline]
    pub fn mark_extensions(&mut self, from: usize, extensions: Extensions) {
        if extensions.is_none() {
            return;
        }
        let len = self.len();
        assert!(from <= len, "extensions from token {from} of {len}");
        let bits = u32::from(extensions.bits()) << EXTENSIONS_SHIFT;
        for word in &mut self.words[from..len] {
            *word |= bits;
        }
        if from < len {
            self.marked = self.marked.with(extensions);
        }
    }
}

/// pub(crate) impl used by the parser to consume `Tokens`.
impl Input {
    /// The input as the parser reads it, fragment starts included.
    #[inline]
    pub fn tokens(&self) -> Tokens<'_> {
        let (fragments, first_fragment) = (true, true);
        let (extensions, marked) = (Extensions::NONE, self.marked);
        let verification = VerificationEnabled::Disabled;
        Tokens { words: &self.words, fragments, first_fragment, extensions, marked, verification }
    }
    #[inline]
    pub(crate) fn kind(&self, idx: usize) -> SyntaxKind {
        self.tokens().kind(idx)
    }
    #[inline]
    pub(crate) fn contextual_kind(&self, idx: usize) -> SyntaxKind {
        self.tokens().contextual_kind(idx)
    }
    #[inline]
    pub(crate) fn edition(&self, idx: usize) -> Edition {
        self.tokens().edition(idx)
    }
    #[inline]
    pub(crate) fn is_joint(&self, n: usize) -> bool {
        self.tokens().is_joint(n)
    }
    #[inline]
    pub(crate) fn is_fragment_start(&self, n: usize) -> bool {
        self.tokens().is_fragment_start(n)
    }
}

/// The parser's input where its words already are: an [`Input`]'s, or a token tree's, which
/// keeps the parser's word for each of its tokens, so that parsing it converts nothing. Each
/// word is as [`word`] makes it, with [`JOINT`] and [`FRAGMENT`]; with `fragments` false the
/// parser ignores [`FRAGMENT`], as it does in an expansion's output.
///
/// The words end in [`Tokens::PAD`] words [`Tokens::EOF_WORD`] past the last token, so that
/// `kind`, `contextual_kind` and `is_joint` up to 3 tokens past a position no further than the
/// end (the parser's reach) are a plain load with no `EOF` branch; past that they panic. Both
/// kind fields of every word are a `SyntaxKind`, so a kind is read with no range check.
/// `is_fragment_start` reads `false` past the end at any index, and `edition` panics there.
///
/// A token is parsed under the syntax extensions of the crate whose source wrote it
/// (`Tokens::extensions_at`): those the caller names for all of them, a file's crate's
/// ([`Tokens::with_extensions`]), and those its own word is marked with, a token tree's
/// ([`Input::mark_extensions`]). With neither, the parse is Rust's grammar.
#[derive(Clone, Copy, Debug)]
pub struct Tokens<'t> {
    words: &'t [u32],
    fragments: bool,
    /// Whether a fragment start on token 0 counts ([`Tokens::without_first_fragment`]).
    first_fragment: bool,
    /// The syntax extensions every token is parsed under ([`edition::Extensions`]).
    extensions: Extensions,
    verification: VerificationEnabled,
    /// Every extension some word is marked with: none for most inputs, whose tokens then
    /// read no mark.
    marked: Extensions,
}

impl<'t> Tokens<'t> {
    /// The `EOF` words that end the words of every `Tokens`.
    pub const PAD: usize = PAD;
    /// The word of each of them.
    pub const EOF_WORD: u32 = EOF_WORD;

    /// The tokens of `words`, which end in [`Tokens::PAD`] words [`Tokens::EOF_WORD`] that are
    /// no token. Panics when they don't, or when a word has a kind field that is no
    /// `SyntaxKind` or an invalid edition. Checks all fields in one pass.
    #[inline]
    pub fn new(words: &'t [u32], fragments: bool) -> Tokens<'t> {
        let Some(tokens) = words.len().checked_sub(PAD) else {
            panic!("the parser's words end in 4 EOF words");
        };
        assert!(
            words[tokens..].iter().all(|&word| word == EOF_WORD),
            "the parser's words end in 4 EOF words"
        );
        // The 4 pad words above are already verified equal to `EOF_WORD` (valid kinds, 0 extensions).
        let extensions = Extensions::NONE;
        let marked = match validate_words(&words[..tokens]) {
            Ok(marked) => marked,
            Err(WordRefused::Kind) => panic!("a parser word holds a kind that is no SyntaxKind"),
            Err(WordRefused::Edition) => panic!("a parser word holds an invalid edition"),
            Err(WordRefused::Extensions) => panic!("a parser word holds unknown syntax extensions"),
        };
        let verification = VerificationEnabled::Disabled;
        Tokens { words, fragments, first_fragment: true, extensions, marked, verification }
    }

    /// Selects verification block syntax for this parse without changing any token word.
    pub fn with_verification(self, verification: VerificationEnabled) -> Tokens<'t> {
        Tokens { verification, ..self }
    }

    pub const fn verification(self) -> VerificationEnabled {
        self.verification
    }

    /// The same tokens, every one parsed under `extensions` too: a file of a crate that turned
    /// them on (`#![blaze::uniq]`, `#![blaze::error_unions]`). A parse's tree depends on them,
    /// so its key must hold them.
    #[inline]
    pub fn with_extensions(self, extensions: Extensions) -> Tokens<'t> {
        Tokens { extensions, ..self }
    }

    /// Every per-token or file extension in this input.
    #[inline]
    pub(crate) fn any_extensions(self) -> Extensions {
        self.extensions.with(self.marked)
    }

    /// The syntax extensions token `idx` is parsed under: the whole input's and its own
    /// word's. The grammar asks it of the token that makes the extension's form (the `uniq`
    /// of `&uniq T`, the `|` of `A | B`), so a macro's tokens and its caller's each keep
    /// their own crate's syntax in one expansion.
    #[inline]
    pub(crate) fn extensions_at(self, idx: usize) -> Extensions {
        match self.marked.is_none() {
            true => self.extensions,
            false => match extensions_of(self.words[idx]) {
                Some(marked) => self.extensions.with(marked),
                None => panic!("a validated token has unknown syntax extensions"),
            },
        }
    }

    /// Every extension some word is marked with ([`Input::mark_extensions`]).
    #[inline]
    pub fn marked(self) -> Extensions {
        self.marked
    }

    /// The same tokens, with a fragment start on token 0 not counted: a token tree's view that
    /// starts inside the invisible group whose opening made its first token a fragment start,
    /// which a conversion of the view alone would not mark.
    #[inline]
    pub fn without_first_fragment(self) -> Tokens<'t> {
        Tokens { first_fragment: false, ..self }
    }

    /// The same tokens, with no fragment start counted: an expansion's output, which the
    /// parser reads as one stream.
    #[inline]
    pub fn ignoring_fragments(self) -> Tokens<'t> {
        Tokens { fragments: false, ..self }
    }

    #[inline]
    pub fn len(self) -> usize {
        self.words.len() - PAD
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    /// Token `i` as the parser sees it: its kind, contextual kind, edition, whether it is
    /// joint and whether it starts a fragment. For comparing inputs made two ways.
    pub fn token(self, i: usize) -> (SyntaxKind, SyntaxKind, Edition, bool, bool) {
        (
            self.kind(i),
            self.contextual_kind(i),
            self.edition(i),
            self.is_joint(i),
            self.is_fragment_start(i),
        )
    }

    /// The kind of token `idx`: `EOF` up to [`Tokens::PAD`] tokens past the last, a panic
    /// past those.
    #[inline]
    pub fn kind(self, idx: usize) -> SyntaxKind {
        kind_of(self.words[idx])
    }
    /// The contextual keyword an `IDENT` at `idx` spells, or `IDENT`; `EOF` for a token of
    /// another kind.
    #[inline]
    pub fn contextual_kind(self, idx: usize) -> SyntaxKind {
        kind_of(self.words[idx] >> CONTEXTUAL_SHIFT)
    }
    #[inline]
    pub(crate) fn edition(self, idx: usize) -> Edition {
        Edition::from_u32((self.words[..self.len()][idx] >> EDITION_SHIFT) & EDITION_MASK)
    }
    /// Whether token `n` is joint to the next.
    #[inline]
    pub fn is_joint(self, n: usize) -> bool {
        self.words[n] & JOINT != 0
    }
    #[inline]
    pub(crate) fn is_fragment_start(self, n: usize) -> bool {
        self.fragments
            && (n != 0 || self.first_fragment)
            && self.words.get(n).map_or(false, |&word| word & FRAGMENT != 0)
    }
}

impl<'t> From<&'t Input> for Tokens<'t> {
    #[inline]
    fn from(input: &'t Input) -> Tokens<'t> {
        input.tokens()
    }
}

impl Input {
    #[inline]
    pub fn len(&self) -> usize {
        self.words.len() - PAD
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Token `i` as the parser sees it: its kind, contextual kind, edition, whether it is
    /// joint and whether it starts a fragment. For comparing inputs made two ways.
    pub fn token(&self, i: usize) -> (SyntaxKind, SyntaxKind, Edition, bool, bool) {
        self.tokens().token(i)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        CONTEXTUAL_SHIFT, EDITION_MASK, EDITION_SHIFT, EOF_WORD, FRAGMENT, Input, JOINT, KIND_MASK,
        MissingToken, PAD, Tokens, WordRefused, edition_bits, token_word, word,
    };
    use crate::{Edition, Extensions, SyntaxKind, VerificationEnabled};

    #[test]
    fn marks_cannot_modify_the_pad() {
        let mut input = Input::with_capacity(1);
        assert_eq!(input.was_joint(), Err(MissingToken::Previous));
        input.push(SyntaxKind::IDENT, Edition::CURRENT);
        assert_eq!(input.mark_fragment_start(1), Err(MissingToken::At { index: 1, len: 1 }));
        assert_eq!(&input.words()[1..], &[EOF_WORD; PAD]);
    }

    /// Every field reads back what was written, for every kind, edition and flag, and no
    /// field disturbs another.
    #[test]
    fn words_read_back_their_fields() {
        let mut input = Input::with_capacity(0);
        let mut expected = Vec::new();
        for raw in 0..=SyntaxKind::__LAST.raw() {
            let kind = SyntaxKind::from(raw);
            for edition in Edition::iter() {
                let contextual = SyntaxKind::from(SyntaxKind::__LAST.raw() - raw);
                let i = input.len();
                let ident = raw % 3 == 0;
                if ident {
                    input.push_ident(contextual, edition);
                } else {
                    input.push(kind, edition);
                }
                let joint = raw % 2 == 0;
                if joint {
                    assert_eq!(input.was_joint(), Ok(()));
                }
                let fragment = raw % 5 == 0;
                if fragment {
                    assert_eq!(input.mark_fragment_start(i), Ok(()));
                }
                expected.push(match ident {
                    true => (SyntaxKind::IDENT, contextual, edition, joint, fragment),
                    false => (kind, SyntaxKind::EOF, edition, joint, fragment),
                });
            }
        }
        for (i, expected) in expected.iter().enumerate() {
            assert_eq!(input.token(i), *expected, "token {i}");
        }
        let words: Vec<u32> = input.tokens().words.to_vec();
        let borrowed = Tokens::new(&words, true);
        assert_eq!(borrowed.verification(), VerificationEnabled::Disabled);
        let without_fragments = Tokens::new(&words, false);
        assert_eq!(borrowed.len(), input.len());
        for (i, &(kind, contextual, edition, joint, _)) in expected.iter().enumerate() {
            assert_eq!(borrowed.token(i), input.token(i), "token {i} borrowed");
            assert_eq!(
                without_fragments.token(i),
                (kind, contextual, edition, joint, false),
                "token {i} without fragments"
            );
        }
        assert_eq!(input.kind(input.len()), SyntaxKind::EOF);
        assert_eq!(input.contextual_kind(input.len() + PAD - 1), SyntaxKind::EOF);
        assert!(!input.is_joint(input.len()) && !input.is_fragment_start(input.len() + 7));
        input.clear();
        assert!(input.is_empty());
    }

    /// A token marked with extensions is parsed under them and the input's, another token of
    /// the same input under the input's alone, and the marks disturb no other field.
    #[test]
    fn a_marked_token_has_its_extensions() {
        let mut input = Input::with_capacity(0);
        input.push(SyntaxKind::AMP, Edition::Edition2021);
        let from = input.len();
        input.push_ident(SyntaxKind::UNIQ_KW, Edition::Edition2021);
        assert_eq!(input.was_joint(), Ok(()));
        input.mark_extensions(from, Extensions::UNIQ);
        input.mark_extensions(input.len(), Extensions::ERROR_UNIONS);
        input.push(SyntaxKind::PIPE, Edition::Edition2015);
        input.mark_extensions(input.len(), Extensions::NONE);
        let tokens = input.tokens();
        assert_eq!(tokens.marked(), Extensions::UNIQ);
        assert_eq!(tokens.any_extensions(), Extensions::UNIQ);
        let at = |tokens: Tokens<'_>| [0, 1, 2].map(|i| tokens.extensions_at(i));
        assert_eq!(at(tokens), [Extensions::NONE, Extensions::UNIQ, Extensions::NONE]);
        let both = Extensions::UNIQ.with(Extensions::ERROR_UNIONS);
        let unions = tokens.with_extensions(Extensions::ERROR_UNIONS);
        assert_eq!(unions.any_extensions(), both);
        assert_eq!(at(unions), [Extensions::ERROR_UNIONS, both, Extensions::ERROR_UNIONS]);
        let ident = (SyntaxKind::IDENT, SyntaxKind::UNIQ_KW, Edition::Edition2021, true, false);
        assert_eq!(tokens.token(1), ident);
        let words: Vec<u32> = tokens.words.to_vec();
        let borrowed = Tokens::new(&words, true);
        assert_eq!((borrowed.marked(), at(borrowed)), (tokens.marked(), at(tokens)));
        let mut copy = Input::with_capacity(0);
        assert_eq!(copy.extend_from_words(&words[1..2]), Ok(()));
        assert_eq!(copy.tokens().extensions_at(0), Extensions::UNIQ);
        copy.clear();
        assert_eq!(copy.tokens().marked(), Extensions::NONE);
    }

    /// The unpadded words of `input`'s tokens, read as before the pad: through
    /// `SyntaxKind::from`'s range check, and `EOF` (not joint, no fragment) past the end.
    struct Unpadded(Vec<u32>);

    impl Unpadded {
        fn kind(&self, i: usize) -> SyntaxKind {
            self.0.get(i).map_or(SyntaxKind::EOF, |&w| {
                let Ok(kind) = u16::try_from(w & KIND_MASK) else {
                    panic!("masked kind exceeds u16");
                };
                SyntaxKind::from(kind)
            })
        }
        fn contextual_kind(&self, i: usize) -> SyntaxKind {
            self.0.get(i).map_or(SyntaxKind::EOF, |&w| {
                let Ok(kind) = u16::try_from((w >> CONTEXTUAL_SHIFT) & KIND_MASK) else {
                    panic!("masked contextual kind exceeds u16");
                };
                SyntaxKind::from(kind)
            })
        }
        fn is_joint(&self, i: usize) -> bool {
            self.0.get(i).is_some_and(|&w| w & JOINT != 0)
        }
        fn is_fragment_start(&self, i: usize) -> bool {
            self.0.get(i).is_some_and(|&w| w & FRAGMENT != 0)
        }
    }

    /// Inputs of every length from 0 to 40, of every kind in turn, joint and fragment starts
    /// mixed, filled twice (the second time after `clear`): the padded input reads the same
    /// kind, contextual kind, jointness and fragment start as the unpadded words at every
    /// position the parser reaches, up to 3 past the end, and has the same length.
    #[test]
    fn the_padded_input_reads_as_the_unpadded_words() {
        let mut input = Input::with_capacity(0);
        let last = SyntaxKind::__LAST.raw();
        for len in 0..=40usize {
            for round in 0..2 {
                input.clear();
                let mut unpadded = Vec::new();
                for i in 0..len {
                    let index = (i * 37 + len * 11 + round) % (usize::from(last) + 1);
                    let Ok(raw) = u16::try_from(index) else {
                        panic!("syntax kind index {index} exceeds u16");
                    };
                    let Some(edition) = Edition::iter().nth(i % Edition::iter().count()) else {
                        panic!("missing edition for token {i}");
                    };
                    let mut w = if i % 4 == 0 {
                        let contextual = SyntaxKind::from(last - raw);
                        input.push_ident(contextual, edition);
                        word(SyntaxKind::IDENT, contextual, edition)
                    } else {
                        input.push(SyntaxKind::from(raw), edition);
                        word(SyntaxKind::from(raw), SyntaxKind::EOF, edition)
                    };
                    if (i + round) % 3 == 0 {
                        assert_eq!(input.was_joint(), Ok(()));
                        w |= JOINT;
                    }
                    if (i + len) % 7 == 0 {
                        assert_eq!(input.mark_fragment_start(i), Ok(()));
                        w |= FRAGMENT;
                    }
                    unpadded.push(w);
                }
                let unpadded = Unpadded(unpadded);
                assert_eq!(input.len(), unpadded.0.len());
                assert_eq!(input.is_empty(), unpadded.0.is_empty());
                assert_eq!(input.tokens().len(), len);
                for i in 0..len + PAD {
                    assert_eq!(input.kind(i), unpadded.kind(i), "kind {i} of {len}");
                    assert_eq!(
                        input.contextual_kind(i),
                        unpadded.contextual_kind(i),
                        "contextual kind {i} of {len}"
                    );
                    assert_eq!(input.is_joint(i), unpadded.is_joint(i), "joint {i} of {len}");
                }
                for i in 0..len + 2 * PAD {
                    assert_eq!(
                        input.is_fragment_start(i),
                        unpadded.is_fragment_start(i),
                        "fragment {i} of {len}"
                    );
                }
            }
        }
    }

    #[test]
    #[should_panic(expected = "the parser's words end in 4 EOF words")]
    fn tokens_without_the_pad_are_refused() {
        let words = [word(SyntaxKind::IDENT, SyntaxKind::EOF, Edition::CURRENT); 6];
        Tokens::new(&words, false);
    }

    #[test]
    #[should_panic(expected = "a parser word holds a kind that is no SyntaxKind")]
    fn a_word_of_no_kind_is_refused() {
        let mut words = vec![KIND_MASK];
        words.extend([EOF_WORD; PAD]);
        Tokens::new(&words, false);
    }

    #[test]
    #[should_panic(expected = "a parser word holds an invalid edition")]
    fn borrowed_words_refuse_invalid_editions() {
        let mut words = [EOF_WORD; PAD + 1];
        words[0] = word(SyntaxKind::IDENT, SyntaxKind::IDENT, Edition::Edition2015)
            | ((edition_bits(Edition::LATEST) + 1) << EDITION_SHIFT);
        assert_eq!(token_word(words[0]), Err(WordRefused::Edition));
        Tokens::new(&words, false);
    }

    #[test]
    fn copied_words_refuse_invalid_editions() {
        let invalid = word(SyntaxKind::IDENT, SyntaxKind::IDENT, Edition::CURRENT)
            | (EDITION_MASK << EDITION_SHIFT);
        assert_eq!(token_word(invalid), Err(WordRefused::Edition));
        assert_eq!(Input::with_capacity(0).extend_from_words(&[invalid]), Err(WordRefused::Edition));
    }

    #[test]
    #[should_panic]
    fn reading_past_the_pad_panics() {
        let input = Input::with_capacity(0);
        input.kind(PAD);
    }

    /// A warm input allocates nothing: its words are the thread's, back on the shelf since
    /// the input before.
    #[test]
    fn a_warm_input_allocates_nothing() {
        let text = "fn f(a: u32) -> u32 { a + 1 }\n".repeat(100);
        let lexed = crate::LexedStr::new(Edition::CURRENT, &text);
        drop(lexed.to_input(Edition::CURRENT));
        blaze_alloc_count::assert_at_most(0, "a warm input of a lexed text", || {
            drop(lexed.to_input(Edition::CURRENT))
        });
    }

    /// Refilling a cleared input as long as before allocates nothing.
    #[test]
    fn a_cleared_input_refills_without_allocating() {
        let mut input = Input::with_capacity(0);
        for _ in 0..1000 {
            input.push(SyntaxKind::IDENT, Edition::CURRENT);
        }
        blaze_alloc_count::assert_at_most(0, "refilling a cleared input", || {
            input.clear();
            for _ in 0..1000 {
                input.push(SyntaxKind::IDENT, Edition::CURRENT);
            }
        });
        assert_eq!(input.len(), 1000);
    }

    /// Words copied out of the middle of another input read as the same tokens there, padded
    /// after, and appending to a reused input allocates nothing once it has had the room.
    #[test]
    fn words_copied_from_a_slice_read_as_they_did() {
        let mut source = Input::with_capacity(0);
        for i in 0..50usize {
            let Ok(raw) = u16::try_from(i % (SyntaxKind::__LAST.index() + 1)) else {
                panic!("syntax kind index exceeds u16");
            };
            source.push(SyntaxKind::from(raw), Edition::CURRENT);
            if i % 3 == 0 {
                assert_eq!(source.was_joint(), Ok(()));
            }
            if i % 5 == 0 {
                assert_eq!(source.mark_fragment_start(i), Ok(()));
            }
        }
        let words = source.tokens().words;
        let mut copy = Input::with_capacity(0);
        for (start, end) in [(0, 0), (0, 50), (7, 19), (20, 21), (49, 50)] {
            copy.clear();
            assert_eq!(copy.extend_from_words(&words[start..end]), Ok(()));
            assert_eq!(copy.len(), end - start);
            for i in 0..end - start {
                assert_eq!(copy.token(i), source.token(start + i), "token {i} of {start}..{end}");
            }
            for i in end - start..end - start + PAD {
                assert_eq!(copy.kind(i), SyntaxKind::EOF);
                assert!(!copy.is_joint(i) && !copy.is_fragment_start(i));
            }
        }
        blaze_alloc_count::assert_at_most(0, "copying a view's words into a reused input", || {
            copy.clear();
            assert_eq!(copy.extend_from_words(&words[..50]), Ok(()));
        });
    }

    #[test]
    fn copied_words_of_no_kind_are_refused() {
        let mut input = Input::with_capacity(1);
        input.push(SyntaxKind::IDENT, Edition::CURRENT);
        let before = input.words().to_vec();
        assert_eq!(input.extend_from_words(&[before[0], KIND_MASK]), Err(WordRefused::Kind));
        assert_eq!(input.words(), before.as_slice());
    }

    /// `without_first_fragment` drops a fragment start on token 0 and on no other.
    #[test]
    fn without_first_fragment_drops_only_token_0s() {
        let mut input = Input::with_capacity(0);
        for i in 0..3 {
            input.push(SyntaxKind::IDENT, Edition::CURRENT);
            assert_eq!(input.mark_fragment_start(i), Ok(()));
        }
        let tokens = input.tokens();
        let without = tokens.without_first_fragment();
        assert!(tokens.is_fragment_start(0) && !without.is_fragment_start(0));
        assert!(without.is_fragment_start(1) && without.is_fragment_start(2));
        assert_eq!(without.kind(0), tokens.kind(0));
    }
}
