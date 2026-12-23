//! See [`Output`]

use crate::{Message, SyntaxKind, event::OutputWords};

/// Output of the parser -- a DFS traversal of a concrete syntax tree.
///
/// Use the [`Output::iter`] method to iterate over traversal steps and consume
/// a syntax tree.
///
/// In a sense, this is just a sequence of [`SyntaxKind`]-colored parenthesis
/// interspersed into the original [`crate::Input`]. The output is fundamentally
/// coordinated with the input and `n_input_tokens` refers to the number of
/// times [`crate::Input::push`] was called.
pub struct Output {
    /// 32-bit encoding of events. If LSB is zero, then that's an index into the
    /// error vector. Otherwise, it's one of the three other variants, with data encoded as
    ///
    /// ```text
    /// |16 bit kind|8 bit n_input_tokens|4 bit tag|4 bit leftover|
    /// ```
    ///
    /// A lazy node's word is followed by one more, its number of input tokens.
    event: crate::scratch::Lent<OutputWords>,
    /// The syntax errors: most are fixed text, borrowed, and only a formatted one is owned.
    error: Vec<Message>,
}

impl Default for Output {
    fn default() -> Output {
        Output::with_event_capacity(0)
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Step<'a> {
    Token { kind: SyntaxKind, n_input_tokens: u8 },
    FloatSplit { ends_in_dot: bool },
    Enter { kind: SyntaxKind },
    Exit,
    Error { msg: &'a str },
}

/// A step of an outline's output ([`crate::TopEntryPoint::parse_outline`]): one of a full
/// parse, or a node the parser skipped.
#[derive(Debug, PartialEq, Eq)]
pub enum OutlineStep<'a> {
    Step(Step<'a>),
    /// A node of `kind` over the next `n_input_tokens` input tokens, not parsed.
    Lazy {
        kind: SyntaxKind,
        n_input_tokens: u32,
    },
}

impl Output {
    /// Preallocate the event buffer. Each `Event` in the input stream maps to
    /// roughly one `u32` in the output, so passing the event count as the
    /// initial capacity avoids most of the amortized `Vec::grow` allocations
    /// during `event::process`.
    pub(crate) fn with_event_capacity(cap: usize) -> Self {
        let mut event = crate::scratch::lend::<OutputWords>();
        crate::event::reserve_hint::<u32>(&mut event, cap);
        Output { event, error: Vec::new() } // alloc: empty until the first syntax error
    }

    const EVENT_MASK: u32 = 0b1;
    const TAG_MASK: u32 = 0x0000_00F0;
    const N_INPUT_TOKEN_MASK: u32 = 0x0000_FF00;
    const KIND_MASK: u32 = 0xFFFF_0000;

    const ERROR_SHIFT: u32 = Self::EVENT_MASK.trailing_ones();
    const TAG_SHIFT: u32 = Self::TAG_MASK.trailing_zeros();
    const N_INPUT_TOKEN_SHIFT: u32 = Self::N_INPUT_TOKEN_MASK.trailing_zeros();
    const KIND_SHIFT: u32 = Self::KIND_MASK.trailing_zeros();

    const TOKEN_EVENT: u8 = 0;
    const ENTER_EVENT: u8 = 1;
    const EXIT_EVENT: u8 = 2;
    const SPLIT_EVENT: u8 = 3;
    /// Followed by a word that is the number of input tokens.
    const LAZY_EVENT: u8 = 4;

    /// The steps of a full parse. Panics at a lazy node: read an outline with [`Output::steps`].
    pub fn iter(&self) -> impl Iterator<Item = Step<'_>> {
        self.steps().map(|step| match step {
            OutlineStep::Step(step) => step,
            OutlineStep::Lazy { kind, .. } => {
                panic!("a lazy {kind:?} in a full parse's output: read an outline with `steps`")
            }
        })
    }

    /// The steps of a full parse or of an outline.
    pub fn steps(&self) -> impl Iterator<Item = OutlineStep<'_>> {
        let mut at = 0;
        core::iter::from_fn(move || {
            let (step, next) = self.step(at)?;
            at = next;
            Some(step)
        })
    }

    /// The step at word `at` (0 for the first) and the word of the next: an index a reader
    /// can keep beside the output it reads, with no borrow held between steps.
    pub fn step(&self, at: usize) -> Option<(OutlineStep<'_>, usize)> {
        let mut at = at;
        {
            let event = *self.event.get(at)?;
            at += 1;
            if event & Self::EVENT_MASK == 0 {
                return Some((
                    OutlineStep::Step(Step::Error {
                        msg: self.error.get(crate::wide(event >> Self::ERROR_SHIFT))?.as_ref(),
                    }),
                    at,
                ));
            }
            let tag = ((event & Self::TAG_MASK) >> Self::TAG_SHIFT).to_le_bytes()[0];
            // A caller can supply any word index, including the length word of a lazy node.
            let raw = crate::low_u16((event & Self::KIND_MASK) >> Self::KIND_SHIFT);
            if raw > SyntaxKind::__LAST.raw() {
                return None;
            }
            let step = match tag {
                Self::TOKEN_EVENT => {
                    let n_input_tokens =
                        ((event & Self::N_INPUT_TOKEN_MASK) >> Self::N_INPUT_TOKEN_SHIFT).to_le_bytes()[0];
                    Step::Token { kind: raw.into(), n_input_tokens }
                }
                Self::ENTER_EVENT => Step::Enter { kind: raw.into() },
                Self::EXIT_EVENT => Step::Exit,
                Self::SPLIT_EVENT => {
                    Step::FloatSplit { ends_in_dot: event & Self::N_INPUT_TOKEN_MASK != 0 }
                }
                Self::LAZY_EVENT => {
                    let n_input_tokens = *self.event.get(at)?;
                    at += 1;
                    return Some((OutlineStep::Lazy { kind: raw.into(), n_input_tokens }, at));
                }
                _ => return None,
            };
            Some((OutlineStep::Step(step), at))
        }
    }

    /// The steps of the first node alone, its kind, and the number of input tokens it took:
    /// for a parse that goes on past the node it is after
    /// ([`crate::Reparser::top_level_item`]). `None` when the steps do not start with a node.
    pub fn into_first_node(mut self) -> Option<(Output, SyntaxKind, usize)> {
        let mut root = None;
        let mut depth = 0usize;
        let mut tokens = 0usize;
        let mut at = 0;
        while let Some((step, next)) = self.step(at) {
            at = next;
            match step {
                OutlineStep::Step(Step::Enter { kind }) => {
                    if depth == 0 {
                        root = Some(kind);
                    }
                    depth += 1;
                }
                OutlineStep::Step(Step::Exit) => depth = depth.checked_sub(1)?,
                OutlineStep::Step(Step::FloatSplit { ends_in_dot }) => {
                    tokens = tokens.checked_add(1)?;
                    depth = depth.checked_sub(1 + usize::from(!ends_in_dot))?;
                }
                OutlineStep::Step(Step::Token { n_input_tokens, .. }) => {
                    tokens = tokens.checked_add(usize::from(n_input_tokens))?;
                }
                OutlineStep::Lazy { n_input_tokens, .. } => {
                    tokens = tokens.checked_add(crate::wide(n_input_tokens))?;
                }
                OutlineStep::Step(Step::Error { .. }) => {}
            }
            if depth == 0 {
                self.event.truncate(at);
                return Some((self, root?, tokens));
            }
        }
        None
    }

    pub(crate) fn token(&mut self, kind: SyntaxKind, n_tokens: u8) {
        let e = (kind.bits() << Self::KIND_SHIFT)
            | (u32::from(n_tokens) << Self::N_INPUT_TOKEN_SHIFT)
            | Self::EVENT_MASK;
        self.event.push(e)
    }

    pub(crate) fn float_split_hack(&mut self, ends_in_dot: bool) {
        let e = (u32::from(Self::SPLIT_EVENT) << Self::TAG_SHIFT)
            | (u32::from(ends_in_dot) << Self::N_INPUT_TOKEN_SHIFT)
            | Self::EVENT_MASK;
        self.event.push(e);
    }

    pub(crate) fn enter_node(&mut self, kind: SyntaxKind) {
        let e = (kind.bits() << Self::KIND_SHIFT)
            | (u32::from(Self::ENTER_EVENT) << Self::TAG_SHIFT)
            | Self::EVENT_MASK;
        self.event.push(e)
    }

    pub(crate) fn leave_node(&mut self) {
        let e = (u32::from(Self::EXIT_EVENT) << Self::TAG_SHIFT) | Self::EVENT_MASK;
        self.event.push(e)
    }

    pub(crate) fn lazy(&mut self, kind: SyntaxKind, n_input_tokens: u32) {
        let e = (kind.bits() << Self::KIND_SHIFT)
            | (u32::from(Self::LAZY_EVENT) << Self::TAG_SHIFT)
            | Self::EVENT_MASK;
        self.event.push(e);
        self.event.push(n_input_tokens);
    }

    /// The low bit distinguishes error indices from other events.
    fn error_word(index: usize) -> Option<u32> {
        let Ok(index) = u32::try_from(index) else { return None };
        if index > u32::MAX >> Self::ERROR_SHIFT {
            return None;
        }
        Some(index << Self::ERROR_SHIFT)
    }

    pub(crate) fn error(&mut self, error: Message) {
        // Reserve the last encodable slot for a single limit diagnostic. Keep
        // processing tokens and nodes so even this output is a balanced tree.
        let Some(e) = Self::error_word(self.error.len()) else { return };
        self.error.push(if e == !Self::EVENT_MASK {
            "too many parser errors to encode further diagnostics".into()
        } else {
            error
        });
        self.event.push(e);
    }
}

#[test]
fn error_indices_cannot_wrap_to_an_earlier_message() {
    let last = crate::wide(u32::MAX >> Output::ERROR_SHIFT);
    assert_eq!(Output::error_word(last), Some(!Output::EVENT_MASK));
    assert_eq!(Output::error_word(last + 1), None);
}

/// A remapped function modifier. Keep verification spellings distinct until lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnQualifier {
    Ghost,
    Proof,
    Spec,
    Pure,
    Comptime,
    Default,
    Final,
    Const,
    Async,
    Gen,
    Unsafe,
    Safe,
    Extern,
}

impl FnQualifier {
    /// For lexical item discovery before the parser remaps contextual keywords.
    pub fn from_word(word: &str, edition: crate::Edition) -> Option<Self> {
        let kind = SyntaxKind::from_keyword(word, edition)
            .or_else(|| SyntaxKind::from_contextual_keyword(word, edition))?;
        Self::from_kind(kind)
    }

    /// Classify a keyword after contextual remapping. An ABI node owns its
    /// `extern` token and optional string in the parsed tree.
    pub fn from_kind(kind: SyntaxKind) -> Option<Self> {
        if kind == SyntaxKind::GHOST_KW {
            Some(Self::Ghost)
        } else if kind == SyntaxKind::PROOF_KW {
            Some(Self::Proof)
        } else if kind == SyntaxKind::SPEC_KW {
            Some(Self::Spec)
        } else if kind == SyntaxKind::PURE_KW {
            Some(Self::Pure)
        } else if kind == SyntaxKind::COMPTIME_KW {
            Some(Self::Comptime)
        } else if kind == SyntaxKind::DEFAULT_KW {
            Some(Self::Default)
        } else if kind == SyntaxKind::FINAL_KW {
            Some(Self::Final)
        } else if kind == SyntaxKind::CONST_KW {
            Some(Self::Const)
        } else if kind == SyntaxKind::ASYNC_KW {
            Some(Self::Async)
        } else if kind == SyntaxKind::GEN_KW {
            Some(Self::Gen)
        } else if kind == SyntaxKind::UNSAFE_KW {
            Some(Self::Unsafe)
        } else if kind == SyntaxKind::SAFE_KW {
            Some(Self::Safe)
        } else if kind == SyntaxKind::EXTERN_KW || kind == SyntaxKind::ABI {
            Some(Self::Extern)
        } else {
            None
        }
    }

    pub(crate) fn is_verification(self) -> bool {
        match self {
            Self::Ghost | Self::Proof | Self::Spec => true,
            Self::Pure | Self::Comptime | Self::Default | Self::Final | Self::Const
            | Self::Async | Self::Gen | Self::Unsafe | Self::Safe | Self::Extern => false,
        }
    }

    /// Fold the direct child kinds of one FN, ending at its own `fn`.
    /// A missing keyword or an unexpected header child yields no result.
    pub fn fold_header<T>(
        children: impl Iterator<Item = SyntaxKind>,
        mut value: T,
        mut fold: impl FnMut(T, Self) -> T,
    ) -> Option<T> {
        let mut verified = false;
        let mut saw_unsafe = false;
        let mut children = children.filter(|kind| !kind.is_trivia()).peekable();
        while let Some(kind) = children.next() {
            if kind == SyntaxKind::FN_KW {
                return Some(value);
            }
            if Self::is_header_decoration(kind) {
                continue;
            }
            // Parsed headers own an ABI subtree even when the ABI string is omitted.
            if kind == SyntaxKind::EXTERN_KW {
                return None;
            }
            let qualifier = Self::from_kind(kind)?;
            if qualifier == Self::Unsafe {
                if saw_unsafe {
                    return None;
                }
                saw_unsafe = true;
            }
            if qualifier == Self::Unsafe && children.peek() == Some(&SyntaxKind::L_PAREN) {
                children.next()?;
                loop {
                    if children.next()? != SyntaxKind::IDENT {
                        return None;
                    }
                    let delimiter = children.next()?;
                    if delimiter == SyntaxKind::R_PAREN {
                        break;
                    }
                    if !matches!(delimiter, SyntaxKind::PIPE | SyntaxKind::COMMA) {
                        return None;
                    }
                }
            }
            if qualifier.is_verification() {
                if verified {
                    return None;
                }
                verified = true;
            }
            value = fold(value, qualifier);
        }
        None
    }

    fn is_header_decoration(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::ATTR | SyntaxKind::VISIBILITY
            | SyntaxKind::DOC_COMMENT | SyntaxKind::IMPL_RESTRICTION)
    }

    /// A direct keyword token in an FN header. The ABI subtree owns `extern`.
    pub fn is_header_keyword(kind: SyntaxKind) -> bool {
        kind == SyntaxKind::FN_KW
            || (!matches!(kind, SyntaxKind::ABI | SyntaxKind::EXTERN_KW) && Self::from_kind(kind).is_some())
    }

    /// Possible direct header tokens inside the list after `unsafe`. Only
    /// `fold_header` establishes that they actually form a list in that position.
    pub fn is_hazard_token(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::L_PAREN | SyntaxKind::R_PAREN | SyntaxKind::IDENT
            | SyntaxKind::PIPE | SyntaxKind::COMMA)
    }

    /// Read one function starting at its FN enter event. Attributes and visibility
    /// are opaque. Only an ABI node containing `extern` and an optional string
    /// can contribute the extern qualifier.
    pub fn fold_steps<'a, T>(
        mut steps: impl Iterator<Item = Step<'a>>,
        initial: T,
        fold: impl FnMut(T, Self) -> T,
    ) -> Option<T> {
        use crate::SyntaxKind::{ABI, EXTERN_KW, FIELD_EXPR, FN, STRING};

        if !matches!(steps.next(), Some(Step::Enter { kind: FN })) {
            return None;
        }
        let mut depth = 0usize;
        // Only field expressions can be closed implicitly. Ordinary headers
        // need no heap allocation, even with nested attribute token trees.
        let mut fields = Vec::new();
        let children = core::iter::from_fn(|| loop {
            match steps.next()? {
                Step::Enter { kind: ABI } if depth == 0 => {
                    let Step::Token { kind: EXTERN_KW, n_input_tokens: 1 } = steps.next()? else {
                        return None;
                    };
                    let next = steps.next()?;
                    let end = if matches!(next, Step::Token { kind: STRING, n_input_tokens: 1 }) {
                        steps.next()?
                    } else {
                        next
                    };
                    return (end == Step::Exit).then_some(ABI);
                }
                Step::Enter { kind } => {
                    if depth == 0 && !Self::is_header_decoration(kind) {
                        return None;
                    }
                    depth = depth.checked_add(1)?;
                    if kind == FIELD_EXPR {
                        fields.push(depth);
                    }
                }
                Step::Exit => {
                    if fields.last() == Some(&depth) {
                        fields.pop()?;
                    }
                    depth = depth.checked_sub(1)?;
                }
                Step::FloatSplit { ends_in_dot } => {
                    for _ in 0..=usize::from(!ends_in_dot) {
                        if fields.pop()? != depth {
                            return None;
                        }
                        depth = depth.checked_sub(1)?;
                    }
                }
                Step::Token { kind, n_input_tokens } if depth == 0 => {
                    return (n_input_tokens == 1
                        && (Self::is_header_keyword(kind) || Self::is_hazard_token(kind))).then_some(kind);
                }
                Step::Error { .. } if depth == 0 => return None,
                Step::Token { .. } | Step::Error { .. } => {}
            }
        });
        Self::fold_header(children, initial, fold)
    }
}
