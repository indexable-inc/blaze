//! See [`Output`]

use crate::{Message, SyntaxKind};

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
    event: crate::scratch::Lent<Words>,
    /// The syntax errors: most are fixed text, borrowed, and only a formatted one is owned.
    error: Vec<Message>,
}

crate::event::per_thread_buffer! {
    /// An output's words: kept per thread at the most they ever held, back on the shelf of
    /// the thread that drops the output.
    Words, WORDS: u32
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
        let mut event = crate::scratch::lend::<Words>();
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
    let last = (u32::MAX >> Output::ERROR_SHIFT) as usize;
    assert_eq!(Output::error_word(last), Some(!Output::EVENT_MASK));
    assert_eq!(Output::error_word(last + 1), None);
}
