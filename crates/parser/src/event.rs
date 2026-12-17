//! This module provides a way to construct a `File`.
//! It is intended to be completely decoupled from the
//! parser, so as to allow to evolve the tree representation
//! and the parser algorithm independently.
use core::{
    cell::Cell,
    mem,
    num::NonZeroU32,
    ops::{Deref, DerefMut},
};

use crate::scratch;

use crate::{
    Message,
    SyntaxKind::{self, TOMBSTONE},
    output::Output,
};

/// `Parser` produces a flat list of `Event`s.
/// They are converted to a tree-structure in
/// a separate pass, via `TreeBuilder`.
///
/// Kept to 8 bytes: error messages live in a side table on the `Parser`
/// (the `errors` vec) and `Event::Error` only stores an index into it.
/// `forward_parent` uses `NonZeroU32` so `Option` is niche-optimised away
/// (the offset is always ≥ 1 because the forward parent sits later in the
/// event stream).
#[derive(Debug, PartialEq, Clone, Copy)]
pub(crate) enum Event {
    /// This event signifies the start of the node.
    /// It should be either abandoned (in which case the
    /// `kind` is `TOMBSTONE`, and the event is ignored),
    /// or completed via a `Finish` event.
    ///
    /// All tokens between a `Start` and a `Finish` would
    /// become the children of the respective node.
    ///
    /// For left-recursive syntactic constructs, the parser produces
    /// a child node before it sees a parent. `forward_parent`
    /// saves the position of current event's parent.
    ///
    /// Consider this path
    ///
    /// foo::bar
    ///
    /// The events for it would look like this:
    ///
    /// ```text
    /// START(PATH) IDENT('foo') FINISH START(PATH) COLON2 IDENT('bar') FINISH
    ///       |                          /\
    ///       |                          |
    ///       +------forward-parent------+
    /// ```
    ///
    /// And the tree would look like this
    ///
    /// ```text
    ///    +--PATH---------+
    ///    |   |           |
    ///    |   |           |
    ///    |  '::'       'bar'
    ///    |
    ///   PATH
    ///    |
    ///   'foo'
    /// ```
    ///
    /// See also `CompletedMarker::precede`.
    Start { kind: SyntaxKind, forward_parent: Option<NonZeroU32> },

    /// Complete the previous `Start` event
    Finish,

    /// Produce a single leaf-element.
    /// `n_raw_tokens` is used to glue complex contextual tokens.
    /// For example, lexer tokenizes `>>` as `>`, `>`, and
    /// `n_raw_tokens = 2` is used to produced a single `>>`.
    Token { kind: SyntaxKind, n_raw_tokens: u8 },
    /// When we parse `foo.0.0` or `foo. 0. 0` the lexer will hand us a float literal
    /// instead of an integer literal followed by a dot as the lexer has no contextual knowledge.
    /// This event instructs whatever consumes the events to split the float literal into
    /// the corresponding parts.
    FloatSplitHack { ends_in_dot: bool },
    /// Index into the parser's side `errors` vec.
    Error { err: u32 },
    /// A node of `kind` an outline leaves unparsed, over the next `n_input_tokens` tokens.
    Lazy { kind: SyntaxKind, n_input_tokens: u32 },
}

const _: () = assert!(size_of::<Event>() == 8, "an event is 8 bytes");

impl Event {
    pub(crate) fn tombstone() -> Self {
        Event::Start { kind: TOMBSTONE, forward_parent: None }
    }
}

/// Input, output and mirrored starts each need their own warm buffer even though all
/// three store u32 words. The slot selects its shelf without storing a key in the buffer.
pub(crate) trait Slot: 'static {
    type Item: 'static;
    const SHELF: BufferShelf<Self::Item>;
}

type BufferShelf<T> = &'static std::thread::LocalKey<Cell<Vec<T>>>;

thread_local! {
    static EVENTS: Cell<Vec<Event>> = const { Cell::new(Vec::new()) };
    static FORWARD_PARENTS: Cell<Vec<SyntaxKind>> = const { Cell::new(Vec::new()) };
    static INPUT_WORDS: Cell<Vec<u32>> = const { Cell::new(Vec::new()) };
    static WORDS: Cell<Vec<u32>> = const { Cell::new(Vec::new()) };
    static MIRRORED_STARTS: Cell<Vec<u32>> = const { Cell::new(Vec::new()) };
}

impl Slot for Event {
    type Item = Event;
    const SHELF: BufferShelf<Event> = &EVENTS;
}

impl Slot for SyntaxKind {
    type Item = SyntaxKind;
    const SHELF: BufferShelf<SyntaxKind> = &FORWARD_PARENTS;
}

pub(crate) enum InputSlot {}
pub(crate) enum OutputSlot {}
pub(crate) enum MirrorSlot {}

impl Slot for InputSlot {
    type Item = u32;
    const SHELF: BufferShelf<u32> = &INPUT_WORDS;
}

impl Slot for OutputSlot {
    type Item = u32;
    const SHELF: BufferShelf<u32> = &WORDS;
}

impl Slot for MirrorSlot {
    type Item = u32;
    const SHELF: BufferShelf<u32> = &MIRRORED_STARTS;
}

/// A nested parse gets a fresh buffer. Of two coming back, keep the larger.
pub(crate) struct Buffer<S: Slot>(Vec<S::Item>);

impl<S: Slot> Default for Buffer<S> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<S: Slot> Deref for Buffer<S> {
    type Target = Vec<S::Item>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<S: Slot> DerefMut for Buffer<S> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<S: Slot> scratch::Shelved for Buffer<S> {
    fn empty(&mut self) {
        self.0.clear();
    }

    fn held(&self) -> usize {
        self.0.capacity()
    }

    fn unshelve() -> Option<Self> {
        let Ok(buffer) = S::SHELF.try_with(Cell::take) else {
            return None; // TLS teardown has already freed the cached buffer.
        };
        (buffer.capacity() != 0).then_some(Self(buffer))
    }

    fn shelve(self) {
        let Ok(()) = S::SHELF.try_with(|shelf| {
            let kept = shelf.take();
            shelf.set(if kept.capacity() >= self.0.capacity() { kept } else { self.0 });
        }) else {
            // TLS teardown: dropping the uncalled closure frees the buffer.
            return;
        };
    }
}

pub(crate) type InputWords = Buffer<InputSlot>;
pub(crate) type OutputWords = Buffer<OutputSlot>;
/// Alternate handles for the start events named by the grammar's markers.
pub(crate) type MirroredStarts = Buffer<MirrorSlot>;

/// The parser's event list, from `Parser::new` to the end of [`process`].
pub(crate) type Events = Buffer<Event>;

/// [`process`]'s chain of forward parents, as long as the longest `precede` chain.
type ForwardParents = Buffer<SyntaxKind>;

/// Reserve only representable hints. A speculative estimate can exceed the maximum
/// vector layout even when the actual events fit, especially on 32-bit hosts.
pub(crate) fn reserve_hint<T>(buffer: &mut Vec<T>, additional: usize) {
    let total = buffer.len().saturating_add(additional);
    if core::alloc::Layout::array::<T>(total).is_ok() {
        buffer.reserve(additional);
    }
}

/// The event list and its mirror each need one slot per event: one `Token` each,
/// and a `Start` and a `Finish` for each of the 1.05 nodes a token, about 3.1 events, so a
/// cold list sized at 3.25 seldom doubles. Warm, this allocates nothing.
pub(crate) fn event_capacity(tokens: usize) -> usize {
    let scaled = tokens.saturating_mul(13);
    scaled / 4 + usize::from(scaled % 4 != 0)
}

pub(crate) fn lend_events(tokens: usize) -> scratch::Lent<Events> {
    let mut events = scratch::lend::<Events>();
    reserve_hint::<Event>(&mut **events, event_capacity(tokens));
    events
}

/// Direct consumer of resolved parser events (`forward_parent` chains unwound, `TOMBSTONE`s
/// skipped, `FloatSplitHack` paired with its following `Finish`). Both [`Output`] and the direct
/// trivia-interspersing [`crate::shortcuts::TriviaDrive`] implement this so [`drive_with`] is the
/// single home of event resolution (zero intermediate `Output` copy on the `FlatTreeSink` path).
pub(crate) trait EventDrive {
    fn enter_node(&mut self, kind: SyntaxKind);
    fn leave_node(&mut self);
    fn token(&mut self, kind: SyntaxKind, n_raw_tokens: u8);
    fn float_split_hack(&mut self, ends_in_dot: bool);
    fn error(&mut self, msg: Message);
    fn lazy(&mut self, kind: SyntaxKind, n_input_tokens: u32);
}

impl EventDrive for Output {
    #[inline(always)]
    fn enter_node(&mut self, kind: SyntaxKind) {
        Output::enter_node(self, kind);
    }

    #[inline(always)]
    fn leave_node(&mut self) {
        Output::leave_node(self);
    }

    #[inline(always)]
    fn token(&mut self, kind: SyntaxKind, n_raw_tokens: u8) {
        Output::token(self, kind, n_raw_tokens);
    }

    #[inline(always)]
    fn float_split_hack(&mut self, ends_in_dot: bool) {
        Output::float_split_hack(self, ends_in_dot);
    }

    #[inline(always)]
    fn error(&mut self, msg: Message) {
        Output::error(self, msg);
    }

    #[inline(always)]
    fn lazy(&mut self, kind: SyntaxKind, n_input_tokens: u32) {
        Output::lazy(self, kind, n_input_tokens);
    }
}

/// Generate the syntax tree with the control of events. `errors` is the
/// side table of error messages built up alongside the `events` stream.
pub(super) fn process(mut events: scratch::Lent<Events>, errors: Vec<Message>) -> Output {
    // Each event becomes roughly one u32 in Output, so preallocate to avoid
    // the amortized grow-one churn we used to see in Output::enter_node.
    let mut res = Output::with_event_capacity(events.len());
    process_into(&mut events, errors, &mut res);
    res
}

/// Resolves `events` and streams them straight into `drive`, skipping the intermediate [`Output`]
/// `u32` buffer completely.
pub(super) fn process_into<D: EventDrive>(
    events: &mut [Event],
    errors: Vec<Message>,
    drive: &mut D,
) {
    scratch::with::<ForwardParents, _>(|forward_parents| {
        drive_with(events, errors, forward_parents, drive);
    });
}

fn drive_with<D: EventDrive>(
    events: &mut [Event],
    mut errors: Vec<Message>,
    forward_parents: &mut Vec<SyntaxKind>,
    res: &mut D,
) {
    for i in 0..events.len() {
        match events[i] {
            // Most nodes have no forward parent: they enter at once, with no list to reverse.
            Event::Start { kind, forward_parent: None } => {
                if kind != TOMBSTONE {
                    res.enter_node(kind);
                }
            }
            Event::Start { kind, forward_parent } => {
                // For events[A, B, C], B is A's forward_parent, C is B's forward_parent,
                // in the normal control flow, the parent-child relation: `A -> B -> C`,
                // while with the magic forward_parent, it writes: `C <- B <- A`.

                // append `A` into parents.
                forward_parents.push(kind);
                let mut idx = i;
                let mut fp = forward_parent;
                while let Some(fwd) = fp {
                    idx += crate::wide(fwd.get());
                    // append `A`'s forward_parent `B`
                    fp = match mem::replace(&mut events[idx], Event::tombstone()) {
                        Event::Start { kind, forward_parent } => {
                            forward_parents.push(kind);
                            forward_parent
                        }
                        Event::Finish
                        | Event::Token { .. }
                        | Event::FloatSplitHack { .. }
                        | Event::Error { .. }
                        | Event::Lazy { .. } => unreachable!("forward parent must be a start"),
                    };
                    // append `B`'s forward_parent `C` in the next stage.
                }

                for kind in forward_parents.drain(..).rev() {
                    if kind != TOMBSTONE {
                        res.enter_node(kind);
                    }
                }
            }
            Event::Finish => res.leave_node(),
            Event::Token { kind, n_raw_tokens } => {
                res.token(kind, n_raw_tokens);
            }
            Event::FloatSplitHack { ends_in_dot } => {
                res.float_split_hack(ends_in_dot);
                let ev = mem::replace(&mut events[i + 1], Event::tombstone());
                assert!(matches!(ev, Event::Finish), "{ev:?}");
            }
            Event::Error { err } => {
                // Move the message out of the side table; each index is visited
                // exactly once, so swapping with an empty one is cheap and
                // avoids any clone.
                let msg = mem::take(&mut errors[crate::wide(err)]);
                res.error(msg);
            }
            Event::Lazy { kind, n_input_tokens } => res.lazy(kind, n_input_tokens),
        }
    }
}
