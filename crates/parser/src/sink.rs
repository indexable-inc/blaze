//! Where the grammar's nodes go: the one seam between the grammar and what is made of a parse.
//!
//! The grammar opens a node before it knows the node's kind, may give it up
//! ([`Sink::abandon`]) and may wrap a finished node in a new one that starts where it did
//! ([`Sink::precede`]). A [`Sink`] is told each of those steps as it happens, with the index of
//! the next input token, and resolves them its own way: [`EventSink`] keeps the flat list of
//! events the tree builder reads once the parse is done; a sink that needs only what the
//! nodes say (an outline) keeps a stack and nothing else. The grammar is the same for every
//! sink (`Parser<'t, S>`): a strategy at one seam, each instantiation tested equal.
//!
//! Handles are `u32`s whose meaning is the sink's own: one for an open node ([`Sink::start`]),
//! and for a finished node its start and its end ([`Done`]).

use core::num::NonZeroU32;
use std::borrow::Cow;

use crate::{
    SyntaxKind::{self, TOMBSTONE},
    event::{self, Event, Events, MirroredStarts},
    input::Tokens,
};

/// A syntax error's message: a fixed one is borrowed, a formatted one owned. The one home of
/// the type: every other module of the crate (the lexer's, the cook's, the parser's and the
/// output's errors) names it as `crate::Message`.
pub type Message = Cow<'static, str>;

/// A finished node's two handles, as its sink made them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Done {
    /// What [`Sink::precede`] and [`Sink::extend_to`] take.
    pub start: u32,
    /// What [`Sink::last_token`] takes.
    pub end: u32,
}

/// What the grammar tells of a parse, step by step. `at` is always the index of the next input
/// token not yet taken.
pub trait Sink {
    /// A node opens. Its kind comes when it is finished ([`Sink::complete`]), if it is.
    fn start(&mut self, at: u32) -> u32;

    /// A node opens that will be finished as `kind`, never abandoned and never preceded: one
    /// of the lists whose children are items, variants or fields, or a source file's root. A
    /// sink that reads items needs to know a list before its first child opens.
    fn start_list(&mut self, kind: SyntaxKind, at: u32) -> u32 {
        let _ = kind;
        self.start(at)
    }

    /// Whether the sink has all it reads of this parse, so that the rest need not be parsed:
    /// asked where a block's next statement would start, and when true no further statement of
    /// that block is read, nor of the blocks around it, each asked in turn as its statement
    /// ends. What the sink is told after it first answers true is of a parse cut short (nodes
    /// closed early, errors for what was not read): a sink that answers true reads none of it,
    /// and its answer never turns false again. A sink that reads the whole parse (the tree
    /// builder's events, an outline's rows) never does: the default.
    #[inline]
    fn satisfied(&self) -> bool {
        false
    }

    /// The next `n_raw_tokens` input tokens are one token of `kind`.
    fn token(&mut self, kind: SyntaxKind, n_raw_tokens: u8);

    /// The open node `mark` is finished as `kind`.
    fn complete(&mut self, mark: u32, kind: SyntaxKind, at: u32) -> Done;

    /// The open node `mark` is given up: what it holds is its parent's.
    fn abandon(&mut self, mark: u32, at: u32);

    /// A node opens that starts where the finished node `done` (a [`Done::start`]) started and
    /// holds it and everything after it.
    fn precede(&mut self, done: u32, at: u32) -> u32;

    /// The finished node `done`, the last thing in the open node `mark`, takes `mark`'s place:
    /// it starts where `mark` did and holds what `mark` held before it.
    fn extend_to(&mut self, done: u32, mark: u32) -> u32;

    /// The next input token is a float literal after a `.`: `x.0.1` or `x.0.`. The open node
    /// `mark` is a field expression ending inside the literal. When the literal does not end
    /// in a dot, `mark` is finished as a `FIELD_EXPR` and the handle returned is a new open
    /// node around it, which the grammar finishes next; else the handle is `mark`'s.
    fn split_float(&mut self, mark: u32, ends_in_dot: bool, at: u32) -> u32;

    /// A syntax error before token `at`.
    fn error(&mut self, message: Message, at: u32);

    /// The next `n_input_tokens` tokens are a node of `kind` left unparsed (an outline's `fn`
    /// body).
    fn lazy(&mut self, kind: SyntaxKind, n_input_tokens: u32, at: u32);

    /// The kind of the last token of the finished node ending at `end` (a [`Done::end`]).
    fn last_token(&self, end: u32, input: Tokens<'_>) -> Option<SyntaxKind>;
}

/// The parent must come strictly later in the event stream.
#[inline]
fn fwd_parent(child: u32, parent: u32) -> NonZeroU32 {
    let Some(distance) = parent.checked_sub(child).and_then(NonZeroU32::new) else {
        panic!("forward parent must follow child");
    };
    distance
}

/// Even the exclusive end of the last node must fit in a `Done` handle.
#[inline]
fn next_event_end(len: usize) -> u32 {
    let Ok(len) = u32::try_from(len) else {
        panic!("parser event count exceeds u32");
    };
    let Some(end) = len.checked_add(1) else {
        panic!("parser event count exceeds u32");
    };
    end
}

/// The sink of a parse whose tree is built: the flat list of events ([`Event`]) that
/// [`event::process`] turns into an [`crate::Output`]. A handle is an event's index.
pub struct EventSink {
    /// The thread's event list, lent until [`event::process`] is done with it.
    pub(crate) events: crate::scratch::Lent<Events>,
    /// Side table of error messages. `Event::Error { err }` carries an index
    /// into this vec, keeping `Event` itself a flat 8-byte enum.
    pub(crate) errors: Vec<Message>,
    /// The last token before this batch, including any grammar remapping.
    pub(crate) previous: Option<SyntaxKind>,
    /// Once a handle would overflow, the batch is a single error node. No
    /// grammar marker (even one opened before the limit) indexes it anymore.
    overflowed: bool,
}

impl EventSink {
    /// Keep the full token coverage, including any literal whose split normally
    /// depends on a pair of field nodes that are being discarded.
    fn keep_leaf(event: &mut Event) -> bool {
        match event {
            Event::Token { .. } | Event::Lazy { .. } => true,
            Event::FloatSplitHack { .. } => {
                *event = Event::Token { kind: SyntaxKind::FLOAT_NUMBER, n_raw_tokens: 1 };
                true
            }
            Event::Start { .. } | Event::Finish | Event::Error { .. } => false,
        }
    }

    #[cold]
    fn begin_overflow(&mut self) {
        self.overflowed = true;
        self.errors.clear();
        self.errors.push("parser event count exceeds u32".into());
        let mut kept = 0;
        for i in 0..self.events.len() {
            let mut event = self.events[i];
            if Self::keep_leaf(&mut event) {
                self.events[kept] = event;
                kept += 1;
            }
        }
        self.events.truncate(kept);
        self.events.push(Event::Start { kind: SyntaxKind::ERROR, forward_parent: None });
        self.events.push(Event::Error { err: 0 });
        self.events.rotate_right(2);
    }

    fn close_overflow(&mut self) {
        if self.overflowed {
            self.events.push(Event::Finish);
            self.overflowed = false;
        }
    }

    pub(crate) fn into_parts(mut self) -> (crate::scratch::Lent<Events>, Vec<Message>) {
        self.close_overflow();
        (self.events, self.errors)
    }

    #[inline]
    fn push(&mut self, mut event: Event) -> u32 {
        if self.overflowed || self.events.len() >= crate::wide(u32::MAX) {
            if !self.overflowed {
                self.begin_overflow();
            }
            if Self::keep_leaf(&mut event) {
                self.events.push(event);
            }
            // No valid exclusive end is zero.
            return 0;
        }
        let end = next_event_end(self.events.len());
        self.events.push(event);
        end
    }

    /// An empty list with room for the events of `tokens` tokens.
    pub(crate) fn for_tokens(tokens: usize) -> EventSink {
        EventSink {
            events: event::lend_events(tokens),
            errors: Vec::new(), // alloc: empty until the first syntax error, an error path
            previous: None,
            overflowed: false,
        }
    }

    /// Resolve a batch of complete items, retaining the buffer and token context.
    pub(crate) fn flush(&mut self, drive: &mut impl event::EventDrive) {
        self.close_overflow();
        self.previous = self.last_token_before(self.events.len());
        event::process_into(&mut self.events, core::mem::take(&mut self.errors), drive);
        self.events.clear();
    }

    fn last_token_before(&self, end: usize) -> Option<SyntaxKind> {
        self.events[..end]
            .iter()
            .rev()
            .find_map(|event| match event {
                Event::Token { kind, .. } => Some(*kind),
                // A lazy node is a balanced `{ ... }`.
                Event::Lazy { .. } => Some(SyntaxKind::R_CURLY),
                Event::Start { .. }
                | Event::Finish
                | Event::FloatSplitHack { .. }
                | Event::Error { .. } => None,
            })
            .or(self.previous)
    }

    fn start_event(&mut self, at: usize) -> (&mut SyntaxKind, &mut Option<NonZeroU32>) {
        match &mut self.events[at] {
            Event::Start { kind, forward_parent } => (kind, forward_parent),
            Event::Finish
            | Event::Token { .. }
            | Event::FloatSplitHack { .. }
            | Event::Error { .. }
            | Event::Lazy { .. } => unreachable!("marker must name a start"),
        }
    }
}

impl Sink for EventSink {
    #[inline]
    fn start(&mut self, _at: u32) -> u32 {
        self.push(Event::tombstone()).checked_sub(1).unwrap_or(u32::MAX)
    }

    #[inline]
    fn token(&mut self, kind: SyntaxKind, n_raw_tokens: u8) {
        self.push(Event::Token { kind, n_raw_tokens });
    }

    #[inline]
    fn complete(&mut self, mark: u32, kind: SyntaxKind, _at: u32) -> Done {
        if !self.overflowed {
            *self.start_event(crate::wide(mark)).0 = kind;
        }
        Done { start: mark, end: self.push(Event::Finish) }
    }

    fn abandon(&mut self, mark: u32, _at: u32) {
        if !self.overflowed && self.events.len().checked_sub(1) == Some(crate::wide(mark)) {
            assert!(matches!(
                self.events.pop(),
                Some(Event::Start { kind: TOMBSTONE, forward_parent: None })
            ));
        }
    }

    #[inline]
    fn precede(&mut self, done: u32, at: u32) -> u32 {
        let new = self.start(at);
        if !self.overflowed {
            *self.start_event(crate::wide(done)).1 = Some(fwd_parent(done, new));
        }
        new
    }

    fn extend_to(&mut self, done: u32, mark: u32) -> u32 {
        if !self.overflowed {
            *self.start_event(crate::wide(mark)).1 = Some(fwd_parent(mark, done));
        }
        done
    }

    fn split_float(&mut self, mark: u32, ends_in_dot: bool, at: u32) -> u32 {
        // we have parse `<something>.`
        // `<something>`.0.1
        // here we need to insert an extra event
        //
        // `<something>`. 0. 1;
        // here we need to change the follow up parse, the return value will cause us to emulate a dot
        // the actual splitting happens later
        let mut open = mark;
        if !ends_in_dot {
            let new = self.start(at);
            if !self.overflowed {
                let (kind, forward_parent) = self.start_event(crate::wide(mark));
                *kind = SyntaxKind::FIELD_EXPR;
                *forward_parent = Some(fwd_parent(mark, new));
            }
            open = new;
        }
        self.push(Event::FloatSplitHack { ends_in_dot });
        open
    }

    fn error(&mut self, message: Message, _at: u32) {
        if self.overflowed {
            return;
        }
        let Ok(err) = u32::try_from(self.errors.len()) else {
            self.begin_overflow();
            return;
        };
        self.errors.push(message);
        self.push(Event::Error { err });
    }

    fn lazy(&mut self, kind: SyntaxKind, n_input_tokens: u32, _at: u32) {
        self.push(Event::Lazy { kind, n_input_tokens });
    }

    fn last_token(&self, end: u32, _input: Tokens<'_>) -> Option<SyntaxKind> {
        if self.overflowed {
            return None;
        }
        let end = crate::wide(end);
        debug_assert_eq!(self.events[end - 1], Event::Finish);
        self.last_token_before(end)
    }
}

/// Keep one event stream while a second projection receives the grammar's node callbacks.
pub(crate) struct EventMirror<S> {
    events: EventSink,
    starts: crate::scratch::Lent<MirroredStarts>,
    /// End of the flattened child if its parent must be abandoned by extend_to.
    flattened_end: u32,
    sink: S,
}

impl<S: Sink> EventMirror<S> {
    pub(crate) fn new(tokens: usize, sink: S) -> Self {
        let mut starts: crate::scratch::Lent<MirroredStarts> = crate::scratch::lend();
        event::reserve_hint::<u32>(&mut **starts, event::event_capacity(tokens));
        Self { events: EventSink::for_tokens(tokens), starts, flattened_end: 0, sink }
    }

    pub(crate) fn finish(mut self) -> (crate::Output, S) {
        if self.events.overflowed {
            self.sink.error("parser event count exceeds u32".into(), self.flattened_end);
        }
        let (events, errors) = self.events.into_parts();
        (event::process(events, errors), self.sink)
    }

    #[inline]
    fn remember(&mut self, event: u32, start: u32) -> u32 {
        let at = crate::wide(event);
        if at >= self.starts.len() {
            self.starts.resize(at + 1, 0);
        }
        self.starts[at] = start;
        event
    }
}

impl<S: Sink> Sink for EventMirror<S> {
    // After exhaustion, flatten new nodes but still resolve every open projection
    // frame. MAX is never an index: even the exclusive event end must fit in u32.
    #[inline]
    fn start(&mut self, at: u32) -> u32 {
        let event = self.events.start(at);
        if event == u32::MAX {
            return event;
        }
        let start = self.sink.start(at);
        self.remember(event, start)
    }

    #[inline]
    fn start_list(&mut self, kind: SyntaxKind, at: u32) -> u32 {
        let event = self.events.start_list(kind, at);
        if event == u32::MAX {
            return event;
        }
        let start = self.sink.start_list(kind, at);
        self.remember(event, start)
    }

    #[inline]
    fn satisfied(&self) -> bool {
        self.sink.satisfied()
    }

    #[inline]
    fn token(&mut self, kind: SyntaxKind, n_raw_tokens: u8) {
        self.events.token(kind, n_raw_tokens);
        self.sink.token(kind, n_raw_tokens);
    }

    #[inline]
    fn complete(&mut self, mark: u32, kind: SyntaxKind, at: u32) -> Done {
        let event = self.events.complete(mark, kind, at);
        if self.events.overflowed {
            self.flattened_end = at;
        }
        if mark == u32::MAX {
            return event;
        }
        let done = self.sink.complete(self.starts[crate::wide(mark)], kind, at);
        // Only `last_token` reads `end`, so it can retain the sink's native handle.
        Done { start: self.remember(mark, done.start), end: done.end }
    }

    fn abandon(&mut self, mark: u32, at: u32) {
        self.events.abandon(mark, at);
        if mark != u32::MAX {
            self.sink.abandon(self.starts[crate::wide(mark)], at);
        }
    }

    fn precede(&mut self, done: u32, at: u32) -> u32 {
        let event = self.events.precede(done, at);
        if event == u32::MAX {
            return event;
        }
        let start = self.sink.precede(self.starts[crate::wide(done)], at);
        self.remember(event, start)
    }

    fn extend_to(&mut self, done: u32, mark: u32) -> u32 {
        if done == u32::MAX || mark == u32::MAX {
            if mark != u32::MAX {
                self.sink.abandon(self.starts[crate::wide(mark)], self.flattened_end);
            }
            return done;
        }
        let event = self.events.extend_to(done, mark);
        let start = self.sink.extend_to(self.starts[crate::wide(done)], self.starts[crate::wide(mark)]);
        self.remember(event, start)
    }

    fn split_float(&mut self, mark: u32, ends_in_dot: bool, at: u32) -> u32 {
        let event = self.events.split_float(mark, ends_in_dot, at);
        if mark == u32::MAX {
            self.sink.token(SyntaxKind::FLOAT_NUMBER, 1);
            return mark;
        }
        let start = self.sink.split_float(self.starts[crate::wide(mark)], ends_in_dot, at);
        self.remember(if self.events.overflowed { mark } else { event }, start)
    }

    fn error(&mut self, message: Message, at: u32) {
        self.sink.error(message.clone(), at);
        self.events.error(message, at);
    }

    fn lazy(&mut self, kind: SyntaxKind, n_input_tokens: u32, at: u32) {
        self.events.lazy(kind, n_input_tokens, at);
        self.sink.lazy(kind, n_input_tokens, at);
    }

    fn last_token(&self, end: u32, input: Tokens<'_>) -> Option<SyntaxKind> {
        if self.events.overflowed { None } else { self.sink.last_token(end, input) }
    }
}

#[cfg(test)]
mod tests {
    use super::{Done, Message, Sink, fwd_parent, next_event_end};
    use crate::{
        Edition, LexedStr,
        SyntaxKind::{self, BLOCK_EXPR, CALL_EXPR, LET_STMT, MACRO_CALL},
        Tokens,
    };

    #[test]
    #[should_panic(expected = "parser event count exceeds u32")]
    fn event_end_cannot_wrap_to_zero() {
        assert_eq!(next_event_end(crate::wide(u32::MAX) - 1), u32::MAX);
        next_event_end(crate::wide(u32::MAX));
    }

    #[test]
    #[should_panic(expected = "forward parent must follow child")]
    fn forward_parent_cannot_wrap_backwards() {
        assert_eq!(fwd_parent(0, u32::MAX).get(), u32::MAX);
        fwd_parent(u32::MAX, 0);
    }

    /// The kinds of the nodes a block's parse finishes, in order; with `stop`, satisfied once a
    /// `MACRO_CALL` is finished.
    struct Kinds {
        stop: bool,
        seen: Vec<SyntaxKind>,
    }

    impl Sink for Kinds {
        fn satisfied(&self) -> bool {
            self.stop && self.seen.contains(&MACRO_CALL)
        }
        fn start(&mut self, _at: u32) -> u32 {
            0
        }
        fn token(&mut self, _kind: SyntaxKind, _n_raw_tokens: u8) {}
        fn complete(&mut self, _mark: u32, kind: SyntaxKind, at: u32) -> Done {
            self.seen.push(kind);
            Done { start: 0, end: at }
        }
        fn abandon(&mut self, _mark: u32, _at: u32) {}
        fn precede(&mut self, _done: u32, _at: u32) -> u32 {
            0
        }
        fn extend_to(&mut self, done: u32, _mark: u32) -> u32 {
            done
        }
        fn split_float(&mut self, mark: u32, _ends_in_dot: bool, _at: u32) -> u32 {
            mark
        }
        fn error(&mut self, _message: Message, _at: u32) {}
        fn lazy(&mut self, kind: SyntaxKind, _n_input_tokens: u32, _at: u32) {
            unreachable!("a block's parse leaves no lazy {kind:?}")
        }
        fn last_token(&self, end: u32, input: Tokens<'_>) -> Option<SyntaxKind> {
            end.checked_sub(1).map(|at| input.kind(crate::wide(at)))
        }
    }

    fn kinds(text: &str, stop: bool) -> Vec<SyntaxKind> {
        let input = LexedStr::new(Edition::CURRENT, text).to_input(Edition::CURRENT);
        crate::block_into(input.tokens(), Kinds { stop, seen: Vec::new() }).seen
    }

    /// A satisfied sink ends the parse at the next statement boundary, in the block the
    /// statement is in and in each block around it: what comes after is not parsed (no
    /// `CALL_EXPR`, no `LET_STMT`, no second `MACRO_CALL`), every node open then is still
    /// finished, and what was finished before the sink was satisfied is what a whole parse
    /// finishes first. Without the answer the same grammar parses it all.
    #[test]
    fn a_satisfied_sink_ends_the_parse_at_the_next_statement() {
        let text = "{ a; if b { c!(); d(); let e = 1; } f(); g!(); }";
        let whole = kinds(text, false);
        assert_eq!(whole.iter().filter(|&&kind| kind == MACRO_CALL).count(), 2);
        assert!(whole.contains(&CALL_EXPR) && whole.contains(&LET_STMT));
        let cut = kinds(text, true);
        assert_eq!(cut.iter().filter(|&&kind| kind == MACRO_CALL).count(), 1);
        assert!(!cut.contains(&CALL_EXPR) && !cut.contains(&LET_STMT), "{cut:?}");
        let Some(call) = cut.iter().position(|&kind| kind == MACRO_CALL) else {
            panic!("missing macro call in {cut:?}");
        };
        let upto = call + 1;
        assert_eq!(cut[..upto], whole[..upto], "the same parse up to the call");
        assert_eq!(cut.last(), Some(&BLOCK_EXPR), "the block itself is finished: {cut:?}");
    }
}
