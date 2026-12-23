//! The chat pane (`hn.ChatPane`, scene/widgets/chat.flecs): a chat session (the daemon's chat mode: an agent over
//! structured events, not a terminal) drawn as a chat. The transcript comes from the model's [`model::chat::Transcript`]
//! (agent-neutral events); each of its items becomes rows (a user message, the agent's markdown split into paragraphs,
//! headings, list items, quotes and code blocks, thinking and tool calls folded to a line, a turn's foot) in a
//! `ui.LazyList`, so only the rows in view are entities. It scrolls on AppKit's physics and sticks to the bottom while
//! the agent writes unless the person scrolled up. The input is a `ui.TextArea` edited here (`Draft`, keys in
//! scene/20-keys.flecs ctx.Chat): Return sends, Shift+Return breaks the line, Escape or Cmd+. interrupts. A draft that starts with a
//! space is an aside: the composer takes the aside's tint, and Return asks it of a fork of the conversation instead
//! (`Link::chat_aside`), its answer in a card over the composer ([`Aside`]) that Escape or its button closes; the
//! conversation never has it.
use super::*;
use harness_native_ui_motion_api::{CopyFlash, Follow, Paced};
use harness_native_ui_timeline_api::GlyphsArrive;
use harness_native_scroll_physics::{Engine, Input, Mutation, Phase, Vec2};
use harness_native_ui_layout_api::{ScrollState, ScrollerGrip, scroll_quietly};
use harness_native_ui_text_api::{Highlight, TextEdit};
use crate::pane::Unit;
use harness_native_render::text::Layout;
use harness_native_render::markdown;
use harness_native_ui_input_api::Tooltip;
use harness_native_ui_look_api::TextStyle;
use harness_native_ui_text_api::{MarkdownText, Text};
use model::chat::group::{self, Act};
use wire::{Detail, Grouped, Item, Piece, Transcript};
use blaze_own::Alloc;
use crate::proto::Value;
use std::collections::HashSet;
use std::rc::Rc;
use std::sync::Arc;

/// What reading and drawing the transcript's words takes, handed to every function that reads inline markdown,
/// typesets a displayed formula or reads a drawing's path: the inline components' vocabulary ([`App::forms`]), the
/// formulas typeset so far ([`App::formulas`], one for the thread that sets words; each read borrows them only for that
/// one call) and the app's allocator ([`App::alloc`]) what is read is made in.
#[derive(Clone, Copy)]
pub(super) struct InlineCx<'a> {
    forms: &'a harness_native_ui_inline::Forms,
    formulas: &'a core::cell::RefCell<harness_native_render::math::Formulas<'static>>,
    alloc: Alloc<'static>,
    shared: wire::Al,
}

impl<'a> InlineCx<'a> {
    /// The allocator what is read is made in.
    pub(super) fn alloc(self) -> Alloc<'static> {
        self.alloc
    }

    /// The shared allocator protocol and UI values live in.
    pub(super) fn shared(self) -> wire::Al {
        self.shared
    }

    /// `src` read as inline markdown.
    pub(super) fn inline(self, src: &str) -> harness_native_render::markdown::Inline {
        harness_native_render::markdown::inline(src, self.forms, &mut self.formulas.borrow_mut())
    }

    /// `tex` typeset, in display style or text style ([`harness_native_render::math::Formulas::typeset`]).
    pub(super) fn typeset(self, tex: &str, display: bool) -> harness_native_render::math::Formula<'static> {
        self.formulas.borrow_mut().typeset(tex, display)
    }
}

impl App {
    /// The app's [`InlineCx`]: its vocabulary, its formulas and its allocators.
    pub(super) fn inline_cx(&self) -> InlineCx<'_> {
        InlineCx { forms: &self.forms, formulas: &self.formulas, alloc: self.alloc, shared: self.shared }
    }
}

/// The protocol's and the transcript's types in the one allocator the app holds protocol values in (crate::proto's
/// [`H`](crate::proto::H), the shared heap: what the link hands the chat and what the transcripts it feeds are in, so a
/// model list from the link and one from a transcript are one type), the names the chat's modules use for them.
pub(in crate::app) mod wire {
    /// The allocator every protocol and transcript value the chat holds lives in.
    pub type Al = crate::proto::H;
    /// Text in [`Al`].
    pub type Str = crate::proto::Str;

    pub type Transcript = harness_native_model::chat::Transcript<Al>;
    pub type Item = harness_native_model::chat::Item<Al>;
    pub type Detail = harness_native_model::chat::Detail<Al>;
    pub type Effect = harness_native_model::chat::Effect<Al>;
    pub type Fed = harness_native_model::chat::Fed<Al>;
    /// A transcript's cells by tool call ([`Transcript::details`]).
    pub type Details = blaze_own::BTreeMap<Str, Detail, Al>;
    pub type Call = harness_native_model::chat::group::Call<Al>;
    pub type Run = harness_native_model::chat::group::Run<Al>;
    pub type Piece = harness_native_model::chat::group::Piece<Al>;
    pub type Grouped = harness_native_model::chat::group::Grouped<Al>;
    pub use crate::proto::Value;

    pub type Event = harness_proto::event::Event<Al>;
    pub type Body = harness_proto::event::Body<Al>;
    pub use crate::proto::ModelChoice;
    pub type ContextUse = harness_proto::event::ContextUse<Al>;
    pub type ContextPart = harness_proto::event::ContextPart<Al>;
    pub use harness_proto::event::ContextCall;
    pub type PlanWindow = harness_proto::event::PlanWindow<Al>;

    pub use crate::proto::{GhChecks, GhItem, GhRef, PageMeta};
    pub type GhCheck = harness_proto::peek::GhCheck<Al>;
    pub use harness_proto::peek::{GhCheckState, GhCi, GhKind, GhState};

    /// The test heap's handle, what a test's protocol values live in.
    #[cfg(test)]
    pub fn test_al() -> Al {
        blaze_own::testing::heap().shared()
    }
}

impl App {
    /// The allocator the chat makes protocol and transcript values in ([`wire::Al`]).
    pub(super) fn wire_alloc(&self) -> wire::Al {
        self.shared
    }
}

/// A test's own [`InlineCx`]: no inline components, formulas on the test heap.
#[cfg(test)]
pub(super) struct TestInline {
    forms: harness_native_ui_inline::Forms,
    formulas: core::cell::RefCell<harness_native_render::math::Formulas<'static>>,
}

#[cfg(test)]
impl TestInline {
    pub(super) fn cx(&self) -> InlineCx<'_> {
        InlineCx {
            forms: &self.forms,
            formulas: &self.formulas,
            alloc: blaze_own::testing::heap().alloc(),
            shared: blaze_own::testing::heap().shared(),
        }
    }
}

#[cfg(test)]
pub(super) fn memo() -> TestInline {
    let formulas = harness_native_render::math::Formulas::new(blaze_own::testing::heap().alloc());
    TestInline { forms: harness_native_ui_inline::Forms::default(), formulas: core::cell::RefCell::new(formulas) }
}

mod checks;
mod context;
mod genui;
mod mention;
mod peek;
mod pick;
pub(super) mod plan;
mod rename;
mod palette;
mod steps;

pub(super) use rename::Rename;
pub(super) use steps::{LiveFace, live_item};
pub(super) use pick::{effort_meter, model_icon};

pub(super) use genui::Live as GenLive;
pub(super) use peek::Live as PeekLive;
pub(crate) use genui::{GenFeel, GenOn};
pub(super) use genui::Prims as GenPrims;

/// A completed `@` mention in a [`Draft`]: one thing, not words. In the draft's text it is the chip as drawn (a
/// [`HOLE`] its icon stands in, then its label, the path's last part) from byte `at` for `len`; the caret is never
/// inside it, a selection takes it whole, erasing back over it takes it whole. Sent and copied it is `@<path>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Atom {
    pub at: usize,
    pub len: usize,
    pub path: String,
}

/// What stands in a draft's text where an atom's icon is drawn (the painter's hole).
const HOLE: char = harness_native_render::text::HOLE;

/// The text being written in a chat's input: its words, the caret and the selection's other end (byte offsets), and an
/// input method's marked text at the caret.
///
/// The invariant: `atoms` are in order and apart, each on character boundaries of `text` starting with a [`HOLE`]; the
/// caret and the anchor are never strictly inside one; `text` holds no [`HOLE`] outside an atom and none of the
/// painter's atom marks.
#[derive(Clone, Debug, Default)]
pub struct Draft {
    pub text: String,
    /// The completed mentions in `text`, in order.
    pub atoms: Vec<Atom>,
    pub caret: usize,
    pub anchor: usize,
    pub marked: Option<String>,
    /// The x (points) up and down keep to, from the first of a run of them.
    pub goal: Option<f32>,
}

/// One edit of a [`Draft`] (an `act.Edit`'s `EditOp`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Move {
    Left,
    Right,
    Up,
    Down,
    WordLeft,
    WordRight,
    LineStart,
    LineEnd,
    DocStart,
    DocEnd,
}

impl Move {
    /// The move an `EditOp` names, less its `select_` (`left`, `word_right`, `doc_end`, ...), if it names one.
    fn named(name: &str) -> Option<Self> {
        Some(match name {
            "left" => Self::Left,
            "right" => Self::Right,
            "up" => Self::Up,
            "down" => Self::Down,
            "word_left" => Self::WordLeft,
            "word_right" => Self::WordRight,
            "line_start" => Self::LineStart,
            "line_end" => Self::LineEnd,
            "doc_start" => Self::DocStart,
            "doc_end" => Self::DocEnd,
            _ => return None,
        })
    }

    /// The move an erasing `EditOp` erases over (`backspace`: back a character, `line_erase`: to the line's start), if
    /// it is one.
    fn erasing(op: &str) -> Option<Self> {
        Some(match op {
            "backspace" => Self::Left,
            "delete" => Self::Right,
            "word_erase" => Self::WordLeft,
            "word_delete" => Self::WordRight,
            "line_erase" => Self::LineStart,
            _ => return None,
        })
    }
}

impl Draft {
    fn sel(&self) -> (usize, usize) {
        let edge = |i| if self.text.is_char_boundary(i) { i } else { self.text.len() };
        let (a, b) = (edge(self.anchor), edge(self.caret));
        (a.min(b), a.max(b))
    }

    pub fn selected(&self) -> &str {
        let (a, b) = self.sel();
        self.text.get(a..b).unwrap_or_default()
    }

    /// The selection as it is copied: each mention in it as `@<path>`.
    pub fn picked(&self) -> String {
        let (a, b) = self.sel();
        self.wire_of(a, b).0
    }

    /// Bytes `a..b` of the text as they are sent, saved and copied: each mention as `@<path>`; and where each mention
    /// starts in that and its path, to make the draft again ([`Self::from_wire`]).
    fn wire_of(&self, a: usize, b: usize) -> (String, Vec<(usize, String)>) {
        let (mut out, mut at, mut mentions) = (String::new(), a, Vec::new()); // alloc: the message, made when sent, saved or copied
        for t in self.atoms.iter().filter(|t| t.at >= a && t.at + t.len <= b) {
            out.push_str(self.text.get(at..t.at).unwrap_or_default());
            mentions.push((out.len(), t.path.clone()));
            out.push('@');
            out.push_str(&t.path);
            at = t.at + t.len;
        }
        out.push_str(self.text.get(at..b).unwrap_or_default());
        (out, mentions)
    }

    /// The whole draft as it is sent, with where its mentions are in that.
    pub fn wire(&self) -> (String, Vec<(usize, String)>) {
        self.wire_of(0, self.text.len())
    }

    /// The draft that sends as `wire`, each of `mentions` (where its `@<path>` starts in `wire`, and the path) an atom
    /// again; one that is not there as said stays words. The caret at the end.
    pub fn from_wire(wire: &str, mentions: &[(usize, String)]) -> Self {
        let mut d = Self::default();
        let mut at = 0;
        for (start, path) in mentions {
            let there = *start >= at && wire.get(*start..).is_some_and(|w| w.strip_prefix('@').is_some_and(|w| w.starts_with(path.as_str())));
            if !there {
                continue;
            }
            d.insert(wire.get(at..*start).unwrap_or_default());
            d.insert_atom(path);
            at = start + 1 + path.len();
        }
        d.insert(wire.get(at..).unwrap_or_default());
        d
    }

    /// The draft taken to be sent: what it sends, the draft left empty.
    fn take_wire(&mut self) -> String {
        let wire = self.wire().0;
        *self = Self::default();
        wire
    }

    /// The atom byte `i` is strictly inside, as its start and end.
    fn atom_over(&self, i: usize) -> Option<(usize, usize)> {
        self.atoms.iter().find(|t| t.at < i && i < t.at + t.len).map(|t| (t.at, t.at + t.len))
    }

    /// Byte `i`, or the nearer edge of the atom it is inside.
    fn snap(&self, i: usize) -> usize {
        self.atom_over(i).map_or(i, |(a, b)| if i - a <= b - i { a } else { b })
    }

    /// Put mention `path` where the selection is, as one atom: its chip's hole and label.
    pub fn insert_atom(&mut self, path: &str) {
        self.insert("");
        let at = self.caret;
        let mut chip = String::from(HOLE); // alloc: one chip's words, on a completion
        chip.extend(harness_native_ui_inline::tail(path).chars().filter(|c| !c.is_control() && !marks(*c)));
        let len = chip.len();
        self.text.insert_str(at, &chip);
        for t in self.atoms.iter_mut().filter(|t| t.at >= at) {
            t.at += len;
        }
        let k = self.atoms.partition_point(|t| t.at < at);
        self.atoms.insert(k, Atom { at, len, path: path.to_owned() });
        (self.caret, self.anchor, self.goal) = (at + len, at + len, None);
    }

    /// Put `s` where the selection is: the mentions in the selection go with it, those after it move. What only an atom
    /// may hold is not typed or pasted in: a no-break space comes in as a space, the painter's marks not at all.
    pub fn insert(&mut self, s: &str) {
        let (a, b) = self.sel();
        let clean: std::borrow::Cow<'_, str> = if s.chars().any(marks) {
            s.chars().filter(|c| !matches!(*c, markdown::ATOM | markdown::PLAIN)).map(|c| if c == HOLE { ' ' } else { c }).collect::<String>().into()
        } else {
            s.into()
        };
        let s = clean.as_ref();
        self.atoms.retain(|t| t.at + t.len <= a || t.at >= b);
        for t in self.atoms.iter_mut().filter(|t| t.at >= b) {
            t.at = t.at - (b - a) + s.len();
        }
        self.text.replace_range(a..b, s);
        self.caret = a + s.len();
        self.anchor = self.caret;
        self.goal = None;
    }

    /// The place before byte `i`: a character back, or a whole mention.
    fn prev(&self, i: usize) -> usize {
        let k = self.text.get(..i).unwrap_or_default().char_indices().next_back().map_or(0, |(k, _)| k);
        self.atoms.iter().find(|t| t.at <= k && k < t.at + t.len).map_or(k, |t| t.at)
    }

    /// The place after byte `i`: a character on, or a whole mention.
    fn next(&self, i: usize) -> usize {
        let k = self.text.get(i..).and_then(|s| s.chars().next()).map_or(self.text.len(), |c| i + c.len_utf8());
        self.atoms.iter().find(|t| t.at < k && k <= t.at + t.len).map_or(k, |t| t.at + t.len)
    }

    fn line_start(&self, i: usize) -> usize {
        self.text.get(..i).unwrap_or_default().rfind('\n').map_or(0, |k| k + 1)
    }

    fn line_end(&self, i: usize) -> usize {
        self.text.get(i..).unwrap_or_default().find('\n').map_or(self.text.len(), |k| i + k)
    }

    fn word_left(&self, mut i: usize) -> usize {
        let word = |c: char| c.is_alphanumeric() || c == '_';
        while i > 0 && !self.text.get(..i).unwrap_or_default().chars().next_back().is_some_and(word) {
            i = self.prev(i);
        }
        while i > 0 && self.text.get(..i).unwrap_or_default().chars().next_back().is_some_and(word) {
            i = self.prev(i);
        }
        i
    }

    fn word_right(&self, mut i: usize) -> usize {
        let word = |c: char| c.is_alphanumeric() || c == '_';
        let n = self.text.len();
        while i < n && !self.text.get(i..).unwrap_or_default().chars().next().is_some_and(word) {
            i = self.next(i);
        }
        while i < n && self.text.get(i..).unwrap_or_default().chars().next().is_some_and(word) {
            i = self.next(i);
        }
        i
    }

    /// Where `m` takes the caret, for the moves along the source; None for the moves along the laid-out lines (up, down,
    /// a line's start and end), which [`App::chat_target`] finds on the input's layout.
    fn target(&self, m: Move) -> Option<usize> {
        let i = self.caret;
        Some(match m {
            Move::Left => self.prev(i),
            Move::Right => self.next(i),
            Move::WordLeft => self.word_left(i),
            Move::WordRight => self.word_right(i),
            Move::DocStart => 0,
            Move::DocEnd => self.text.len(),
            Move::Up | Move::Down | Move::LineStart | Move::LineEnd => return None,
        })
    }

    /// Move the caret by `m` to `to`; with `select` the selection's other end stays. A plain left or right over a
    /// selection collapses it to that side, as AppKit does. Up and down keep the column they started from (`goal`).
    fn go(&mut self, m: Move, to: usize, select: bool) {
        let (a, b) = self.sel();
        if !select && a != b && matches!(m, Move::Left | Move::Right) {
            self.caret = if m == Move::Left { a } else { b };
        } else {
            self.caret = self.snap(to);
        }
        if !select {
            self.anchor = self.caret;
        }
        if !matches!(m, Move::Up | Move::Down) {
            self.goal = None;
        }
    }

    /// Erase the selection, or from the caret to `to`.
    /// One edit of a single-line field (`EditOp` names: a move, `select_` and a move, or an erase), with the editor's
    /// byte-boundary and selection rules; the palette's query and the start page's and a lesson's fields all edit by
    /// it. Whether `op` was one.
    pub(in crate::app) fn edit_line(&mut self, op: &str) -> bool {
        let (select, name) = op.strip_prefix("select_").map_or((false, op), |n| (true, n));
        if let Some(m) = Move::named(name) {
            let to = self.target(m).unwrap_or(match m {
                Move::Up | Move::LineStart | Move::DocStart => 0,
                Move::Left | Move::Right | Move::Down | Move::WordLeft | Move::WordRight | Move::LineEnd | Move::DocEnd => self.text.len(),
            });
            self.go(m, to, select);
            return true;
        }
        if let Some(m) = Move::erasing(op) {
            let to = self.target(m).unwrap_or(0);
            self.erase(to);
            return true;
        }
        false
    }

    fn erase(&mut self, to: usize) {
        if self.anchor == self.caret {
            self.anchor = to;
        }
        self.insert("");
    }

    /// Leave an aside: the spaces the draft starts with go (they are what makes it one, [`is_aside`]), what follows
    /// stays as an ordinary message, the caret and selection keeping their place in it. Whether it was one.
    fn leave_aside(&mut self) -> bool {
        let n = self.text.len() - self.text.trim_start_matches(' ').len();
        if n == 0 {
            return false;
        }
        let (caret, anchor) = (self.caret.saturating_sub(n), self.anchor.saturating_sub(n));
        (self.caret, self.anchor) = (0, n);
        self.insert("");
        (self.caret, self.anchor) = (caret, anchor);
        true
    }

    /// What a press at byte `i` selects by `unit`: nothing (the caret there), its word, or its line.
    fn span(&self, i: usize, unit: Unit) -> (usize, usize) {
        match unit {
            Unit::Cell => (i, i),
            Unit::Word => word_around(&self.text, i),
            Unit::Line => (self.line_start(i), self.line_end(i)),
        }
    }

    /// A press at byte `i` by `unit`: what it selects ([`Self::span`]) is the selection, the caret at its end. The span,
    /// for a drag from it to keep whole ([`Self::drag_to`]).
    fn press(&mut self, i: usize, unit: Unit) -> (usize, usize) {
        let span = self.span(i, unit);
        // A mention is taken whole: a press in one puts the caret at its nearer edge, a word or line reaches round it.
        let span = if span.0 == span.1 {
            let at = self.snap(span.0);
            (at, at)
        } else {
            (self.atom_over(span.0).map_or(span.0, |t| t.0), self.atom_over(span.1).map_or(span.1, |t| t.1))
        };
        (self.anchor, self.caret, self.goal) = (span.0, span.1, None);
        span
    }

    /// A press that selected `held` dragged to byte `i`: the selection runs from `held`'s far end to the far end of what
    /// `unit` takes at `i`, so the pressed word or line stays whole whichever way the drag goes.
    fn drag_to(&mut self, i: usize, unit: Unit, held: (usize, usize)) {
        let s = self.span(i, unit);
        (self.anchor, self.caret) = if s.0 < held.0 { (held.1, self.atom_over(s.0).map_or(s.0, |t| t.0)) } else { (held.0, self.atom_over(s.1).map_or(s.1, |t| t.1)) };
    }

    /// The words shown (the marked text in at the caret) and the TextEdit's units: caret, anchor, marked range (UTF-16).
    fn shown(&self) -> (String, [u32; 4]) {
        let u = |s: &str| u32::try_from(s.encode_utf16().count()).unwrap_or(u32::MAX);
        match &self.marked {
            Some(m) => {
                let mut t = self.text.clone();
                if !t.is_char_boundary(self.caret) {
                    return (t, [0; 4]);
                }
                t.insert_str(self.caret, m);
                let lo = u(self.text.get(..self.caret).unwrap_or_default());
                let hi = lo.saturating_add(u(m));
                (t, [hi, hi, lo, hi])
            }
            None => (self.text.clone(), [u(self.text.get(..self.caret).unwrap_or_default()), u(self.text.get(..self.anchor).unwrap_or_default()), 0, 0]),
        }
    }

    /// [`Self::shown`] for a field that draws mentions as chips (a chat's composer, its words `MarkdownText`): the
    /// words as the painter reads plain words with atoms ([`markdown::PLAIN`]), which it sets as the words of
    /// [`Self::shown`], so the units are those.
    fn shown_chips(&self) -> (String, [u32; 4]) {
        let (plain, units) = self.shown();
        // The marked text went in at the caret: the atoms after it are that much on.
        let pushed = self.marked.as_ref().map_or(0, String::len);
        let mut out = String::from(markdown::PLAIN); // alloc: the composer's words, when they change
        let mut at = 0;
        for t in &self.atoms {
            let start = t.at + if t.at >= self.caret { pushed } else { 0 };
            out.push_str(plain.get(at..start).unwrap_or_default());
            out.push(markdown::ATOM);
            out.push_str(&t.path);
            out.push(markdown::ATOM);
            out.push_str(plain.get(start + HOLE.len_utf8()..start + t.len).unwrap_or_default());
            out.push(markdown::ATOM);
            at = start + t.len;
        }
        out.push_str(plain.get(at..).unwrap_or_default());
        (out, units)
    }
}

/// Whether `c` is a character only an atom may hold in a draft: its hole, or one of the painter's marks.
fn marks(c: char) -> bool {
    matches!(c, HOLE | markdown::ATOM | markdown::PLAIN)
}

/// A chat pane's own state, by session: its rows' heights, the folds the person set (by call, run, thinking or code key:
/// open or folded; everything starts folded), the input, its scroll.
pub struct ChatState {
    heights: view::Heights,
    fold: HashMap<String, bool>,
    pub draft: Draft,
    engine: Engine,
    clock: std::time::Instant,
    y: f32,
    rev: usize,
    /// Kept at the bottom as the agent writes (until the person scrolls up, again once they scroll back down).
    stick: bool,
    content: f32,
    shift: f32,
    /// When the last attach was tried, and whether the link's stream is this pane's (events, not a terminal's text).
    tried: Option<f32>,
    ours: bool,
    /// The transcript's selection (where it was started, where it reaches), and the press-and-drag making one.
    sel: Option<(Spot, Spot)>,
    drag: Option<Drag>,
    /// The last press was in the transcript (not the input) and nothing was typed since: Command-A selects the
    /// transcript, not the draft.
    reading: bool,
    /// The table rows opened below their rows as records, by the transcript row the table is (its key).
    rows_open: HashMap<String, usize>,
    /// The model and effort picker's menu open under the composer (chat/pick.rs), and which; its highlight.
    pick: Option<pick::Pick>,
    /// The model and effort a spawn asked it to start on ([`App::chat_started_on`]): seeded into its transcript at every
    /// attach, since an attach replays the log from nothing and a Claude chat's log names neither until its agent is up.
    started: Option<(Option<String>, Option<String>)>,
    pick_nav: pick::PickNav,
    /// Its effort as this app moves it (a swipe over the control, the menu's slider, a key): shown at once, sent once it
    /// rests (chat/pick.rs).
    effort: pick::EffortState,
    /// The composer's scroll once its words outgrow it: wheels on AppKit's physics, the caret kept in view.
    input_scroll: view::field::FieldScroll,
    /// The agent's words as they show (hn.Theme.chat_stream): each text block's pace through the bursts it comes in, by
    /// block; how much of each block not yet all shown shows ([`settled_len`], then its pace); and when each row of a
    /// block that streamed in here was first laid out (its glyphs fade in from then on, [`GlyphsArrive`]).
    stream: HashMap<String, Stream>,
    cut: HashMap<String, usize>,
    row_born: HashMap<String, f32>,
    /// Kept at the bottom on a spring while it sticks; the pane clock's time it was last stepped.
    follow: Follow,
    stepped: f64,
    /// A pane showed it last frame: what comes now is written while the person watches. Shown again after a frame
    /// without (another tab was in front), what came meanwhile is there at once, not written in ([`ChatState::catch_up`]).
    on_screen: bool,
    /// The chip under the pointer, its hover card, and the GitHub refs its words name (chat/peek.rs).
    peek: peek::Peek,
    /// The `@` file mention menu over the composer (chat/mention.rs).
    mention: mention::Mention,
    /// The pictures pasted into the message being written (absolute paths of PNG or JPEG files), sent with it.
    images: Vec<String>,
    /// The context popover pressed open to the whole account (chat/context.rs), until another press or Escape.
    ctx_open: bool,
    /// The draft as native.json keeps it (`drafts`): read once, when the pane first shows it, and what was last written
    /// there (its words and pictures), so [`App::flush_drafts`] writes only what changed.
    draft_read: bool,
    draft_saved: (String, Vec<String>),
    /// Each picture's size in pixels as its header says (None: not one this app can show), read once: the composer's
    /// and the transcript's thumbnails.
    sizes: HashMap<String, Option<(u32, u32)>>,
    /// The aside asked from this composer, shown over it until closed ([`Aside`]).
    aside: Option<Aside>,
}

/// What an aside's answer is as the link delivers it: the fork's words (markdown), or why there are none.
type AsideAnswer = Result<String, String>;

/// An aside asked from a chat's composer (Return on a draft that starts with a space): the question, and its answer
/// once it came. The link's thread puts the answer in `slot` (`Link::chat_aside`); the pane takes it from there as it
/// fills. A new aside replaces this one, and the old one's answer, if it still comes, lands in a slot no one reads.
pub(super) struct Aside {
    asked: String,
    slot: Arc<std::sync::Mutex<Option<AsideAnswer>>>,
    answer: Option<AsideAnswer>,
}

impl Aside {
    /// Its answer taken from the link's slot, once the link put it there.
    fn pull(&mut self) {
        if self.answer.is_none() {
            self.answer = self.slot.lock().unwrap_or_else(std::sync::PoisonError::into_inner).take();
        }
    }
}

/// Whether a draft is an aside: it starts with a space.
fn is_aside(d: &Draft) -> bool {
    d.text.starts_with(' ')
}

impl ChatState {
    /// Take chat `sid`'s draft from native.json (`drafts`: `{"s14": {"text", "images"}}`), what was being written when
    /// the app last quit; a picture whose file is gone is left out.
    fn read_draft(&mut self, sid: u64, a: crate::proto::H) {
        self.draft_read = true;
        let Some(d) = crate::prefs::object("drafts", a).remove(&format!("s{sid}")) else { return };
        let text = d.get("text").and_then(crate::proto::Value::as_str).unwrap_or("").to_owned();
        let list = |k: &str| d.get(k).and_then(crate::proto::Value::as_list).unwrap_or(&[]);
        let images: Vec<String> = list("images")
            .iter()
            .filter_map(crate::proto::Value::as_str)
            .filter(|p| std::path::Path::new(p).is_file())
            .map(str::to_owned)
            .collect();
        // Its mentions: where each `@<path>` starts in the text, and the path.
        let mentions: Vec<(usize, String)> = list("mentions")
            .iter()
            .filter_map(|m| Some((usize::try_from(m.at(0)?.as_u64()?).ok()?, m.at(1)?.as_str()?.to_owned())))
            .collect();
        self.draft = Draft::from_wire(&text, &mentions);
        self.images.clone_from(&images);
        self.draft_saved = (self.draft.text.clone(), images);
    }

    /// Shown again after another tab was in front: every text block as it is now shows whole and at rest (no pace, no
    /// glyphs fading in), as history does on an attach, so only what comes from here on is written in.
    fn catch_up(&mut self, t: &Transcript, forms: &harness_native_ui_inline::Forms) {
        for item in &t.items {
            let Item::Text { block, text, done } = item else { continue };
            let have = settled_len(text, *done, forms);
            self.stream.insert(block.as_str().to_owned(), Stream { paced: Paced::at(have), live: false }); // alloc: one entry per text block, kept with the pane
        }
        self.cut.clear();
        self.row_born.clear();
    }
}

/// One text block of a chat's transcript as it shows: its pace, and whether it streamed in while the pane watched (its
/// glyphs fade in) or was there when it attached (history: shown whole, at rest).
struct Stream {
    paced: Paced,
    live: bool,
}

/// Seconds after an attach during which the blocks that come are the log replayed (history), not words being written.
const REPLAY_SECS: f32 = 0.5;

/// What a Cmd+C in a chat took, so its pulse plays there: the transcript's selection, the input's, or row `.1` of the
/// table in transcript row `.0` (its key).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Copied {
    Transcript,
    Input,
    TableRow(String, usize),
    /// A cell's field's words (its words node).
    Field(u64),
}

/// A place in a chat's transcript: row `row`, its `part`th words ([`texts`]), UTF-16 unit `at` of what they show (the
/// markers out of markdown). Places order as they read.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Spot {
    row: usize,
    part: usize,
    at: usize,
}

/// A press-and-drag selecting in a chat pane: in its input (byte offsets of the draft) or its transcript, by `unit`,
/// the press's own span kept whole as it extends.
#[derive(Clone, Copy, Debug)]
enum Drag {
    Input { unit: Unit, span: (usize, usize) },
    List { unit: Unit, span: (Spot, Spot) },
}

impl ChatState {
    /// A pane's state as it first shows, its collections in `alloc` (the app's).
    pub(super) fn new(alloc: Alloc<'static>) -> Self {
        Self {
            heights: view::Heights::default(),
            fold: HashMap::new(),
            draft: Draft::default(),
            engine: Engine::new(sidebar::config(0.0, 0.0, 0.0, 0.0, 0, 0.5), Mutation::None),
            clock: std::time::Instant::now(),
            y: 0.0,
            rev: 0,
            stick: true,
            content: 0.0,
            shift: 0.0,
            tried: None,
            ours: false,
            sel: None,
            drag: None,
            reading: false,
            rows_open: HashMap::new(),
            pick: None,
            pick_nav: pick::PickNav::default(),
            effort: pick::EffortState::default(),
            started: None,
            input_scroll: view::field::FieldScroll::default(),
            stream: HashMap::new(),
            cut: HashMap::new(),
            row_born: HashMap::new(),
            follow: Follow::default(),
            stepped: 0.0,
            on_screen: false,
            peek: peek::Peek::new(alloc),
            mention: mention::Mention::default(),
            images: Vec::new(),
            ctx_open: false,
            draft_read: false,
            draft_saved: (String::new(), Vec::new()),
            sizes: HashMap::new(),
            aside: None,
        }
    }
}

/// A row of the transcript.
#[derive(Clone, Debug)]
enum Row {
    /// What the person wrote; true when their pictures are over it (a row of its own, [`Row::Pictures`]); and, for a
    /// finished turn whose steps fold away, its fold key and whether it is open (its hover-only steps button).
    User(String, bool, Option<(String, bool)>),
    /// The pictures the person sent with a message, over its words (absolute paths); true when no words came with them.
    Pictures(Vec<String>, bool),
    /// A pull request or issue said on its own (its source, `<PR …/>`): its card, filled as its hover card is
    /// (chat/peek.rs fill_card).
    RefCard(String),
    Prose(String),
    Heading(u8, String),
    ListItem { depth: usize, mark: String, text: String },
    Quote(String),
    Code { lang: String, text: String },
    /// A displayed formula (`$$…$$` or `\[…\]` on lines of its own, a ```math fence): its LaTeX, which typesets
    /// ([`math_row`]). Drawn centred, set as `$$…$$` inline markdown; a selection takes it whole and copies its source.
    Math(String),
    /// An agent's own tool call: its line (the tool's name, its main argument, how it is going: its `hn.chat_status`,
    /// running or no_result, while it has no result; a small mark when it failed) and, opened, its input and result.
    Tool { block: String, name: String, arg: String, state: Option<&'static str>, shown: Shown, failed: bool, input: String, result: String },
    /// The one quiet line a run of calls or a lone harness REPL cell folds to ([`steps::Line`]).
    Steps(steps::Line),
    /// One output of an opened line's steps ([`steps::Out`]).
    Out(steps::Out),
    /// A table, record or list (the kernel's shown value, opened from its one-line preview), its first `cap` rows.
    Grid { v: blaze_own::Arc<Value, wire::Al>, cap: usize },
    /// A markdown table in the agent's words.
    Table(Rc<view::table::Table>),
    /// What a cell draws (its Svelte markup's tree, [`genui`]), the cell (`<repl>.<task>`) its events name, and the call
    /// (`block`) whose code its hover-only code button shows (`code`: shown now).
    Ui { v: blaze_own::Arc<Value, wire::Al>, cell: String, block: String, code: bool },
    Thinking { block: String, open: bool, text: String, live: bool },
    Note(String),
    Error(String),
}

impl Row {
    fn prefab(&self) -> &'static str {
        match self {
            Row::User(_, false, _) => "hn.ChatUser",
            Row::User(_, true, _) => "hn.ChatUserUnder",
            Row::Pictures(_, false) => "hn.ChatSentPictures",
            Row::Pictures(_, true) => "hn.ChatSentPicturesLast",
            Row::RefCard(_) => "hn.ChatRefCard",
            Row::Prose(_) => "hn.ChatProse",
            Row::Heading(1, _) => "hn.ChatH1",
            Row::Heading(2, _) => "hn.ChatH2",
            Row::Heading(..) => "hn.ChatH3",
            // A bullet small and faint, a number or a task's box at the words' size, muted.
            Row::ListItem { mark, .. } if mark.ends_with('.') => "hn.ChatItemNumber",
            Row::ListItem { mark, .. } if mark == "\u{2610}" || mark == "\u{2611}" => "hn.ChatItemTask",
            Row::ListItem { .. } => "hn.ChatItem",
            Row::Quote(_) => "hn.ChatQuote",
            Row::Code { .. } => "hn.ChatCode",
            Row::Math(_) => "hn.ChatMath",
            Row::Tool { shown: Shown::Full, failed: true, .. } => "hn.ChatToolOpenFailed",
            Row::Tool { shown: Shown::Full, .. } => "hn.ChatToolOpen",
            Row::Tool { failed: true, .. } => "hn.ChatToolFailed",
            Row::Tool { .. } => "hn.ChatTool",
            Row::Steps(l) => l.prefab(),
            Row::Out(o) => o.prefab(),
            Row::Grid { .. } => "hn.StepGrid",
            Row::Table(_) => "hn.ChatTable",
            Row::Ui { .. } => "hn.ChatUi",
            Row::Thinking { open: true, .. } => "hn.ChatThinkingOpen",
            Row::Thinking { .. } => "hn.ChatThinking",
            Row::Note(_) => "hn.ChatNote",
            Row::Error(_) => "hn.ChatError",
        }
    }
}

/// A displayed formula's row: the formula, or when RaTeX cannot read it a card of its source (a displayed formula's
/// source as inline code would be a chip alone in the column).
fn math_row(tex: String, fx: InlineCx<'_>) -> Row {
    let set = fx.typeset(&tex, true);
    match set {
        Ok(_) => Row::Math(tex),
        Err(_) => Row::Code { lang: "latex".into(), text: tex },
    }
}

/// The displayed formula `lines` start with: a line that opens with `$$` or `\[`, to the first line that ends with its
/// closer (the same one or a later one, before any blank line): its LaTeX and how many lines it takes. None when they do not
/// start one: the closer is not at a line's end (inline math in a sentence), or has not come yet (still streaming: its words
/// show as written until it does).
fn display_math(lines: &[&str]) -> Option<(String, usize)> {
    let first = lines.first()?.trim();
    let (open, close) = if first.starts_with("$$") {
        ("$$", "$$")
    } else if first.starts_with("\\[") {
        ("\\[", "\\]")
    } else {
        return None;
    };
    let mut body: Vec<&str> = Vec::new();
    for (k, l) in lines.iter().enumerate() {
        let t = l.trim();
        let t = if k == 0 { t.strip_prefix(open)? } else { t };
        if k > 0 && t.is_empty() {
            return None;
        }
        match t.find(close) {
            Some(at) if at + close.len() == t.len() => {
                body.push(t.get(..at)?);
                let tex = body.join("\n").trim().to_owned();
                return (!tex.is_empty()).then_some((tex, k + 1));
            }
            Some(_) => return None,
            None => body.push(t),
        }
    }
    None
}

/// Markdown split into the rows it is drawn as: paragraphs, headings, list items (with their continuation lines), quotes
/// (each kept a line apart, less its indent and the block's trailing white space, so inline markdown reads a soft break
/// as a space and two trailing spaces or a backslash as a hard one), displayed formulas (`$$…$$` or `\[…\]` on lines of
/// their own, a ```math fence: [`Row::Math`]), fenced code (an unclosed fence, still streaming, runs to the end) and GitHub tables (lines of pipes
/// that are no table, as code). While it is `live` (still streaming) a table's row arrives whole: a last row not yet ended
/// is held back, and so is a head whose delimiter line has not come.
fn blocks(md: &str, live: bool, out: &mut Vec<Row>, fx: InlineCx<'_>) {
    /// A block's lines as its inline markdown: a line apart, each less its indent, the whole less its trailing white space.
    fn lines_of<'a>(ls: impl Iterator<Item = &'a str>) -> String {
        ls.map(str::trim_start).collect::<Vec<_>>().join("\n").trim_end().to_owned()
    }
    let lines: Vec<&str> = md.lines().collect();
    let mut para: Vec<&str> = Vec::new();
    let flush = |para: &mut Vec<&str>, out: &mut Vec<Row>| {
        if !para.is_empty() {
            let words = lines_of(para.iter().copied());
            // A pull request or issue said on its own is the thing itself: its card, not a chip in a sentence.
            out.push(if !live && alone_ref(&words, fx) { Row::RefCard(words) } else { Row::Prose(words) });
            para.clear();
        }
    };
    let mut i = 0;
    while let Some(rest) = lines.get(i..) {
        let Some(&line) = rest.first() else { break };
        let t = line.trim_start();
        if let Some(fence) = ["```", "~~~"].into_iter().find(|&f| t.starts_with(f)) {
            flush(&mut para, out);
            let after = t.strip_prefix(fence).unwrap_or_default();
            let lang = after.split_whitespace().next().unwrap_or_default().to_owned();
            let mut code = Vec::new();
            i += 1;
            while let Some(&next) = lines.get(i) {
                if next.trim_start().starts_with(fence) { break; }
                code.push(next);
                i += 1;
            }
            // A ```math fence, once closed, is the formula it holds (its blank lines dropped: a formula is one paragraph);
            // a ```latex or ```tex one is source to show, code.
            if lang == "math" && i < lines.len() {
                out.push(math_row(code.iter().filter(|l| !l.trim().is_empty()).copied().collect::<Vec<_>>().join("\n"), fx));
            } else {
                out.push(Row::Code { lang, text: code.join("\n") });
            }
            i += 1;
            continue;
        }
        if t.is_empty() {
            flush(&mut para, out);
            i += 1;
            continue;
        }
        if let Some((tex, used)) = display_math(rest) {
            flush(&mut para, out);
            out.push(math_row(tex, fx));
            i += used;
            continue;
        }
        let hashes = t.chars().take_while(|&c| c == '#').count();
        if let (Ok(level @ 1..=6), Some(title)) = (u8::try_from(hashes), t.get(hashes..).and_then(|s| s.strip_prefix(' '))) {
            flush(&mut para, out);
            out.push(Row::Heading(level, title.trim().trim_end_matches('#').trim().to_owned()));
            i += 1;
            continue;
        }
        if t.contains('|') {
            if let Some((mut table, used)) = harness_native_render::markdown::table(rest) {
                flush(&mut para, out);
                if live && i + used == lines.len() && !md.ends_with('\n') {
                    table.rows.pop();
                }
                out.push(Row::Table(Rc::new(md_table(&table, fx))));
                i += used;
                continue;
            }
            let last = i + 1 == lines.len() || (i + 2 == lines.len() && !md.ends_with('\n'));
            if live && t.starts_with('|') && last {
                break;
            }
        }
        if t.starts_with('|') {
            flush(&mut para, out);
            let mut rows = Vec::new();
            while let Some(&next) = lines.get(i) {
                if !next.trim_start().starts_with('|') { break; }
                rows.push(next.trim());
                i += 1;
            }
            out.push(Row::Code { lang: String::new(), text: rows.join("\n") });
            continue;
        }
        if let Some(q) = t.strip_prefix('>') {
            flush(&mut para, out);
            let mut text = vec![q];
            i += 1;
            while let Some(next) = lines.get(i).and_then(|s| s.trim_start().strip_prefix('>')) {
                text.push(next);
                i += 1;
            }
            out.push(Row::Quote(lines_of(text.into_iter())));
            continue;
        }
        if t.chars().all(|c| c == '-' || c == '*' || c == '_' || c == ' ') && t.len() >= 3 {
            flush(&mut para, out);
            i += 1;
            continue;
        }
        if let Some((mark, rest)) = item(t) {
            flush(&mut para, out);
            let depth = (line.len() - t.len()) / 2;
            let mut text = vec![rest];
            i += 1;
            while let Some(&n) = lines.get(i) {
                let nt = n.trim_start();
                if nt.is_empty() || item(nt).is_some() || n.len() == nt.len() || nt.starts_with("```") {
                    break;
                }
                text.push(nt);
                i += 1;
            }
            out.push(Row::ListItem { depth, mark, text: lines_of(text.into_iter()) });
            continue;
        }
        para.push(line);
        i += 1;
    }
    flush(&mut para, out);
}

/// A markdown table as `ui.Table` shows it: its cells inline markdown (a plain number a number, at the end unless the
/// delimiter line says otherwise), its columns aligned as the delimiter line says.
fn md_table(t: &harness_native_render::markdown::Table, fx: InlineCx<'_>) -> view::table::Table {
    use harness_native_render::markdown::Align as A;
    use view::table::{Align, Cell, Column, Kind};
    let number = |s: &str| {
        let s = s.trim_end_matches('%').trim_start_matches(['$', '+', '-']).replace(',', "");
        !s.is_empty() && s.parse::<f64>().is_ok()
    };
    let cols = t
        .head
        .iter()
        .zip(&t.align)
        .map(|(h, a)| Column {
            name: fx.inline(h).text,
            align: match a {
                A::None => Align::Auto,
                A::Left => Align::Start,
                A::Center => Align::Center,
                A::Right => Align::End,
            },
        })
        .collect();
    let rows = t
        .rows
        .iter()
        .map(|r| r.iter().map(|c| Cell::new(if number(c) { Kind::Number } else { Kind::Markdown }, c.as_str())).collect())
        .collect();
    view::table::Table { cols, rows, head: true }
}

/// Whether paragraph `words` is one `<PR …/>` or `<Issue …/>` and nothing else: the component's block form, its card
/// (hn.ChatRefCard), where in a sentence it is its chip.
fn alone_ref(words: &str, fx: InlineCx<'_>) -> bool {
    let w = words.trim();
    let m = fx.inline(w);
    m.tags.len() == 1
        && m.tags.first().is_some_and(|tag| matches!(tag.tag.name.as_str(), "PR" | "Issue"))
        && w.starts_with('<')
        && (w.ends_with("/>") || w.ends_with("</PR>") || w.ends_with("</Issue>"))
        && w.matches('<').count() == 1 + usize::from(w.ends_with('>') && !w.ends_with("/>"))
}

/// A list item's mark (`•` for a bullet, `3.` for a number) and its words.
fn item(t: &str) -> Option<(String, &str)> {
    for b in ["- ", "* ", "+ "] {
        if let Some(r) = t.strip_prefix(b) {
            let checkbox = r.strip_prefix("[ ] ").map(|r| ("\u{2610}", r)).or_else(|| r.strip_prefix("[x] ").map(|r| ("\u{2611}", r)));
            return Some(match checkbox {
                Some((m, r)) => (m.to_owned(), r),
                None => ("\u{2022}".to_owned(), r),
            });
        }
    }
    let n = t.chars().take_while(char::is_ascii_digit).count();
    if n > 0 && n < 4 {
        let rest = t.get(n..)?;
        if let Some(r) = rest.strip_prefix(". ").or_else(|| rest.strip_prefix(") ")) {
            return Some((format!("{}.", t.get(..n)?), r));
        }
    }
    None
}

/// Pretty JSON of a tool's input, its main string fields shown as they read (a command or code with real newlines).
fn tool_input(v: &wire::Value, al: wire::Al) -> String {
    if let Some((_, wire::Value::Text(s))) = v.as_map().filter(|o| o.len() == 1).and_then(|o| o.iter().next()) {
        return s.as_str().to_owned();
    }
    match blaze_json::to_string_in(v, blaze_json::WriteOptions::PRETTY, al) {
        Ok(s) => s.as_str().to_owned(),
        // A value JSON cannot hold (a float that is not finite) is said, not shown blank.
        Err(e) => format!("(an input JSON cannot show: {})", blaze_text::Shown(&e)),
    }
}

/// The key in a chat's `open` set that shows card `block`'s code.
fn code_key(block: &str) -> String {
    format!("{block}#code")
}

/// How much of an agent's own tool call shows: its line alone (every call at first, a failure too), or all of it (a call
/// the person opened). Nothing opens by itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shown {
    Folded,
    Full,
}

impl Shown {
    /// Call `block` given the folds set (`fold`).
    fn of(fold: &HashMap<String, bool>, block: &str) -> Self {
        if fold.get(block).copied().unwrap_or(false) { Shown::Full } else { Shown::Folded }
    }
}

/// A drawn view's code button's glyph (cod-code).
const CODE_ICON: &str = "\u{EAC4}";

fn secs(ms: u64) -> String {
    if ms >= 60_000 { format!("{}m {}s", ms / 60_000, (ms % 60_000) / 1000) } else { format!("{:.1}s", crate::app::wide(ms) / 1000.0) }
}

/// A shown scalar or cell as words: null as `null`, strings as they are.
fn cell_text(v: &Value) -> String {
    match v {
        Value::Null => "null".into(),
        Value::Bool(b) => b.to_string(),
        Value::Int(n) => n.to_string(),
        Value::Float(f) => format!("{f:?}"),
        Value::Text(s) => s.as_str().to_owned(),
        Value::Bytes(_) | Value::List(_) | Value::Map(_) => format!("{v:?}"),
    }
}

/// The first `n` lines of `s`, and a line saying how many more there were.
fn head_lines(s: &str, n: usize) -> String {
    let lines: Vec<&str> = s.trim_end().lines().collect();
    if lines.len() <= n {
        return lines.join("\n");
    }
    format!("{}\n\u{2026} {} more lines", lines.get(..n).unwrap_or_default().join("\n"), lines.len() - n)
}

/// Text field `k` of map `v`; empty when it is missing or not text.
fn field<'v>(v: &'v wire::Value, k: &str) -> &'v str {
    v.get(k).and_then(wire::Value::as_str).unwrap_or("")
}

/// harness-chat's plain sentence for `s` ([`group::plain`]), as a std `String` for the rows still on std.
fn plain(s: &str, al: wire::Al) -> String {
    group::plain(s, al).as_str().to_owned()
}

/// Whether a shown value (or a genui tree) has nothing to draw: null, a grid with no rows, blank text or error, an
/// empty list of views.
fn empty_value(v: &wire::Value) -> bool {
    let blank = |k: &str| field(v, k).trim().is_empty();
    match v {
        wire::Value::Null => true,
        wire::Value::List(a) => a.iter().all(empty_value),
        wire::Value::Map(o) if o.contains_key("type") => false, // a genui element
        wire::Value::Map(_) | wire::Value::Bool(_) | wire::Value::Int(_) | wire::Value::Float(_) | wire::Value::Text(_) | wire::Value::Bytes(_) => match field(v, "t") {
            "table" | "record" | "list" => v.get("rows").and_then(wire::Value::as_list).map_or(true, <[wire::Value]>::is_empty),
            "text" => blank("v"),
            "error" => blank("stack") && blank("message"),
            "scalar" => false,
            // A page of the harness browser is never drawn in the transcript: a page opened for the person is a line
            // that shows it in the browser pane when pressed (steps::Out::Page with a view).
            "browser" => true,
            _ => true,
        },
    }
}

/// A harness REPL cell standing alone (not in a run): its one line ([`steps::call_line`]), and opened, its outputs
/// ([`steps::outs`]). A cell that drew (and did not fail) is its view alone, no line over it: the view is the message,
/// and its code shows under it from the view's hover-only code button.
fn cell_rows(block: &str, d: &Detail, call: Option<&wire::Call>, fold: &HashMap<String, bool>, out: &mut Vec<Row>) {
    let failed = call.is_some_and(|c| c.failed);
    let code = fold.get(&code_key(block)).copied().unwrap_or(false);
    let draws = !empty_value(&d.ui);
    if draws && !failed {
        out.push(Row::Ui { v: d.ui.clone(), cell: d.cell.as_str().to_owned(), block: block.to_owned(), code });
        if code {
            out.push(Row::Code { lang: "ts".into(), text: d.code.as_str().to_owned() });
        }
        return;
    }
    let open = fold.get(block).copied().unwrap_or(false);
    if let Some(c) = call {
        out.push(Row::Steps(steps::call_line(block, c, d, open)));
    }
    if draws {
        out.push(Row::Ui { v: d.ui.clone(), cell: d.cell.as_str().to_owned(), block: block.to_owned(), code: false });
    }
    if open {
        steps::outs(block, d, fold, out);
    }
}

/// Item `n`'s rows, keyed `i{n}.{k}` so a row keeps its key as it streams and as runs form around it.
/// A text block shows as far as its cut says ([`Shows`]), as words still coming.
fn item_rows(t: &Transcript, n: usize, shows: Shows<'_>, out: &mut Vec<(String, Row)>) {
    let fold = shows.fold;
    let mut part = Vec::new();
    let Some(item) = t.items.get(n) else { return };
    match item {
        // Waiting for the agent to take it: it shows over the composer (fill_chat_queued), not here yet.
        Item::User { .. } if t.is_queued(n) => {}
        Item::User { text, images } => {
            let words = !text.trim().is_empty();
            if !images.is_empty() {
                part.push(Row::Pictures(images.iter().map(|i| i.as_str().to_owned()).collect(), !words));
            }
            if words || images.is_empty() {
                part.push(Row::User(text.as_str().to_owned(), !images.is_empty(), None));
            }
        }
        Item::Text { block, text, done } => match shows.cut.get(block.as_str()) {
            Some(&k) => {
                // A whole block can replace streamed bytes or reuse a block ID.
                // Only the current text determines which byte offsets are UTF-8 boundaries.
                blocks(bstd::safety::truncate_utf8(text.as_str(), k), true, &mut part, shows.fx);
            }
            None => blocks(text, !done, &mut part, shows.fx),
        },
        Item::Thinking { block, text, done } => {
            if !text.trim().is_empty() || !done {
                let open = fold.get(block.as_str()).copied().unwrap_or(false);
                part.push(Row::Thinking { block: block.as_str().to_owned(), open, text: text.as_str().to_owned(), live: !done });
            }
        }
        Item::Tool { block, name, input, partial, result, done } => {
            if let Some(d) = t.details.get(block) {
                cell_rows(block, d, group::call(t, n, t.allocator()).as_ref(), fold, &mut part);
            } else {
                let failed = result.as_ref().is_some_and(|r| r.error);
                // A failure is a small mark in its detail (src/app/chat.rs fill_row), never its words in red.
                // How it is going, as a status icon (scene/widgets/chat_status.flecs): none once it has a result.
                let state = match result {
                    Some(_) => None,
                    None if *done && !t.busy => Some("no_result"),
                    None => Some("running"),
                };
                let input_text = if *done { tool_input(input, t.allocator()) } else { partial.as_str().to_owned() };
                part.push(Row::Tool {
                    block: block.as_str().to_owned(),
                    name: name.as_str().to_owned(),
                    arg: model::chat::main_arg(input).to_string(),
                    state,
                    shown: Shown::of(fold, block),
                    failed,
                    input: input_text,
                    result: result.as_ref().map(|r| r.text.as_str().to_owned()).unwrap_or_default(),
                });
            }
        }
        Item::Note { text } => part.push(Row::Note(text.as_str().to_owned())),
        Item::Error { text } => part.push(Row::Error(text.as_str().to_owned())),
        // A turn ends quietly: no time or cost under it (an interruption shows as its own note).
        Item::TurnEnd { .. } => {}
    }
    for (k, r) in part.into_iter().enumerate() {
        out.push((format!("i{n}.{k}"), r));
    }
}

/// The transcript as rows ([`Grouped`]), and the keys of the rows nested under a run. A turn (the person's message to
/// its turn's end) that did anything on the way shows as the message and its last answer, its one line for all of it
/// ([`steps::turn_line`]) folded away behind the message's hover-only steps button once the turn is done: what the agent said last is the answer, what came before (its narration, its calls, its
/// reasoning) is how it got there, and opens under the line when the person presses it. While the turn runs, its line
/// says what it is doing and its newest words show as they come. Everything shows, as runs, when the person keeps
/// every step (native.json `chat_steps: "all"`, [`Shows::all`]).
fn rows_nested(t: &Transcript, shows: Shows<'_>) -> (Vec<(String, Row)>, HashSet<String>) {
    let fold = shows.fold;
    let g = Grouped::of(t, t.allocator());
    let mut out = Vec::new();
    let mut nested = HashSet::new();
    let is_user = |p: &Piece| matches!(p, Piece::Item(n) if matches!(t.items.get(*n), Some(Item::User { .. })) && !t.is_queued(*n));
    let starts: Vec<usize> = g.pieces.iter().enumerate().filter(|(_, p)| is_user(p)).map(|(i, _)| i).collect();
    // Before the first message (a log's own start), then each message's turn.
    let mut bounds = vec![0];
    bounds.extend(starts.iter().copied().filter(|&s| s > 0));
    bounds.push(g.pieces.len());
    bounds.dedup();
    for w in bounds.windows(2) {
        let &[start, end] = w else { break };
        let Some(turn) = g.pieces.as_slice().get(start..end) else { break };
        let Some((Piece::Item(u), rest)) = turn.split_first().filter(|(p, _)| is_user(p)) else {
            for piece in turn {
                piece_rows(t, piece, shows, false, &mut out, &mut nested);
            }
            continue;
        };
        let item = |p: &Piece| match p {
            Piece::Item(n) => Some(*n),
            Piece::Run(_) => None,
        };
        let ended = rest.iter().filter_map(item).find_map(|n| match t.items.get(n)? {
            Item::TurnEnd { duration_ms, .. } => Some(*duration_ms),
            Item::User { .. } | Item::Text { .. } | Item::Thinking { .. } | Item::Tool { .. } | Item::Note { .. } | Item::Error { .. } => None,
        });
        // Its answer: the last words it said; what always shows beside it: a view a cell drew (the view is the message),
        // a failure, a note.
        let answer = rest.iter().filter_map(item).filter(|&n| matches!(t.items.get(n), Some(Item::Text { .. }))).last();
        let draws = |n: usize| match t.items.get(n) {
            Some(Item::Tool { block, .. }) => t.details.get(block).is_some_and(|d| !empty_value(&d.ui)),
            None | Some(Item::User { .. } | Item::Text { .. } | Item::Thinking { .. } | Item::Note { .. } | Item::Error { .. } | Item::TurnEnd { .. }) => false,
        };
        let shown = |n: usize| {
            Some(n) == answer || draws(n) || matches!(t.items.get(n), Some(Item::Error { .. } | Item::Note { .. } | Item::TurnEnd { .. }))
        };
        let folds = rest.iter().any(|p| item(p).map_or(true, |n| !shown(n)));
        let message = out.len();
        item_rows(t, *u, shows, &mut out);
        if shows.all || !folds {
            for piece in rest {
                piece_rows(t, piece, shows, false, &mut out, &mut nested);
            }
            continue;
        }
        let key = format!("turn:{u}");
        let open = fold.get(&key).copied().unwrap_or(false);
        let calls: Vec<wire::Call> = rest
            .iter()
            .flat_map(|p| match p {
                Piece::Item(n) => core::slice::from_ref(n),
                Piece::Run(r) => r.items.as_slice(),
            })
            .filter_map(|&n| group::call(t, n, t.allocator()))
            .collect();
        let live = ended.is_none() && t.busy;
        // A finished turn's line stays folded away: its steps button on the message's row (hover-only) shows it, and
        // the steps under it; while the turn runs, its line says what it is doing.
        if !live {
            if let Some((_, Row::User(_, _, steps))) = out.iter_mut().skip(message).find(|(_, r)| matches!(r, Row::User(..))) {
                *steps = Some((key.clone(), open));
            }
        }
        // Opened, the line heads the steps under it. While the turn runs (and it is not opened) its line comes last,
        // under the newest words, where the next thing will appear: the item marks where the work is.
        let line = (live || open).then(|| (key.clone(), Row::Steps(steps::turn_line(&key, &calls, t, ended.flatten(), live, open))));
        let last = live && !open;
        if !last {
            out.extend(line.clone());
        }
        // A turn whose steps are one run: the turn's line already is that run's (the same marks), so the run shows
        // opened under it with no line of its own, never two identical lines one inside the other.
        let lone_run = rest.iter().filter(|p| matches!(p, Piece::Run(_))).count() == 1;
        for piece in rest {
            if open || item(piece).is_some_and(shown) {
                let from = out.len();
                piece_rows(t, piece, shows, lone_run, &mut out, &mut nested);
                if open && item(piece).map_or(true, |n| !shown(n)) {
                    nested.extend(out.iter().skip(from).map(|(k, _)| k.clone()));
                }
            }
        }
        // A page a step opened for the person (browser.open) is what the turn did for them, not how: while the steps
        // are folded away it stays as one line under the turn, the page's host as a link that shows it in the browser
        // pane (opened, each step says its own). One line a view, at the address the turn left it.
        if !open {
            let mut pages: Vec<(u64, String, String)> = Vec::new(); // alloc: a turn's pages, a handful
            for &n in rest.iter().flat_map(|p| match p {
                Piece::Item(n) => core::slice::from_ref(n),
                Piece::Run(r) => r.items.as_slice(),
            }) {
                let Some(Item::Tool { block, .. }) = t.items.get(n) else { continue };
                let Some(d) = t.details.get(block) else { continue };
                for e in &d.effects {
                    if let Some(view) = steps::pane_view(&e.value) {
                        pages.retain(|(v, _, _)| *v != view);
                        let said = |k: &str| field(&e.value, k).to_owned();
                        pages.push((view, said("url"), said("title")));
                    }
                }
            }
            for (view, url, title) in pages {
                out.push((format!("{key}.page{view}"), Row::Out(steps::Out::Page { verb: "Opened".into(), url, tip: title, view: Some(view) })));
            }
        }
        if last {
            out.extend(line);
        }
    }
    (out, nested)
}

/// One piece's rows: an item's, or a run as its one line ([`steps::run_line`]) and nothing else until the person opens
/// it; opened, each cell's outputs ([`steps::outs`], set in by their own prefabs) and each agent tool call and reasoning
/// between them as its own folded line, nested. `headless`: the run has no line of its own and shows opened (its turn's
/// line stands for it). A text block shows as far as its cut says ([`Shows`]).
fn piece_rows(t: &Transcript, piece: &Piece, shows: Shows<'_>, headless: bool, out: &mut Vec<(String, Row)>, nested: &mut HashSet<String>) {
    let fold = shows.fold;
    match piece {
        Piece::Item(n) => item_rows(t, *n, shows, out),
        Piece::Run(run) => {
            let key = run.key(t.allocator()).as_str().to_owned();
            if !headless {
                let open = fold.get(&key).copied().unwrap_or(false);
                out.push((key.clone(), Row::Steps(steps::run_line(&key, run, t, open))));
                if !open {
                    return;
                }
            }
            for &n in &run.items {
                let from = out.len();
                let cell = match t.items.get(n) {
                    Some(Item::Tool { block, .. }) => t.details.get(block).map(|d| (block, d)),
                    None | Some(Item::User { .. } | Item::Text { .. } | Item::Thinking { .. } | Item::Note { .. } | Item::Error { .. } | Item::TurnEnd { .. }) => None,
                };
                match cell {
                    Some((block, d)) => {
                        let mut part = Vec::new();
                        steps::outs(block, d, fold, &mut part);
                        out.extend(part.into_iter().enumerate().map(|(k, r)| (format!("i{n}.{k}"), r)));
                    }
                    None => {
                        item_rows(t, n, shows, out);
                        nested.extend(out.iter().skip(from).map(|(k, _)| k.clone()));
                    }
                }
            }
        }
    }
}

/// The transcript as rows.
fn rows(t: &Transcript, shows: Shows<'_>) -> Vec<(String, Row)> {
    rows_nested(t, shows).0
}

/// What decides how the transcript shows besides itself: the folds the person set, how far each text block still
/// streaming shows (byte offset, by block; a block not in it shows whole), and whether every step shows (`all`:
/// native.json `chat_steps: "all"`) rather than each turn folded to its answer.
#[derive(Clone, Copy)]
struct Shows<'a> {
    fold: &'a HashMap<String, bool>,
    cut: &'a HashMap<String, usize>,
    all: bool,
    /// The formulas typeset so far, which a displayed formula's row is typeset by.
    fx: InlineCx<'a>,
}

impl<'a> Shows<'a> {
    /// `all`: the person keeps every step of a turn in view (native.json `chat_steps: "all"`), which the app reads once
    /// per launch into [`App::steps_all`]; `fx`: [`App::formulas`].
    fn of(st: &'a ChatState, all: bool, fx: InlineCx<'a>) -> Self {
        Self { fold: &st.fold, cut: &st.cut, all, fx }
    }
}

/// How much of a text block still streaming in can show without what shows changing as more comes (byte offset): up to
/// its last whitespace (a word still coming would hop to the next line as it grows), short of an inline code span or a
/// bold run not closed yet (its markers would show, then vanish and restyle it), and short of a last line that is only a
/// block's opening so far (a list's `-`, a heading's `#`, a fence: the line would change kind), and short of an inline
/// component still coming (`<Cite loc="…">four at` with no `</Cite>` yet: its tag would show as written, then turn
/// into its chip). Done, all of it.
fn settled_len(text: &str, done: bool, forms: &harness_native_ui_inline::Forms) -> usize {
    settled_len_with(text, done, |name| forms.known(name))
}

/// [`settled_len`] with `component` saying which tag names are inline components.
fn settled_len_with(text: &str, done: bool, component: impl Fn(&str) -> bool) -> usize {
    if done {
        return text.len();
    }
    let mut end = text.char_indices().rev().find(|(_, c)| c.is_whitespace()).map_or(0, |(i, c)| i + c.len_utf8());
    // The line still being written: held back while it only opens a block.
    let line = text.get(..end).unwrap_or_default().rfind('\n').map_or(0, |i| i + 1);
    let head = text.get(line..end).unwrap_or_default().trim_start();
    let fence = |l: &str| l.starts_with("```") || l.starts_with("~~~");
    let marker = |w: &str| {
        matches!(w, "-" | "*" | "+" | ">" | "|")
            || w.chars().all(|c| c == '#')
            || w.strip_suffix(['.', ')']).is_some_and(|d| !d.is_empty() && d.chars().all(|c| c.is_ascii_digit()))
    };
    if fence(head) || (!head.is_empty() && head.split_whitespace().all(marker)) {
        end = line;
    }
    // Inside an open fence the words are code: no inline markers to balance.
    if text.get(..end).unwrap_or_default().lines().filter(|l| fence(l.trim_start())).count() % 2 == 1 {
        return end;
    }
    let para = text.get(..end).unwrap_or_default().rfind("\n\n").map_or(0, |i| i + 2);
    let tail = text.get(para..end).unwrap_or_default();
    if tail.matches('`').count() % 2 == 1 {
        end = para + tail.rfind('`').unwrap_or(0);
    }
    let tail = text.get(para..end).unwrap_or_default();
    if tail.matches("**").count() % 2 == 1 {
        end = para + tail.rfind("**").unwrap_or(0);
    }
    // The last component tag opened in the paragraph: held back until it is whole (`<Name … />`, or `<Name …>` and its
    // `</Name>`). Only names of the vocabulary: `Vec<T>` and `a < b` are words.
    let tail = text.get(para..end).unwrap_or_default();
    let opened = tail.char_indices().rev().find_map(|(i, c)| {
        let name: &str = tail.get(i..)?.strip_prefix('<')?.split(|c: char| !c.is_ascii_alphanumeric()).next()?;
        (c == '<' && component(name)).then_some((i, name))
    });
    if let Some((i, name)) = opened {
        let rest = tail.get(i..).unwrap_or_default();
        let whole = match rest.find('>') {
            None => false,
            Some(close) if rest.get(..close).unwrap_or_default().ends_with('/') => true,
            Some(_) => rest.contains(&format!("</{name}>")),
        };
        if !whole {
            end = para + i;
        }
    }
    end
}

/// Whether row key `key` (a call's block, a run's `run:` key, a thinking's block, a card's `block#code`, a value's
/// `block#v…`) shows open now: only when the person opened it.
fn is_open(fold: &HashMap<String, bool>, key: &str) -> bool {
    fold.get(key).copied().unwrap_or(false)
}

/// UTF-16 units in `s`.
fn units(s: &str) -> usize {
    s.encode_utf16().count()
}

/// The byte offset of UTF-16 unit `u` of `s` (a unit inside a character: that character's start; past the end: the end).
fn byte_of(s: &str, u: usize) -> usize {
    let mut n = 0;
    for (b, c) in s.char_indices() {
        n += c.len_utf16();
        if n > u {
            return b;
        }
    }
    s.len()
}

/// The word (letters, digits, `_`) at byte `i` of `s` (at its end, the word before), or the one character there.
fn word_around(s: &str, i: usize) -> (usize, usize) {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    match s.get(i..).unwrap_or_default().chars().next() {
        Some(c) if word(c) => {
            let a = s.get(..i).unwrap_or_default().char_indices().rev().take_while(|&(_, c)| word(c)).last().map_or(i, |(k, _)| k);
            let b = s.get(i..).unwrap_or_default().char_indices().find(|&(_, c)| !word(c)).map_or(s.len(), |(k, _)| i + k);
            (a, b)
        }
        Some(c) => (i, i + c.len_utf8()),
        None => match s.get(..i).unwrap_or_default().chars().next_back() {
            Some(c) if word(c) => word_around(s, i - c.len_utf8()),
            Some(_) | None => (i, i),
        },
    }
}

/// Words of a row a selection can cover ([`texts`]): the node that draws them, what it is given (as [`fill_row`] gives
/// it), and how a copy takes them.
#[derive(Clone, Debug, PartialEq)]
struct Words {
    /// The node that draws them: its part names below the row, a `/` apart. None ("") when no node of their own draws
    /// them (a drawn control's label): a selection is not placed in them, a copy that covers them takes them.
    path: std::borrow::Cow<'static, str>,
    /// The node that draws them while `path`'s is not made (a table's cell while the table is stacked); "" when none.
    alt: std::borrow::Cow<'static, str>,
    /// What the node is given, and whether that is inline markdown.
    src: String,
    md: bool,
    /// What a copy that covers them whole takes when it is not what they show (a table cell's url, shown as its host).
    full: Option<String>,
    /// What a copy puts between them and the words before them in their row.
    sep: &'static str,
    /// A table's cell: a copy keeps its place when it is empty, so the columns after it stay theirs.
    cell: bool,
}

impl Words {
    /// Words the node at `path` draws, a space after the ones before them.
    fn at(path: impl Into<std::borrow::Cow<'static, str>>, src: impl Into<String>, md: bool) -> Self {
        Self { path: path.into(), alt: "".into(), src: src.into(), md, full: None, sep: " ", cell: false }
    }

    /// The node under `row` that draws them, if it is made.
    fn node<'a>(&self, row: View<'a>) -> Option<View<'a>> {
        let at = |path: &str| if path.is_empty() { None } else { path.split('/').try_fold(row, |v, n| v.part(n)) };
        at(&self.path).or_else(|| at(&self.alt))
    }
}

/// The words of a row a selection can cover, in reading order.
fn texts(r: &Row, fx: InlineCx<'_>) -> Vec<Words> {
    match r {
        Row::User(s, ..) => vec![Words::at("bubble/text", s.clone(), false)],
        Row::Prose(s) | Row::Heading(_, s) | Row::Quote(s) => vec![Words::at("text", s.clone(), true)],
        Row::ListItem { mark, text, .. } => vec![Words::at("mark", mark.clone(), false), Words::at("text", text.clone(), true)],
        Row::Code { text, .. } => vec![Words::at("card/text", text.clone(), false)],
        Row::Tool { shown: Shown::Full, input, result, .. } => {
            vec![Words::at("body/input", input.clone(), false), Words::at("body/result", tool_result(result), false)]
        }
        Row::Thinking { open: true, text, .. } => vec![Words::at("body/text", text.trim(), false)],
        Row::Note(s) | Row::Error(s) => vec![Words::at("text", s.clone(), false)],
        Row::Out(o) => o.texts(),
        // What a cell drew: each element's own words (genui.rs `texts`).
        Row::Ui { v, .. } => genui::texts(v, fx),
        Row::Steps(_) | Row::Tool { .. } | Row::Thinking { .. } | Row::Grid { .. } | Row::Table(_) | Row::Pictures(..) | Row::RefCard(_) | Row::Math(_) => {
            Vec::new()
        }
    }
}

/// Words cut for a copy (each with its [`Words::sep`]) as one text: each after its separator, the first after none.
fn joined<'a>(bits: impl IntoIterator<Item = (&'a str, &'a str)>) -> String {
    let mut out = String::new();
    for (k, (sep, s)) in bits.into_iter().enumerate() {
        if k > 0 {
            out.push_str(sep);
        }
        out.push_str(s);
    }
    out
}

/// A tool's result as its open row shows it (an ellipsis while it has none).
fn tool_result(result: &str) -> &str {
    if result.is_empty() { "\u{2026}" } else { result.trim_end() }
}

/// What words given `src` show (inline markdown: the markers out), which a [`Spot`]'s units count in.
fn shown(src: &str, md: bool, fx: InlineCx<'_>) -> String {
    if md { fx.inline(src).text } else { src.to_owned() }
}

/// The words given `src` from unit `a` to `b` of what they show ([`shown`]), for the pasteboard: a formula in them as its
/// LaTeX as written (`$x^2$`), not the hole it leaves.
fn shown_cut(src: &str, md: bool, a: usize, b: usize, fx: InlineCx<'_>) -> String {
    if !md {
        return src.get(byte_of(src, a)..byte_of(src, b)).unwrap_or_default().to_owned();
    }
    let m = fx.inline(src);
    let s = m.text.as_str();
    let mut out = String::new();
    let mut from = a;
    for f in m.math.iter().filter(|f| (a..b).contains(&f.at)) {
        out.push_str(s.get(byte_of(s, from)..byte_of(s, f.at)).unwrap_or_default());
        out.push_str(&f.source);
        from = f.at + 1;
    }
    out.push_str(s.get(byte_of(s, from)..byte_of(s, b)).unwrap_or_default());
    out
}

/// The units of row `row`'s `part`th words (`len` long) the selection `lo..hi` covers, if any.
fn covered(lo: Spot, hi: Spot, row: usize, part: usize, len: usize) -> Option<(usize, usize)> {
    let here = (row, part);
    if here < (lo.row, lo.part) || here > (hi.row, hi.part) {
        return None;
    }
    let a = if here == (lo.row, lo.part) { lo.at.min(len) } else { 0 };
    let b = if here == (hi.row, hi.part) { hi.at.min(len) } else { len };
    Some((a, b))
}

/// A row selected only whole (a table, search results, a drawn chart): no words of its own to place a selection in,
/// copied as [`Row::markdown`]. A selection takes it when it reaches past its middle: its one place is `at` 0 (above
/// the middle) or 1 (below), in part 0.
fn atomic(r: &Row, fx: InlineCx<'_>) -> bool {
    texts(r, fx).iter().all(|t| t.path.is_empty()) && r.markdown(fx).is_some_and(|m| !m.trim().is_empty())
}

/// Whether the selection `lo..hi` takes atomic row `row` whole.
fn takes_whole(lo: Spot, hi: Spot, row: usize) -> bool {
    lo <= Spot { row, part: 0, at: 0 } && Spot { row, part: 0, at: 1 } <= hi
}

impl Row {
    /// The row as markdown, for a copy that takes it whole (None: its words as shown).
    fn markdown(&self, fx: InlineCx<'_>) -> Option<String> {
        Some(match self {
            Row::User(s, ..) | Row::Prose(s) | Row::Note(s) | Row::Error(s) => s.clone(),
            Row::Pictures(images, _) => images.iter().map(|p| format!("![image]({p})")).collect::<Vec<_>>().join("\n"),
            Row::RefCard(src) => src.clone(),
            Row::Heading(n, s) => format!("{} {s}", "#".repeat(usize::from(*n))),
            Row::ListItem { depth, mark, text } => {
                let mark = match mark.as_str() {
                    "\u{2022}" => "-",
                    "\u{2610}" => "- [ ]",
                    "\u{2611}" => "- [x]",
                    m => m,
                };
                format!("{}{mark} {text}", "  ".repeat(*depth))
            }
            Row::Quote(s) => format!("> {s}"),
            Row::Code { lang, text } => format!("```{lang}\n{text}\n```"),
            Row::Math(tex) => format!("$$\n{tex}\n$$"),
            Row::Table(t) => t.markdown(),
            Row::Grid { v, .. } => grid_table(v).markdown(),
            Row::Out(o) => return o.markdown(),
            Row::Ui { v, .. } => genui::plain(v, fx),
            Row::Tool { .. } | Row::Thinking { .. } | Row::Steps(_) => {
                return None;
            }
        })
    }
}

/// The transcript's text from `lo` to `hi`, for the pasteboard: a row taken whole as markdown, a row cut by the
/// selection as it shows; rows a blank line apart (list items a line).
fn transcript_text(rows: &[(String, Row)], lo: Spot, hi: Spot, fx: InlineCx<'_>) -> String {
    let mut out = String::new();
    let mut last: Option<&Row> = None;
    for (i, (_, r)) in rows.iter().enumerate().take(hi.row + 1).skip(lo.row) {
        // A row with no words to select (a table) is taken whole when the selection reaches past its middle.
        let piece = if atomic(r, fx) {
            match r.markdown(fx).filter(|_| takes_whole(lo, hi, i)) {
                Some(md) => md,
                None => continue,
            }
        } else {
            let mut whole = true;
            let mut bits: Vec<(&str, String)> = Vec::new(); // alloc: the words one copy takes of a row
            for (k, t) in texts(r, fx).iter().enumerate() {
                let n = units(&shown(&t.src, t.md, fx));
                let Some((a, b)) = covered(lo, hi, i, k, n) else {
                    whole = false;
                    continue;
                };
                whole &= a == 0 && b == n;
                if a < b {
                    let all = t.full.clone().filter(|_| a == 0 && b == n);
                    bits.push((t.sep, all.unwrap_or_else(|| shown_cut(&t.src, t.md, a, b, fx))));
                } else if t.cell && n == 0 {
                    bits.push((t.sep, String::new()));
                }
            }
            if bits.iter().all(|(_, s)| s.is_empty()) {
                continue;
            }
            match r.markdown(fx).filter(|_| whole) {
                Some(md) => md,
                None if whole => bits.iter().map(|(_, s)| s.as_str()).collect::<Vec<_>>().join("\n"),
                None => joined(bits.iter().map(|(sep, s)| (*sep, s.as_str()))),
            }
        };
        if let Some(prev) = last {
            let list = matches!(prev, Row::ListItem { .. }) && matches!(r, Row::ListItem { .. });
            out.push_str(if list { "\n" } else { "\n\n" });
        }
        out.push_str(&piece);
        last = Some(r);
    }
    out
}

/// How far across `x` is from `l` (0 over it).
fn across(l: &Laid, x: f32) -> f32 {
    if x < l.x { l.x - x } else { (x - (l.x + l.w)).max(0.0) }
}

/// Words node `e` laid out as the painter draws it (its lines broken at its laid width), and where it is (window points).
fn words_layout(paint: &mut Painter, e: EntityView<'_>) -> Option<(Rc<Layout>, Laid)> {
    let text = e.try_cloned::<&Text>()?;
    let laid = e.try_cloned::<&Laid>()?;
    let style = e.try_cloned::<&TextStyle>().unwrap_or_default();
    let md = e.has(MarkdownText::id());
    Some((paint.layout_as(text.s.as_str(), &style, laid.w.max(1.0) + 0.5, md), laid))
}

/// Where editable words node `e` shows its caret (window points, x, y, width, height), for the input method's candidate
/// window: at the start of its marked text, else at its caret (its `TextEdit`), on its layout ([`words_layout`]), a line
/// tall. None while it is not laid out or edits nothing.
fn words_caret(paint: &mut Painter, e: EntityView<'_>) -> Option<[f32; 4]> {
    let (lay, l) = words_layout(paint, e)?;
    let te = e.try_cloned::<&TextEdit>()?;
    let Ok(at) = usize::try_from(if te.mark_hi > te.mark_lo { te.mark_lo } else { te.caret }) else { return None };
    let (x, top, h) = match lay.lines.is_empty() {
        true => (0.0, 0.0, l.h),
        false => {
            let (x, li) = lay.caret(at);
            let line = lay.lines.get(li)?;
            (x, line.top, line.height)
        }
    };
    Some([l.x + x, l.y + top, 2.0, h])
}

/// The scroll along one axis that keeps place `at` (points from the content's start) in a view `view` long over content
/// `len` long, moved from `from` as little as it can: kept while `at` shows, else just far enough to show it at the near
/// edge, and never past the content's end (so it comes back as the content shrinks).
fn keep_in_view(from: f32, at: f32, view: f32, len: f32) -> f32 {
    let to = if at < from {
        at
    } else if at > from + view {
        at - view
    } else {
        from
    };
    to.clamp(0.0, (len - view).max(0.0))
}

/// Chat pane `pv`'s composer card (scene/widgets/chat.flecs hn.ChatPane's foot.card: the words and their pictures).
fn composer(pv: View<'_>) -> Option<View<'_>> {
    pv.part("foot")?.part("card")
}

/// Chat pane `pv`'s composer's words' area (its ui.field.GrowingTextArea).
fn composer_area(pv: View<'_>) -> Option<View<'_>> {
    composer(pv)?.part("entry")?.part("area")
}

/// Chat pane `p`'s input words.
fn input_text(w: WorldRef<'_>, p: u64) -> Option<View<'_>> {
    composer_area(View::of(w.entity_from_id(p)))?.part("text")
}

impl App {
    /// The genui gallery (`HARNESS_NATIVE_GALLERY=genui`, src/gallery.rs): fill its `hn.ChatUi` with `tree`, a cell's
    /// tree as the kernel sends it, measured by this app's typesetter and drawn in its ground's scheme, as a chat card's is.
    pub(crate) fn fill_genui_gallery(&self, root: u64, tree: &Value) {
        let w = self.world.world_ref();
        let v = View::of(w.entity_from_id(root));
        let scheme = harness_native_ui_look_api::Scheme { dark: self.chat_dark() };
        if v.entity().try_cloned::<&harness_native_ui_look_api::Scheme>() != Some(scheme) {
            v.entity().set(scheme);
        }
        let Some(ui) = v.part("ui") else { return };
        let mut paint = self.paint.borrow_mut();
        let mut measure = |s: &str, style: &TextStyle, md: bool| paint.width(s, style, md);
        // HARNESS_NATIVE_GENUI_CELLS: the cells a CellRef in the tree shows (checked as the shot starts).
        let cells = crate::gallery::genui_cells(self.config(), self.shared).ok().flatten();
        genui::fill_in(ui, tree, "gallery.0", cells, Some(&self.genui), true, &mut measure, self.inline_cx());
    }

    /// Whether a chat (its transcript, composer and cells, on the theme's `tone_ground`) draws dark: the window's appearance.
    pub(super) fn chat_dark(&self) -> bool {
        self.dark
    }

    /// Whether the terminal's ground (`hn.Theme.term_ground`, `tone_term_ground`: a terminal pane's) is dark in the window's
    /// appearance.
    pub(super) fn term_ground_dark(&self) -> bool {
        let f = crate::look::tone(self.world.world_ref(), "term_ground");
        let c = if self.dark { f.dark } else { f.light };
        0.2126 * c.r + 0.7152 * c.g + 0.0722 * c.b < 0.5
    }

    /// Whether the focused pane shows a chat session (keys go to its input).
    pub(super) fn chat_focused(&self) -> bool {
        self.focused_chat().is_some()
    }

    /// The focused pane, its chat session's object and session id, when it shows one.
    pub(in crate::app) fn focused_chat(&self) -> Option<(u64, u64, u64)> {
        let p = self.focused_pane()?;
        let o = model::shows(self.world.world_ref(), p)?;
        if model::pane_kind(o) != model::PaneKind::Chat {
            return None;
        }
        let e = o.id().0;
        Some((p, e, self.session_of(e)?))
    }

    /// Chat `sid` was spawned on `model` at `effort` (cmd+N's remembered choice, or a pick of another kind's model): its
    /// choice from now, so the frame that first shows it already names them ([`Transcript::start_on`]), and again at each
    /// attach. Neither given (a deep link's session, a plain spawn): nothing to seed.
    pub(in crate::app) fn chat_started_on(&self, sid: u64, model: Option<&str>, effort: Option<&str>) {
        if model.is_none() && effort.is_none() {
            return;
        }
        self.chat.borrow_mut().entry(sid).or_insert_with(|| ChatState::new(self.alloc)).started = Some((model.map(str::to_owned), effort.map(str::to_owned)));
        let al = self.wire_alloc();
        self.chats.borrow_mut().entry(sid).or_insert_with(|| Transcript::new_in(al)).start_on(model, effort);
    }

    /// Feed a shot's recorded chat `sid` (`bytes`, the fixture's frames) to its transcript in `chats`. A frame in it that is
    /// no event of this schema, or a header it refuses, invalidates the whole recording. Report the error and
    /// discard the partial transcript.
    fn feed_shot(&self, chats: &mut std::collections::HashMap<u64, Transcript>, sid: u64, bytes: &[u8]) {
        let al = self.wire_alloc();
        let fed = chats.entry(sid).or_insert_with(|| Transcript::new_in(al)).feed(bytes);
        if !fed.is_clean() {
            eprintln!("shot fixture chat {sid}: {}", blaze_text::Shown(&fed));
            chats.remove(&sid);
        }
    }

    /// Fill a chat pane from its session's transcript: attach for its events, its rows in view, its input and status.
    pub(super) fn fill_chat_pane(&self, pane: u64, e: u64) {
        let Some(sid) = self.session_of(e) else { return };
        let external = self.external_session(sid);
        let w = self.world.world_ref();
        let pv = View::of(w.entity_from_id(pane));
        self.external_footer(pv, external);
        let mut states = self.chat.borrow_mut();
        let st = states.entry(sid).or_insert_with(|| ChatState::new(self.alloc));
        if external.is_none() && !st.draft_read {
            st.read_draft(sid, self.shared);
        }
        // Its own stream of events: attach (again a second after a try while it runs, once when it ended). The stream
        // outlives the agent (a resume's events come on it), and a past chat's is its log replayed by the daemon. A stream
        // the link holds from before the session was known to be a chat is a terminal's: dropped for ours.
        let attached = self.link.attached(sid);
        if external.is_some() {
            // External transcripts are supplied by the library reader, never by a daemon attach.
        } else if attached && !st.ours {
            self.link.detach(sid);
        } else if !attached {
            st.ours = false;
            let running = self.status_of(e) == "running";
            let due = match st.tried {
                None => true,
                Some(t) => running && self.time - t > 1.0,
            };
            if due {
                st.tried = Some(self.time);
                st.ours = true;
                // The log replays from the start: what comes first is history again.
                st.stream.clear();
                st.cut.clear();
                st.row_born.clear();
                let mut chats = self.chats.borrow_mut();
                chats.remove(&sid);
                if let Some((m, e)) = &st.started {
                    let al = self.wire_alloc();
                    chats.entry(sid).or_insert_with(|| Transcript::new_in(al)).start_on(m.as_deref(), e.as_deref());
                }
                // A shot's recorded chat stands in for the daemon's stream.
                match self.shot_feed.get(&sid) {
                    Some(bytes) => self.feed_shot(&mut chats, sid, bytes),
                    None => {
                        drop(chats);
                        self.link.attach(sid, 80, 24, true);
                    }
                }
            }
        }
        // Drawn in the window's appearance on the theme's ground (`tone_ground`, not the terminal's): a chat is a page, so it
        // takes the app's theme, not the Ghostty theme's.
        let scheme = harness_native_ui_look_api::Scheme { dark: self.chat_dark() };
        for part in ["list", "foot"] {
            if let Some(v) = pv.part(part) {
                if v.entity().try_cloned::<&harness_native_ui_look_api::Scheme>() != Some(scheme) {
                    v.entity().set(scheme);
                }
            }
        }
        self.watch_chats();
        let chats = self.chats.borrow();
        let empty = Transcript::new_in(self.wire_alloc());
        let t = chats.get(&sid).unwrap_or(&empty);
        let (rows, nested) = rows_nested(t, Shows::of(st, self.steps_all, self.inline_cx()));
        // The pictures shown (a sent message's, the draft's): each one's size read once.
        let pics = rows.iter().flat_map(|(_, r)| match r {
            Row::Pictures(images, _) => images.as_slice(),
            Row::User(..) | Row::RefCard(_) | Row::Prose(_) | Row::Heading(..) | Row::ListItem { .. }
            | Row::Quote(_) | Row::Code { .. } | Row::Math(_) | Row::Tool { .. } | Row::Steps(_)
            | Row::Out(_) | Row::Grid { .. } | Row::Table(_) | Row::Ui { .. } | Row::Thinking { .. }
            | Row::Note(_) | Row::Error(_) => &[],
        });
        for p in pics.chain(st.images.iter()) {
            if !st.sizes.contains_key(p) {
                st.sizes.insert(p.clone(), mention::image_size(p)); // alloc: one entry per picture, kept with the pane
            }
        }
        // The rows of blocks that streamed in while this pane watched: their glyphs fade in as they come, from when the row
        // was first laid out (a row first painted long after, scrolled back to, shows at rest).
        let came = crate::look::arrive(w, "chat_stream");
        let mut arrives: HashMap<&str, GlyphsArrive> = HashMap::new(); // alloc: the frame's live rows, read by fresh_rows
        for (key, _) in &rows {
            let item = key.strip_prefix('i').and_then(|k| k.split_once('.')).and_then(|(n, _)| n.parse::<usize>().ok());
            let live = item.and_then(|n| t.items.get(n)).is_some_and(|it| {
                matches!(it, Item::Text { block, .. } if st.stream.get(block.as_str()).is_some_and(|s| s.live))
            });
            if live {
                let born = match st.row_born.get(key) {
                    Some(&b) => b,
                    None => {
                        st.row_born.insert(key.clone(), self.time); // alloc: one key per streamed row, kept with the pane
                        self.time
                    }
                };
                arrives.insert(key.as_str(), GlyphsArrive { born, ..came });
            }
        }
        // A run's rows sit in from its line by `chat_nest` (each row's own padding, from its prefab, plus that).
        let nest_by = view::prefab(w, "hn.ChatNest").and_then(|p| p.try_cloned::<&harness_native_ui_layout_api::Padding>()).map_or(0.0, |p| p.l);
        // The pull request and issue cards in view, filled after the stack (their rows' entities, their rows).
        let mut cards: Vec<(u64, usize)> = Vec::new();
        if let Some((list, stack)) = pv.part("list").and_then(|list| list.part("rows").map(|stack| (list, stack))) {
            let room = list.entity().try_cloned::<&Laid>().map_or(600.0, |l| l.h);
            let pad = stack.entity().try_cloned::<&harness_native_ui_layout_api::Padding>().unwrap_or_default();
            // The transcript's selection: the selection plate under the words it covers (harness-native-render select.rs).
            let sel = st.sel.map(|(a, b)| (a.min(b), a.max(b))).filter(|(a, b)| a != b);
            // Tables measure their columns with the typesetter.
            let mut paint = self.paint.borrow_mut();
            let mut measure = |s: &str, style: &TextStyle, md: bool| paint.width(s, style, md);
            let rows_open = &st.rows_open;
            let sizes = &st.sizes;
            let fresh_rows = |row: View<'_>, i: usize, new: bool| {
                let Some((key, content)) = rows.get(i) else { return };
                if matches!(content, Row::RefCard(_)) {
                    cards.push((row.id(), i)); // alloc: the cards in view, this frame
                }
                if new {
                    row.set(HoverAmt::default());
                    if let Some(h) = row.part("head") {
                        h.set(HoverAmt::default());
                    }
                }
                let ctx = RowCtx { sid, sizes: Some(sizes), key, open: rows_open.get(key).copied(), ui: external.is_none().then_some(&self.genui), playing: t.busy, cells: Some(&t.details), fx: self.inline_cx() };
                fill_row(row, content, &ctx, &mut measure);
                if external.is_some() && matches!(content, Row::Ui { .. }) {
                    Self::external_inert_cell(row);
                }
                if let Some(mut pad) = view::prefab(w, content.prefab()).and_then(|p| p.try_cloned::<&harness_native_ui_layout_api::Padding>()) {
                    if nested.contains(key) {
                        pad.l += nest_by;
                    }
                    if row.entity().try_cloned::<&harness_native_ui_layout_api::Padding>() != Some(pad) {
                        row.set(pad);
                    }
                }
                // A line's own guide (hn.ChatGuideOff, clear) shows as hn.ChatGuide's when the line is one of an opened
                // run's calls, so the run's calls hang on one guide with what they opened.
                if matches!(content, Row::Tool { .. } | Row::Thinking { .. }) {
                    if let Some(g) = row.part("guide").and_then(|g| g.part("line")) {
                        let look = if nested.contains(key) { "hn.ChatGuide" } else { "hn.ChatGuideOff" };
                        let want = view::prefab(w, look).and_then(|p| View::of(p).part("line")).and_then(|l| l.entity().try_cloned::<&Fill>());
                        if let Some(f) = want {
                            if g.entity().try_cloned::<&Fill>() != Some(f) {
                                g.set(f);
                            }
                        }
                    }
                }
                let words = texts(content, self.inline_cx());
                if words.iter().all(|t| t.path.is_empty()) && atomic(content, self.inline_cx()) {
                    let whole = sel.is_some_and(|(lo, hi)| takes_whole(lo, hi, i));
                    select_all_words(row.entity(), whole, self.inline_cx());
                }
                // What a cell drew is there at once: only a reply's words stream in.
                let arrive = arrives.get(key.as_str()).copied().filter(|_| !matches!(content, Row::Ui { .. }));
                for (k, t) in words.iter().enumerate() {
                    let Some(node) = t.node(row) else { continue };
                    let e = node.entity();
                    match arrive {
                        Some(a) if e.try_cloned::<&GlyphsArrive>() != Some(a) => _ = e.set(a),
                        None if e.has(GlyphsArrive::id()) => _ = e.remove(GlyphsArrive::id()),
                        Some(_) | None => {}
                    }
                    let range = sel.and_then(|(lo, hi)| covered(lo, hi, i, k, units(&shown(&t.src, t.md, self.inline_cx()))));
                    match range.filter(|(a, b)| a < b) {
                        Some((a, b)) => {
                            let te = TextEdit { caret: u32::try_from(b).unwrap_or(u32::MAX), anchor: u32::try_from(a).unwrap_or(u32::MAX), ..TextEdit::default() };
                            if e.try_cloned::<&TextEdit>() != Some(te) {
                                e.set(te);
                            }
                        }
                        None if e.has(TextEdit::id()) => _ = e.remove(TextEdit::id()),
                        None => {}
                    }
                }
            };
            let s = view::lazy_stack(
                stack,
                &mut st.heights,
                (st.y - pad.t).max(0.0),
                room,
                rows.len(),
                |i| rows.get(i).map_or("", |(key, _)| key.as_str()),
                |i| rows.get(i).map_or("", |(_, content)| content.prefab()),
                // A cell with a dialog or a sheet open keeps its row out of view: a modal stays up until it is dismissed.
                |i| matches!(rows.get(i), Some((_, Row::Ui { v, .. })) if genui::holds_modal(v)),
                fresh_rows,
            );
            st.content = s.content + pad.t + pad.b;
            st.shift += s.shift;
        }
        // The input: its words (the marked text in), caret and selection, focused while the pane has the keyboard.
        let focused =
            self.focused && self.focused_pane() == Some(pane) && !self.tree_focus && self.palette.is_none() && !self.genui_editing()
                && !self.renaming() && st.pick.is_none();
        // Its chips: the one under the pointer, its card, and the live state of the pull requests, issues and places it
        // names (relative places from the session's directory, as a press opens them: chat_open_at).
        let cwd = self
            .world
            .world_ref()
            .entity_from_id(e)
            .try_cloned::<&model::Cwd>()
            .map_or_else(|| self.home_dir.as_str().to_owned(), |c| c.s.as_str().to_owned());
        self.fill_chat_peek(pv, st, t, &rows, focused, &cwd);
        // Each card in view as its hover card would be: the same lines, from the same answers.
        for (id, i) in cards {
            let Some((_, Row::RefCard(src))) = rows.get(i) else { continue };
            let Some(tag) = self.inline_cx().inline(src).tags.into_iter().next() else { continue };
            if let Some(card) = View::of(w.entity_from_id(id)).part("card") {
                self.fill_card(card, st, &tag.tag, &cwd, true);
            }
        }
        if external.is_some() {
            return;
        }
        self.fill_chat_mention(pv, sid, st, &cwd, focused);
        let ended = self.status_of(e) != "running";
        // The pictures pasted into the message, over its words, each with its remove button.
        if let Some(strip) = composer(pv).and_then(|c| c.part("entry")).and_then(|e| e.part("attach")) {
            let h = crate::look::width(w, "chat_attach_tall");
            fill_pictures(strip, &st.images, Some(&st.sizes), h, "hn.ChatAttach", Some(sid));
        }
        self.fill_chat_aside(pv, sid, st);
        // A draft that starts with a space is an aside (chat_send_draft): the card takes the aside's tint while it is.
        let aside = is_aside(&st.draft);
        if let Some(card) = composer(pv) {
            let (fill, line) = if aside { ("aside", "aside_line") } else { ("card", "line") };
            let f = crate::look::tone(w, fill);
            if card.entity().try_cloned::<&Fill>() != Some(f) {
                card.entity().set(f);
            }
            let l = crate::look::tone(w, line);
            let edge = harness_native_ui_look_api::Edge { dark: l.dark, light: l.light };
            if card.entity().try_cloned::<&harness_native_ui_look_api::Edge>() != Some(edge) {
                card.entity().set(edge);
            }
        }
        if let Some(area) = composer_area(pv) {
            let (shown, [caret, anchor, lo, hi]) = st.draft.shown_chips();
            let blank = st.draft.text.is_empty() && st.draft.marked.is_none();
            if let Some(h) = area.part("hint_at").and_then(|a| a.part("hint")) {
                // Nothing while it is empty (how to stop a running turn, while one runs); an
                // aside's, while it asks nothing past its space, that it stays out of the conversation.
                let agent = match model::kind_name(w.entity_from_id(e)) {
                    "codex" => "Codex",
                    "cursor" => "Cursor",
                    _ => "Claude",
                };
                // While a turn runs, how to stop it (the bindings of act.ChatInterrupt, scene/20-keys.flecs).
                let stop = self.hints("ChatInterrupt");
                let hint = match (blank, ended) {
                    _ if aside && st.draft.text.trim().is_empty() && st.draft.marked.is_none() => format!("Ask {agent} aside: the answer stays out of the conversation"),
                    (false, _) => String::new(),
                    // An empty field says nothing: a field under a chat needs no label. Only what is not obvious shows:
                    // how to stop a running turn.
                    (true, false) if t.busy && !stop.is_empty() => format!("{stop} to stop"),
                    (true, _) => String::new(),
                };
                h.text(&hint);
            }
            if let Some(txt) = area.part("text") {
                // Its words are plain words with atoms (the painter's inline reader draws each mention as a chip).
                if !txt.entity().has(MarkdownText::id()) {
                    txt.entity().set(MarkdownText::default());
                }
                txt.text(&shown);
                self.sync_draft_caret(txt, [caret, anchor, lo, hi], focused);
                // Grown past its most, it scrolls on its FieldScroll (step_chat_inputs), the caret kept in view.
            }
        }
        // The lantern, while nothing was sent in it yet.
        if let Some(sky) = pv.part("lantern") {
            let on = harness_native_ui_text_api::Lantern { on: !t.items.iter().any(|i| matches!(i, Item::User { .. })), lit: self.relit };
            if sky.entity().try_cloned::<&harness_native_ui_text_api::Lantern>() != Some(on) {
                sky.set(on);
            }
        }
        // The composer's bar: its model, effort, context and the send button, for this chat.
        if let Some(bar) = composer(pv).and_then(|c| c.part("bar")) {
            let o = w.entity_from_id(e);
            let listed = o.try_cloned::<&model::AgentModel>().unwrap_or_default();
            let can_send = !st.draft.text.trim().is_empty() || !st.images.is_empty();
            let session = pick::PickSession {
                sid, t, kind: model::kind_name(o), eff: &mut st.effort, listed: (listed.s.as_str(), listed.effort.as_str()), ended,
            };
            self.fill_composer_bar(bar, session, pick::ComposerControls {
                editable: true, ctx_open: st.ctx_open, menu_open: st.pick.is_some(), can_send, summary: o.try_cloned::<&model::AgentContext>(),
            });
        }
        // The model and effort menus hang off the bar's controls; hn.SideChat hosts them outside every clip.
        if let Some(bar) = (self.focused_pane() == Some(pv.id())).then(|| View::of(w.entity_from_id(self.ids.side_chat))) {
            let o = w.entity_from_id(e);
            // The model and the effort it runs with, as den's picker (chat/pick.rs `Label`), the daemon's listing its last
            // say.
            let listed = o.try_cloned::<&model::AgentModel>().unwrap_or_default();
            let listed = (listed.s.as_str(), listed.effort.as_str());
            let session = pick::PickSession { sid, t, kind: model::kind_name(o), eff: &mut st.effort, listed, ended };
            self.fill_chat_pick(bar, session, st.pick, &mut st.pick_nav);
        }
        if let Some(foot) = pv.part("foot") {
            self.fill_chat_activity(foot, e, t, ended);
            self.fill_chat_queued(foot, t);
        }
    }

    /// The strip over chat `e`'s composer: what runs for it now, one chip each, in this order: its turn's step (what the
    /// agent does, named by the step its cell is on, never the tool: "blaze check · 6 min"), each command still running
    /// under it, and each sub-agent this turn has (at work, waiting for input, done or failed). Each says how it stands by
    /// its glyph and, while it runs, how long it has, ticking (the running glyph breathes, so frames keep coming). A
    /// command's or sub-agent's press selects it in the sidebar; under the pointer, a chip's card says more
    /// ([`App::fill_activity_pop`]). Past [`ACTIVITY_MAX`] chips, one more says how many are left. Empty while nothing
    /// runs, and then without its air.
    fn fill_chat_activity(&self, foot: View<'_>, e: u64, t: &Transcript, ended: bool) {
        let Some(strip) = foot.part("activity") else { return };
        let w = self.world.world_ref();
        let o = w.entity_from_id(e);
        let now = model::now_ms();
        let mut chips: Vec<Chip> = Vec::new(); // alloc: a few chips, a frame
        // The turn itself has no chip: its line in the transcript shows what it is on (its item, steps.rs), and a
        // chip saying it again in words was noise. The strip is for what runs beside it: sub-agents and commands.
        let working = t.busy && !ended;
        let turn_from = t.turn_since.unwrap_or(u64::MAX);
        let chats = self.chats.borrow();
        let mut watch: Vec<u64> = Vec::new(); // alloc: a few sub-agents, a frame
        o.each_child(|c| {
            let id = c.id().0;
            let status = self.status_of(id);
            let start = c.try_cloned::<&model::Created>().map(|c| c.ms).filter(|&m| m > 0);
            let end = c.try_cloned::<&model::Ended>().map(|c| c.ms);
            let name = || c.try_cloned::<&model::Name>().map(|n| n.s.as_str().split_whitespace().collect::<Vec<_>>().join(" ")).unwrap_or_default();
            if self.run_of(id).is_some() {
                if status != "running" {
                    return;
                }
                let cmd = c.try_cloned::<&model::Name>().map(|n| n.s.as_str().to_owned()).unwrap_or_default();
                let took = start.map(|s| ran_for(now.saturating_sub(s))).unwrap_or_default();
                let mut pop = vec![PopLine::Head(super::short_cmd(&cmd)), PopLine::Meta(meta(&["Command", &running_for(&took)]))];
                if cmd.trim() != super::short_cmd(&cmd) {
                    pop.push(PopLine::Text(clip_lines(cmd.trim(), POP_LINES, POP_CHARS)));
                }
                chips.push(Chip { key: format!("r{id}"), state: "running", words: super::short_cmd(&cmd), took, action: format!("select:{id}"), pop });
                return;
            }
            if !c.has(model::Object::id()) {
                return;
            }
            // A sub-agent: up and at work, up and waiting for the person, or ended during this turn (done or failed).
            let code = c.try_cloned::<&model::ExitCode>().map(|x| x.code).filter(|&x| x != 0);
            let state = match status {
                "running" if c.has(model::Busy::id()) => "running",
                "running" => "waiting",
                _ if !working || end.map_or(true, |m| m < turn_from) => return,
                "killed" | "lost" => "failed",
                _ if code.is_some() => "failed",
                _ => "done",
            };
            let ran = start.map(|s| end.unwrap_or(now).saturating_sub(s));
            let took = if state == "running" { ran.map(ran_for).unwrap_or_default() } else { String::new() };
            let sid = c.try_cloned::<&model::Object>().map(|ob| ob.id);
            if let Some(sid) = sid.filter(|_| c.has(model::ChatMode::id())) {
                watch.push(sid);
            }
            let sub = sid.and_then(|sid| chats.get(&sid));
            let listed = c.try_cloned::<&model::AgentModel>().unwrap_or_default();
            let pop = agent_pop(&name(), state, sub, listed.s.as_str(), listed.effort.as_str(), ran, self.inline_cx());
            chips.push(Chip { key: format!("s{id}"), state, words: name(), took, action: format!("select:{id}"), pop });
        });
        drop(chats);
        for sid in watch {
            self.watch_chat(sid);
        }
        if chips.len() > ACTIVITY_MAX {
            let more = chips.len() - (ACTIVITY_MAX - 1);
            let rest: Vec<String> = chips.iter().skip(ACTIVITY_MAX - 1).map(|c| c.words.clone()).collect();
            chips.truncate(ACTIVITY_MAX - 1);
            let pop = rest.into_iter().map(PopLine::Text).collect();
            chips.push(Chip { key: "more".to_owned(), state: "more", words: format!("{more} more"), took: String::new(), action: String::new(), pop });
        }
        let air = if chips.is_empty() { 0.0 } else { crate::look::width(w, "chat_activity_air") };
        let pad = harness_native_ui_layout_api::Padding { l: 0.0, r: 0.0, t: 0.0, b: air };
        if strip.entity().try_cloned::<&harness_native_ui_layout_api::Padding>() != Some(pad) {
            strip.set(pad);
        }
        view::for_each(strip, "hn.ChatActivityItem", chips.iter().map(|c| (c.key.as_str(), c)), |v, c, _| {
            if let Some(i) = v.part("icon") {
                if c.state == "more" {
                    status_on(i, None);
                    i.icon(ACT_MORE);
                } else {
                    status_on(i, Some(c.state));
                }
            }
            if let Some(l) = v.part("words") {
                l.text(&c.words);
            }
            if let Some(l) = v.part("took") {
                l.text(&if c.took.is_empty() { String::new() } else { format!("\u{b7} {}", c.took) });
            }
            let a = Action { name: c.action.as_str().into() };
            if v.entity().try_cloned::<&Action>() != Some(a.clone()) {
                v.entity().set(a);
            }
        });
        if let Some(pop) = foot.part("activity_pop") {
            // The running turn's item in the transcript (its line's head, hn.StepLineLive) opens the turn's card: what it
            // is on, for how long, and the steps so far.
            let turn = working.then(|| turn_chip(t, now, self.home_dir.as_str()));
            let head = foot.entity().parent().and_then(|pane| View::of(pane).part("list")).and_then(|l| l.part("rows")).and_then(|rows| {
                let mut found = None;
                rows.entity().each_child(|c| {
                    if found.is_none() && c.name().starts_with("turn:") {
                        found = View::of(c).part("head").filter(|h| h.part("block").is_some());
                    }
                });
                found
            });
            fill_activity_pop(pop, strip, &chips, head.zip(turn.as_ref()));
        }
    }

    /// Attach chat `sid`'s events once, for a look only (its transcript then fills as a shown chat's does): a sub-agent
    /// whose chip shows over its parent's composer. A shot's recorded chat is fed instead.
    /// Asked while the transcripts are borrowed (the pane's fill), so it waits for the next fill ([`App::watch_chats`]).
    fn watch_chat(&self, sid: u64) {
        if self.external_session(sid).is_some() {
            return;
        }
        let mut w = self.watched.borrow_mut();
        if !w.0.contains(&sid) {
            w.0.insert(sid);
            w.1.push(sid);
        }
    }

    /// Attach the chats [`App::watch_chat`] asked for, before a pane's fill borrows the transcripts.
    fn watch_chats(&self) {
        let due = core::mem::take(&mut self.watched.borrow_mut().1);
        for sid in due {
            if self.external_session(sid).is_some() || self.link.attached(sid) || self.chats.borrow().contains_key(&sid) {
                continue;
            }
            match self.shot_feed.get(&sid) {
                Some(bytes) => self.feed_shot(&mut self.chats.borrow_mut(), sid, bytes),
                None => self.link.attach(sid, 80, 24, true),
            }
        }
    }

    /// The messages chat `e`'s person sent while its turn runs that the agent has not taken yet, over the composer (the
    /// foot's `queued` slot, hn.ChatQueued each), oldest first; they join the transcript as the agent takes them.
    fn fill_chat_queued(&self, foot: View<'_>, t: &Transcript) {
        let Some(slot) = foot.part("queued") else { return };
        let air = crate::look::width(self.world.world_ref(), "chat_activity_air");
        let pad = harness_native_ui_layout_api::Padding { l: 0.0, r: 0.0, t: 0.0, b: if t.queued.is_empty() { 0.0 } else { air } };
        if slot.entity().try_cloned::<&harness_native_ui_layout_api::Padding>() != Some(pad) {
            slot.set(pad);
        }
        let shown = t.queued.iter().filter_map(|&n| match t.items.get(n)? {
            Item::User { text, images } => {
                let words = match (text.trim().is_empty(), images.len()) {
                    (false, _) => text.trim().to_owned(),
                    (true, 1) => "1 picture".to_owned(),
                    (true, k) => format!("{k} pictures"),
                };
                Some((format!("q{n}"), words))
            }
            Item::Text { .. } | Item::Thinking { .. } | Item::Tool { .. } | Item::Note { .. } | Item::Error { .. } | Item::TurnEnd { .. } => None,
        });
        view::for_each(slot, "hn.ChatQueued", shown, |v, words, _| {
            if let Some(t) = v.part("bubble").and_then(|b| b.part("text")) {
                t.text(&words);
            }
        });
    }

    /// Chat pane `pv`'s aside card (its foot's `aside` slot, hn.ChatAside) while chat `sid` has one: the working ring
    /// and the question in a quiet note while it is asked, then the answer's words as the transcript draws them, or the
    /// error naming what failed; its close button closes it (`chat:aside_close:<sid>`).
    fn fill_chat_aside(&self, pv: View<'_>, sid: u64, st: &mut ChatState) {
        let Some(slot) = pv.part("foot").and_then(|f| f.part("aside")) else { return };
        let rows: Option<Vec<Row>> = st.aside.as_mut().map(|a| {
            a.pull();
            let mut rows = Vec::new(); // alloc: the card's few rows, this frame's
            match &a.answer {
                None => rows.push(Row::Note(a.asked.clone())),
                Some(Ok(words)) => blocks(words, false, &mut rows, self.inline_cx()),
                Some(Err(why)) => rows.push(Row::Error(why.clone())),
            }
            rows
        });
        let asking = st.aside.as_ref().is_some_and(|a| a.answer.is_none());
        view::for_each_of(slot, rows.is_some().then_some(("card", "hn.ChatAside", ())), |_, (), _| {});
        let (Some(rows), Some(plate)) = (rows, slot.part("card").and_then(|c| c.part("plate"))) else { return };
        if let Some(head) = plate.part("head") {
            if let Some(act) = head.part("act") {
                view::for_each_of(act, asking.then_some(("working", "hn.ChatAsideWorking", ())), |_, (), _| {});
            }
            if let Some(b) = head.part("close") {
                b.action(&format!("chat:aside_close:{sid}"));
                if let Some(icon) = b.part("icon") {
                    icon.icon(REMOVE_ICON);
                }
            }
        }
        let Some(body) = plate.part("body") else { return };
        let mut paint = self.paint.borrow_mut();
        let mut measure = |s: &str, style: &TextStyle, md: bool| paint.width(s, style, md);
        let keyed = rows.iter().enumerate().map(|(i, r)| (format!("r{i}"), r.prefab(), r));
        view::for_each_of(body, keyed, |v, r, _| fill_row(v, r, &RowCtx::nowhere(self.inline_cx()), &mut measure));
    }

    /// Once a frame's layout has settled: every chat pane whose transcript was laid out at a new width this frame (a cmd+S
    /// fold, a resize: its words re-wrapped live) holds its view still in this same frame. Stuck to the bottom, the bottom
    /// stays; scrolled up, the row at the top of the view keeps its share above the top (`view::lazy_anchor`), so the line
    /// being read stays put while its words re-wrap. Whether a scroll moved (the frame is laid out once more).
    pub(super) fn anchor_chats(&mut self) -> bool {
        let w = self.world.world_ref();
        let mut moved = false;
        for p in self.panes() {
            let Some(o) = model::shows(w, p) else { continue };
            if model::pane_kind(o) != model::PaneKind::Chat {
                continue;
            }
            let Some(sid) = self.session_of(o.id().0) else { continue };
            let Some(list) = View::of(w.entity_from_id(p)).part("list") else { continue };
            let Some(stack) = list.part("rows") else { continue };
            let Some(l) = list.entity().try_cloned::<&Laid>().filter(|l| l.h > 0.0) else { continue };
            let mut states = self.chat.borrow_mut();
            let Some(st) = states.get_mut(&sid) else { continue };
            let pad = stack.entity().try_cloned::<&harness_native_ui_layout_api::Padding>().unwrap_or_default();
            let Some(a) = view::lazy_anchor(stack, &mut st.heights, (st.y - pad.t).max(0.0)) else { continue };
            st.content += a.grew;
            let max = (st.content - l.h).max(0.0);
            let by = if st.stick { a.grew } else { a.shift };
            let y = (st.y + by).clamp(0.0, max);
            if (y - st.y).abs() <= 0.001 {
                continue;
            }
            // The follow keeps its distance to the end; the physics adopts the new place on its next step (`rev`).
            st.follow.shift(y - st.y);
            st.y = y;
            st.rev += 1;
            scroll_quietly(list.entity(), ScrollState { x: 0.0, y });
            moved = true;
        }
        moved
    }

    /// Step every chat pane's scroll a frame: stuck to the bottom while it is, kept still when rows above grew, the
    /// physics advanced.
    pub(super) fn step_chat_scroll(&mut self) {
        let w = self.world.world_ref();
        let mut moving = false;
        // The chats a pane shows this frame; one that no pane showed last frame comes back caught up.
        let shown: std::collections::BTreeSet<u64> = self
            .panes()
            .into_iter()
            .filter_map(|p| model::shows(w, p).filter(|o| model::pane_kind(*o) == model::PaneKind::Chat))
            .filter_map(|o| self.session_of(o.id().0))
            .collect();
        let mut back = HashSet::new();
        {
            let chats = self.chats.borrow();
            let mut states = self.chat.borrow_mut();
            for &sid in &shown {
                let st = states.entry(sid).or_insert_with(|| ChatState::new(self.alloc));
                if !st.on_screen {
                    if let Some(t) = chats.get(&sid) {
                        st.catch_up(t, &self.forms);
                    }
                    back.insert(sid);
                }
            }
            for (sid, st) in states.iter_mut() {
                st.on_screen = shown.contains(sid);
            }
        }
        for p in self.panes() {
            let Some(o) = model::shows(w, p) else { continue };
            if model::pane_kind(o) != model::PaneKind::Chat {
                continue;
            }
            let Some(sid) = self.session_of(o.id().0) else { continue };
            let Some(list) = View::of(w.entity_from_id(p)).part("list") else { continue };
            let Some(l) = list.entity().try_cloned::<&Laid>().filter(|l| l.h > 0.0) else { continue };
            let mut states = self.chat.borrow_mut();
            let st = states.entry(sid).or_insert_with(|| ChatState::new(self.alloc));
            let reshown = back.contains(&sid);
            // A drag or a page on the overlay scroller moved the list: that is the origin now, off the bottom.
            if let Some(s) = list.entity().try_cloned::<&ScrollState>().filter(|s| (s.y - st.y).abs() > 0.01) {
                if list.entity().try_cloned::<&ScrollerGrip>().is_some_and(|g| g.drag != 0 || g.page != 0) {
                    st.y = s.y;
                    st.stick = false;
                    st.rev += 1;
                }
            }
            let t = st.clock.elapsed().as_secs_f64();
            // A frame's step, capped so a pane first shown (or a stall) does not leap.
            let dt = crate::app::scalar(t - st.stepped).clamp(0.0, 0.1);
            st.stepped = t;
            if self.pace_chat(sid, st, dt) {
                moving = true;
            }
            let max = (st.content - l.h).max(0.0);
            let mut origin = st.y;
            let busy = st.engine.needs_frame();
            if st.stick && !busy {
                // Following the agent: the end glides in on a spring as rows grow under it (rows above it that changed
                // height moved it as far), instead of the view jumping a line at a time.
                st.follow.shift(st.shift);
                // While the log replays (a pane just opened) it lands on the end: the history was there, not written now.
                let replay = reshown || st.tried.is_some_and(|a| self.time - a < REPLAY_SECS);
                let far = if replay { 0.0 } else { crate::look::width(w, "chat_stream") };
                let (y, going) = st.follow.step(max, crate::look::tune(w, "chat_stream"), far, dt);
                if (y - st.y).abs() > 0.01 {
                    origin = y;
                    st.rev += 1;
                }
                moving |= going;
            } else if st.shift.abs() > 0.01 && !busy {
                origin = (st.y + st.shift).clamp(0.0, max);
                st.rev += 1;
            } else if st.y > max && !busy {
                origin = max;
                st.rev += 1;
            }
            st.shift = 0.0;
            st.engine.configure(sidebar::config(
                l.w,
                l.h,
                st.content,
                origin,
                st.rev,
                1.0 / f64::from(self.grid.scale.max(0.5)),
            ));
            st.engine.advance(t);
            let y = crate::app::scalar(st.engine.report().y);
            if st.engine.needs_frame() {
                moving = true;
            } else if !st.stick && y >= max - 2.0 {
                // Scrolled back to the bottom: it follows the agent again.
                st.stick = true;
            }
            st.y = y;
            if !st.stick || st.engine.needs_frame() {
                // The reader's scroll has it: a follow begins where they leave it.
                st.follow = Follow::at(y);
            }
            if list.entity().try_cloned::<&ScrollState>().map_or(true, |s| (s.y - y).abs() > 0.001) {
                // Following the agent at the bottom moves it quietly; a scroll of the reader's shows the scroller.
                if st.stick && !st.engine.needs_frame() {
                    scroll_quietly(list.entity(), ScrollState { x: 0.0, y });
                } else {
                    list.entity().set(ScrollState { x: 0.0, y });
                }
            }
        }
        moving |= self.step_chat_inputs();
        if moving {
            self.poke();
        }
        // Visible caret animation is owned by the renderer's shared caret primitive, including overlays and rename fields.
        // A cell's controls: its field's typing, a dragged slider, an open select.
        self.step_genui();
        // A press off the picker's open menu closes it.
        self.step_chat_pick();
        self.step_genui_common();
    }

    /// Step session `sid`'s text blocks' pace a frame `dt` seconds long: each shows as far as it can without changing
    /// ([`settled_len`]), reached at its pace (hn.Theme.chat_stream's `Pace`), so a burst of words reads in evenly instead
    /// of landing as a paragraph in one frame. A block first seen just after an attach is the log replayed: whole at once.
    /// Whether one still has words to show (another frame is wanted).
    fn pace_chat(&self, sid: u64, st: &mut ChatState, dt: f32) -> bool {
        let pace = crate::look::pace(self.world.world_ref(), "chat_stream");
        let chats = self.chats.borrow();
        let Some(t) = chats.get(&sid) else { return false };
        let replay = st.tried.is_some_and(|a| self.time - a < REPLAY_SECS);
        let mut behind = false;
        for item in &t.items {
            let Item::Text { block, text, done } = item else { continue };
            let block = block.as_str();
            let have = settled_len(text, *done, &self.forms);
            if !st.stream.contains_key(block) {
                let s = Stream { paced: Paced::at(if replay { have } else { 0 }), live: !replay };
                st.stream.insert(block.to_owned(), s); // alloc: one entry per text block, kept with the pane
            }
            let Some(s) = st.stream.get_mut(block) else { continue };
            let k = s.paced.step(have, pace, dt);
            behind |= !s.paced.caught_up(have);
            if k >= text.len() {
                st.cut.remove(block);
            } else if let Some(c) = st.cut.get_mut(block) {
                *c = k;
            } else {
                st.cut.insert(block.to_owned(), k); // alloc: one key per block still streaming
            }
        }
        behind
    }

    /// Step every chat pane's composer scroll a frame (harness_native_ui_view::field): its caret's line from the last
    /// layout kept in view, a wheel's physics advanced. Whether one still moves.
    fn step_chat_inputs(&self) -> bool {
        let w = self.world.world_ref();
        let points_per_pixel = 1.0 / f64::from(self.grid.scale.max(0.5));
        let mut moving = false;
        for p in self.panes() {
            let Some(o) = model::shows(w, p) else { continue };
            if model::pane_kind(o) != model::PaneKind::Chat {
                continue;
            }
            let Some(sid) = self.session_of(o.id().0) else { continue };
            let Some(area) = composer_area(View::of(w.entity_from_id(p))) else {
                continue;
            };
            let caret =
                input_text(w, p).and_then(|t| words_caret(&mut self.paint.borrow_mut(), t.entity())).map(|[_, y, _, h]| [y, y + h]);
            let mut states = self.chat.borrow_mut();
            moving |= states.entry(sid).or_insert_with(|| ChatState::new(self.alloc)).input_scroll.step(area.entity(), caret, points_per_pixel);
        }
        moving
    }

    /// A scroll over a chat pane's composer while its words outgrow it scrolls them (its FieldScroll's physics); else
    /// over its transcript, the transcript's physics take it (scrolling up lets go of the bottom). Whether it was over
    /// either.
    pub(super) fn chat_wheel(&mut self, ev: &sidebar::Wheel, z: f32) -> bool {
        let w = self.world.world_ref();
        let (x, y) = (self.pointer.x, self.pointer.y);
        let k = if ev.precise { 1.0 / z } else { 1.0 };
        let input = self.panes().into_iter().find_map(|p| {
            let o = model::shows(w, p)?;
            if model::pane_kind(o) != model::PaneKind::Chat {
                return None;
            }
            let area = composer_area(View::of(w.entity_from_id(p)))?;
            area.entity().try_cloned::<&Laid>()?.contains(x, y).then_some(())?;
            Some((self.session_of(o.id().0)?, area.entity()))
        });
        if let Some((sid, area)) = input {
            let took = self.chat.borrow_mut().entry(sid).or_insert_with(|| ChatState::new(self.alloc)).input_scroll.wheel(
                area,
                [ev.dx * k, ev.dy * k],
                ev.precise,
                ev.phase,
                ev.momentum,
            );
            if took {
                self.poke();
                return true;
            }
        }
        let Some((sid, _)) = self.panes().into_iter().find_map(|p| {
            let o = model::shows(w, p)?;
            if model::pane_kind(o) != model::PaneKind::Chat {
                return None;
            }
            let l = View::of(w.entity_from_id(p)).part("list")?.entity().try_cloned::<&Laid>()?;
            l.contains(x, y).then(|| (self.session_of(o.id().0), l)).and_then(|(s, l)| s.map(|s| (s, l)))
        }) else {
            return false;
        };
        let mut states = self.chat.borrow_mut();
        let st = states.entry(sid).or_insert_with(|| ChatState::new(self.alloc));
        let t = st.clock.elapsed().as_secs_f64();
        st.engine.wheel(
            Input {
                delta: Vec2::new(f64::from(ev.dx * k), f64::from(ev.dy * k)),
                precise: ev.precise,
                direct: Phase::from_ns(ev.phase),
                momentum: Phase::from_ns(ev.momentum),
                timestamp: t,
            },
            t,
        );
        if ev.dy > 0.0 {
            st.stick = false;
        }
        drop(states);
        self.poke();
        true
    }

    /// Open or fold a tool call's, a run's or thinking's row, a card's code (`block#code`) or a value (`block#v…`): the other way from how it
    /// shows now, kept by its key as more calls stream in.
    pub(super) fn chat_toggle(&mut self, block: &str) {
        let Some((_, _, sid)) = self.focused_chat().or_else(|| self.any_chat_with(block)) else { return };
        let mut states = self.chat.borrow_mut();
        let st = states.entry(sid).or_insert_with(|| ChatState::new(self.alloc));
        let open = is_open(&st.fold, block);
        st.fold.insert(block.to_owned(), !open);
        drop(states);
        self.poke();
    }

    /// A finished turn's steps button (`{sid}:{turn key}`): show its steps under its message, or fold them again. It names
    /// its chat, so it works in a pane that does not have the keyboard.
    pub(super) fn chat_turn_toggle(&mut self, rest: &str) {
        let Some((sid, key)) = rest.split_once(':').and_then(|(s, k)| Some((s.parse::<u64>().ok()?, k))) else { return };
        let mut states = self.chat.borrow_mut();
        let st = states.entry(sid).or_insert_with(|| ChatState::new(self.alloc));
        let open = is_open(&st.fold, key);
        st.fold.insert(key.to_owned(), !open);
        drop(states);
        self.poke();
    }

    fn any_chat_with(&self, block: &str) -> Option<(u64, u64, u64)> {
        // A card's code (`block#code`) and a value (`block#v…`) belong to their call's block.
        let block = block.split('#').next().unwrap_or(block);
        let block = block.strip_prefix("run:").unwrap_or(block);
        let chats = self.chats.borrow();
        let sid = chats.iter().filter(|(_, t)| t.items.iter().any(|i| matches!(i, Item::Tool { block: b, .. } | Item::Thinking { block: b, .. } if b == block))).map(|(sid, _)| sid).min()?;
        Some((0, 0, *sid))
    }

    /// Run `f` on the focused chat's draft; true when there is one.
    fn with_draft(&mut self, f: impl FnOnce(&mut Draft)) -> bool {
        if self.palette_editing() { return self.palette_draft(f); }
        // A name being renamed takes them first (chat/rename.rs), then a cell's field that has the keys, then the input.
        if self.renaming() {
            return self.rename_draft(f);
        }
        // The start page's field, or a lesson's (src/app/learn.rs).
        if self.learn_editing() {
            return self.learn_draft(f);
        }
        if self.focused_chat().is_some_and(|(_, _, sid)| self.external_session(sid).is_some()) {
            return true;
        }
        if self.genui_editing() {
            return self.genui_draft(f);
        }
        let Some((_, _, sid)) = self.focused_chat() else { return false };
        if self.external_session(sid).is_some() {
            return true;
        }
        f(&mut self.chat.borrow_mut().entry(sid).or_insert_with(|| ChatState::new(self.alloc)).draft);
        self.poke();
        true
    }

    /// Send chat `sid`'s draft (Return) with the pictures pasted into it, the draft emptied; nothing while it holds only
    /// blanks and no picture. A draft that starts with a space is asked aside instead ([`App::chat_ask_aside`]).
    pub(in crate::app) fn chat_send_draft(&mut self, sid: u64) {
        if self.external_session(sid).is_some() {
            return;
        }
        if self.chat.borrow().get(&sid).is_some_and(|st| is_aside(&st.draft)) {
            return self.chat_ask_aside(sid);
        }
        // A chat's first message asking to understand something ("explain bloom filters") is not answered with a wall
        // of words: it becomes a lesson (short steps, questions, what is missed coming back), and the draft is spent on
        // that. Later in a chat, the conversation is the agent's (its Quiz me button makes one a lesson).
        let topic = if self.sent(sid) {
            None
        } else {
            self.chat.borrow().get(&sid).filter(|st| st.images.is_empty()).and_then(|st| match harness_learn::intent::of(&st.draft.text) {
                // The topic borrows the draft inside the `Ref` this statement drops, and the draft
                // is spent below: owned here.
                harness_learn::Intent::Learn { topic } => Some(topic.to_owned()),
                harness_learn::Intent::Do => None,
            })
        };
        if let Some(topic) = topic {
            if let Some(st) = self.chat.borrow_mut().get_mut(&sid) {
                st.draft.take_wire();
            }
            return self.learn_teach(&topic);
        }
        let (text, images) = {
            let mut states = self.chat.borrow_mut();
            let Some(st) = states.get_mut(&sid) else { return };
            let d = &mut st.draft;
            if d.text.trim().is_empty() && st.images.is_empty() {
                return;
            }
            let text = d.take_wire().trim_end().to_owned();
            crate::audio::cue("send");
            st.stick = true;
            (text, core::mem::take(&mut st.images))
        };
        self.link.chat_send(sid, &text, images);
        self.poke();
    }

    /// Ask chat `sid`'s draft (an aside: it starts with a space) of a fork of its conversation, trimmed, the draft
    /// emptied and its card over the composer asking; the pictures pasted into the draft stay for the next message (an
    /// aside takes none). Nothing while the draft holds only blanks.
    fn chat_ask_aside(&mut self, sid: u64) {
        if self.external_session(sid).is_some() {
            return;
        }
        let (text, slot) = {
            let mut states = self.chat.borrow_mut();
            let Some(st) = states.get_mut(&sid) else { return };
            let d = &mut st.draft;
            if d.text.trim().is_empty() {
                return;
            }
            let text = d.take_wire().trim().to_owned();
            let slot: Arc<std::sync::Mutex<Option<AsideAnswer>>> = Arc::default();
            st.aside = Some(Aside { asked: text.clone(), slot: Arc::clone(&slot), answer: None });
            (text, slot)
        };
        self.link.chat_aside(sid, &text, move |a| *slot.lock().unwrap_or_else(std::sync::PoisonError::into_inner) = Some(a));
        self.poke();
    }

    /// Escape in the focused chat: its aside's card closed, if one shows. Whether one did.
    fn chat_aside_close(&mut self) -> bool {
        let Some((_, _, sid)) = self.focused_chat() else { return false };
        let closed = self.chat.borrow_mut().get_mut(&sid).is_some_and(|st| st.aside.take().is_some());
        if closed {
            self.poke();
        }
        closed
    }

    /// The focused chat's draft, an aside, made an ordinary message ([`Draft::leave_aside`]); with `at_start`, only
    /// while its caret is before the space with nothing selected. Whether it was.
    fn chat_leave_aside(&mut self, at_start: bool) -> bool {
        let Some((_, _, sid)) = self.focused_chat() else { return false };
        let left = self.chat.borrow_mut().get_mut(&sid).is_some_and(|st| {
            let d = &mut st.draft;
            d.marked.is_none() && (!at_start || (d.caret == 0 && d.anchor == 0)) && d.leave_aside()
        });
        if left {
            self.poke();
        }
        left
    }

    /// An aside card's close button (`chat:aside_close:<sid>`): chat `sid`'s aside closed.
    pub(in crate::app) fn chat_aside_dismiss(&mut self, rest: &str) {
        let Ok(sid) = rest.parse::<u64>() else {
            eprintln!("harness-native: chat:aside_close:{rest} names no session");
            return;
        };
        if let Some(st) = self.chat.borrow_mut().get_mut(&sid) {
            st.aside = None;
        }
        self.poke();
    }

    /// An `act.Edit` on the focused chat's input (scene/20-keys.flecs ctx.Chat).
    pub(super) fn chat_edit(&mut self, op: &str) {
        if self.palette_editing() { return self.palette_edit(op); }
        // A name being renamed has the keys before anything in the pane (chat/rename.rs).
        if self.renaming() {
            return self.rename_edit(op);
        }
        if self.learn_editing() {
            return self.learn_edit(op);
        }
        if self.focused_chat().is_some_and(|(_, _, sid)| self.external_session(sid).is_some()) {
            // Its text remains selectable and copyable; there is no agent or draft here to edit or interrupt.
            return;
        }
        if self.genui_editing() {
            return self.genui_edit(op);
        }
        if op == "pick_model" || op == "effort_next" {
            return self.chat_pick_key(op);
        }
        // An open `@` mention menu takes the arrows, Tab, Return and Escape (chat/mention.rs).
        if self.chat_mention_key(op) {
            return;
        }
        // An open picker menu takes the arrows and Return (chat/pick.rs).
        if let Some((_, _, sid)) = self.focused_chat() {
            if self.chat_pick_nav(sid, op) {
                return;
            }
        }
        // Escape closes the picker's menu, what a cell floats over the transcript (a popover, a menu, a dialog), and an
        // aside's card, before it interrupts.
        if op == "interrupt" && (self.chat_pick_close() || self.genui_escape() || self.chat_aside_close() || self.chat_ctx_close()) {
            return;
        }
        // Then Escape leaves an aside being written, and so does Backspace with the caret before its space, where there
        // is nothing to erase and the space, unseen while the hint shows, could not be found: the draft is an ordinary
        // message again.
        if matches!(op, "interrupt" | "backspace") && !self.renaming() && !self.genui_editing() && self.chat_leave_aside(op == "backspace") {
            return;
        }
        let Some((_, _, sid)) = self.focused_chat() else { return };
        self.tree_focus = false;
        let (select, name) = match op.strip_prefix("select_") {
            Some(n) => (true, n),
            None => (false, op),
        };
        if let Some(m) = Move::named(name) {
            if let Some(to) = self.chat_target(m) {
                self.with_draft(|d| d.go(m, to, select));
            }
            return;
        }
        if let Some(m) = Move::erasing(op) {
            if let Some(to) = self.chat_target(m) {
                self.with_draft(|d| d.erase(to));
            }
            return;
        }
        match op {
            "newline" => _ = self.with_draft(|d| d.insert("\n")),
            // Tab with no mention menu open types a tab, as before it was bound.
            "complete" => _ = self.with_draft(|d| d.insert("\t")),
            // Return, or Command-Return (which submits a cell's TextArea).
            "send" | "submit" => self.chat_send_draft(sid),
            "interrupt" => {
                let busy = self.chats.borrow().get(&sid).is_some_and(|t| t.busy);
                if busy {
                    self.link.chat_interrupt(sid);
                } else {
                    self.with_draft(|d| d.anchor = d.caret);
                    if let Some(st) = self.chat.borrow_mut().get_mut(&sid) {
                        st.sel = None;
                    }
                }
            }
            _ => eprintln!("harness-native: keys: act.Edit has no edit {op:?}"),
        }
        self.poke();
    }

    /// Write every chat draft that changed since it was last written to native.json (`drafts`, by session; an empty one
    /// leaves it), in one write: the window calls this as it goes idle, so a pause in typing keeps the draft across a
    /// quit without a write per key.
    pub(crate) fn flush_drafts(&self) {
        let mut states = self.chat.borrow_mut();
        let changed: Vec<(u64, String, Vec<String>, (String, Vec<(usize, String)>))> = states
            .iter()
            .filter(|(sid, _)| self.external_session(**sid).is_none())
            .filter(|(_, st)| st.draft_read && (st.draft.text.as_str(), st.images.as_slice()) != (st.draft_saved.0.as_str(), st.draft_saved.1.as_slice()))
            .map(|(sid, st)| (*sid, st.draft.text.clone(), st.images.clone(), st.draft.wire()))
            .collect();
        if changed.is_empty() {
            return;
        }
        let a = self.shared;
        let mut drafts = crate::prefs::object("drafts", a);
        for (sid, text, images, (wire, mentions)) in changed {
            let key = format!("s{sid}");
            if text.trim().is_empty() && images.is_empty() {
                drop(drafts.remove(&key));
            } else {
                // Each mention a pair `[at, path]`, as serde_json wrote a `(usize, String)`.
                let mut pairs = blaze_own::Vec::with_capacity_in(mentions.len().min(256), a);
                for (at, path) in &mentions {
                    pairs.push(blaze_data::value!(in a; [at, path]));
                }
                let v = blaze_data::value!(in a; {"text": wire, "images": images, "mentions": crate::proto::Value::List(pairs)});
                drafts.insert(crate::proto::text(&key, a), v);
            }
            if let Some(st) = states.get_mut(&sid) {
                st.draft_saved = (text, images);
            }
        }
        crate::prefs::set("drafts", crate::proto::Value::Map(drafts), a);
    }

    /// Pictures pasted into the focused chat's message (absolute paths of PNG or JPEG files this app can show): shown over
    /// its words and sent with it. Whether a chat took them (false while a name or a cell's field has the keys, or the
    /// palette is open, or no chat has them, or one of them is not such a picture).
    pub(in crate::app) fn chat_attach(&mut self, paths: &[String]) -> bool {
        if self.palette.is_some() || self.renaming() || self.genui_editing() || paths.is_empty() {
            return false;
        }
        let Some((_, _, sid)) = self.focused_chat() else { return false };
        if self.external_session(sid).is_some() {
            return false;
        }
        let sizes: Vec<_> = paths.iter().map(|p| mention::image_size(p)).collect();
        if sizes.iter().any(Option::is_none) {
            return false;
        }
        let mut states = self.chat.borrow_mut();
        let st = states.entry(sid).or_insert_with(|| ChatState::new(self.alloc));
        for (p, wh) in paths.iter().zip(sizes) {
            st.sizes.insert(p.clone(), wh);
            if !st.images.contains(p) {
                st.images.push(p.clone());
            }
        }
        st.reading = false;
        drop(states);
        self.poke();
        true
    }

    /// A press on the context meter (`chat:ctx:<sid>`): its popover opens to the whole account, or closes again.
    pub(in crate::app) fn chat_ctx_toggle(&mut self, rest: &str) {
        let Ok(sid) = rest.parse::<u64>() else {
            eprintln!("harness-native: chat:ctx:{rest} names no session");
            return;
        };
        // Loading this chat's normal view fetches its detailed breakdown; all other rows use small summaries.
        if let Some(entity) = self.entity_of(sid) { self.select(Some(entity)); self.tree_focus = false; }
        let mut states = self.chat.borrow_mut();
        let was = states.get(&sid).is_some_and(|st| st.ctx_open);
        for st in states.values_mut() { st.ctx_open = false; }
        states.entry(sid).or_insert_with(|| ChatState::new(self.alloc)).ctx_open = !was;
        drop(states);
        self.poke();
    }

    /// Escape or a device collapse closes every pinned inline context card, including another row's.
    pub(in crate::app) fn chat_ctx_close(&mut self) -> bool {
        let mut closed = false;
        for st in self.chat.borrow_mut().values_mut() { closed |= core::mem::take(&mut st.ctx_open); }
        if closed { self.poke(); }
        closed
    }

    /// A pasted picture's remove button (`chat:unattach:<sid>:<i>`): picture `i` out of chat `sid`'s message.
    pub(in crate::app) fn chat_unattach(&mut self, rest: &str) {
        let Some((sid, i)) = rest.split_once(':').and_then(|(s, i)| Some((s.parse::<u64>().ok()?, i.parse::<usize>().ok()?))) else {
            eprintln!("harness-native: chat:unattach:{rest} names no session and picture");
            return;
        };
        if let Some(st) = self.chat.borrow_mut().get_mut(&sid) {
            if i < st.images.len() {
                st.images.remove(i);
            }
        }
        self.poke();
    }

    /// Text typed (a key no binding took), committed by an input method or pasted, into the focused chat's input.
    /// Whether a chat took it.
    pub(super) fn chat_type(&mut self, text: &str) -> bool {
        if self.palette_editing() { self.palette_type(text); return true; }
        if self.focused_chat().is_some_and(|(_, _, sid)| self.external_session(sid).is_some()) {
            return true;
        }
        // An open searchable menu (the models') has the keys: what is typed filters it.
        if let Some((_, _, sid)) = self.focused_chat() {
            if self.chat_pick_type(sid, harness_native_ui_view::search::Edit::Type(text)) {
                return true;
            }
        }
        // A pasteboard's line ends (CRLF from Windows text, a lone CR from old Mac text) as the input's newlines.
        let text = text.replace("\r\n", "\n").replace('\r', "\n");
        let typed: String = text.chars().filter(|c| *c == '\n' || *c == '\t' || (!c.is_control() && !('\u{F700}'..='\u{F8FF}').contains(c))).collect();
        if let Some((_, _, sid)) = self.focused_chat() {
            if let Some(st) = self.chat.borrow_mut().get_mut(&sid) {
                st.reading = false;
            }
        }
        self.with_draft(|d| {
            d.marked = None;
            if !typed.is_empty() {
                d.insert(&typed);
            }
        })
    }

    /// Command-X in the focused chat: its input's selection taken out, for the pasteboard (None: nothing selected there;
    /// the transcript is read-only, so a selection in it is not cut).
    pub(super) fn chat_cut(&mut self) -> Option<String> {
        let mut cut = String::new();
        self.with_draft(|d| {
            cut = d.picked();
            if !cut.is_empty() {
                d.insert("");
            }
        });
        (!cut.is_empty()).then_some(cut)
    }

    /// An input method's marked text on the focused chat's input. Whether a chat took it.
    pub(super) fn chat_set_marked(&mut self, text: Option<&str>) -> bool {
        self.with_draft(|d| d.marked = text.filter(|s| !s.is_empty()).map(str::to_owned))
    }

    pub(super) fn chat_marked(&self) -> Option<Option<String>> {
        if self.palette_editing() { return Some(self.palette.as_ref().and_then(|p| p.query.marked.clone())); }
        if let Some(r) = &self.rename {
            return Some(r.marked());
        }
        if let Some(m) = self.learn_marked() {
            return Some(m);
        }
        if self.focused_chat().is_some_and(|(_, _, sid)| self.external_session(sid).is_some()) {
            return Some(None);
        }
        if let Some(m) = self.genui_marked() {
            return Some(m);
        }
        let (_, _, sid) = self.focused_chat()?;
        if self.external_session(sid).is_some() {
            return Some(None);
        }
        Some(self.chat.borrow().get(&sid).and_then(|s| s.draft.marked.clone()))
    }

    /// What the focused chat has selected, for Command-C: its transcript's selection (a row taken whole as markdown),
    /// else its input's.
    pub(super) fn chat_copy(&self) -> Option<Option<(String, Copied)>> {
        if self.palette_editing() { return self.palette_copy(); }
        if let Some(c) = self.rename_copy() {
            return Some(c);
        }
        if let Some(c) = self.learn_copy() {
            return Some(c);
        }
        if !self.focused_chat().is_some_and(|(_, _, sid)| self.external_session(sid).is_some()) {
            if let Some((text, node)) = self.genui_copy() {
                return Some((!text.is_empty()).then_some((text, Copied::Field(node))));
            }
        }
        let (_, _, sid) = self.focused_chat()?;
        let states = self.chat.borrow();
        let Some(st) = states.get(&sid) else { return Some(None) };
        if let Some((a, b)) = st.sel.filter(|(a, b)| a != b) {
            let chats = self.chats.borrow();
            let empty = Transcript::new_in(self.wire_alloc());
            let rows = rows(chats.get(&sid).unwrap_or(&empty), Shows::of(st, self.steps_all, self.inline_cx()));
            let text = transcript_text(&rows, a.min(b), a.max(b), self.inline_cx());
            return Some((!text.is_empty()).then_some((text, Copied::Transcript)));
        }
        let picked = st.draft.picked();
        if !picked.is_empty() {
            return Some(Some((picked, Copied::Input)));
        }
        // A table row: the one under the pointer, else the first one opened, as a markdown table of its header and it.
        let chats = self.chats.borrow();
        let empty = Transcript::new_in(self.wire_alloc());
        let rows = rows(chats.get(&sid).unwrap_or(&empty), Shows::of(st, self.steps_all, self.inline_cx()));
        let at = |key: &str, r: usize| {
            let t = rows.iter().find(|(k, _)| k == key).and_then(|(_, row)| row_table(row))?;
            (r < t.rows.len()).then(|| (t.row_markdown(r), Copied::TableRow(key.to_owned(), r)))
        };
        if let Some((key, r)) = self.hovered_table_row() {
            if let Some(copied) = at(&key, r) {
                return Some(Some(copied));
            }
        }
        Some(rows.iter().find_map(|(k, _)| st.rows_open.get(k).and_then(|&r| at(k, r))))
    }

    /// Pulse what a copy in the focused chat took (`what`, from [`Self::chat_copy`]): the transcript's selected words, the
    /// input's, or a table's row. Each gets a fresh `CopyFlash` of the selection's CopyLook.
    pub(super) fn chat_flash(&self, what: &Copied) {
        let pane = self.focused_chat().map(|c| c.0);
        if pane.is_none() && !matches!(what, Copied::Field(_)) {
            return;
        }
        let w = self.world.world_ref();
        let list = pane.and_then(|p| View::of(w.entity_from_id(p)).part("list")).and_then(|l| l.part("rows"));
        let mut hit: Vec<u64> = Vec::new(); // alloc: the few nodes one copy pulses
        match what {
            Copied::Input => hit.extend(pane.and_then(|p| input_text(w, p)).map(|t| t.id())),
            Copied::Field(node) => hit.push(*node),
            Copied::Transcript => {
                if let Some(list) = list {
                    let root = list.id();
                    w.new_query::<&TextEdit>().each_entity(|e, te| {
                        if te.anchor != te.caret && core::iter::successors(e.parent(), |n| n.parent()).take(32).any(|n| n.id().0 == root) {
                            hit.push(e.id().0);
                        }
                    });
                }
            }
            Copied::TableRow(key, r) => {
                if let Some(row) = list.and_then(|l| l.part(key)) {
                    hit.extend(view::table::row_node(row.entity(), *r).map(|n| n.id().0));
                }
            }
        }
        if hit.is_empty() {
            return;
        }
        crate::audio::cue("copy");
        let pulse = CopyFlash { whole: matches!(what, Copied::TableRow(..)), ..harness_native_render::select::Look::of(w).kick() };
        for id in hit {
            w.entity_from_id(id).set(pulse);
        }
    }

    /// The transcript row (its key) and table row under the pointer, when it is over a table in a chat.
    fn hovered_table_row(&self) -> Option<(String, usize)> {
        let w = self.world.world_ref();
        let t = w.entity_named(APP).target(Hovered::id(), 0)?;
        let (table, r) = view::table::row_under(t)?;
        let row = core::iter::successors(Some(table), |n| n.parent())
            .take(8)
            .find(|n| n.parent().is_some_and(|p| p.name() == "rows" && p.parent().is_some_and(|l| l.name() == "list")))?;
        Some((row.name().to_string(), r))
    }

    /// A press on a table row in a chat (`{sid}:{key}:{row}`): open it below as a record, or close it when it is open.
    pub(super) fn chat_row_toggle(&mut self, rest: &str) {
        let Some((head, r)) = rest.rsplit_once(':') else { return };
        let Some((sid, key)) = head.split_once(':') else { return };
        let (Ok(sid), Ok(r)) = (sid.parse::<u64>(), r.parse::<usize>()) else { return };
        let mut states = self.chat.borrow_mut();
        let open = &mut states.entry(sid).or_insert_with(|| ChatState::new(self.alloc)).rows_open;
        if open.get(key) == Some(&r) {
            open.remove(key);
        } else {
            open.insert(key.to_owned(), r);
        }
        drop(states);
        self.poke();
    }

    /// A sideways scroll over a table: it takes it while its columns overhang its room. Whether one did.
    pub(super) fn table_wheel(&mut self, ev: &sidebar::Wheel, z: f32) -> bool {
        if ev.dx.abs() <= ev.dy.abs() {
            return false;
        }
        let w = self.world.world_ref();
        let Some(t) = w.entity_named(APP).target(Hovered::id(), 0) else { return false };
        let dx = if ev.precise { ev.dx / z } else { ev.dx * 12.0 };
        if view::table::scroll_sideways(t, -dx) {
            self.poke();
            return true;
        }
        false
    }

    /// Command-A in the focused chat: the whole transcript after a press in it, else the input's draft. Whether a chat
    /// took it.
    pub(super) fn chat_select_all(&mut self) -> bool {
        if self.palette_editing() { return self.palette_draft(|d| (d.anchor, d.caret) = (0, d.text.len())); }
        if self.renaming() || self.learn_editing() {
            return self.with_draft(|d| (d.anchor, d.caret) = (0, d.text.len()));
        }
        let Some((_, _, sid)) = self.focused_chat() else { return false };
        let n = self.chat_rows(sid).len();
        let reading = self.chat.borrow().get(&sid).is_some_and(|st| st.reading);
        if reading {
            let mut states = self.chat.borrow_mut();
            let st = states.entry(sid).or_insert_with(|| ChatState::new(self.alloc));
            st.sel = (n > 0).then_some((Spot { row: 0, part: 0, at: 0 }, Spot { row: n, part: 0, at: 0 }));
            st.draft.anchor = st.draft.caret;
            drop(states);
            self.poke();
            return true;
        }
        self.with_draft(|d| {
            d.anchor = 0;
            d.caret = d.text.len();
        })
    }

    /// The focused chat's input laid out as drawn, where it is, and its session.
    fn input_layout(&mut self) -> Option<(Rc<Layout>, Laid, u64, u64)> {
        let (p, _, sid) = self.focused_chat()?;
        let w = self.world.world_ref();
        let txt = input_text(w, p)?;
        let (lay, laid) = words_layout(&mut self.paint.borrow_mut(), txt.entity())?;
        Some((lay, laid, p, sid))
    }

    /// Where `m` takes the focused chat's caret (a byte offset of its draft): along the source, or along the input's
    /// lines as they wrap (up and down keep their column's x, a line's start and end are the wrapped line's). None
    /// while there is no input laid out, or an input method holds marked text.
    fn chat_target(&mut self, m: Move) -> Option<usize> {
        let (_, _, sid) = self.focused_chat()?;
        let along = self.chat.borrow().get(&sid).map_or(Some(0), |st| st.draft.target(m));
        if along.is_some() {
            return along;
        }
        let (lay, _, _, sid) = self.input_layout()?;
        let mut states = self.chat.borrow_mut();
        along_lines(&mut states.entry(sid).or_insert_with(|| ChatState::new(self.alloc)).draft, &lay, m)
    }

    /// Where the focused chat's caret is (window points, zoomed), for the input method's candidate window: the start of
    /// the marked text, else the caret ([`words_caret`]): a cell's field's while it has the keys, else the input's.
    pub(super) fn chat_caret_rect(&mut self) -> Option<Option<[f32; 4]>> {
        if self.palette_editing() {
            let z = self.zoom();
            let caret = self.palette_text().and_then(|t| words_caret(&mut self.paint.borrow_mut(), t.entity()));
            return Some(caret.map(|r| r.map(|v| v * z)));
        }
        let z = self.zoom();
        let zoomed = |r: Option<[f32; 4]>| r.map(|r| r.map(|v| v * z));
        if let Some(node) = self.rename.as_ref().and_then(|r| self.rename_node(r.obj)) {
            let w = self.world.world_ref();
            return Some(zoomed(words_caret(&mut self.paint.borrow_mut(), w.entity_from_id(node))));
        }
        if let Some(r) = self.genui_caret() {
            return Some(zoomed(r));
        }
        let (p, ..) = self.focused_chat()?;
        let w = self.world.world_ref();
        let Some(t) = input_text(w, p) else { return Some(None) };
        Some(zoomed(words_caret(&mut self.paint.borrow_mut(), t.entity())))
    }

    /// The byte of the focused chat's draft nearest window point `(x, y)` on its input.
    fn input_index(&mut self, x: f32, y: f32) -> Option<usize> {
        let (lay, l, _, sid) = self.input_layout()?;
        let u = lay.index_at(x - l.x, y - l.y);
        self.chat.borrow().get(&sid).map(|st| byte_of(&st.draft.text, u))
    }

    /// The transcript place of chat pane `p` nearest window point `(x, y)`: in the words under it, else the start of the
    /// next words below, else the end of the last. None when no words are in view.
    fn transcript_spot(&mut self, p: u64, rows: &[(String, Row)], x: f32, y: f32) -> Option<Spot> {
        let w = self.world.world_ref();
        let stack = View::of(w.entity_from_id(p)).part("list")?.part("rows")?;
        let keys: HashMap<&str, usize> = rows.iter().enumerate().map(|(i, (k, _))| (k.as_str(), i)).collect();
        let mut found: Vec<(usize, View<'_>)> = Vec::new();
        stack.entity().each_child(|c| {
            if let Some(&i) = keys.get(c.name().as_str()) {
                found.push((i, View::of(c)));
            }
        });
        found.sort_by_key(|(i, _)| *i);
        let mut last = None;
        for (i, row) in found {
            let (_, content) = rows.get(i)?;
            if atomic(content, self.inline_cx()) {
                let Some(l) = row.entity().try_cloned::<&Laid>() else { continue };
                if y < l.y + l.h {
                    return Some(Spot { row: i, part: 0, at: usize::from(y >= l.y + l.h * 0.5) });
                }
                last = Some(Spot { row: i, part: 0, at: 1 });
                continue;
            }
            // The row's words that are drawn: which they are, their node, where it is and how long they are.
            let parts: Vec<(usize, View<'_>, Laid, usize)> = texts(content, self.inline_cx())
                .iter()
                .enumerate()
                .filter_map(|(k, t)| {
                    let node = t.node(row)?;
                    let l = node.entity().try_cloned::<&Laid>()?;
                    Some((k, node, l, units(&shown(&t.src, t.md, self.inline_cx()))))
                })
                .collect(); // alloc: one row's words, for this press or move
            // Words side by side (a table's cells, a list item's mark and text): of those on the pointer's line, the ones
            // under it, else the nearest across.
            let on_line = parts.iter().filter(|p| p.2.y <= y && y < p.2.y + p.2.h).min_by(|a, b| across(&a.2, x).total_cmp(&across(&b.2, x)));
            if let Some(&(k, node, ..)) = on_line {
                let (lay, l) = words_layout(&mut self.paint.borrow_mut(), node.entity())?;
                return Some(Spot { row: i, part: k, at: lay.index_at(x - l.x, y - l.y) });
            }
            for &(k, _, l, n) in &parts {
                if y < l.y {
                    return Some(Spot { row: i, part: k, at: 0 });
                }
                last = Some(Spot { row: i, part: k, at: n });
            }
        }
        last
    }

    /// What a press at `s` selects by `unit`: nothing (a place), its word, or its words whole.
    fn spot_span(rows: &[(String, Row)], s: Spot, unit: Unit, fx: InlineCx<'_>) -> (Spot, Spot) {
        if rows.get(s.row).is_some_and(|(_, r)| atomic(r, fx)) {
            let whole = (Spot { at: 0, ..s }, Spot { at: 1, ..s });
            return if unit == Unit::Cell { (s, s) } else { whole };
        }
        let text = rows.get(s.row).and_then(|(_, r)| texts(r, fx).into_iter().nth(s.part)).map(|t| shown(&t.src, t.md, fx));
        let Some(t) = text else { return (s, s) };
        match unit {
            Unit::Cell => (s, s),
            Unit::Word => {
                let (a, b) = word_around(&t, byte_of(&t, s.at));
                (Spot { at: units(t.get(..a).unwrap_or_default()), ..s }, Spot { at: units(t.get(..b).unwrap_or_default()), ..s })
            }
            Unit::Line => (Spot { at: 0, ..s }, Spot { at: units(&t), ..s }),
        }
    }

    /// A left press: in the focused chat's input it places the caret (a double press a word, a triple its line), in
    /// its transcript it starts a selection there; a drag extends either. A press on a cell's field is the field's
    /// ([`Self::genui_pointer_down`]). Whether a chat took it.
    pub(super) fn chat_pointer_down(&mut self, clicks: isize) -> bool {
        let took = self.genui_common_down();
        if self.genui_pointer_down(clicks) || took {
            return true;
        }
        let Some((p, _, sid)) = self.focused_chat() else { return false };
        let (x, y) = (self.pointer.x, self.pointer.y);
        let unit = Unit::of_clicks(clicks);
        let w = self.world.world_ref();
        let pv = View::of(w.entity_from_id(p));
        let over = |v: Option<View<'_>>| v.and_then(|v| v.entity().try_cloned::<&Laid>()).is_some_and(|l| l.contains(x, y));
        // On the composer's card is on the words (its insets too): the controls are the status bar's, under it.
        let in_input = over(composer(pv));
        let in_list = over(pv.part("list"));
        // A press on a cell's control is the control's (genui/control.rs): it starts no selection in the transcript.
        let on_control = w.entity_named(APP).target(Hovered::id(), 0).is_some_and(|h| {
            core::iter::successors(Some(h), |n| n.parent())
                .take(6)
                .any(|n| n.try_cloned::<&Action>().is_some_and(|a| a.name.as_str().starts_with("ui:")))
        });
        if in_list && on_control {
            return true;
        }
        if in_input {
            let at = self.input_index(x, y);
            let mut states = self.chat.borrow_mut();
            let st = states.entry(sid).or_insert_with(|| ChatState::new(self.alloc));
            (st.sel, st.reading) = (None, false);
            if let Some(i) = at.filter(|_| st.draft.marked.is_none()) {
                let span = st.draft.press(i, unit);
                st.drag = Some(Drag::Input { unit, span });
            }
        } else if in_list {
            let rows = self.chat_rows(sid);
            let spot = self.transcript_spot(p, &rows, x, y);
            let mut states = self.chat.borrow_mut();
            let st = states.entry(sid).or_insert_with(|| ChatState::new(self.alloc));
            st.draft.anchor = st.draft.caret;
            (st.sel, st.reading) = (None, true);
            if let Some(s) = spot {
                let span = Self::spot_span(&rows, s, unit, self.inline_cx());
                st.sel = Some(span);
                st.drag = Some(Drag::List { unit, span });
            }
        } else {
            return false;
        }
        self.poke();
        true
    }

    /// The pointer moved with a chat's press held: its selection follows (the press's own span kept whole), a cell's
    /// field's as well ([`Self::genui_pointer_drag`]). Whether a chat is being dragged in.
    pub(super) fn chat_pointer_drag(&mut self) -> bool {
        if self.genui_common_drag() || self.genui_pointer_drag() {
            return true;
        }
        let held = self.chat.borrow().iter().find_map(|(sid, st)| st.drag.map(|d| (*sid, d)));
        let Some((sid, drag)) = held else { return false };
        let Some((p, ..)) = self.focused_chat().filter(|c| c.2 == sid) else {
            if let Some(st) = self.chat.borrow_mut().get_mut(&sid) {
                st.drag = None;
            }
            return false;
        };
        let (x, y) = (self.pointer.x, self.pointer.y);
        match drag {
            Drag::Input { unit, span } => {
                if let Some(i) = self.input_index(x, y) {
                    self.chat.borrow_mut().entry(sid).or_insert_with(|| ChatState::new(self.alloc)).draft.drag_to(i, unit, span);
                }
            }
            Drag::List { unit, span: (a0, a1) } => {
                let rows = self.chat_rows(sid);
                if let Some(at) = self.transcript_spot(p, &rows, x, y) {
                    let s = Self::spot_span(&rows, at, unit, self.inline_cx());
                    let sel = if s.0 < a0 { (a1, s.0) } else { (a0, s.1) };
                    self.chat.borrow_mut().entry(sid).or_insert_with(|| ChatState::new(self.alloc)).sel = Some(sel);
                }
            }
        }
        self.poke();
        true
    }

    /// The press let go: a drag ends (a cell's field's too), and a transcript selection that covers nothing goes. Whether
    /// a chat was dragged in.
    pub(super) fn chat_pointer_up(&mut self) -> bool {
        let mut any = self.genui_common_up() | self.genui_pointer_up();
        let mut pressed = None;
        for (sid, st) in self.chat.borrow_mut().iter_mut() {
            if let Some(drag) = st.drag.take() {
                any = true;
                if st.sel.is_some_and(|(a, b)| a == b) {
                    st.sel = None;
                    // A single press that selected nothing: a press on an inline component or a link there opens it.
                    if let Drag::List { unit: Unit::Cell, span: (s, _) } = drag {
                        pressed = Some((*sid, s));
                    }
                }
            }
        }
        if let Some((sid, s)) = pressed {
            self.chat_open_at(sid, s);
        }
        if any {
            self.poke();
        }
        any
    }

    /// Open what transcript place `s` of session `sid` is on: an inline component (`<Path loc="...">`, through the scene's
    /// `ui.inline`, relative paths from the session's directory) or a markdown link, in the browser pane on the right; an
    /// Option-press opens it outside ([`App::open_target`]). A component that cannot open says why in the log, naming it.
    fn chat_open_at(&mut self, sid: u64, s: Spot) {
        let rows = self.chat_rows(sid);
        let Some(t) = rows.get(s.row).and_then(|(_, r)| texts(r, self.inline_cx()).into_iter().nth(s.part)).filter(|t| t.md) else { return };
        let m = self.inline_cx().inline(&t.src);
        let w = self.world.world_ref();
        let target = if let Some(t) = m.tags.iter().find(|t| (t.start..t.end).contains(&s.at)) {
            let home = self.home_dir.as_str();
            let cwd = self
                .focused_chat()
                .filter(|c| c.2 == sid)
                .and_then(|(_, e, _)| w.entity_from_id(e).try_cloned::<&model::Cwd>())
                .map(|c| c.s.as_str().to_owned())
                .unwrap_or_else(|| home.to_owned());
            match harness_native_render::inline::target(w, &t.tag, &cwd, home) {
                Ok(target) => target,
                Err(why) => {
                    eprintln!("harness-native: chat {sid}: {why}");
                    return;
                }
            }
        } else if let Some(l) = m.links.iter().find(|l| (l.0..l.1).contains(&s.at)) {
            l.2.clone()
        } else {
            return;
        };
        self.open_target(&target, self.press.1.alt);
    }

    /// Session `sid`'s transcript as rows.
    fn chat_rows(&self, sid: u64) -> Vec<(String, Row)> {
        let chats = self.chats.borrow();
        let empty = Transcript::new_in(self.wire_alloc());
        let states = self.chat.borrow();
        let none = ChatState::new(self.alloc);
        rows(chats.get(&sid).unwrap_or(&empty), Shows::of(states.get(&sid).unwrap_or(&none), self.steps_all, self.inline_cx()))
    }
}

/// Where `m` takes draft `d`'s caret along its lines as laid out in `lay` (up and down keep their column's x, a line's
/// start and end are the wrapped line's). None while an input method holds marked text.
fn along_lines(d: &mut Draft, lay: &Layout, m: Move) -> Option<usize> {
    if d.marked.is_some() {
        return None;
    }
    let n = units(&d.text);
    if lay.lines.is_empty() {
        return Some(if matches!(m, Move::Down | Move::LineEnd) { d.text.len() } else { 0 });
    }
    let (x, li) = lay.caret(units(d.text.get(..d.caret)?));
    let line = lay.lines.get(li)?;
    let u = match m {
        Move::Up | Move::Down => {
            let goal = *d.goal.get_or_insert(x);
            let next = if m == Move::Up { li.checked_sub(1) } else { Some(li + 1).filter(|&i| i < lay.lines.len()) };
            match next {
                Some(i) => {
                    let l = lay.lines.get(i)?;
                    lay.index_at(goal, l.top + l.height * 0.5)
                }
                None if m == Move::Up => 0,
                None => n,
            }
        }
        Move::LineStart => line.start,
        // Before the newline that ends it, or before the space a soft wrap broke at (after it is the next line's start).
        Move::LineEnd if line.hard_break => line.end.saturating_sub(1).max(line.start),
        Move::LineEnd if line.end < n => {
            let b = byte_of(&d.text, line.end);
            let space = d.text.get(..b)?.chars().next_back().is_some_and(char::is_whitespace);
            if space { line.end - 1 } else { line.end }
        }
        Move::LineEnd | Move::Left | Move::Right | Move::WordLeft | Move::WordRight | Move::DocStart | Move::DocEnd => line.end,
    };
    Some(byte_of(&d.text, u))
}

/// Where a transcript row is, for the parts that act on it: its session, its key, and the table row opened in it.
struct RowCtx<'k> {
    sid: u64,
    /// The pictures' sizes ([`ChatState::sizes`]), for a sent message's thumbnails.
    sizes: Option<&'k HashMap<String, Option<(u32, u32)>>>,
    key: &'k str,
    open: Option<usize>,
    /// The app's cell controls in use, for a cell's UI (None: drawn from the tree alone).
    ui: Option<&'k core::cell::RefCell<GenLive>>,
    /// Its agent is at work: a cell's UI new to the transcript plays (genui's `playing`).
    playing: bool,
    /// The transcript's cells by tool call, for a cell's UI that shows another (a CellRef).
    cells: Option<&'k wire::Details>,
    /// The formulas typeset so far ([`App::formulas`]), for its inline markdown and displayed formulas.
    fx: InlineCx<'k>,
}

impl<'k> RowCtx<'k> {
    /// A row drawn outside the transcript (in a cell's generated UI): its tables' rows do not open.
    fn nowhere(fx: InlineCx<'k>) -> Self {
        RowCtx { sid: 0, sizes: None, key: "", open: None, ui: None, playing: false, cells: None, fx }
    }
}

impl RowCtx<'_> {
    /// What a press on a table row in this row sends (the row's number after it); None outside the transcript.
    fn row_action(&self) -> Option<String> {
        (!self.key.is_empty()).then(|| format!("chat:row:{}:{}", self.sid, self.key))
    }
}

/// A table's measure: words (in a style, inline markdown or not) to their one-line width in points.
type Measure<'m> = dyn FnMut(&str, &TextStyle, bool) -> f32 + 'm;

/// Keep `strip`'s pictures (one `prefab` each, its `pic` part or itself the picture) in step with `images`: each `h` tall at
/// its own aspect, no wider than chat_attach_max_w for a draft's. With `remove` (the chat's session), each one's remove
/// button takes it out of the draft (`chat:unattach:<sid>:<i>`).
fn fill_pictures(strip: View<'_>, images: &[String], sizes: Option<&HashMap<String, Option<(u32, u32)>>>, h: f32, prefab: &str, remove: Option<u64>) {
    let w = strip.entity().world();
    let widest = if remove.is_some() { crate::look::width(w, "chat_attach_wide") } else { f32::INFINITY };
    let shows = images.iter().enumerate().filter_map(|(i, p)| sizes.and_then(|s| s.get(p).copied().flatten()).map(|wh| (format!("p{i}"), prefab, (i, p, wh))));
    view::for_each_of(strip, shows, |v, (i, path, (iw, ih)), new| {
        // Its hover spring (a HoverGroup's): what shows its remove button only while the pointer is on it.
        if new && remove.is_some() {
            v.set(HoverAmt::default());
        }
        let (iw, ih) = (crate::app::scalar(f64::from(iw)), crate::app::scalar(f64::from(ih)));
        let k = (h / ih.max(1.0)).min(widest / iw.max(1.0));
        let size = Size {
            w: Sizing { kind: SizeKind::Fixed, value: (iw * k).round(), min: 0.0, max: 0.0 },
            h: Sizing { kind: SizeKind::Fixed, value: (ih * k).round(), min: 0.0, max: 0.0 },
        };
        let pic = v.part("pic").unwrap_or(v).entity();
        if pic.try_cloned::<&Size>() != Some(size) {
            pic.set(size);
        }
        let handle = harness_native_ui_text_api::Picture { handle: path.as_str().into() };
        if pic.try_cloned::<&harness_native_ui_text_api::Picture>() != Some(handle.clone()) {
            pic.set(handle);
        }
        if let (Some(sid), Some(b)) = (remove, v.part("corner").and_then(|c| c.part("remove"))) {
            let action = Action { name: format!("chat:unattach:{sid}:{i}").as_str().into() };
            if b.entity().try_cloned::<&Action>() != Some(action.clone()) {
                b.entity().set(action);
            }
            if let Some(icon) = b.part("icon") {
                icon.icon(REMOVE_ICON);
            }
        }
    });
}

/// The most chips the activity strip shows before one says how many more (fill_chat_activity).
const ACTIVITY_MAX: usize = 5;
/// The glyph of the chip that says how many more there are (codicon's ellipsis).
const ACT_MORE: &str = "\u{EA7C}";
/// The most lines, and characters, of words a chip's card shows (an agent's last message, a command).
const POP_LINES: usize = 4;
const POP_CHARS: usize = 280;
/// The most steps a turn chip's card lists (the newest), before a line says how many came before.
const POP_STEPS: usize = 8;

/// One chip of the activity strip: its key, its `hn.chat_status` (or "more"), its words, how long it has run (empty when
/// it is not running), its press's action and its card's lines.
struct Chip {
    key: String,
    state: &'static str,
    words: String,
    took: String,
    action: String,
    pop: Vec<PopLine>,
}

/// One line of a chip's card (hn.ChatActivityPop*).
enum PopLine {
    /// What it is, strong.
    Head(String),
    /// Model and effort, how long: muted.
    Meta(String),
    /// What it is doing, a few plain lines (a command).
    Text(String),
    /// One block of what it said last, as the transcript shows it: inline markdown, drawn by the same MarkdownText.
    Said(String),
    /// One step a cell took: its kind (`hn.StepKind`) and its words ([`StepWords`]).
    Step(&'static str, StepWords),
    /// The running step's item (ui.Block), large: the card's picture.
    Item(&'static str),
}

/// Where the turn in flight's items begin: after the newest message the agent took (one still queued is not its yet).
fn turn_start(t: &Transcript) -> usize {
    t.items.iter().enumerate().rev().find(|(k, item)| matches!(item, Item::User { .. }) && !t.is_queued(*k)).map_or(0, |(k, _)| k + 1)
}

/// About how many tokens `text` is (four characters each), in a few figures: `240`, `1.2k`, `18k`.
fn tokens_of(text: &str) -> String {
    let chars = text.chars().count();
    let n = chars / 4 + usize::from(chars % 4 != 0);
    match n {
        0..1000 => n.to_string(),
        1000..10_000 => format!("{:.1}k", f64::from(u16::try_from(n).unwrap_or(u16::MAX)) / 1000.0),
        _ => format!("{}k", n / 1000),
    }
}

/// How long something has run, the way a person says it: `12 s`, `1 min 20 s`, `6 min`, `1 h 5 min`.
fn ran_for(ms: u64) -> String {
    let s = ms / 1000;
    match s {
        0..60 => format!("{s} s"),
        60..300 if s % 60 != 0 => format!("{} min {} s", s / 60, s % 60),
        60..3600 => format!("{} min", s / 60),
        _ if (s / 60) % 60 == 0 => format!("{} h", s / 3600),
        _ => format!("{} h {} min", s / 3600, (s / 60) % 60),
    }
}

/// "Running for 6 min", or "Running" when when it began is not known.
fn running_for(took: &str) -> String {
    if took.is_empty() { "Running".to_owned() } else { format!("Running for {took}") }
}

/// Words joined by a middle dot, the empty ones left out.
fn meta(parts: &[&str]) -> String {
    parts.iter().filter(|p| !p.trim().is_empty()).copied().collect::<Vec<_>>().join(" \u{b7} ")
}

/// `s` cut to its first `lines` lines and `chars` characters, an ellipsis where it was cut.
fn clip_lines(s: &str, lines: usize, chars: usize) -> String {
    let kept: Vec<&str> = s.lines().filter(|l| !l.trim().is_empty()).take(lines).collect();
    let mut out: String = kept.join("\n").chars().take(chars).collect();
    if out.len() < s.trim().len() {
        out.push('\u{2026}');
    }
    out
}

/// A step's words as a chip says them: a command by what it runs (`blaze check`), anything else by its own words while
/// it runs (`Reading chat.rs`), without the ellipsis (its time follows).
pub(super) fn step_words(e: &wire::Effect) -> String {
    let cmd = super::short_cmd(&e.target);
    if e.kind == "exec" && !cmd.is_empty() {
        return cmd;
    }
    let w = e.doing.trim().trim_end_matches('\u{2026}').trim_end_matches("...").trim();
    if w.is_empty() { e.done.trim().to_owned() } else { w.to_owned() }
}

/// The turn's chip: what the turn in flight does now, named by the step running in its newest running cell (its words
/// and how long that step has run), else its running tool's main argument (a shell's command), else what its newest
/// words or reasoning are, timed from the turn's start. Its card: what the turn is on, how long the turn has run, and
/// the steps its cells took so far ([`turn_steps`]).
/// `home`: the home directory, a path under it said from `~`.
fn turn_chip(t: &Transcript, now: u64, home: &str) -> Chip {
    let since = turn_start(t);
    let turn = t.turn_since.map(|s| ran_for(now.saturating_sub(s))).unwrap_or_default();
    let mut words = "Working".to_owned();
    let mut from = t.turn_since;
    for i in t.items.iter().skip(since).rev() {
        match i {
            Item::Tool { block, name, input, result: None, .. } => {
                from = t.started.get(block).copied().or(from);
                match t.details.get(block) {
                    Some(d) => match d.effects.iter().rev().find(|e| e.status == "running") {
                        Some(e) => {
                            words = step_words(e);
                            from = e.started_ms.or(from);
                        }
                        None => words = "Running code".to_owned(),
                    },
                    None => {
                        let arg = model::chat::main_arg(input).to_string();
                        let bash = ["bash", "shell", "exec", "command"].iter().any(|k| name.to_ascii_lowercase().contains(k));
                        words = match (bash, arg.is_empty()) {
                            (true, false) => super::short_cmd(&arg),
                            // What it works on, never the tool's name ("ts", "exec"): a name says nothing to a person.
                            (false, false) => arg,
                            (_, true) => "Working".to_owned(),
                        };
                    }
                }
                break;
            }
            // Reasoning or words as they come: about how many tokens so far, timed from when the block began.
            Item::Thinking { text, done: false, .. } => {
                words = format!("Thinking \u{b7} {} tokens", tokens_of(text));
                from = t.step_since.or(from);
                break;
            }
            Item::Text { text, done: false, .. } => {
                words = format!("Writing \u{b7} {} tokens", tokens_of(text));
                from = t.step_since.or(from);
                break;
            }
            Item::User { .. } | Item::Note { .. } | Item::Error { .. } | Item::TurnEnd { .. }
            | Item::Tool { result: Some(_), .. } | Item::Thinking { done: true, .. } | Item::Text { done: true, .. } => {}
        }
    }
    let took = from.map(|s| ran_for(now.saturating_sub(s))).unwrap_or_default();
    let steps = turn_steps(t, since, home);
    // Its item, large, over its words: the kind of the step it is on (the newest listed; thinking between steps).
    let kind = steps.iter().rev().find_map(|l| match l {
        PopLine::Step(kind, _) => Some(*kind),
        PopLine::Head(_) | PopLine::Meta(_) | PopLine::Text(_) | PopLine::Said(_) | PopLine::Item(_) => None,
    });
    // Words only: what it is on and for how long, then its steps. No picture of the step over them.
    let _ = kind;
    let mut pop = vec![PopLine::Head(words.clone()), PopLine::Meta(meta(&["This turn", &running_for(&turn)]))];
    pop.extend(steps);
    Chip { key: "step".to_owned(), state: "running", words, took, action: String::new(), pop }
}

/// The steps the turn from item `since` on took outside its cells, so far, as a card lists them (the newest
/// [`POP_STEPS`], a line first saying how many came before): files read and written, commands run, agents started,
/// pages fetched; waiting is bookkeeping and is left out. A failed one says what it could not do.
/// A step's words as a line says them: the verb in the UI's words ("Ran", "Read", "Couldn't run"), then what it was
/// done to in the code face (a command, a path), a path cut in its middle so its file shows, a command at its end so its
/// program shows.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct StepWords {
    pub verb: String,
    pub what: String,
    pub path: bool,
}

impl StepWords {
    /// Split `words` (what the step says it does or did) about its target `target` (its command or path; `exec`: a
    /// command): the words before the target are the verb, the target (a command shortened as a row says it, a path
    /// from `~`) what. Words that do not name their target are the verb alone.
    pub(super) fn of(words: &str, target: &str, exec: bool, home: &str) -> Self {
        let target = target.lines().next().unwrap_or("").trim();
        let what = if exec { super::short_cmd(target) } else { tilde_path(target, home) };
        // Where the target begins in the words: its first few characters, else its first word (a command the words
        // shortened past its directory).
        let head: String = target.chars().take(12).collect();
        let first = target.split_whitespace().next().unwrap_or("");
        let at = (!head.is_empty())
            .then(|| words.find(&head))
            .flatten()
            .or_else(|| (!what.is_empty()).then(|| words.find(what.as_str())).flatten())
            .or_else(|| (!first.is_empty()).then(|| words.find(&format!(" {first}")).map(|i| i + 1)).flatten());
        match at {
            Some(i) if !what.is_empty() => {
                StepWords { verb: words.get(..i).unwrap_or_default().trim().trim_end_matches(':').to_owned(), what, path: !exec && target.contains('/') }
            }
            Some(_) | None => StepWords { verb: words.trim().to_owned(), what: String::new(), path: false },
        }
    }
}

/// `p` from the home directory as `~` when it is under it.
fn tilde_path(p: &str, home: &str) -> String {
    match p.strip_prefix(home.trim_end_matches('/')).filter(|r| !home.is_empty() && (r.is_empty() || r.starts_with('/'))) {
        Some(r) => format!("~{r}"),
        None => p.to_owned(),
    }
}

fn turn_steps(t: &Transcript, since: usize, home: &str) -> Vec<PopLine> {
    let mut all: Vec<PopLine> = Vec::new(); // alloc: a turn's steps, while its card is up
    for i in t.items.iter().skip(since) {
        let Item::Tool { block, .. } = i else { continue };
        let Some(d) = t.details.get(block) else { continue };
        for e in d.effects.iter().filter(|e| e.kind != "wait") {
            let kind = steps::effect_kind(e);
            let doing = e.doing.trim().trim_end_matches('\u{2026}').trim_end_matches("...").trim();
            let words = match e.status.as_str() {
                "running" if !doing.is_empty() => doing.to_owned(),
                "running" => step_words(e),
                "error" => steps::tried(doing, &e.done),
                _ if e.done.is_empty() => step_words(e),
                _ => e.done.as_str().to_owned(),
            };
            all.push(PopLine::Step(kind, StepWords::of(&words, &e.target, e.kind == "exec" || e.kind == "build", home)));
        }
    }
    if all.is_empty() {
        return all;
    }
    let cut = all.len().saturating_sub(POP_STEPS);
    let mut out = Vec::new();
    if cut > 0 {
        out.push(PopLine::Meta(format!("{cut} earlier step{}", if cut == 1 { "" } else { "s" })));
    }
    out.extend(all.into_iter().skip(cut));
    out
}

/// A sub-agent's card: its name, its model and effort and how long it ran, then what it does now, else the last thing
/// it said (a few lines).
fn agent_pop(name: &str, state: &str, t: Option<&Transcript>, model: &str, effort: &str, ran: Option<u64>, fx: InlineCx<'_>) -> Vec<PopLine> {
    let model = t.map(|t| t.model.as_str()).filter(|m| !m.is_empty()).unwrap_or(model);
    // Its name as the agent lists it ("Opus 5.5"), when it did.
    let model = t.and_then(|t| t.models.iter().find(|c| c.is(model))).map_or(model, |c| if c.name.is_empty() { model } else { c.name.as_str() });
    let effort = t.map(|t| t.effort.as_str()).filter(|e| !e.is_empty()).unwrap_or(effort);
    let ran = ran.map(ran_for).unwrap_or_default();
    let how = match state {
        "running" => running_for(&ran),
        "waiting" => "Waiting for input".to_owned(),
        "failed" => if ran.is_empty() { "Failed".to_owned() } else { format!("Failed after {ran}") },
        _ => if ran.is_empty() { "Done".to_owned() } else { format!("Done in {ran}") },
    };
    let mut out = vec![PopLine::Head(name.to_owned()), PopLine::Meta(meta(&[model, effort, &how]))];
    let Some(t) = t else { return out };
    let doing = (state == "running").then(|| turn_chip_words(t)).flatten();
    let said = t.items.iter().rev().find_map(|i| match i {
        Item::Text { text, .. } if !text.trim().is_empty() => Some(text.as_str()),
        Item::User { .. } | Item::Text { .. } | Item::Thinking { .. } | Item::Tool { .. } | Item::Note { .. } | Item::Error { .. } | Item::TurnEnd { .. } => None,
    });
    match (doing, said) {
        (Some(d), _) => out.push(PopLine::Text(d)),
        (None, Some(s)) => out.extend(said_lines(s, fx)),
        (None, None) => {}
    }
    out
}

/// The first blocks of a message, as a card's lines: split as the transcript splits it ([`blocks`]: the same parse) and
/// each drawn as inline markdown, never its source. A list item leads with its mark, a heading is strong; a code
/// block, a table or a formula is left to the chat.
fn said_lines(md: &str, fx: InlineCx<'_>) -> Vec<PopLine> {
    let mut rows = Vec::new();
    blocks(md.trim(), false, &mut rows, fx);
    rows.into_iter()
        .filter_map(|r| match r {
            Row::Prose(s) | Row::Quote(s) => Some(s),
            Row::Heading(_, s) => Some(format!("**{s}**")),
            Row::ListItem { mark, text, .. } => Some(format!("{mark} {text}")),
            Row::User(..) | Row::Pictures(..) | Row::RefCard(_) | Row::Code { .. } | Row::Math(_)
            | Row::Tool { .. } | Row::Steps(_) | Row::Out(_) | Row::Grid { .. } | Row::Table(_)
            | Row::Ui { .. } | Row::Thinking { .. } | Row::Note(_) | Row::Error(_) => None,
        })
        .take(POP_LINES)
        .map(PopLine::Said)
        .collect()
}

/// What a sub-agent's turn in flight does now, in a few words ("Now: cargo build"), None when it says nothing yet.
fn turn_chip_words(t: &Transcript) -> Option<String> {
    let since = turn_start(t);
    t.items.iter().skip(since).rev().find_map(|i| match i {
        Item::Tool { block, input, name, result: None, .. } => Some(match t.details.get(block).and_then(|d| d.effects.iter().rev().find(|e| e.status == "running")) {
            Some(e) => step_words(e),
            None => {
                let arg = model::chat::main_arg(input).to_string();
                if arg.is_empty() { name.as_str().to_owned() } else { arg }
            }
        }),
        Item::Thinking { done: false, .. } => Some("Thinking".to_owned()),
        Item::Text { done: false, text, .. } => Some(clip_lines(text.trim(), POP_LINES, POP_CHARS)).filter(|s| !s.is_empty()).or(Some("Writing".to_owned())),
        Item::User { .. } | Item::Note { .. } | Item::Error { .. } | Item::TurnEnd { .. }
        | Item::Tool { result: Some(_), .. } | Item::Thinking { done: true, .. } | Item::Text { done: true, .. } => None,
    }).map(|s| if s.contains('\n') { s } else { format!("Now: {s}") })
}

/// The card of the activity chip under the pointer (or the one whose card the pointer crossed onto), over it in
/// `pop` (the foot's `activity_pop` overlay slot): a ui.Menu, its lines by key. None while the pointer is elsewhere.
fn fill_activity_pop<'v>(pop: View<'v>, strip: View<'v>, chips: &[Chip], item: Option<(View<'v>, &Chip)>) {
    let w = pop.entity().world();
    let hovered = w.entity_named(APP).target(Hovered::id(), 0);
    let plate = pop.part("plate");
    let under = |id: u64| hovered.is_some_and(|h| core::iter::successors(Some(h), |n| n.parent()).take(64).any(|n| n.id().0 == id));
    // The chip its card is open on, while the pointer is on the card.
    let held = plate.filter(|p| under(p.id())).and_then(|p| p.entity().target(harness_native_ui_layout_api::AnchoredTo::id(), 0)).map(|t| t.id().0);
    let on = |chip: View<'_>| {
        let id = chip.id();
        under(id) || held == Some(id) || plate.is_some_and(|p| view::bridged(w.entity_from_id(id), p.entity()))
    };
    // A chip of the strip under the pointer, else the running turn's item in the transcript (`item`, its card the
    // turn's).
    // With the pointer on the item itself, its card (a chip under it would claim the pointer as crossing to its own).
    let shown = item
        .filter(|(v, _)| under(v.id()))
        .or_else(|| chips.iter().find_map(|c| strip.part(&c.key).filter(|v| on(*v)).map(|v| (v, c))))
        .or_else(|| item.filter(|(v, _)| on(*v)))
        .filter(|(_, c)| !c.pop.is_empty());
    view::for_each_of(pop, shown.map(|_| ("plate", "hn.ChatActivityPop", ())), |_, (), _| {});
    let (Some(plate), Some((chip, c))) = (pop.part("plate"), shown) else { return };
    plate.anchored(chip.id());
    let lines = c.pop.iter().enumerate().map(|(i, l)| {
        let prefab = match l {
            PopLine::Head(_) => "hn.ChatActivityPopHead",
            PopLine::Meta(_) => "hn.ChatActivityPopMeta",
            PopLine::Text(_) => "hn.ChatActivityPopText",
            PopLine::Said(_) => "hn.ChatActivityPopSaid",
            PopLine::Step(..) => "hn.ChatActivityPopStep",
            PopLine::Item(_) => "hn.ChatActivityPopItem",
        };
        (format!("{}{i}", c.key), prefab, l)
    });
    view::for_each_of(plate, lines, |v, l, _| match l {
        PopLine::Head(s) | PopLine::Meta(s) | PopLine::Text(s) | PopLine::Said(s) => {
            v.text(s);
        }
        PopLine::Item(kind) => {
            if let Some(b) = v.part("block") {
                let e = b.entity();
                let mut block = e.try_cloned::<&harness_native_ui_text_api::PixelBlock>().unwrap_or_default();
                if block.face.as_str() != *kind {
                    block.face = (*kind).into();
                    e.set(block);
                }
            }
        }
        PopLine::Step(kind, s) => {
            if let Some(i) = v.part("icon") {
                i.icon(&steps::kind_glyph(w, kind));
            }
            if let Some(t) = v.part("words") {
                t.text(&s.verb);
            }
            if let Some(t) = v.part("what") {
                t.text(&s.what);
                let mode = harness_native_ui_text_api::Truncate { mode: if s.path { harness_native_ui_text_api::TruncateMode::Middle } else { harness_native_ui_text_api::TruncateMode::Tail } };
                if t.entity().try_cloned::<&harness_native_ui_text_api::Truncate>() != Some(mode) {
                    t.entity().set(mode);
                }
            }
        }
    });
}

/// The remove button's glyph on a pasted picture (codicon's close).
const REMOVE_ICON: &str = "\u{EA76}";

/// Draw Markdown outside a live transcript using the same block parser and row widgets.
pub(super) fn fill_markdown(v: View<'_>, source: &str, measure: &mut Measure<'_>, fx: InlineCx<'_>) {
    let mut rows = Vec::new(); // alloc: bounded Markdown blocks owned by this preview
    blocks(source, false, &mut rows, fx);
    // Reference cards need live transcript context; a standalone preview keeps their inline links visible.
    for row in &mut rows {
        if let Row::RefCard(text) = row { *row = Row::Prose(core::mem::take(text)); }
    }
    view::for_each_of(v, rows.iter().enumerate().map(|(i, r)| (format!("m{i}"), r.prefab(), r)), |row, r, _| {
        fill_row(row, r, &RowCtx::nowhere(fx), measure);
    });
}

/// Fill one transcript row from what it shows.
fn fill_row(row: View<'_>, r: &Row, ctx: &RowCtx<'_>, measure: &mut Measure<'_>) {
    let text = |name: &str, s: &str| {
        if let Some(p) = row.part(name) {
            p.text(s);
        }
    };
    match r {
        Row::User(s, _, steps) => {
            if let Some(t) = row.part("bubble").and_then(|b| b.part("text")) {
                t.text(s);
            }
            // A finished turn's steps button: shows the steps folded away under the message, or folds them again.
            if let Some(slot) = row.part("steps") {
                view::for_each_of(slot, steps.as_ref().map(|s| ("b", "hn.ChatTurnSteps", s)), |b, (key, open), _| {
                    b.action(&format!("chat:turn:{}:{key}", ctx.sid));
                    tooltip(b, if *open { "Hide steps" } else { "Show steps" });
                });
            }
        }
        // Filled by the app after the stack (chat/peek.rs fill_card), as a hover card is.
        Row::RefCard(_) => {}
        Row::Pictures(images, _) => {
            let h = crate::look::width(row.entity().world(), "chat_sent_tall");
            fill_pictures(row, images, ctx.sizes, h, "hn.ChatSentPicture", None);
        }
        Row::Prose(s) | Row::Heading(_, s) | Row::Quote(s) | Row::Note(s) | Row::Error(s) => text("text", s),
        // The formula alone, as inline markdown sets it in display style.
        Row::Math(tex) => text("text", &format!("$${tex}$$")),
        Row::ListItem { depth, mark, text: s } => {
            text("mark", mark);
            text("text", s);
            if let Some(i) = row.part("indent") {
                let want = crate::app::count(*depth) * crate::look::width(row.entity().world(), "chat_list_nest");
                let e = i.entity();
                if e.try_cloned::<&Size>().map_or(true, |z| (z.w.value - want).abs() > 0.01) {
                    e.set(Size {
                        w: Sizing { kind: SizeKind::Fixed, value: want, min: 0.0, max: 0.0 },
                        h: Sizing { kind: SizeKind::Fixed, value: 1.0, min: 0.0, max: 0.0 },
                    });
                }
            }
        }
        Row::Code { lang, text: s } => {
            if let Some(t) = row.part("card").and_then(|c| c.part("text")) {
                t.text(s);
                let file = format!("code.{lang}");
                let e = t.entity();
                if !lang.is_empty() && harness_native_render::highlight::knows(&file) {
                    if e.try_cloned::<&Highlight>().map_or(true, |h| h.file.as_str() != file) {
                        e.set(Highlight { file: file.as_str().into() });
                    }
                } else if e.has(Highlight::id()) {
                    e.remove(Highlight::id());
                }
            }
        }
        Row::Tool { block, name, arg, state, shown, failed, input, result } => {
            if let Some(h) = row.part("head") {
                h.action(&format!("chat:open:{block}"));
                // A failure is one small dot in its detail, in the failed tone (hn.ChatToolFailed), never its words in red.
                let mark = if *failed { "\u{2022}" } else { "" };
                line(h, name, arg, mark, "", Some(*shown != Shown::Folded), (*state).map(|s| ("state", s)));
            }
            if let Some(c) = row.part("body").and_then(|b| b.part("card")) {
                if let Some(i) = c.part("input") {
                    i.text(input);
                }
                if let Some(o) = c.part("result") {
                    o.text(tool_result(result));
                }
            }
        }
        Row::Thinking { block, text: s, live, open } => {
            if let Some(h) = row.part("head") {
                h.action(&format!("chat:open:{block}"));
                line(h, "", "", "", "", Some(*open), Some(("glyph", if *live { "thinking" } else { "thought" })));
            }
            if let Some(t) = row.part("body").and_then(|b| b.part("text")) {
                t.text(s.trim());
            }
        }
        Row::Steps(l) => steps::fill_line(row, l),
        Row::Out(o) => steps::fill(row, o),
        Row::Grid { v, cap } => fill_grid(row, v, *cap, ctx, measure),
        Row::Table(t) => {
            if let Some(grid) = row.part("card").and_then(|c| c.part("grid")) {
                let action = ctx.row_action();
                let opts = view::table::Opts { look: "hn.ChatTable", shown: t.rows.len(), action: action.as_deref(), open: ctx.open, ..view::table::Opts::default() };
                view::table(grid, t, opts, measure);
            }
        }
        Row::Ui { v, cell, block, code } => {
            genui::fill_in(row, v, cell, ctx.cells, ctx.ui, ctx.playing, measure, ctx.fx);
            // Its code's button, in the gutter.
            if let Some(b) = row.part("code_at").and_then(|z| z.part("code")).filter(|_| !block.is_empty()) {
                // Only while its code is open (to shut it): nothing appears beside a view under the pointer.
                b.action(&if *code { format!("chat:open:{}", code_key(block)) } else { String::new() });
                tooltip(b, if *code { "Hide code" } else { "" });
                if let Some(i) = b.part("icon") {
                    i.icon(if *code { CODE_ICON } else { "" });
                    crate::look::hover_show(i.entity(), row.entity().id().0, true);
                }
            }
        }
    }
}

/// A shown table, record or list (mcp/src/shown.ts) as a `ui.Table`'s data, Nushell's way: a table gets an index column
/// and a header, a record its keys (dim) beside its values, a list an index; each cell typed by its value and its column's
/// type (numbers, bools, urls, nulls, code-ish strings in the monospace face).
fn grid_table(v: &Value) -> view::table::Table {
    use view::table::{Align, Cell, Column, Kind};
    let kind = field(v, "t");
    let cols: Vec<(&str, &str)> = v
        .get("cols")
        .and_then(Value::as_list)
        .into_iter()
        .flatten()
        .map(|c| (field(c, "name"), field(c, "type")))
        .collect();
    let rows: &[Value] = v.get("rows").and_then(Value::as_list).unwrap_or(&[]);
    let index = kind != "record";
    let mut columns = Vec::new();
    if index {
        columns.push(Column { name: "#".into(), align: Align::End });
    }
    columns.extend(cols.iter().map(|(name, _)| Column { name: (*name).to_owned(), align: Align::Auto }));
    let rows = rows
        .iter()
        .enumerate()
        .map(|(r, row)| {
            let mut out = Vec::with_capacity(columns.len().min(256));
            if index {
                out.push(Cell::new(Kind::Dim, r.to_string()));
            }
            let null = Value::Null;
            for (c, (_, ty)) in cols.iter().enumerate() {
                let x = row.at(c).unwrap_or(&null);
                out.push(if kind == "record" && c == 0 { Cell::new(Kind::Dim, cell_text(x)) } else { value_cell(x, ty) });
            }
            out
        })
        .collect();
    view::table::Table { cols: columns, rows, head: kind == "table" }
}

/// The table a transcript row shows, as `ui.Table` holds it.
fn row_table(r: &Row) -> Option<view::table::Table> {
    match r {
        Row::Table(t) => Some((**t).clone()),
        Row::Grid { v, .. } => Some(grid_table(v)),
        Row::User(..) | Row::Pictures(..) | Row::RefCard(_) | Row::Prose(_) | Row::Heading(..)
        | Row::ListItem { .. } | Row::Quote(_) | Row::Code { .. } | Row::Math(_) | Row::Tool { .. }
        | Row::Steps(_) | Row::Out(_) | Row::Ui { .. } | Row::Thinking { .. } | Row::Note(_)
        | Row::Error(_) => None,
    }
}

/// A JSON value as a typed table cell, `ty` its column's type (mcp/src/shown.ts; "" when none): a null dim, a bool a
/// mark, a number or a number column's string at the end, a web link its host, an inline reference (`<Path …/>`) its
/// chip, a date, nested value or code-ish string in the code face, else words.
fn value_cell(x: &Value, ty: &str) -> view::table::Cell {
    use view::table::{Cell, Kind};
    let url = |s: &str| (s.starts_with("https://") || s.starts_with("http://")) && !s.contains(char::is_whitespace);
    match x {
        Value::Null => Cell::new(Kind::Dim, "null"),
        Value::Bool(b) => Cell::new(Kind::Bool, b.to_string()),
        Value::Int(n) => Cell::new(Kind::Number, n.to_string()),
        Value::Float(f) => Cell::new(Kind::Number, format!("{f:?}")),
        Value::Text(s) if url(s.as_str()) => Cell::new(Kind::Url, s.as_str()),
        // A reference written as the chat's inline component (a row's source): drawn as its chip, as in a reply.
        Value::Text(s) if ["<Path ", "<Symbol ", "<Link ", "<PR ", "<Issue "].iter().any(|t| s.contains(t)) => Cell::new(Kind::Markdown, s.as_str()),
        Value::Text(s) if ty == "number" => Cell::new(Kind::Number, s.as_str()),
        Value::Text(s) if ty == "nested" || ty == "date" || codeish(s.as_str()) => Cell::new(Kind::Code, s.as_str()),
        Value::Text(s) => Cell::new(Kind::Text, s.as_str()),
        x => Cell::new(Kind::Code, format!("{x:?}")),
    }
}

/// Whether a string reads as code rather than words: one token (no spaces) with a path, id or symbol's marks in it, or
/// letters and digits mixed (`r12`, `src/app.rs`, `snake_case`, `a1b2c3`).
fn codeish(s: &str) -> bool {
    if s.chars().count() < 2 || s.contains(char::is_whitespace) {
        return false;
    }
    let marks = s.contains(['/', '_', ':', '=', '#', '@', '(', '{', '[', '<', '\\']);
    let digit = s.contains(|c: char| c.is_ascii_digit());
    let letter = s.contains(char::is_alphabetic);
    marks || (digit && letter)
}

/// Set a foot's words, folding it away when it has none.
fn foot(f: View<'_>, s: &str) {
    f.text(s);
    let want = s.is_empty().then_some(Size { w: Sizing::GROW, h: Sizing::fixed(0.0) });
    if f.entity().try_cloned::<&Size>() != want {
        match want {
            Some(z) => {
                f.set(z);
            }
            None => {
                f.entity().remove(Size::id());
            }
        }
    }
}

/// A shown table, record or list (mcp/src/shown.ts) in a `ui.Table` ([`grid_table`]): its first `cap` rows, a press on a
/// row of a table or list opening it below as a record. A foot says how many rows there are when not all show.
fn fill_grid(row: View<'_>, v: &Value, cap: usize, ctx: &RowCtx<'_>, measure: &mut Measure<'_>) {
    let kind = field(v, "t");
    let data = grid_table(v);
    let total = v.get("total").and_then(Value::as_u64).map_or(data.rows.len(), |t| usize::try_from(t).unwrap_or(usize::MAX));
    let shown = data.rows.len().min(cap);
    if let Some(grid) = row.part("card").and_then(|c| c.part("grid")) {
        let action = ctx.row_action().filter(|_| kind != "record");
        let opts = view::table::Opts { look: "hn.ChatTable", shown, action: action.as_deref(), open: ctx.open, ..view::table::Opts::default() };
        view::table(grid, &data, opts, measure);
    }
    if let Some(f) = row.part("foot") {
        let unit = if kind == "record" { "fields" } else if kind == "list" { "items" } else { "rows" };
        foot(f, &if shown < total { format!("{shown} of {total} {unit}") } else { String::new() });
    }
}

/// Mark every word under `e` selected whole (`on`) or not, so the selection plate covers an atomic row the transcript's
/// selection takes and a copy's pulse plays on it.
fn select_all_words(e: EntityView<'_>, on: bool, fx: InlineCx<'_>) {
    let mut todo = vec![e]; // alloc: the walk of one row's nodes
    while let Some(n) = todo.pop() {
        if let Some(t) = n.try_cloned::<&Text>() {
            let len = units(&shown(t.s.as_str(), n.has(MarkdownText::id()), fx));
            match on && len > 0 {
                true => {
                    let te = TextEdit { anchor: 0, caret: u32::try_from(len).unwrap_or(u32::MAX), ..TextEdit::default() };
                    if n.try_cloned::<&TextEdit>() != Some(te) {
                        n.set(te);
                    }
                }
                false if n.has(TextEdit::id()) => _ = n.remove(TextEdit::id()),
                false => {}
            }
        }
        n.each_child(|c| todo.push(c));
    }
}

/// Fill one line (hn.ChatLine: a call's, a run's, a step's, a thought's): its words, argument in the code face, detail,
/// its hover-only chevron turned to `open` (None: a step, which opens nothing), and `status` (the line part that shows it,
/// `glyph` leading or `state` trailing, and its `hn.chat_status` name; the other part takes no room). On hover its
/// tooltip: the status's words, then `tip` (how long it took; none when both are empty).
fn line(h: View<'_>, words: &str, arg: &str, detail: &str, tip: &str, open: Option<bool>, status: Option<(&str, &str)>) {
    if let (Some(p), Some(open)) = (h.part("chevron"), open) {
        p.icon(crate::look::CHEVRON);
        crate::look::disclose(p.entity(), open);
    }
    for (part, s) in [("words", words), ("detail", detail)] {
        if let Some(p) = h.part(part) {
            p.text(s);
        }
    }
    // An argument with nothing to say takes no room, the room after it neither.
    if let Some(p) = h.part("arg") {
        p.text(arg);
        room(p, "arg", arg.is_empty());
    }
    // A status icon where one says it, nothing (and no room) where none does.
    let mut said = String::new();
    for part in ["glyph", "state"] {
        if let Some(p) = h.part(part) {
            let name = status.filter(|(at, _)| *at == part).map(|(_, name)| name);
            let words = status_on(p, name);
            room(p, part, name.is_none());
            if !words.is_empty() {
                said = words;
            }
        }
    }
    match (said.is_empty(), tip.is_empty()) {
        (true, _) => tooltip(h, tip),
        (false, true) => tooltip(h, &said),
        (false, false) => tooltip(h, &format!("{said} \u{00B7} {tip}")),
    }
}

/// Fold line part `p` (its `part` in hn.ChatLineLook) to nothing (`gone`): no width, no room after it; or give it back
/// the prefab's own size (none: its natural width) and the room after it. Written only on change.
fn room(p: View<'_>, part: &str, gone: bool) {
    let e = p.entity();
    if gone == e.try_cloned::<&Size>().is_some_and(|z| z.w == Sizing::fixed(0.0)) {
        return;
    }
    if gone {
        p.set(Size { w: Sizing::fixed(0.0), h: Sizing::FIT });
        p.set(harness_native_ui_layout_api::Padding::default());
        return;
    }
    let Some(look) = view::prefab(e.world(), "hn.ChatLineLook").and_then(|l| View::of(l).part(part)) else {
        eprintln!("harness-native: the scene's hn.ChatLineLook has no {part}");
        return;
    };
    match look.entity().try_cloned::<&Size>() {
        Some(z) => {
            p.set(z);
        }
        None => {
            e.remove(Size::id());
        }
    }
    p.set(look.entity().try_cloned::<&harness_native_ui_layout_api::Padding>().unwrap_or_default());
}

/// Show chat status `name` (`hn.chat_status.<name>`, scene/widgets/chat_status.flecs) on icon node `v`: its glyph (or
/// its drawing, a Vector in its Stroke), its tone and, for one that breathes, the running dot's breath (src/look.rs) while it shows, so nothing moves once the agent
/// is done; `None` shows nothing. Returns its words (the tooltip of whatever shows it), empty for none. Written only on
/// change. The scene is compiled in, so a status it lacks is a bug.
fn status_on(v: View<'_>, name: Option<&str>) -> String {
    use crate::look::Breath;
    use harness_native_ui_look_api::Stroke;
    use harness_native_ui_text_api::{Icon, Vector};
    let e = v.entity();
    let Some(name) = name else {
        v.icon("");
        if e.has(Breath::id()) {
            e.remove(Breath::id());
        }
        if e.has(Vector::id()) {
            e.remove(Vector::id());
        }
        return String::new();
    };
    let Some(s) = view::prefab(e.world(), &format!("hn.chat_status.{name}")) else {
        eprintln!("harness-native: the scene has no hn.chat_status.{name} (scene/widgets/chat_status.flecs)");
        return status_on(v, None);
    };
    let Some(fill) = s.try_cloned::<&Fill>() else {
        eprintln!("harness-native: hn.chat_status.{name} has no Fill");
        return status_on(v, None);
    };
    // Its glyph, or its drawing (a Vector in its Stroke: the draw pass paints an Icon first, so the Icon goes).
    match (s.try_cloned::<&Icon>(), s.try_cloned::<&Vector>()) {
        (_, Some(vec)) => {
            if e.has(Icon::id()) {
                e.remove(Icon::id());
            }
            let Some(stroke) = s.try_cloned::<&Stroke>() else {
                eprintln!("harness-native: hn.chat_status.{name} has a Vector but no Stroke");
                return status_on(v, None);
            };
            if e.try_cloned::<&Stroke>() != Some(stroke) {
                v.set(stroke);
            }
            if e.try_cloned::<&Vector>().as_ref() != Some(&vec) {
                v.set(vec);
            }
        }
        (Some(glyph), None) => {
            if e.has(Vector::id()) {
                e.remove(Vector::id());
            }
            v.icon(glyph.glyph.as_str());
        }
        (None, None) => {
            eprintln!("harness-native: hn.chat_status.{name} has neither an Icon nor a Vector");
            return status_on(v, None);
        }
    }
    if e.try_cloned::<&Fill>() != Some(fill) {
        v.set(fill);
    }
    match (s.try_cloned::<&Breath>(), e.has(Breath::id())) {
        (Some(b), false) => {
            v.set(b);
        }
        (None, true) => {
            e.remove(Breath::id());
        }
        (Some(_), true) | (None, false) => {}
    }
    s.try_cloned::<&Tooltip>().map(|t| t.text.as_str().to_owned()).unwrap_or_default()
}

/// Set node `v`'s tooltip to `s`, or take it away when `s` is empty (written only on change).
fn tooltip(v: View<'_>, s: &str) {
    let had = v.entity().try_cloned::<&Tooltip>();
    if s.is_empty() {
        if had.is_some() {
            v.entity().remove(Tooltip::id());
        }
    } else if had.map_or(true, |t| t.text.as_str() != s) {
        v.set(Tooltip { text: s.into() });
    }
}

impl App {
    /// Every Draft editor uses the same TextEdit/caret primitive and Ghostty blink preference, with no overlay-specific cursor.
    pub(in crate::app) fn sync_draft_caret(&self, text: View<'_>, units: [u32; 4], focused: bool) {
        let old = text.entity().try_cloned::<&TextEdit>().unwrap_or_default();
        let [caret, anchor, mark_lo, mark_hi] = units;
        let moved = [old.caret, old.anchor, old.mark_lo, old.mark_hi] != units || (focused && !old.focused);
        let next = TextEdit {
            caret, anchor, mark_lo, mark_hi, focused,
            blink: self.look.themes.get(usize::from(self.dark)).map_or(old.blink, |theme| theme.blink),
            since: if moved { self.time } else { old.since }, ..old
        };
        if next != old { text.set(next); }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A transcript of the events of before schema 1 `lines` (JSON, as a log held them), in the test heap.
    fn transcript_of(lines: &[Value]) -> Result<Transcript, String> {
        let a = wire::test_al();
        let mut t = Transcript::new_in(a);
        for l in lines {
            let e = wire::Event::from_json(l, a);
            t.apply(&e.ok_or_else(|| format!("no event: {l:?}"))?);
        }
        Ok(t)
    }

    /// What of a block still streaming may show: whole words, never a bold run or code span still open, never a line that
    /// so far only opens a list item, a heading or a fence; all of it once done.
    /// An aside is left by taking the spaces it starts with: what follows stays, the caret keeps its place in it, and a
    /// draft that is no aside is left alone.
    #[test]
    fn leaving_an_aside_keeps_the_words() {
        let mut d = Draft { text: "  why".into(), caret: 4, anchor: 4, ..Draft::default() };
        assert!(d.leave_aside());
        assert_eq!((d.text.as_str(), d.caret, d.anchor), ("why", 2, 2));
        assert!(!d.leave_aside());
        let mut blank = Draft { text: " ".into(), ..Draft::default() };
        assert!(blank.leave_aside());
        assert_eq!((blank.text.as_str(), blank.caret), ("", 0));
    }

    /// A page a step opened is the browser pane's to show: its shown value draws nothing in the transcript.
    #[test]
    fn a_page_draws_nothing_in_the_transcript() {
        let a = wire::test_al();
        let page = blaze_data::value!(in a; {"t": "browser", "view": "4", "url": "https://x", "title": "", "pane": true});
        assert!(empty_value(&page));
        assert_eq!(steps::pane_view(&page), Some(4), "the browser pane's to show");
    }

    #[test]
    fn streaming_words_show_only_what_more_cannot_change() {
        fn at(t: &str) -> &str {
            &t[..settled_len(t, false, &harness_native_ui_inline::Forms::default())]
        }
        assert_eq!(at("The quick bro"), "The quick ");
        assert_eq!(at("see **the bo"), "see ");
        assert_eq!(at("see **the** bo"), "see **the** ");
        assert_eq!(at("run `cargo te"), "run ");
        assert_eq!(at("Done.\n\n- "), "Done.\n\n");
        assert_eq!(at("Done.\n12. "), "Done.\n");
        assert_eq!(at("Done.\n```rus"), "Done.\n");
        assert_eq!(at("```\nlet a = **b "), "```\nlet a = **b ");
        assert_eq!(settled_len("half a wo", true, &harness_native_ui_inline::Forms::default()), 9);
        // A component still coming is held back whole; one that is whole shows; a type's angle brackets are words.
        let on = |t: &str| t[..settled_len_with(t, false, |n| n == "Cite" || n == "Path")].to_owned();
        assert_eq!(on("Use <Cite loc=\"/a.md\" line={3}>as few "), "Use ");
        assert_eq!(on("Use <Cite loc=\"/a.md\" "), "Use ");
        assert_eq!(on("Use <Cite loc=\"/a.md\">as few</Cite> agents no"), "Use <Cite loc=\"/a.md\">as few</Cite> agents ");
        assert_eq!(on("See <Path loc=\"/a\" /> and mo"), "See <Path loc=\"/a\" /> and ");
        assert_eq!(on("a Vec<T> is fi"), "a Vec<T> is ");
    }

    /// A run is one folded line and nothing under it, its table and its failure included, until the person opens it; its
    /// words say what failed; opened, its cells' outputs show (the table as a one-line preview, folded); a cell that drew
    /// is its view, no line over it.
    #[test]
    fn runs_fold_to_one_line_and_open_only_when_asked() -> Result<(), String> {
        let a = wire::test_al();
        let cell = |id: &str, exec: Value, value: Value, ui: Value| {
            vec![
                blaze_data::value!(in a; {"ev": "tool_call", "block": id, "name": "ts", "input": {"code": "x"}}),
                blaze_data::value!(in a; {"ev": "tool_result", "block": id, "text": "", "error": false}),
                blaze_data::value!(in a; {"ev": "tool_detail", "block": id, "status": "done", "ms": 3, "code": "x",
                    "effects": [exec], "value": value, "ui": ui}),
            ]
        };
        let exec = |code: u8, out: &str| {
            blaze_data::value!(in a; {"kind": "exec", "done": "Ran x", "status": if code == 0 { "ok" } else { "error" },
                "detail": format!("exit {code}"), "value": {"t": "text", "v": out}})
        };
        let table = blaze_data::value!(in a; {"t": "table", "total": 1, "rows": [["abc", "t"]],
            "cols": [{"name": "hash", "type": "string"}, {"name": "author", "type": "string"}]});
        let view = blaze_data::value!(in a; {"type": "Text", "props": {}, "children": ["hi"]});
        let mut lines = vec![blaze_data::value!(in a; {"ev": "user", "text": "go"})];
        lines.extend(cell("a", exec(1, "boom"), Value::Null, Value::Null));
        lines.extend(cell("b", exec(0, "abc|t"), table, Value::Null));
        lines.extend(cell("c", exec(0, "ok"), Value::Null, Value::Null));
        lines.extend(cell("d", blaze_data::value!(in a; {"kind": "exec", "done": "Ran y", "status": "ok", "detail": "exit 0",
            "value": {"t": "text", "v": ""}}), Value::Null, view));
        lines.push(blaze_data::value!(in a; {"ev": "block", "block": "m", "kind": "text", "text": "Done."}));
        lines.push(blaze_data::value!(in a; {"ev": "turn_end", "ok": true, "stop": "end_turn"}));
        let t = transcript_of(&lines)?;
        let (fold, cut) = (HashMap::new(), HashMap::new());
        let (rows, nested) = rows_nested(&t, Shows { fold: &fold, cut: &cut, all: true, fx: memo().cx() });
        let kinds: Vec<(&str, &str)> = rows.iter().map(|(k, r)| (k.as_str(), r.prefab())).collect();
        assert_eq!(kinds[1].1, "hn.StepLineFailed", "{kinds:?}");
        assert!(matches!(&rows[1].1, Row::Steps(l) if !l.open && !l.why.is_empty() && l.words.contains("couldn't")), "{kinds:?}");
        // Nothing under the folded run: no failure, no table, no output.
        assert!(nested.is_empty(), "{kinds:?}");
        assert!(matches!(&rows[2].1, Row::Ui { block, code: false, .. } if block == "d"), "{kinds:?}");
        assert_eq!(rows.len(), 4, "user, run, view, prose: {kinds:?}");
        // Opened, its cells' outputs show; the table only as its folded preview.
        let key = rows[1].0.clone();
        let opened = super::rows(&t, Shows { fold: &HashMap::from([(key, true)]), cut: &cut, all: true, fx: memo().cx() });
        let shown: Vec<&str> = opened.iter().map(|(_, r)| r.prefab()).collect();
        assert!(opened.iter().any(|(_, r)| matches!(r, Row::Out(steps::Out::Value { open: false, .. }))), "{shown:?}");
        assert!(!opened.iter().any(|(_, r)| matches!(r, Row::Grid { .. })), "{shown:?}");
        // The view's code button shows the cell's code under the view.
        let code = HashMap::from([(code_key("d"), true)]);
        let cut = HashMap::new();
        let shown = super::rows(&t, Shows { fold: &code, cut: &cut, all: true, fx: memo().cx() });
        assert!(matches!(&shown[3].1, Row::Code { lang, .. } if lang == "ts"), "{:?}", shown.iter().map(|(_, r)| r.prefab()).collect::<Vec<_>>());
        // By default a finished turn is its message (its steps button standing for how it got there), the view a cell drew,
        // and its answer; opened, its line (naming what failed) shows, and the steps nested under it.
        let fold = HashMap::new();
        let (turned, nested) = rows_nested(&t, Shows { fold: &fold, cut: &cut, all: false, fx: memo().cx() });
        let kinds: Vec<&str> = turned.iter().map(|(_, r)| r.prefab()).collect();
        assert_eq!(turned.len(), 3, "message, view, answer (the turn's line folded away): {kinds:?}");
        assert!(matches!(&turned[0].1, Row::User(_, _, Some((k, false))) if k == "turn:0"), "its steps button: {kinds:?}");
        assert!(matches!(&turned[1].1, Row::Ui { block, .. } if block == "d"), "{kinds:?}");
        assert!(matches!(&turned[2].1, Row::Prose(s) if s == "Done."), "{kinds:?}");
        assert!(nested.is_empty());
        let open = HashMap::from([("turn:0".to_owned(), true)]);
        let (all, nested) = rows_nested(&t, Shows { fold: &open, cut: &cut, all: false, fx: memo().cx() });
        assert!(matches!(&all[1].1, Row::Steps(l) if l.key == "turn:0" && l.open && l.words.contains("couldn't")), "opened, its line names what failed");
        // Its steps are one run, whose line the turn's already is: the run's outputs show under the turn's line, with no
        // second line of the same marks inside it.
        assert_eq!(all.iter().filter(|(_, r)| matches!(r, Row::Steps(_))).count(), 1, "opened, one line: {:?}", all.iter().map(|(_, r)| r.prefab()).collect::<Vec<_>>());
        assert!(all.iter().any(|(k, r)| matches!(r, Row::Out(_)) && nested.contains(k)), "opened, its run's outputs show nested");
        assert_eq!(all.last().map(|(_, r)| r.prefab()), Some("hn.ChatProse"), "the answer stays last");
        Ok(())
    }

    /// How long something ran reads as a person says it, and the turn's chip names the step its cell is on (a command
    /// by what it runs), never the tool, with how long that step has run.
    #[test]
    fn the_turn_chip_names_the_step_and_its_time() -> Result<(), String> {
        let a = wire::test_al();
        assert_eq!([ran_for(12_000), ran_for(80_000), ran_for(360_000), ran_for(3_900_000)], ["12 s", "1 min 20 s", "6 min", "1 h 5 min"]);
        let lines = [
            blaze_data::value!(in a; {"ev": "session", "agent": "claude", "model": "m"}),
            blaze_data::value!(in a; {"ev": "user", "text": "check it", "ts": 1_000}),
            blaze_data::value!(in a; {"ev": "busy", "busy": true, "ts": 1_000}),
            blaze_data::value!(in a; {"ev": "tool_call", "block": "c", "name": "mcp__harness__ts", "input": {"code": "await follow('blaze check')"}, "ts": 2_000}),
            blaze_data::value!(in a; {"ev": "tool_detail", "block": "c", "cell": "repl.t1", "status": "running", "code": "",
                "effects": [{"kind": "read", "doing": "Reading a.rs", "done": "Read a.rs", "status": "ok"},
                            {"kind": "exec", "doing": "Running blaze check", "target": "cd /x && blaze check", "status": "running", "started_ms": 4_000}]}),
            blaze_data::value!(in a; {"ev": "user", "text": "and then land it", "ts": 5_000}),
            blaze_data::value!(in a; {"ev": "busy", "busy": true, "ts": 5_000}),
        ];
        let t = transcript_of(&lines)?;
        let home = "/home/t";
        let c = turn_chip(&t, 4_000 + 360_000, home);
        assert_eq!((c.words.as_str(), c.took.as_str()), ("blaze check", "6 min"));
        assert!(c.pop.iter().any(|l| matches!(l, PopLine::Step(_, s) if s.verb == "Read a.rs")), "its card lists the steps so far");
        assert!(
            c.pop.iter().any(|l| matches!(l, PopLine::Step(_, s) if s.verb == "Running" && s.what == "blaze check" && !s.path)),
            "a command: its verb in words, what it runs in the code face"
        );
        let read = StepWords::of("Read /Volumes/x/crates/a.rs", "/Volumes/x/crates/a.rs", false, home);
        assert_eq!((read.verb.as_str(), read.what.as_str(), read.path), ("Read", "/Volumes/x/crates/a.rs", true), "a path, cut in its middle");
        let failed = StepWords::of("Couldn't run git -C /x fetch", "git -C /x fetch", true, home);
        assert_eq!((failed.verb.as_str(), failed.what.as_str()), ("Couldn't run", "git -C /x fetch"));
        // The message sent meanwhile waits over the composer, not in the transcript, until Claude takes it.
        assert!(t.queued.iter().copied().eq([2]));
        let (fold, cut) = (HashMap::new(), HashMap::new());
        let shown = rows(&t, Shows { fold: &fold, cut: &cut, all: false, fx: memo().cx() });
        assert!(!shown.iter().any(|(_, r)| matches!(r, Row::User(s, ..) if s == "and then land it")));
        Ok(())
    }

    /// A pull request or issue said alone, as its own paragraph once its words are whole, is its card; in a sentence, or
    /// next to other words, it stays a chip in the prose.
    #[test]
    fn a_ref_alone_is_its_card() {
        let mut out = Vec::new();
        blocks("Landed it:\n\n<PR repo=\"indexable-inc/blaze\" n={1904} />\n\nSee <PR repo=\"a/b\" n={2} /> too.", false, &mut out, memo().cx());
        let kinds: Vec<&str> = out.iter().map(Row::prefab).collect();
        assert_eq!(kinds, ["hn.ChatProse", "hn.ChatRefCard", "hn.ChatProse"], "{kinds:?}");
        let held = memo();
                let fx = held.cx();
        assert!(alone_ref("<Issue repo=\"a/b\" n={3}>the bug</Issue>", fx));
        assert!(!alone_ref("<PR repo=\"a/b\" n={1} /> and <PR repo=\"a/b\" n={2} />", fx));
        assert!(!alone_ref("<Path loc=\"/x\" />", fx), "only a pull request or issue has a card");
        let mut live = Vec::new();
        blocks("<PR repo=\"a/b\" n={1} />", true, &mut live, memo().cx());
        assert_eq!(live.iter().map(Row::prefab).collect::<Vec<_>>(), ["hn.ChatProse"], "still streaming, a chip until it is whole");
    }

    #[test]
    fn markdown_splits_into_rows() {
        let mut out = Vec::new();
        blocks("# Title\n\nSome *words*\nwrapped.\n\n- one\n  more\n- two\n\n```ts\nconst x = 1;\n```\n> quoted", false, &mut out, memo().cx());
        let kinds: Vec<&str> = out.iter().map(Row::prefab).collect();
        assert_eq!(kinds, ["hn.ChatH1", "hn.ChatProse", "hn.ChatItem", "hn.ChatItem", "hn.ChatCode", "hn.ChatQuote"]);
        assert!(matches!(&out[1], Row::Prose(s) if s == "Some *words*\nwrapped."));
        assert!(matches!(&out[2], Row::ListItem { text, .. } if text == "one\nmore"));
        // An ordered item and a task take their own markers' prefabs (a number and a box at the words' size).
        let mut out = Vec::new();
        blocks("1. first
        2. second
        - [ ] todo
        - [x] done", false, &mut out, memo().cx());
        let kinds: Vec<&str> = out.iter().map(Row::prefab).collect();
        assert_eq!(kinds, ["hn.ChatItemNumber", "hn.ChatItemNumber", "hn.ChatItemTask", "hn.ChatItemTask"]);
    }

    /// A displayed formula on lines of its own (`$$…$$`, `\[…\]`, one line or several) or in a ```math fence is a row of its
    /// own, breaking the paragraph round it; one RaTeX cannot read is a card of its source, as a ```latex fence always is;
    /// `$$` inside a sentence, or one not closed yet, stays in the words.
    #[test]
    fn displayed_math_is_a_row_of_its_own() {
        let src = "Take $x$:\n$$\n\\frac{a}{b}\n$$\nso\n\n\\[ x^2 \\]\n\n```math\n\\sum_i i\n```\n\n```latex\nx^2\n```\n\n$$\\frac{1}{$$\n\nsay $$x$$ here";
        let mut out = Vec::new();
        blocks(src, false, &mut out, memo().cx());
        let kinds: Vec<&str> = out.iter().map(Row::prefab).collect();
        assert_eq!(kinds, ["hn.ChatProse", "hn.ChatMath", "hn.ChatProse", "hn.ChatMath", "hn.ChatMath", "hn.ChatCode", "hn.ChatCode", "hn.ChatProse"]);
        let tex: Vec<&str> = out.iter().filter_map(|r| if let Row::Math(t) = r { Some(t.as_str()) } else { None }).collect();
        assert_eq!(tex, ["\\frac{a}{b}", "x^2", "\\sum_i i"]);
        assert!(matches!(&out[6], Row::Code { lang, text } if lang == "latex" && text == "\\frac{1}{"), "{:?}", out[6].prefab());
        assert_eq!(out[1].markdown(memo().cx()).as_deref(), Some("$$\n\\frac{a}{b}\n$$"), "copied whole as its source");
        let mut live = Vec::new();
        blocks("so\n\n$$\n\\frac{a}{", true, &mut live, memo().cx());
        assert_eq!(live.iter().map(Row::prefab).collect::<Vec<_>>(), ["hn.ChatProse", "hn.ChatProse"], "unclosed, its words for now");
    }

    /// A markdown table becomes one table row: typed cells, its alignment, numbers at the end; while it streams, its last
    /// line (maybe cut) waits, and a table still on its header shows as nothing yet.
    #[test]
    fn markdown_tables_become_tables() -> Result<(), String> {
        use view::table::{Align, Kind};
        let src = "Here:\n\n| name | `a|b` | n |\n|:-|:-:|-|\n| **x** | y \\| z | 12 |\n| [w](https://w.io) | | 3.5 |\n\nafter";
        let mut out = Vec::new();
        blocks(src, false, &mut out, memo().cx());
        let kinds: Vec<&str> = out.iter().map(Row::prefab).collect();
        assert_eq!(kinds, ["hn.ChatProse", "hn.ChatTable", "hn.ChatProse"]);
        let Some(Row::Table(t)) = out.get(1) else { return Err(format!("missing table in {kinds:?}")) };
        assert_eq!(t.cols.iter().map(|c| c.name.as_str()).collect::<Vec<_>>(), ["name", "a|b", "n"]);
        assert_eq!(t.cols.iter().map(|c| c.align).collect::<Vec<_>>(), [Align::Start, Align::Center, Align::Auto]);
        assert_eq!(t.rows.len(), 2);
        assert_eq!(t.cell(0, 2).kind, Kind::Number);
        assert_eq!(t.align(2), Align::End);
        assert_eq!(t.row_markdown(0), "| name | a\\|b | n |\n| :-- | :-: | --- |\n| **x** | y \\| z | 12 |");

        // Streaming: the cut last line waits; a header alone shows nothing.
        let mut live = Vec::new();
        blocks("| a | b |\n|---|---|\n| 1 | 2 |\n| 3", true, &mut live, memo().cx());
        let Some(Row::Table(t)) = live.first() else { return Err("no table while streaming".into()) };
        assert_eq!(t.rows.len(), 1);
        let mut head = Vec::new();
        blocks("Hi\n\n| a | b |", true, &mut head, memo().cx());
        assert_eq!(head.iter().map(Row::prefab).collect::<Vec<_>>(), ["hn.ChatProse"]);
        Ok(())
    }

    /// Property: a mention is one thing. The caret steps over it, erasing back takes it whole, typing before it
    /// moves it, it is sent and saved as `@<path>` and comes back an atom, and the painter sets the composer's words
    /// as the draft's own text, so a caret's units mean the same place in both.
    #[test]
    fn a_mention_is_one_atom() -> Result<(), String> {
        let mut d = Draft::default();
        d.insert("see ");
        d.insert_atom("packages/harness/src/main.rs");
        d.insert(" now");
        let chip = format!("{HOLE}main.rs");
        assert_eq!(d.text, format!("see {chip} now"));
        assert_eq!(d.wire().0, "see @packages/harness/src/main.rs now");
        // Over it in one step each way, never inside.
        let end = 4 + chip.len();
        (d.caret, d.anchor) = (end, end);
        let to = d.target(Move::Left).ok_or("missing caret target")?;
        d.go(Move::Left, to, false);
        assert_eq!(d.caret, 4);
        let to = d.target(Move::Right).ok_or("missing caret target")?;
        d.go(Move::Right, to, false);
        assert_eq!(d.caret, end);
        // A press in it lands on its nearer edge; a word pressed in it is all of it.
        d.press(6, Unit::Cell);
        assert_eq!((d.anchor, d.caret), (4, 4));
        assert_eq!(d.press(7, Unit::Word), (4, end));
        assert_eq!(d.picked(), "@packages/harness/src/main.rs");
        // Typed before it, it moves; what the painter reads sets the same words.
        (d.caret, d.anchor) = (0, 0);
        d.insert("do ");
        assert_eq!(d.atoms[0].at, 7);
        let (shown, _) = d.shown_chips();
        let set = memo().cx().inline(&shown);
        assert_eq!(set.text, d.text);
        assert_eq!((set.tags.len(), set.tags[0].start, set.tags[0].end), (1, 7, 7 + units(&chip)));
        // Saved and read back, it is an atom again.
        let (wire, mentions) = d.wire();
        let back = Draft::from_wire(&wire, &mentions);
        assert_eq!((back.text.as_str(), &back.atoms), (d.text.as_str(), &d.atoms));
        // Erased back from its end, it goes whole; a pasted hole is a space.
        let end = d.atoms[0].at + d.atoms[0].len;
        (d.caret, d.anchor) = (end, end);
        d.erase(d.target(Move::Left).ok_or("missing caret target")?);
        assert_eq!((d.text.as_str(), d.atoms.len()), ("do see  now", 0));
        d.insert(&format!("a{HOLE}b"));
        assert!(!d.text.contains(HOLE));
        Ok(())
    }

    #[test]
    fn draft_edits_like_a_mac_text_field() -> Result<(), String> {
        let step = |d: &mut Draft, m: Move, select: bool| -> Result<(), String> {
            let to = d.target(m).ok_or("missing caret target")?;
            d.go(m, to, select);
            Ok(())
        };
        let mut d = Draft::default();
        d.insert("hello world");
        step(&mut d, Move::WordLeft, false)?;
        assert_eq!(d.caret, 6);
        step(&mut d, Move::WordRight, true)?;
        assert_eq!(d.selected(), "world");
        d.insert("there");
        assert_eq!(d.text, "hello there");
        d.erase(d.target(Move::WordLeft).ok_or("missing caret target")?);
        assert_eq!(d.text, "hello ");
        assert_eq!(d.span(2, Unit::Word), (0, 5));
        assert_eq!(word_around("a \u{e9}t\u{e9} b", 4), (2, 7));
        Ok(())
    }

    /// A copy across the transcript takes the rows it covers whole as markdown, and the cut ones as they show (the
    /// markdown markers out, counted in UTF-16).
    #[test]
    fn a_transcript_copy_is_markdown_whole_and_shown_cut() {
        let rows: Vec<(String, Row)> = [
            Row::Prose("say **h\u{e9}llo** there".into()),
            Row::ListItem { depth: 0, mark: "\u{2022}".into(), text: "one".into() },
            Row::ListItem { depth: 0, mark: "\u{2022}".into(), text: "two".into() },
            Row::Code { lang: "rs".into(), text: "fn main() {}".into() },
        ]
        .into_iter()
        .enumerate()
        .map(|(i, r)| (format!("i{i}"), r))
        .collect();
        let at = |row, part, at| Spot { row, part, at };
        let held = memo();
                let fx = held.cx();
        assert_eq!(transcript_text(&rows, at(0, 0, 4), at(2, 1, 3), fx), "h\u{e9}llo there\n\n- one\n- two");
        assert_eq!(transcript_text(&rows, at(1, 0, 0), at(3, 0, 2), fx), "- one\n- two\n\nfn");
        assert_eq!(transcript_text(&rows, at(3, 0, 0), at(3, 0, 12), fx), "```rs\nfn main() {}\n```");
    }

    /// A copy across a drawn table's cells takes them a tab apart and its rows a line apart, an empty cell keeping its
    /// place; a url cell covered whole is its url, cut it is what shows; a card with no words of its own is taken whole.
    #[test]
    fn a_drawn_table_copies_as_tabbed_cells() {
        let a = wire::test_al();
        let ui = blaze_data::value!(in a; {"type": "Column", "props": {}, "children": [
            {"type": "Text", "props": {"text": "Cafes"}, "children": []},
            {"type": "Table", "props": {"columns": ["place", "away", "site"], "rows": [
                {"place": "Onda", "away": "", "site": "https://www.onda.example/menu"},
                {"place": "Tide", "away": "4 min", "site": null}]}, "children": []},
            {"type": "Button", "props": {"label": "More"}, "children": []}]});
        let held = memo();
        let fx = held.cx();
        let words = genui::texts(&ui, fx);
        let paths: Vec<&str> = words.iter().map(|t| &*t.path).collect();
        assert_eq!(paths[..3], ["body/g0/g0", "body/g0/g1/card/grid/scroll/inner/head/c0/text", "body/g0/g1/card/grid/scroll/inner/head/c1/text"]);
        assert_eq!(&*words[4].path, "body/g0/g1/card/grid/scroll/inner/body/r0/c0/text");
        assert_eq!((&*words[4].alt, &*words[5].alt), ("body/g0/g1/card/grid/stack/s0/title", "body/g0/g1/card/grid/stack/s0/fields/f1/value"));
        assert_eq!(words.last().map(|t| (&*t.path, t.src.as_str())), Some(("", "More")), "a control's label is copied, not placed");
        let rows = vec![("i0".to_owned(), Row::Ui { v: blaze_own::Arc::new_in(ui, a), cell: String::new(), block: String::new(), code: false })];
        let at = |part, at| Spot { row: 0, part, at };
        // From the header's second cell to the middle of the last row's first.
        assert_eq!(transcript_text(&rows, at(2, 0), at(7, 2), fx), "away\tsite\nOnda\t\thttps://www.onda.example/menu\nTi");
        // Inside the url cell: its host, as it shows.
        assert_eq!(transcript_text(&rows, at(6, 0), at(6, 4), fx), "onda");
        // Everything: the same words, whole.
        assert_eq!(
            transcript_text(&rows, at(0, 0), at(10, 4), fx),
            "Cafes\nplace\taway\tsite\nOnda\t\thttps://www.onda.example/menu\nTide\t4 min\tnull\nMore"
        );
        let button = blaze_data::value!(in a; {"type": "Button", "props": {"label": "Go"}, "children": []});
        let only = Row::Ui { v: blaze_own::Arc::new_in(button, a), cell: String::new(), block: String::new(), code: false };
        assert!(atomic(&only, fx), "no words of its own to place a selection in");
        assert_eq!(only.markdown(fx).as_deref(), Some("Go"));
    }
}
