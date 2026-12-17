//! A chat session's state from its agent-neutral events (harness-proto's `event`; harness/src/chat/mod.rs has the table of
//! what each means). This is the one reducer of a chat's events: the daemon folds every event it records through it (the
//! chat's title, model, busy state and the agent's own session id for a resume), the daemon's restore of a past chat folds
//! the log file through it, and the app folds the events an attach sends through it to draw the transcript.
//!
//! Partials (`block_start`, `delta`, `tool_start`, `tool_delta`) grow an item, and the final (`block`, `tool_call`)
//! replaces what they grew. A `tool_detail` (what a harness REPL cell a tool call ran did: its steps and value) is kept by
//! its call's block beside the items, whole each time, whichever comes first. Nothing here knows which agent wrote it.
//!
//! [`Transcript::feed`] takes the bytes of a chat attach stream (its event frames, harness-proto's `T_EVENT`) in any
//! pieces and returns what it skipped ([`Fed`]) for its driver to say; [`Transcript::apply`] one typed event.
//!
//! Sans-IO, on bstd: a transcript holds everything in the allocator it was made with ([`Transcript::new_in`]); the free
//! functions that make text take theirs.
#![no_std]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]

pub mod group;

use core::alloc::{Allocator, AllocatorClone};

use blaze_data::Value;
use blaze_own::{AllocFailure, Arc, BTreeMap, CloneIn, DefaultIn, String, VecDeque};
use harness_proto::OwnedVec;
use blaze_text::{Put, Show, Writes};
#[cfg(test)]
use blaze_text::text_in;
use harness_proto::cbor;
use harness_proto::event::{self as ev, Body, Event, Kind};
use harness_proto::frame::{self, FrameError};

/// One thing the transcript shows, in the order it happened.
#[derive(Clone, Debug, PartialEq)]
pub enum Item<A: Allocator> {
    /// What the person sent: their words and the pictures with them (absolute paths).
    User { text: String<A>, images: OwnedVec<String<A>, A> },
    /// The agent's words (markdown), streaming until `done`.
    Text { block: String<A>, text: String<A>, done: bool },
    /// The agent's reasoning, streaming until `done`.
    Thinking { block: String<A>, text: String<A>, done: bool },
    /// A tool call: its name, its input (JSON; partial text while it streams) and, once it came, its result.
    Tool { block: String<A>, name: String<A>, input: Value<A>, partial: String<A>, result: Option<ToolResult<A>>, done: bool },
    /// Something said about the conversation (it was interrupted).
    Note { text: String<A> },
    /// The agent failed.
    Error { text: String<A> },
    /// A turn ended: how (`end_turn`, `interrupted`, `error`), how long it took and what it cost.
    TurnEnd { ok: bool, stop: String<A>, duration_ms: Option<u64>, cost_usd: Option<f64> },
}

#[derive(Clone, Debug, PartialEq)]
pub struct ToolResult<A: Allocator> {
    pub text: String<A>,
    pub error: bool,
}

/// What a harness REPL cell a tool call ran did (`tool_detail`, harness/src/chat/mod.rs): its steps outside the REPL and
/// its value. Values (`value`, a step's `value`) stay JSON in the kernel's shape (mcp/src/shown.ts): `{t: table | record |
/// list, cols, rows, total}`, `{t: scalar, type, v}`, `{t: text, v, total}`, `{t: error, message, stack}`, or null; shared,
/// so a row that draws one holds it without a copy.
#[derive(PartialEq)]
pub struct Detail<A: Allocator> {
    /// The cell, `<repl>.<task>`: what an event from the UI it draws names (`Request::UiEvent`).
    pub cell: String<A>,
    /// `running`, `done` or `error`.
    pub status: String<A>,
    pub ms: Option<u64>,
    pub code: String<A>,
    pub effects: OwnedVec<Effect<A>, A>,
    /// Steps past the kernel's cap, not kept.
    pub dropped: u64,
    pub value: Arc<Value<A>, A>,
    /// What the cell draws (Svelte markup in the kernel, `mcp/src/ui/`): a `{type, props, children}` tree or a list of
    /// them, or null.
    pub ui: Arc<Value<A>, A>,
    pub logs: String<A>,
}

/// One step a cell took outside the REPL (mcp/src/effects.ts).
#[derive(PartialEq)]
pub struct Effect<A: Allocator> {
    /// `exec`, `read`, `write`, `delete`, `net`, `search`, `spawn` or `sql`.
    pub kind: String<A>,
    /// Its words while it runs and once it is done.
    pub doing: String<A>,
    pub done: String<A>,
    pub target: String<A>,
    /// `running`, `ok` or `error`.
    pub status: String<A>,
    /// When it started (ms since the epoch), when the kernel said.
    pub started_ms: Option<u64>,
    pub ms: Option<u64>,
    pub detail: String<A>,
    pub value: Arc<Value<A>, A>,
}

/// By hand: the shared values' `Arc` clones only with an allocator its clones may free each other's blocks with.
impl<A: AllocatorClone> Clone for Detail<A> {
    fn clone(&self) -> Self {
        Self {
            cell: self.cell.clone(),
            status: self.status.clone(),
            ms: self.ms,
            code: self.code.clone(),
            effects: self.effects.clone(),
            dropped: self.dropped,
            value: Arc::clone(&self.value),
            ui: Arc::clone(&self.ui),
            logs: self.logs.clone(),
        }
    }
}

/// By hand, as [`Detail`]'s.
impl<A: AllocatorClone> Clone for Effect<A> {
    fn clone(&self) -> Self {
        Self {
            kind: self.kind.clone(),
            doing: self.doing.clone(),
            done: self.done.clone(),
            target: self.target.clone(),
            status: self.status.clone(),
            started_ms: self.started_ms,
            ms: self.ms,
            detail: self.detail.clone(),
            value: Arc::clone(&self.value),
        }
    }
}

/// Empty, its values null: what a view builds a detail from field by field (the app's gallery).
impl<A: Allocator + Copy> DefaultIn<A> for Detail<A> {
    fn try_default_in(alloc: A) -> Result<Self, AllocFailure> {
        Ok(Self {
            cell: String::new_in(alloc),
            status: String::new_in(alloc),
            ms: None,
            code: String::new_in(alloc),
            effects: OwnedVec::new_in(alloc),
            dropped: 0,
            value: Arc::try_new_in(Value::Null, alloc).map_err(|r| r.why)?,
            ui: Arc::try_new_in(Value::Null, alloc).map_err(|r| r.why)?,
            logs: String::new_in(alloc),
        })
    }
}

/// Empty, its value null.
impl<A: Allocator + Copy> DefaultIn<A> for Effect<A> {
    fn try_default_in(alloc: A) -> Result<Self, AllocFailure> {
        Ok(Self {
            kind: String::new_in(alloc),
            doing: String::new_in(alloc),
            done: String::new_in(alloc),
            target: String::new_in(alloc),
            status: String::new_in(alloc),
            started_ms: None,
            ms: None,
            detail: String::new_in(alloc),
            value: Arc::try_new_in(Value::Null, alloc).map_err(|r| r.why)?,
        })
    }
}

impl<A: Allocator + Copy> Detail<A> {
    /// The event's detail copied into `alloc`, its values shared from here on.
    fn of<B: Allocator>(d: &ev::Detail<B>, alloc: A) -> Self {
        let mut effects = OwnedVec::with_capacity_in(d.effects.len().min(256), alloc);
        effects.extend(d.effects.iter().map(|e| Effect {
            kind: e.kind.clone_in(alloc),
            doing: e.doing.clone_in(alloc),
            done: e.done.clone_in(alloc),
            target: e.target.clone_in(alloc),
            status: e.status.clone_in(alloc),
            started_ms: e.started_ms,
            ms: e.ms,
            detail: e.detail.clone_in(alloc),
            value: Arc::new_in(e.value.copy_in(alloc), alloc),
        }));
        Self {
            cell: d.cell.clone_in(alloc),
            status: d.status.clone_in(alloc),
            ms: d.ms,
            code: d.code.clone_in(alloc),
            effects,
            dropped: d.effects_dropped,
            value: Arc::new_in(d.value.copy_in(alloc), alloc),
            ui: Arc::new_in(d.ui.copy_in(alloc), alloc),
            logs: d.logs.clone_in(alloc),
        }
    }
}

/// A session's transcript and what the status line shows, all of it in one allocator.
pub struct Transcript<A: Allocator> {
    pub items: OwnedVec<Item<A>, A>,
    /// A turn is in flight.
    pub busy: bool,
    /// When the turn in flight began, and when its newest item (a block, a call, a message) began (ms since the epoch,
    /// the events' own stamps): how long it and its current step have run. None outside a turn.
    pub turn_since: Option<u64>,
    pub step_since: Option<u64>,
    pub agent: String<A>,
    pub model: String<A>,
    /// The reasoning effort it runs with; empty when its `session` event did not say.
    pub effort: String<A>,
    /// The agent's own id for the conversation (Claude's session id, Codex's thread id): what resumes it. Empty when the
    /// log never said (a chat recorded before `session` events carried it).
    pub session_id: String<A>,
    /// The models the agent offers (its latest `models` event); empty when it never listed them.
    pub models: OwnedVec<ev::ModelChoice<A>, A>,
    /// The person's latest choice of model (a [`ev::ModelChoice::id`]) and of effort (`choice` events); empty when they
    /// never chose. What a resume starts the agent with.
    pub chosen_model: String<A>,
    pub chosen_effort: String<A>,
    /// How much of the model's context window the conversation fills, as the agent last said (its `context` event: the
    /// tokens, the window (0: unknown), the last call's split and the parts); None before it said.
    pub context: Option<ev::ContextUse<A>>,
    /// How much of the person's plan is used, window by window, as the agent last said in this chat (its latest `plan`
    /// event), and when it said it (the event's stamp, ms since the epoch): the account's, so the app shows the latest of
    /// any chat of the same agent kind. Empty before it said.
    pub plan: OwnedVec<ev::PlanWindow<A>, A>,
    pub plan_at: u64,
    /// What the conversation has cost so far (the sum of its turns' `cost_usd`); None while no turn said.
    pub cost_usd: Option<f64>,
    /// The first user message's first line, cut to [`TITLE_CHARS`].
    pub title: String<A>,
    /// Moves on every change (what the view redraws on).
    pub rev: u64,
    /// Each tool call's REPL cell, by the call's block.
    pub details: BTreeMap<String<A>, Detail<A>, A>,
    /// When each tool call began (its first event's `ts`, ms since the epoch), by its block.
    pub started: BTreeMap<String<A>, u64, A>,
    /// The person's messages sent while a turn was in flight that the agent has not taken yet (their items' indices,
    /// oldest first): Claude takes what waits with its next tool result, or as its turn ends; Codex one a turn, as the
    /// turn before it ends (the daemon's adapter queues them).
    pub queued: VecDeque<usize, A>,
    /// The item each block id is, for its deltas and its final form.
    at: BTreeMap<String<A>, usize, A>,
    /// Bytes of a frame not finished yet.
    buf: frame::Bytes<A>,
}

/// Two transcripts are equal when they hold the same conversation: the redraw counter, a part frame not finished yet and
/// when things began (a reattach replays a call's whole event in place of its partials, so its stamps differ) are
/// bookkeeping, not state. (`A: PartialEq` because harness-proto's event types derive theirs.)
impl<A: Allocator + PartialEq> PartialEq for Transcript<A> {
    fn eq(&self, o: &Self) -> bool {
        (&self.models, &self.chosen_model, &self.chosen_effort, &self.context, &self.plan, self.plan_at, self.cost_usd)
            == (&o.models, &o.chosen_model, &o.chosen_effort, &o.context, &o.plan, o.plan_at, o.cost_usd)
            && (&self.items, self.busy, &self.agent, &self.model, &self.effort, &self.session_id, &self.title, &self.details, &self.at)
                == (&o.items, o.busy, &o.agent, &o.model, &o.effort, &o.session_id, &o.title, &o.details, &o.at)
            && self.queued == o.queued
    }
}

impl<A: Allocator + Copy> DefaultIn<A> for Transcript<A> {
    fn try_default_in(alloc: A) -> Result<Self, AllocFailure> {
        Ok(Self::new_in(alloc))
    }
}

/// How many characters of the first user line a title keeps.
pub const TITLE_CHARS: usize = 60;

/// A chat's title from its first user message, in `alloc`: its first line with words on it (a heading's or a quote's
/// marks taken off), its whitespace folded to single spaces, cut at the last word that fits in [`TITLE_CHARS`] with an
/// ellipsis (a first word longer than that is cut inside it), and no comma or colon left before the ellipsis.
#[must_use]
pub fn title_of<A: Allocator>(text: &str, alloc: A) -> String<A> {
    let first = text
        .lines()
        .map(|l| l.trim().trim_start_matches(['#', '>']).trim())
        .find(|l| !l.is_empty())
        .unwrap_or("");
    let mut s = String::new_in(alloc);
    let mut n = 0;
    for word in first.split_whitespace() {
        let len = word.chars().count();
        let gap = usize::from(n > 0);
        if n + gap + len > TITLE_CHARS {
            if n == 0 {
                s.extend(word.chars().take(TITLE_CHARS));
            }
            let kept = s.trim_end_matches([',', ';', ':', '-', '.', ' ']).len();
            s.truncate(kept);
            s.push('\u{2026}');
            return s;
        }
        if gap == 1 {
            s.push(' ');
        }
        s.push_str(word);
        n += gap + len;
    }
    s
}

/// `to` becomes `text`, in the memory it already has where it fits.
fn set<A: Allocator>(to: &mut String<A>, text: &str) {
    to.clear();
    to.push_str(text);
}

/// What [`Transcript::feed`] could not apply, for its driver to say (`#[must_use]`: a skipped frame is a schema bug, never
/// a torn write, so it is not to go unsaid). Its [`Show`] form is the lines to log.
#[must_use]
pub struct Fed<A: Allocator> {
    /// Each event frame that is not an event (why, as harness-proto's decoder says), in order; each was skipped.
    pub skipped: OwnedVec<cbor::Error<A>, A>,
    /// A refused header or allocation. The remaining bytes in this feed were dropped.
    pub dropped: Option<FrameError>,
}

impl<A: Allocator> Fed<A> {
    /// Every whole frame was applied.
    #[must_use]
    pub fn is_clean(&self) -> bool {
        self.skipped.is_empty() && self.dropped.is_none()
    }
}

impl<A: Allocator> Show for Fed<A> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        for e in &self.skipped {
            out.str("harness-chat: an event frame that is not an event: ").show(e).char('\n');
        }
        if let Some(e) = &self.dropped {
            out.str("harness-chat: ").show(e).str("; the rest of the stream is dropped\n");
        }
    }
}

impl<A: Allocator + Copy> Transcript<A> {
    /// Empty, in `alloc` (nothing is allocated until the first event).
    #[must_use]
    pub fn new_in(alloc: A) -> Self {
        Self {
            items: OwnedVec::new_in(alloc),
            busy: false,
            turn_since: None,
            step_since: None,
            agent: String::new_in(alloc),
            model: String::new_in(alloc),
            effort: String::new_in(alloc),
            session_id: String::new_in(alloc),
            models: OwnedVec::new_in(alloc),
            chosen_model: String::new_in(alloc),
            chosen_effort: String::new_in(alloc),
            context: None,
            plan: OwnedVec::new_in(alloc),
            plan_at: 0,
            cost_usd: None,
            title: String::new_in(alloc),
            rev: 0,
            details: BTreeMap::new_in(alloc),
            started: BTreeMap::new_in(alloc),
            queued: VecDeque::new_in(alloc),
            at: BTreeMap::new_in(alloc),
            buf: frame::Bytes::new_in(alloc),
        }
    }

    /// What it holds its state in.
    #[must_use]
    pub fn allocator(&self) -> A {
        *self.buf.allocator()
    }

    /// Whether item `n` is a message of the person's the agent has not taken yet ([`Transcript::queued`]).
    #[must_use]
    pub fn is_queued(&self, n: usize) -> bool {
        // Indices are appended in item order and consumed from the front.
        let (first, second) = self.queued.as_slices();
        first.binary_search(&n).is_ok() || second.binary_search(&n).is_ok()
    }

    /// The name of tool call `block`, once its call came.
    #[must_use]
    pub fn tool_name(&self, block: &str) -> Option<&str> {
        match self.items.get(*self.at.get(block)?)? {
            Item::Tool { name, .. } => Some(name.as_str()),
            Item::User { .. } | Item::Text { .. } | Item::Thinking { .. } | Item::Note { .. } | Item::Error { .. } | Item::TurnEnd { .. } => None,
        }
    }

    /// The model and effort chat was spawned on (cmd+N's remembered choice), as its choice until its log says one: what
    /// its picker shows from its first frame, before its agent is up to say what it runs (Claude names its model only in
    /// its `init`, and its log has no `choice` for a launch's `--model`). A `choice` in the log replaces it; a `session`
    /// event leaves it, as it leaves any choice.
    pub fn start_on(&mut self, model: Option<&str>, effort: Option<&str>) {
        self.rev = self.rev.wrapping_add(1);
        if let Some(m) = model.filter(|m| self.chosen_model.is_empty() && !m.is_empty()) {
            set(&mut self.chosen_model, m);
        }
        if let Some(e) = effort.filter(|e| self.chosen_effort.is_empty() && !e.is_empty()) {
            set(&mut self.chosen_effort, e);
        }
    }

    /// Bytes of a chat attach stream: its whole event frames are applied, a part frame waits for the rest. A frame that
    /// is not an event (a schema bug, never a torn write: the socket carries whole frames) is skipped, and a header this
    /// schema refuses or a frame buffer that cannot grow drops the remaining bytes. [`Fed`] reports both.
    pub fn feed(&mut self, mut bytes: &[u8]) -> Fed<A> {
        let mut fed = Fed { skipped: OwnedVec::new_in(self.allocator()), dropped: None };
        while !bytes.is_empty() {
            // Validate the header before copying payload bytes. An attach may replay many frames in one slice.
            if self.buf.len() < frame::HEAD {
                let take = (frame::HEAD - self.buf.len()).min(bytes.len());
                let (Some(part), Some(rest)) = (bytes.get(..take), bytes.get(take..)) else { break };
                if let Err(error) = self.buf.try_extend_from_slice(part) {
                    fed.dropped = Some(FrameError::Allocation(error));
                    self.buf.clear();
                    break;
                }
                bytes = rest;
            }
            let Some(prefix) = self.buf.as_slice().get(..frame::HEAD) else { break };
            let Ok(header) = <&[u8; frame::HEAD]>::try_from(prefix) else { break };
            let (t, len) = match frame::check(header) {
                Ok(head) => head,
                Err(e) => {
                    fed.dropped = Some(e);
                    self.buf.clear();
                    break;
                }
            };
            let needed = frame::HEAD + len - self.buf.len();
            let take = needed.min(bytes.len());
            let (Some(part), Some(rest)) = (bytes.get(..take), bytes.get(take..)) else { break };
            if let Err(error) = self.buf.try_extend_from_slice(part) {
                fed.dropped = Some(FrameError::Allocation(error));
                self.buf.clear();
                break;
            }
            bytes = rest;
            if take < needed {
                break;
            }
            if t == frame::T_EVENT {
                let Some(payload) = self.buf.as_slice().get(frame::HEAD..) else { break };
                match cbor::decode::<Event<A>, A>(payload, self.allocator()) {
                    Ok(e) => self.apply(&e),
                    Err(e) => {
                        if let Err(refused) = fed.skipped.try_push(e) {
                            fed.dropped = Some(FrameError::Allocation(refused.why));
                            self.buf.clear();
                            break;
                        }
                    }
                }
            }
            self.buf.clear();
        }
        fed
    }

    fn push(&mut self, block: &str, item: Item<A>) {
        if !block.is_empty() {
            self.at.insert(String::from_str_in(block, self.allocator()), self.items.len());
        }
        self.items.push(item);
    }

    fn get(&mut self, block: &str) -> Option<&mut Item<A>> {
        let i = *self.at.get(block)?;
        self.items.get_mut(i)
    }

    /// When tool call `block` began, unless it was said already.
    fn start(&mut self, block: &str, ts: u64) {
        let alloc = self.allocator();
        _ = self.started.get_or_insert_with(block, |b| (String::from_str_in(b, alloc), ts));
    }

    /// One event; what it holds is copied into the transcript's allocator.
    pub fn apply(&mut self, e: &Event<A>) {
        self.rev = self.rev.wrapping_add(1);
        let had = self.items.len();
        self.apply_body(e);
        if self.items.len() != had {
            self.step_since = Some(e.ts);
        }
    }

    fn apply_body(&mut self, e: &Event<A>) {
        let a = self.allocator();
        match &e.body {
            Body::Session { agent, model, session_id, effort } => {
                set(&mut self.agent, agent);
                set(&mut self.model, model);
                set(&mut self.effort, effort.as_deref().unwrap_or(""));
                if let Some(id) = session_id.as_ref().filter(|id| !id.is_empty()) {
                    set(&mut self.session_id, id);
                }
            }
            // harness-proto's event types have no `CloneIn`: these copies stay in the event's allocator type (A).
            Body::Models { models } => self.models.clone_from(models),
            Body::Choice { model, effort } => {
                // Shown at once (the next turn runs with it); the agent's `session` event confirms it, naming the model
                // as it runs.
                if let Some(m) = model {
                    set(&mut self.chosen_model, m);
                    let named = self
                        .models
                        .iter()
                        .find(|c| c.is(m))
                        .map_or(m.as_str(), |c| if c.model.is_empty() { c.id.as_str() } else { c.model.as_str() });
                    set(&mut self.model, named);
                }
                if let Some(e) = effort {
                    set(&mut self.chosen_effort, e);
                    set(&mut self.effort, e);
                }
            }
            Body::Context(c) => self.context = Some(c.clone()),
            Body::Plan { windows } => {
                self.plan.clone_from(windows);
                self.plan_at = e.ts;
            }
            Body::User { text, images } => {
                if self.title.is_empty() {
                    self.title = title_of(text, a);
                }
                // Sent while a turn runs, it waits until the agent takes it.
                if self.busy {
                    self.queued.push_back(self.items.len());
                }
                self.push("", Item::User { text: text.clone_in(a), images: images.clone_in(a) });
            }
            Body::Busy { busy } => {
                if *busy && !self.busy {
                    self.turn_since = Some(e.ts);
                } else if !*busy {
                    (self.turn_since, self.step_since) = (None, None);
                }
                self.busy = *busy;
            }
            Body::BlockStart { block, kind } => {
                let item = match kind {
                    Kind::Thinking => Item::Thinking { block: block.clone_in(a), text: String::new_in(a), done: false },
                    Kind::Text => Item::Text { block: block.clone_in(a), text: String::new_in(a), done: false },
                };
                self.push(block, item);
            }
            Body::Delta { block, text: more } => {
                if let Some(Item::Text { text, done: false, .. } | Item::Thinking { text, done: false, .. }) = self.get(block) {
                    text.push_str(more);
                }
            }
            Body::Block { block, kind, text } => {
                let item = match kind {
                    Kind::Thinking => Item::Thinking { block: block.clone_in(a), text: text.clone_in(a), done: true },
                    Kind::Text => Item::Text { block: block.clone_in(a), text: text.clone_in(a), done: true },
                };
                match self.get(block) {
                    Some(slot) => *slot = item,
                    None => self.push(block, item),
                }
            }
            Body::ToolStart { block, name } => {
                self.start(block, e.ts);
                let item = Item::Tool {
                    block: block.clone_in(a),
                    name: name.clone_in(a),
                    input: Value::Null,
                    partial: String::new_in(a),
                    result: None,
                    done: false,
                };
                self.push(block, item);
            }
            Body::ToolDelta { block, json } => {
                if let Some(Item::Tool { partial, done: false, .. }) = self.get(block) {
                    partial.push_str(json);
                }
            }
            Body::ToolCall { block, name, input } => {
                self.start(block, e.ts);
                match self.get(block) {
                    Some(Item::Tool { name: n, input: i, partial, done, .. }) => {
                        set(n, name);
                        *i = input.copy_in(a);
                        // The whole call replaces its streamed arguments (a replay that left them out holds the same).
                        partial.clear();
                        *done = true;
                    }
                    None | Some(Item::User { .. } | Item::Text { .. } | Item::Thinking { .. } | Item::Note { .. } | Item::Error { .. } | Item::TurnEnd { .. }) => self.push(
                        block,
                        Item::Tool {
                            block: block.clone_in(a),
                            name: name.clone_in(a),
                            input: input.copy_in(a),
                            partial: String::new_in(a),
                            result: None,
                            done: true,
                        },
                    ),
                }
            }
            Body::ToolResult { block, text, error } => {
                let r = ToolResult { text: text.clone_in(a), error: *error };
                match self.get(block) {
                    Some(Item::Tool { result, .. }) => *result = Some(r),
                    None | Some(Item::User { .. } | Item::Text { .. } | Item::Thinking { .. } | Item::Note { .. } | Item::Error { .. } | Item::TurnEnd { .. }) => {
                        self.push("", Item::Note { text: r.text });
                    }
                }
                // Claude hands what the person sent meanwhile to the model with a tool's result.
                if self.agent == "claude" {
                    self.queued.clear();
                }
            }
            Body::ToolDetail(d) => {
                self.details.insert(d.block.clone_in(a), Detail::of(d, a));
            }
            Body::Note { text } => self.push("", Item::Note { text: text.clone_in(a) }),
            Body::Error { text } => self.push("", Item::Error { text: text.clone_in(a) }),
            Body::TurnEnd { ok, stop, duration_ms, cost_usd, .. } => {
                let cost_usd = cost_usd.filter(|c| c.is_finite() && *c >= 0.0);
                if let Some(c) = cost_usd {
                    let sum = self.cost_usd.unwrap_or(0.0) + c;
                    if sum.is_finite() {
                        self.cost_usd = Some(sum);
                    }
                }
                // A turn's partials that never came whole (the agent died mid-block) stop streaming.
                // Earlier turns already closed their partials. Late whole blocks arrive done.
                for it in self.items.iter_mut().rev() {
                    match it {
                        Item::Text { done, .. } | Item::Thinking { done, .. } | Item::Tool { done, .. } => *done = true,
                        Item::TurnEnd { .. } => break,
                        Item::User { .. } | Item::Note { .. } | Item::Error { .. } => {}
                    }
                }
                self.push(
                    "",
                    Item::TurnEnd { ok: *ok, stop: stop.clone_in(a), duration_ms: *duration_ms, cost_usd },
                );
                // What waited is taken now: all of it by Claude, the next one by Codex (one a turn).
                if self.agent == "codex" {
                    self.queued.pop_front();
                } else {
                    self.queued.clear();
                }
            }
        }
    }
}

/// The keys a tool call's main argument is under, the one a person reads first first.
const MAIN_KEYS: [&str; 9] = ["command", "code", "file_path", "path", "pattern", "query", "url", "prompt", "description"];

/// Format the tool's command, path or query directly into the caller's output.
/// If none is present, use the first text value in map order.
#[must_use]
pub fn main_arg<B: Allocator>(input: &Value<B>) -> impl core::fmt::Display + '_ {
    let first = MAIN_KEYS
        .iter()
        .find_map(|k| input.get(k).and_then(Value::as_str))
        .or_else(|| input.as_map().and_then(|o| o.iter().find_map(|(_, v)| v.as_str())))
        .unwrap_or("");
    core::fmt::from_fn(move |out| {
        for (index, word) in first.split_whitespace().enumerate() {
            if index != 0 {
                out.write_str(" ")?;
            }
            out.write_str(word)?;
        }
        Ok(())
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::testing::TestHeap;
    use bstd::test::expect_ok;

    fn s(text: &str) -> String<TestHeap> {
        String::from_str_in(text, TestHeap)
    }

    /// One event from its JSON line (the NDJSON shape the reducer read before schema 1, which `from_json` reads).
    fn event(line: &str) -> Event<TestHeap> {
        let v = expect_ok(blaze_json::read_in(line.as_bytes(), blaze_json::Limits::SHIPPED, TestHeap));
        expect_ok(Event::from_json(&v, TestHeap).ok_or("invalid event fixture"))
    }

    /// A title is the first line with words, its spaces folded, cut between words with an ellipsis and never mid-word
    /// (but a single word too long for it), no comma left hanging before the ellipsis.
    #[test]
    fn a_title_is_cut_between_words() {
        assert_eq!(title_of("\n\n  ## fix   the\tbuild  \nmore", TestHeap), "fix the build");
        let long = "please look at why the sidebar rows read claude and a number, then make them say what they are";
        let t = title_of(long, TestHeap);
        assert_eq!(t, "please look at why the sidebar rows read claude and a\u{2026}");
        assert!(t.chars().count() <= TITLE_CHARS + 1 && long.starts_with(t.trim_end_matches('\u{2026}')));
        assert_eq!(
            title_of("one two three four five six seven eight nine ten eleven, twelve thirteen", TestHeap),
            "one two three four five six seven eight nine ten eleven\u{2026}"
        );
        let word = text_in(TestHeap, |o| o.repeat('x', TITLE_CHARS + 5));
        let cut = text_in(TestHeap, |o| o.repeat('x', TITLE_CHARS).char('\u{2026}'));
        assert_eq!(title_of(&word, TestHeap), cut);
        assert_eq!(title_of("   ", TestHeap), "");
    }

    #[test]
    fn partials_grow_and_the_final_replaces_them() -> Result<(), &'static str> {
        let lines = [
            r#"{"ev":"user","text":"hi"}"#,
            r#"{"ev":"busy","busy":true}"#,
            r#"{"ev":"block_start","block":"m:0","kind":"text"}"#,
            r#"{"ev":"delta","block":"m:0","text":"Hel"}"#,
            r#"{"ev":"delta","block":"m:0","text":"lo"}"#,
            r#"{"ev":"tool_start","block":"t1","name":"ts"}"#,
            r#"{"ev":"block","block":"m:0","kind":"text","text":"Hello!"}"#,
            r#"{"ev":"tool_call","block":"t1","name":"ts","input":{"code":"1+1"}}"#,
            r#"{"ev":"tool_detail","block":"t1","status":"done","ms":3,"code":"1+1","effects":[{"kind":"read","done":"Read a","status":"ok"}],"value":{"t":"scalar","type":"number","v":2}}"#,
            r#"{"ev":"tool_result","block":"t1","text":"2","error":false}"#,
            r#"{"ev":"turn_end","ok":true,"stop":"end_turn","duration_ms":1200,"cost_usd":0.01}"#,
            r#"{"ev":"busy","busy":false}"#,
        ];
        let mut all = frame::Bytes::new_in(TestHeap);
        for l in lines {
            all.extend_from_slice(expect_ok(event(l).frame(TestHeap)).as_slice());
        }
        // Fed in two pieces cut mid-frame.
        let mut t = Transcript::new_in(TestHeap);
        let (a, b) = all.as_slice().split_at_checked(57).ok_or("fixture shorter than the split")?;
        assert!(t.feed(a).is_clean());
        assert!(t.feed(b).is_clean());
        assert_eq!(t.items.len(), 4);
        assert!(t.items.get(1) == Some(&Item::Text { block: s("m:0"), text: s("Hello!"), done: true }));
        assert!(matches!(t.items.get(2), Some(Item::Tool { result: Some(r), done: true, .. }) if r.text == "2"));
        assert!(!t.busy);
        assert_eq!(t.details.get("t1").and_then(|d| d.effects.first()).map(|e| e.done.as_str()), Some("Read a"));
        use blaze_text::PutDisplay;
        let input = blaze_data::value!(in TestHeap; {"code": "1 +\n 1"});
        assert_eq!(text_in(TestHeap, |out| out.put_display(&main_arg(&input))), "1 + 1");
        Ok(())
    }

    #[test]
    fn attach_discards_partial_buffer_on_allocation_failure() {
        let bytes = expect_ok(frame::frame(frame::T_DATA, &[1; 1024], TestHeap));
        for fail_at in [0, 1] {
            let failing = blaze_own::testing::FailAt::at(TestHeap, fail_at);
            let mut transcript = Transcript::new_in(&failing);
            let fed = transcript.feed(bytes.as_slice());
            assert!(matches!(fed.dropped, Some(FrameError::Allocation(AllocFailure::Refused { .. }))));
            assert!(transcript.buf.is_empty());
            assert!(transcript.feed(bytes.as_slice()).is_clean());
        }
    }

    #[test]
    fn attach_handles_split_headers_and_empty_frames() {
        let mut bytes = expect_ok(frame::frame(frame::T_DATA, &[], TestHeap));
        bytes.extend_from_slice(expect_ok(event(r#"{"ev":"user","text":"hi"}"#).frame(TestHeap)).as_slice());
        for cut in 0..=bytes.len() {
            let mut t = Transcript::new_in(TestHeap);
            let (prefix, rest) = bytes.as_slice().split_at(cut);
            assert!(t.feed(prefix).is_clean());
            assert!(t.feed(rest).is_clean());
            assert_eq!(t.items.len(), 1);
            assert!(t.buf.is_empty());
        }
    }

    /// A frame that is not an event is skipped and said, and the frames after it still apply; a header of the JSON
    /// protocol drops the rest.
    #[test]
    fn a_bad_frame_is_reported_not_printed() {
        let mut bytes = expect_ok(frame::frame(frame::T_EVENT, &[0xff], TestHeap));
        bytes.extend_from_slice(expect_ok(event(r#"{"ev":"user","text":"hi"}"#).frame(TestHeap)).as_slice());
        let mut t = Transcript::new_in(TestHeap);
        let fed = t.feed(bytes.as_slice());
        assert!(fed.skipped.len() == 1 && fed.dropped.is_none());
        assert_eq!(t.items.len(), 1, "the event after the bad frame stands");
        let fed = t.feed(&[1, 0, 0, 0, 0]);
        assert!(fed.skipped.is_empty() && fed.dropped == Some(FrameError::JsonProtocol { t: 1 }));
        let said = text_in(TestHeap, |o| o.show(&fed));
        assert!(said.starts_with("harness-chat: frame type 1 ") && said.ends_with("; the rest of the stream is dropped\n"), "{said}");
    }

    fn fed(parts: &[&[&str]]) -> Transcript<TestHeap> {
        let mut t = Transcript::new_in(TestHeap);
        for l in parts.iter().flat_map(|p| p.iter()) {
            t.apply(&event(l));
        }
        t
    }

    /// A message sent mid-turn waits until the agent takes it: Claude with its next tool result, Codex as the turn ends;
    /// when the turn and each call began is kept.
    #[test]
    fn mid_turn_messages_wait_until_taken() {
        let start = [
            r#"{"ev":"session","agent":"claude","model":"m"}"#,
            r#"{"ev":"user","text":"go","ts":10}"#,
            r#"{"ev":"busy","busy":true,"ts":11}"#,
            r#"{"ev":"tool_start","block":"t1","name":"ts","ts":20}"#,
            r#"{"ev":"tool_call","block":"t1","name":"ts","input":{},"ts":25}"#,
            r#"{"ev":"user","text":"also this","ts":30}"#,
            r#"{"ev":"busy","busy":true,"ts":31}"#,
        ];
        let result = r#"{"ev":"tool_result","block":"t1","text":"ok","error":false}"#;
        let t = fed(&[&start]);
        assert!(t.queued.iter().copied().eq([2]) && t.turn_since == Some(11) && t.started["t1"] == 20);
        assert!(t.is_queued(2) && !t.is_queued(0));
        let t = fed(&[&start, &[result]]);
        assert!(t.queued.is_empty(), "claude takes it with the tool's result");
        let mut codex = start;
        codex[0] = r#"{"ev":"session","agent":"codex","model":"m"}"#;
        let t = fed(&[&codex, &[result]]);
        assert!(t.queued.iter().copied().eq([2]), "codex takes it only as the turn ends");
        let t = fed(&[&codex, &[r#"{"ev":"user","text":"one more","ts":32}"#, r#"{"ev":"turn_end","ok":true,"stop":"end_turn"}"#]]);
        assert!(t.queued.iter().copied().eq([3]) && t.is_queued(3) && !t.is_queued(2));
        let t = fed(&[&codex, &[r#"{"ev":"turn_end","ok":true,"stop":"end_turn"}"#, r#"{"ev":"busy","busy":false}"#]]);
        assert!(t.queued.is_empty() && t.turn_since.is_none());
    }

    #[test]
    fn non_finite_and_negative_turn_costs_do_not_poison_total() {
        let mut t = Transcript::new_in(TestHeap);
        let turn_end = |cost_usd| Event {
            ts: 1,
            body: Body::TurnEnd {
                ok: true,
                stop: s("end_turn"),
                duration_ms: None,
                cost_usd,
                usage: Value::Null,
                text: String::new_in(TestHeap),
            },
        };
        t.apply(&turn_end(Some(0.25)));
        for bad in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, -1.0] {
            t.apply(&turn_end(Some(bad)));
        }
        assert_eq!(t.cost_usd, Some(0.25));
        t.apply(&turn_end(Some(0.75)));
        assert_eq!(t.cost_usd, Some(1.0));
        assert!(t == t);
        let mut overflow = Transcript::new_in(TestHeap);
        overflow.apply(&turn_end(Some(f64::MAX)));
        overflow.apply(&turn_end(Some(f64::MAX)));
        assert_eq!(overflow.cost_usd, Some(f64::MAX));
    }
}
