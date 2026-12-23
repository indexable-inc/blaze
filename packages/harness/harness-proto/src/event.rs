//! A chat's agent-neutral events: what the daemon records, a chat attach streams and a chat log holds (the table of
//! what each means is in packages/harness/harness/src/chat/mod.rs). Each is one [`crate::frame::T_EVENT`] frame, a map
//! with `ev` naming it and `ts` (ms since the epoch) beside its fields.
#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_data::{Cursor, FromValue, Map, ShapeError, ToValue, Value};
use blaze_own::{DefaultIn, String};
use crate::OwnedVec;
use blaze_text::{Writes, text_in};

use crate::wire::{self, Out, float, float_opt, named, or_default, record, tag, unknown_tag, value_or_null};

/// One event: when, and what.
#[derive(Clone, PartialEq)]
pub struct Event<A: Allocator> {
    /// Ms since the epoch, stamped as the daemon records it.
    pub ts: u64,
    /// Its fields sit beside `ts` in the one map.
    pub body: Body<A>,
}

/// A text or thinking block.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub enum Kind {
    #[default]
    Text,
    Thinking,
}

impl Kind {
    /// Its name on the wire.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Text => "text",
            Self::Thinking => "thinking",
        }
    }
}

impl<A: Allocator + Clone> ToValue<A> for Kind {
    fn to_value(&self, alloc: A) -> Value<A> {
        self.name().to_value(alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for Kind {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        named(c, [Self::Text, Self::Thinking], Self::name)
    }
}

/// What happened. A `block` names one assistant block (text, thinking) or one tool call, unique in the session.
#[derive(Clone, PartialEq)]
pub enum Body<A: Allocator> {
    /// The agent started (or resumed) with this model; `session_id` is its own id for the conversation, what a resume
    /// names. `effort` is the reasoning effort it runs with (claude's `--effort`, codex's `model_reasoning_effort`), when
    /// known. Both left out when None.
    Session { agent: String<A>, model: String<A>, session_id: Option<String<A>>, effort: Option<String<A>> },
    /// The models the agent offers, each with the efforts it takes, in its own order: its own list (claude's
    /// `list_models` control request, codex's `model/list`), asked for as it starts. What the composer's pickers list
    /// and what a [`Body::Choice`] is checked against.
    Models { models: OwnedVec<ModelChoice<A>, A> },
    /// The person chose the model (a [`ModelChoice::id`]) and/or the effort the turns from here on run with (written by
    /// the daemon as it asks the agent for it, before the agent's `session` event confirms it). A resume starts the agent
    /// with the latest of each. Each left out when None.
    Choice { model: Option<String<A>>, effort: Option<String<A>> },
    /// How much of the model's context window the conversation fills, after a turn.
    Context(ContextUse<A>),
    /// How much of the person's plan with the agent's maker is used, as the agent last said (claude's
    /// `rate_limit_event`, codex's `account/rateLimits/updated`): each of the plan's windows (the five-hour one, the
    /// weekly one). The account's, not the chat's: every chat of the agent's kind shares it.
    Plan { windows: OwnedVec<PlanWindow<A>, A> },
    /// The person's message (written by the daemon as it sends it): its words and the pictures sent with it (absolute
    /// paths of PNG or JPEG files, a pasted picture's as the app saved it; left out when none).
    User { text: String<A>, images: OwnedVec<String<A>, A> },
    /// A turn started (true) or ended (false).
    Busy { busy: bool },
    /// A block began streaming (partial).
    BlockStart { block: String<A>, kind: Kind },
    /// More of a streaming block (partial).
    Delta { block: String<A>, text: String<A> },
    /// A block, whole (replaces its partials).
    Block { block: String<A>, kind: Kind, text: String<A> },
    /// A tool call began, its arguments streaming (partial).
    ToolStart { block: String<A>, name: String<A> },
    /// More of its arguments' JSON text (partial).
    ToolDelta { block: String<A>, json: String<A> },
    /// The call, whole (replaces its partials); `input` as the agent gave it.
    ToolCall { block: String<A>, name: String<A>, input: Value<A> },
    /// What the call returned.
    ToolResult { block: String<A>, text: String<A>, error: bool },
    /// What a harness REPL cell the call ran did, whole each time.
    ToolDetail(Detail<A>),
    /// Something said about the conversation that is not the assistant's words (an interrupt).
    Note { text: String<A> },
    /// The agent reported an error, or the daemon did about this chat.
    Error { text: String<A> },
    /// The turn is over: how (`stop`: end_turn | interrupted | error | ...), how long, what it cost (the turn's own;
    /// none when the agent says none; both left out when None), the usage the agent reported, and its last assistant
    /// words.
    TurnEnd {
        ok: bool,
        stop: String<A>,
        duration_ms: Option<u64>,
        cost_usd: Option<f64>,
        usage: Value<A>,
        text: String<A>,
    },
}

/// How much of the model's context window the conversation fills (tokens), as the agent last reported it
/// ([`Body::Context`]): claude's last call of a turn (its input, cache and output tokens) against `modelUsage`'s
/// `contextWindow`; codex's `thread/tokenUsage/updated` (`last.totalTokens` against `modelContextWindow`).
#[derive(Clone, PartialEq, Eq)]
pub struct ContextUse<A: Allocator> {
    pub used: u64,
    /// 0 when the agent did not say.
    pub window: u64,
    /// That call's own split, exact (from the agent's usage); left out when None.
    pub last: Option<ContextCall>,
    /// What the context holds, part by part, each the agent's own count or harness's named estimate (the meter's
    /// popover; harness/src/chat/context.rs). Empty when nothing split it, and in a log from before parts existed
    /// (left out when empty).
    pub parts: OwnedVec<ContextPart<A>, A>,
}

impl<A: Allocator> ContextUse<A> {
    /// `used` of `window`, with no split and no parts (what the NDJSON of before schema 1 said).
    #[must_use]
    pub fn new_in(used: u64, window: u64, alloc: A) -> Self {
        Self { used, window, last: None, parts: OwnedVec::new_in(alloc) }
    }
}

/// The call that filled the context ([`ContextUse::last`]), as the agent's usage reports it: exact.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub struct ContextCall {
    /// Input tokens neither read from the prompt cache nor written to it.
    pub input: u64,
    /// Input tokens read from the prompt cache.
    pub cache_read: u64,
    /// Input tokens written to the prompt cache (claude's `cache_creation_input_tokens`; codex reports none).
    pub cache_write: u64,
    pub output: u64,
    /// Thinking tokens: claude's turn's `output_tokens_details.thinking_tokens` (the whole turn's), codex's last call's
    /// `reasoningOutputTokens`. None when the agent did not say (and left out).
    pub thinking: Option<u64>,
}

/// One part of what the context holds ([`ContextUse::parts`]).
#[derive(Clone, PartialEq, Eq)]
pub struct ContextPart<A: Allocator> {
    /// What it is, stable across turns: claude's category id (`system_prompt`, `mcp_tools`, ...), `note.<topic>` for a
    /// topic of harness's system note, `messages.<role>` (`user`, `assistant`, `tool_calls`, `tool_results`, `thinking`),
    /// `rest`.
    pub id: String<A>,
    /// Its name as the popover says it.
    pub name: String<A>,
    pub tokens: u64,
    /// The part this one splits (its `id`), empty for a part of the whole: a split is shown under its part and is not
    /// added to the whole again.
    pub of: String<A>,
    /// How harness estimated it (`o200k_base`: counted with that tokenizer; `rest`: the agent's exact total less the other
    /// parts), empty when the number is the agent's own count.
    pub estimate: String<A>,
}

/// Nothing used of an unknown window, nothing allocated.
impl<A: Allocator + Clone> DefaultIn<A> for ContextUse<A> {
    fn try_default_in(alloc: A) -> Result<Self, blaze_own::AllocFailure> {
        Ok(Self::new_in(0, 0, alloc))
    }
}

/// Every field empty, nothing allocated.
impl<A: Allocator + Clone> DefaultIn<A> for ContextPart<A> {
    fn try_default_in(alloc: A) -> Result<Self, blaze_own::AllocFailure> {
        Ok(Self {
            id: String::new_in(alloc.clone()),
            name: String::new_in(alloc.clone()),
            tokens: 0,
            of: String::new_in(alloc.clone()),
            estimate: String::new_in(alloc),
        })
    }
}

impl<A: Allocator> ContextPart<A> {
    /// [`ContextPart::estimate`] for a part counted with harness's tokenizer.
    pub const O200K: &str = "o200k_base";
    /// [`ContextPart::estimate`] for a part that is the agent's exact total less the others.
    pub const REST: &str = "rest";
}

/// One window of the person's plan ([`Body::Plan`]): a span of time whose use the maker caps, how much of it is used,
/// when it starts again, and whether the agent warned of it or refused for it.
#[derive(Clone, PartialEq)]
pub struct PlanWindow<A: Allocator> {
    /// Its short name as the status bar says it: `5h`, `week`, `Opus week`, `day`.
    pub name: String<A>,
    /// The share of it used, 0 to 1.
    pub used: f64,
    /// When it resets (unix seconds), when the agent says (left out when None).
    pub resets_at: Option<u64>,
    /// The agent says it is past its warning threshold (claude's `allowed_warning`, or [`PlanWindow::WARN`] of it used).
    pub warn: bool,
    /// The agent refuses for it: the window is used up (claude's `rejected`, or all of it used).
    pub limited: bool,
}

/// An unnamed window, nothing used, nothing allocated.
impl<A: Allocator + Clone> DefaultIn<A> for PlanWindow<A> {
    fn try_default_in(alloc: A) -> Result<Self, blaze_own::AllocFailure> {
        Ok(Self { name: String::new_in(alloc), used: 0.0, resets_at: None, warn: false, limited: false })
    }
}

impl<A: Allocator> PlanWindow<A> {
    /// The share of a window from which it warns when the agent names no threshold of its own (claude's usual
    /// `surpassedThreshold`; codex names none).
    pub const WARN: f64 = 0.75;
}

/// One model an agent offers ([`Body::Models`]).
#[derive(Clone)]
pub struct ModelChoice<A: Allocator> {
    /// What a switch names (claude's alias, `opus`; codex's model id).
    pub id: String<A>,
    /// The model it runs as (`claude-opus-5-5`), what the agent's `session` event names; empty when the agent did not say.
    pub model: String<A>,
    /// Its name as the agent shows it (`Opus 5.5`).
    pub name: String<A>,
    /// The agent's line about it.
    pub about: String<A>,
    /// The reasoning efforts it takes, lowest first; none when it takes no effort.
    pub efforts: OwnedVec<String<A>, A>,
    /// The effort it runs with when none is chosen, when the agent says (left out when None).
    pub effort: Option<String<A>>,
}

/// Field by field. Written out, not derived: a derive would also ask `A: PartialEq`, which no allocator handle
/// (`SharedAlloc`, `Alloc`) is, so the link could not tell an unchanged model list (src/link.rs in harness-native).
impl<A: Allocator> PartialEq for ModelChoice<A> {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
            && self.model == other.model
            && self.name == other.name
            && self.about == other.about
            && self.efforts == other.efforts
            && self.effort == other.effort
    }
}

impl<A: Allocator> ModelChoice<A> {
    /// Whether this is the model a `session` event (or a choice) names: by its id or by the model it runs as.
    #[must_use]
    pub fn is(&self, model: &str) -> bool {
        !model.is_empty() && (self.id.as_str() == model || self.model.as_str() == model)
    }
}

/// Every field empty, nothing allocated.
impl<A: Allocator + Clone> DefaultIn<A> for ModelChoice<A> {
    fn try_default_in(alloc: A) -> Result<Self, blaze_own::AllocFailure> {
        Ok(Self {
            id: String::new_in(alloc.clone()),
            model: String::new_in(alloc.clone()),
            name: String::new_in(alloc.clone()),
            about: String::new_in(alloc.clone()),
            efforts: OwnedVec::new_in(alloc),
            effort: None,
        })
    }
}

/// A REPL cell's state, as a `tool_detail` event carries it (mcp/src/effects.ts and shown.ts shape its parts).
#[derive(Clone, PartialEq)]
pub struct Detail<A: Allocator> {
    pub block: String<A>,
    /// `<repl>.<task>`.
    pub cell: String<A>,
    /// running | done | error.
    pub status: String<A>,
    /// Left out when None.
    pub ms: Option<u64>,
    pub code: String<A>,
    pub effects: OwnedVec<Effect<A>, A>,
    /// Steps past the kernel's cap, not kept.
    pub effects_dropped: u64,
    /// The cell's value as the app shows it (shown.ts), or null.
    pub value: Value<A>,
    /// What the cell draws (mcp/src/ui/), or null.
    pub ui: Value<A>,
    pub logs: String<A>,
}

/// Every field empty (null values), nothing allocated.
impl<A: Allocator + Clone> DefaultIn<A> for Detail<A> {
    fn try_default_in(alloc: A) -> Result<Self, blaze_own::AllocFailure> {
        Ok(Self {
            block: String::new_in(alloc.clone()),
            cell: String::new_in(alloc.clone()),
            status: String::new_in(alloc.clone()),
            ms: None,
            code: String::new_in(alloc.clone()),
            effects: OwnedVec::new_in(alloc.clone()),
            effects_dropped: 0,
            value: Value::Null,
            ui: Value::Null,
            logs: String::new_in(alloc),
        })
    }
}

/// One step a cell took outside the REPL (mcp/src/effects.ts).
#[derive(Clone, PartialEq)]
pub struct Effect<A: Allocator> {
    /// Left out when None, as `started_ms` and `ms` are.
    pub n: Option<u64>,
    /// exec | read | write | delete | net | search | spawn | sql.
    pub kind: String<A>,
    /// Its words while it runs and once it is done.
    pub doing: String<A>,
    pub done: String<A>,
    pub target: String<A>,
    /// running | ok | error.
    pub status: String<A>,
    pub started_ms: Option<u64>,
    pub ms: Option<u64>,
    /// "exit 0", "5 results", "3.2 KB".
    pub detail: String<A>,
    pub value: Value<A>,
}

/// Every field empty (null values), nothing allocated.
impl<A: Allocator + Clone> DefaultIn<A> for Effect<A> {
    fn try_default_in(alloc: A) -> Result<Self, blaze_own::AllocFailure> {
        Ok(Self {
            n: None,
            kind: String::new_in(alloc.clone()),
            doing: String::new_in(alloc.clone()),
            done: String::new_in(alloc.clone()),
            target: String::new_in(alloc.clone()),
            status: String::new_in(alloc.clone()),
            started_ms: None,
            ms: None,
            detail: String::new_in(alloc),
            value: Value::Null,
        })
    }
}

impl<A: Allocator + Clone> Event<A> {
    /// This event as its [`crate::frame::T_EVENT`] frame's bytes in `alloc`: what a chat attach sends and its log holds.
    /// Replace an oversized event with a bounded error at the same timestamp so later records remain readable.
    ///
    /// # Errors
    /// The frame buffer could not be allocated or its header was rejected.
    pub fn frame<B: Allocator + Clone>(&self, alloc: B) -> Result<crate::frame::Bytes<B>, crate::frame::FrameError> {
        let mut payload = crate::cbor::encode(self, alloc.clone());
        if payload.len() > crate::frame::MAX_FRAME {
            let text = text_in(alloc.clone(), |out| {
                out.str("chat event of ").int(payload.len()).str(" bytes exceeds the frame limit")
            });
            let error = Event { ts: self.ts, body: Body::Error { text } };
            payload = crate::cbor::encode(&error, alloc.clone());
        }
        crate::frame::frame(crate::frame::T_EVENT, payload.as_slice(), alloc)
    }
}

/// The NDJSON of before schema 1, read as its reducer read it: a field missing or of another kind is its empty value.
/// It reads the fields of a map; a value that is no map has none.
struct Old<'v, B: Allocator>(Option<&'v Map<B>>);

impl<'v, B: Allocator> Old<'v, B> {
    fn of(v: &'v Value<B>) -> Self {
        Self(v.as_map())
    }

    fn at(&self, k: &str) -> Option<&'v Value<B>> {
        self.0.and_then(|m| m.get(k))
    }

    fn str(&self, k: &str) -> Option<&'v str> {
        self.at(k).and_then(Value::as_str)
    }

    fn u64(&self, k: &str) -> Option<u64> {
        self.at(k).and_then(Value::as_u64)
    }

    fn bool(&self, k: &str) -> bool {
        self.at(k).and_then(Value::as_bool).unwrap_or(false)
    }

    fn list(&self, k: &str) -> &'v [Value<B>] {
        self.at(k).and_then(Value::as_list).unwrap_or(&[])
    }

    /// The text at `k`, `""` when it is missing or not text, in `alloc`.
    fn text<A: Allocator>(&self, k: &str, alloc: A) -> String<A> {
        wire::text(self.str(k).unwrap_or(""), alloc)
    }

    /// The value at `k` copied into `alloc`, null when missing.
    fn value<A: Allocator + Clone>(&self, k: &str, alloc: A) -> Value<A> {
        self.at(k).map_or(Value::Null, |v| v.copy_in(alloc))
    }
}

impl<A: Allocator + Clone> Event<A> {
    /// The event a JSON object is, read as the reducer before schema 1 read it: a field missing or of another type is
    /// its empty value (a string `""`, a flag false, a number none). None for an object that names no `ev`, or an `ev`
    /// this schema has no event for. The one place the NDJSON of before schema 1 is understood (the migration, and the
    /// kernel's REPL cell posts for [`Detail::of_task`]). The event is built in `alloc`.
    #[must_use]
    pub fn from_json<B: Allocator>(v: &Value<B>, alloc: A) -> Option<Self> {
        let o = Old::of(v);
        let a = || alloc.clone();
        let s = |k: &str| o.text(k, alloc.clone());
        let block = || s("block");
        let kind = || if o.str("kind") == Some("thinking") { Kind::Thinking } else { Kind::Text };
        let non_empty = |k: &str| o.str(k).filter(|i| !i.is_empty()).map(|i| wire::text(i, alloc.clone()));
        let maybe = |k: &str| o.str(k).map(|i| wire::text(i, alloc.clone()));
        let body = match o.str("ev")? {
            "session" => Body::Session {
                agent: s("agent"),
                model: s("model"),
                session_id: non_empty("session_id"),
                effort: non_empty("effort"),
            },
            "models" => {
                let list = o.list("models");
                let mut models = OwnedVec::with_capacity_in(list.len().min(wire::INITIAL_ENTRIES), a());
                for m in list {
                    let m = Old::of(m);
                    let mut efforts = OwnedVec::new_in(a());
                    for e in m.list("efforts").iter().filter_map(Value::as_str) {
                        efforts.push(wire::text(e, a()));
                    }
                    models.push(ModelChoice {
                        id: m.text("id", a()),
                        model: m.text("model", a()),
                        name: m.text("name", a()),
                        about: m.text("about", a()),
                        efforts,
                        effort: m.str("effort").map(|e| wire::text(e, a())),
                    });
                }
                Body::Models { models }
            }
            "choice" => Body::Choice { model: maybe("model"), effort: maybe("effort") },
            // The NDJSON of before schema 1 had no split and no parts.
            "context" => Body::Context(ContextUse::new_in(o.u64("used").unwrap_or(0), o.u64("window").unwrap_or(0), a())),
            "user" => Body::User { text: s("text"), images: OwnedVec::new_in(a()) },
            "busy" => Body::Busy { busy: o.bool("busy") },
            "block_start" => Body::BlockStart { block: block(), kind: kind() },
            "delta" => Body::Delta { block: block(), text: s("text") },
            "block" => Body::Block { block: block(), kind: kind(), text: s("text") },
            "tool_start" => Body::ToolStart { block: block(), name: s("name") },
            "tool_delta" => Body::ToolDelta { block: block(), json: s("json") },
            "tool_call" => Body::ToolCall { block: block(), name: s("name"), input: o.value("input", a()) },
            "tool_result" => Body::ToolResult { block: block(), text: s("text"), error: o.bool("error") },
            "tool_detail" => Body::ToolDetail(Detail {
                block: block(),
                cell: s("cell"),
                status: s("status"),
                ms: o.u64("ms"),
                code: s("code"),
                effects: Effect::list_from_json(o.list("effects"), a()),
                effects_dropped: o.u64("effects_dropped").unwrap_or(0),
                value: o.value("value", a()),
                ui: o.value("ui", a()),
                logs: s("logs"),
            }),
            "note" => Body::Note { text: s("text") },
            "error" => Body::Error { text: s("text") },
            "turn_end" => Body::TurnEnd {
                ok: o.bool("ok"),
                stop: s("stop"),
                duration_ms: o.u64("duration_ms"),
                cost_usd: o.at("cost_usd").and_then(Value::as_f64).filter(|x| x.is_finite()),
                usage: o.value("usage", a()),
                text: s("text"),
            },
            _ => return None,
        };
        Some(Self { ts: o.u64("ts").unwrap_or(0), body })
    }
}

impl<A: Allocator + Clone> Effect<A> {
    /// A step as the kernel's JSON shapes it (effects.ts), each field its empty value when missing, in `alloc`.
    #[must_use]
    pub fn from_json<B: Allocator>(e: &Value<B>, alloc: A) -> Self {
        let e = Old::of(e);
        let s = |k: &str| e.text(k, alloc.clone());
        Self {
            n: e.u64("n"),
            kind: s("kind"),
            doing: s("doing"),
            done: s("done"),
            target: s("target"),
            status: s("status"),
            started_ms: e.u64("started_ms"),
            ms: e.u64("ms"),
            detail: s("detail"),
            value: e.value("value", alloc.clone()),
        }
    }

    fn list_from_json<B: Allocator>(list: &[Value<B>], alloc: A) -> OwnedVec<Self, A> {
        let mut out = OwnedVec::with_capacity_in(list.len().min(wire::INITIAL_ENTRIES), alloc.clone());
        for e in list {
            out.push(Self::from_json(e, alloc.clone()));
        }
        out
    }
}

impl<A: Allocator + Clone> Detail<A> {
    /// The `tool_detail` of tool call `block` from a REPL cell as the kernel posts it (`repl_task`, mcp/src/tasks.ts),
    /// in `alloc`.
    #[must_use]
    pub fn of_task<B: Allocator>(block: &str, task: &Map<B>, alloc: A) -> Self {
        let t = Old(Some(task));
        let s = |k: &str| t.text(k, alloc.clone());
        let repl = t.str("repl").unwrap_or("repl");
        let id = t.str("id").unwrap_or("t?");
        Self {
            block: wire::text(block, alloc.clone()),
            cell: text_in(alloc.clone(), |out| out.str(repl).byte(b'.').str(id)),
            status: s("status"),
            ms: match (t.u64("started_ms"), t.u64("ended_ms")) {
                (Some(a), Some(b)) => Some(b.saturating_sub(a)),
                (None, _) | (Some(_), None) => None,
            },
            code: s("code"),
            effects: Effect::list_from_json(t.list("effects"), alloc.clone()),
            effects_dropped: t.u64("effects_dropped").unwrap_or(0),
            value: t.value("value", alloc.clone()),
            ui: t.value("ui", alloc.clone()),
            logs: s("logs"),
        }
    }
}

impl<A: Allocator> Body<A> {
    /// Its `ev` name.
    #[must_use]
    pub fn name(&self) -> &'static str {
        match self {
            Self::Session { .. } => "session",
            Self::Models { .. } => "models",
            Self::Choice { .. } => "choice",
            Self::Context(_) => "context",
            Self::Plan { .. } => "plan",
            Self::User { .. } => "user",
            Self::Busy { .. } => "busy",
            Self::BlockStart { .. } => "block_start",
            Self::Delta { .. } => "delta",
            Self::Block { .. } => "block",
            Self::ToolStart { .. } => "tool_start",
            Self::ToolDelta { .. } => "tool_delta",
            Self::ToolCall { .. } => "tool_call",
            Self::ToolResult { .. } => "tool_result",
            Self::ToolDetail(_) => "tool_detail",
            Self::Note { .. } => "note",
            Self::Error { .. } => "error",
            Self::TurnEnd { .. } => "turn_end",
        }
    }

    /// The block (or tool call) it is about, if any.
    #[must_use]
    pub fn block(&self) -> Option<&str> {
        match self {
            Self::BlockStart { block, .. }
            | Self::Delta { block, .. }
            | Self::Block { block, .. }
            | Self::ToolStart { block, .. }
            | Self::ToolDelta { block, .. }
            | Self::ToolCall { block, .. }
            | Self::ToolResult { block, .. }
            | Self::ToolDetail(Detail { block, .. }) => Some(block.as_str()),
            Self::Session { .. }
            | Self::Models { .. }
            | Self::Choice { .. }
            | Self::Context(_)
            | Self::Plan { .. }
            | Self::User { .. }
            | Self::Busy { .. }
            | Self::Note { .. }
            | Self::Error { .. }
            | Self::TurnEnd { .. } => None,
        }
    }

    /// A partial a whole block replaces.
    #[must_use]
    pub fn partial(&self) -> bool {
        matches!(self, Self::BlockStart { .. } | Self::Delta { .. } | Self::ToolStart { .. } | Self::ToolDelta { .. })
    }

    /// It starts a block's partials (the place in the conversation its whole form takes).
    #[must_use]
    pub fn starts(&self) -> bool {
        matches!(self, Self::BlockStart { .. } | Self::ToolStart { .. })
    }

    /// A block that came whole (it replaces its partials).
    #[must_use]
    pub fn whole(&self) -> bool {
        matches!(self, Self::Block { .. } | Self::ToolCall { .. })
    }
}

// ---------------------------------------------------------------- writing

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Event<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        o.field("ts", &self.ts);
        self.body.put(&mut o);
        o.done()
    }
}

impl<A: Allocator> Body<A> {
    /// Its `ev` and fields into `o`.
    fn put<B: Allocator + Clone>(&self, o: &mut Out<B>) {
        o.tag("ev", self.name());
        match self {
            Self::Session { agent, model, session_id, effort } => {
                o.field("agent", agent).field("model", model).some("session_id", session_id).some("effort", effort);
            }
            Self::Models { models } => _ = o.field("models", models),
            Self::Choice { model, effort } => _ = o.some("model", model).some("effort", effort),
            Self::Context(c) => c.put(o),
            Self::Plan { windows } => _ = o.field("windows", windows),
            Self::User { text, images } => _ = o.field("text", text).list_unless_empty("images", images.as_slice()),
            Self::Busy { busy } => _ = o.field("busy", busy),
            Self::BlockStart { block, kind } => _ = o.field("block", block).field("kind", kind),
            Self::Delta { block, text } => _ = o.field("block", block).field("text", text),
            Self::Block { block, kind, text } => _ = o.field("block", block).field("kind", kind).field("text", text),
            Self::ToolStart { block, name } => _ = o.field("block", block).field("name", name),
            Self::ToolDelta { block, json } => _ = o.field("block", block).field("json", json),
            Self::ToolCall { block, name, input } => _ = o.field("block", block).field("name", name).field("input", input),
            Self::ToolResult { block, text, error } => {
                o.field("block", block).field("text", text).field("error", error);
            }
            Self::ToolDetail(d) => d.put(o),
            Self::Note { text } | Self::Error { text } => _ = o.field("text", text),
            Self::TurnEnd { ok, stop, duration_ms, cost_usd, usage, text } => {
                o.field("ok", ok)
                    .field("stop", stop)
                    .some("duration_ms", duration_ms)
                    .some("cost_usd", cost_usd)
                    .field("usage", usage)
                    .field("text", text);
            }
        }
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Body<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        self.put(&mut o);
        o.done()
    }
}

impl<A: Allocator> ContextUse<A> {
    fn put<B: Allocator + Clone>(&self, o: &mut Out<B>) {
        o.field("used", &self.used).field("window", &self.window).some("last", &self.last).list_unless_empty("parts", self.parts.as_slice());
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for ContextUse<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        self.put(&mut o);
        o.done()
    }
}

impl<B: Allocator + Clone> ToValue<B> for ContextCall {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        o.field("input", &self.input)
            .field("cache_read", &self.cache_read)
            .field("cache_write", &self.cache_write)
            .field("output", &self.output)
            .some("thinking", &self.thinking);
        o.done()
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for ContextPart<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        o.field("id", &self.id)
            .field("name", &self.name)
            .field("tokens", &self.tokens)
            .field("of", &self.of)
            .field("estimate", &self.estimate);
        o.done()
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for PlanWindow<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        o.field("name", &self.name)
            .field("used", &self.used)
            .some("resets_at", &self.resets_at)
            .field("warn", &self.warn)
            .field("limited", &self.limited);
        o.done()
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for ModelChoice<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        o.field("id", &self.id)
            .field("model", &self.model)
            .field("name", &self.name)
            .field("about", &self.about)
            .field("efforts", &self.efforts)
            .some("effort", &self.effort);
        o.done()
    }
}

impl<A: Allocator> Detail<A> {
    fn put<B: Allocator + Clone>(&self, o: &mut Out<B>) {
        o.field("block", &self.block)
            .field("cell", &self.cell)
            .field("status", &self.status)
            .some("ms", &self.ms)
            .field("code", &self.code)
            .field("effects", &self.effects)
            .field("effects_dropped", &self.effects_dropped)
            .field("value", &self.value)
            .field("ui", &self.ui)
            .field("logs", &self.logs);
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Detail<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        self.put(&mut o);
        o.done()
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Effect<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        o.some("n", &self.n)
            .field("kind", &self.kind)
            .field("doing", &self.doing)
            .field("done", &self.done)
            .field("target", &self.target)
            .field("status", &self.status)
            .some("started_ms", &self.started_ms)
            .some("ms", &self.ms)
            .field("detail", &self.detail)
            .field("value", &self.value);
        o.done()
    }
}

// ---------------------------------------------------------------- reading

const BODY: &[&str] = &[
    "session", "models", "choice", "context", "plan", "user", "busy", "block_start", "delta", "block", "tool_start",
    "tool_delta", "tool_call", "tool_result", "tool_detail", "note", "error", "turn_end",
];

impl<A: Allocator + Clone> FromValue<A> for Event<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        // `ts` beside the body's fields: the body's reader skips it.
        let ts = record(c, |f| or_default(f, "ts", &a))?;
        Ok(Self { ts, body: c.get()? })
    }
}

impl<A: Allocator + Clone> FromValue<A> for Body<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        let a = &a;
        Ok(match tag(c, "ev")? {
            "session" => record(c, |f| {
                Ok(Self::Session {
                    agent: f.take("agent")?,
                    model: f.take("model")?,
                    session_id: f.take_opt("session_id")?,
                    effort: f.take_opt("effort")?,
                })
            })?,
            "models" => record(c, |f| Ok(Self::Models { models: f.take("models")? }))?,
            "choice" => record(c, |f| Ok(Self::Choice { model: f.take_opt("model")?, effort: f.take_opt("effort")? }))?,
            "context" => Self::Context(c.get()?),
            "plan" => record(c, |f| Ok(Self::Plan { windows: f.take("windows")? }))?,
            "user" => record(c, |f| Ok(Self::User { text: f.take("text")?, images: or_default(f, "images", a)? }))?,
            "busy" => record(c, |f| Ok(Self::Busy { busy: f.take("busy")? }))?,
            "block_start" => record(c, |f| Ok(Self::BlockStart { block: f.take("block")?, kind: f.take("kind")? }))?,
            "delta" => record(c, |f| Ok(Self::Delta { block: f.take("block")?, text: f.take("text")? }))?,
            "block" => record(c, |f| {
                Ok(Self::Block { block: f.take("block")?, kind: f.take("kind")?, text: f.take("text")? })
            })?,
            "tool_start" => record(c, |f| Ok(Self::ToolStart { block: f.take("block")?, name: f.take("name")? }))?,
            "tool_delta" => record(c, |f| Ok(Self::ToolDelta { block: f.take("block")?, json: f.take("json")? }))?,
            "tool_call" => record(c, |f| {
                Ok(Self::ToolCall { block: f.take("block")?, name: f.take("name")?, input: f.take("input")? })
            })?,
            "tool_result" => record(c, |f| {
                Ok(Self::ToolResult { block: f.take("block")?, text: f.take("text")?, error: f.take("error")? })
            })?,
            "tool_detail" => Self::ToolDetail(c.get()?),
            "note" => record(c, |f| Ok(Self::Note { text: f.take("text")? }))?,
            "error" => record(c, |f| Ok(Self::Error { text: f.take("text")? }))?,
            "turn_end" => record(c, |f| {
                Ok(Self::TurnEnd {
                    ok: f.take("ok")?,
                    stop: f.take("stop")?,
                    duration_ms: f.take_opt("duration_ms")?,
                    cost_usd: float_opt(f, "cost_usd")?,
                    usage: value_or_null(f, "usage")?,
                    text: or_default(f, "text", a)?,
                })
            })?,
            _ => return Err(unknown_tag(c, "ev", BODY)),
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for ContextUse<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        record(c, |f| {
            Ok(Self {
                used: f.take("used")?,
                window: f.take("window")?,
                last: f.take_opt("last")?,
                parts: or_default(f, "parts", &a)?,
            })
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for ContextCall {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        record(c, |f| {
            Ok(Self {
                input: f.take("input")?,
                cache_read: f.take("cache_read")?,
                cache_write: f.take("cache_write")?,
                output: f.take("output")?,
                thinking: f.take_opt("thinking")?,
            })
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for ContextPart<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        let a = &a;
        record(c, |f| {
            Ok(Self {
                id: f.take("id")?,
                name: f.take("name")?,
                tokens: f.take("tokens")?,
                of: or_default(f, "of", a)?,
                estimate: or_default(f, "estimate", a)?,
            })
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for PlanWindow<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        let a = &a;
        record(c, |f| {
            Ok(Self {
                name: f.take("name")?,
                used: float(f, "used")?,
                resets_at: f.take_opt("resets_at")?,
                warn: or_default(f, "warn", a)?,
                limited: or_default(f, "limited", a)?,
            })
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for ModelChoice<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        let a = &a;
        record(c, |f| {
            Ok(Self {
                id: f.take("id")?,
                model: or_default(f, "model", a)?,
                name: or_default(f, "name", a)?,
                about: or_default(f, "about", a)?,
                efforts: or_default(f, "efforts", a)?,
                effort: f.take_opt("effort")?,
            })
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for Detail<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        let a = &a;
        record(c, |f| {
            Ok(Self {
                block: f.take("block")?,
                cell: f.take("cell")?,
                status: f.take("status")?,
                ms: f.take_opt("ms")?,
                code: or_default(f, "code", a)?,
                effects: or_default(f, "effects", a)?,
                effects_dropped: or_default(f, "effects_dropped", a)?,
                value: value_or_null(f, "value")?,
                ui: value_or_null(f, "ui")?,
                logs: or_default(f, "logs", a)?,
            })
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for Effect<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        let a = &a;
        record(c, |f| {
            Ok(Self {
                n: f.take_opt("n")?,
                kind: or_default(f, "kind", a)?,
                doing: or_default(f, "doing", a)?,
                done: or_default(f, "done", a)?,
                target: or_default(f, "target", a)?,
                status: or_default(f, "status", a)?,
                started_ms: f.take_opt("started_ms")?,
                ms: f.take_opt("ms")?,
                detail: or_default(f, "detail", a)?,
                value: value_or_null(f, "value")?,
            })
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cbor::{decode, encode};
    use crate::frame;
    use blaze_own::testing::TestHeap;

    #[test]
    fn from_json_filters_non_finite_cost_so_frame_round_trips() -> Result<(), crate::cbor::Error<TestHeap>> {
        let h = TestHeap;
        for bad in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            let raw = blaze_data::value!(in h; {"ev": "turn_end", "ok": true, "stop": "end_turn", "cost_usd": bad, "ts": 5u64});
            let ev = Event::from_json(&raw, h);
            assert!(ev.is_some());
            if let Some(ev) = ev {
                assert!(matches!(ev.body, Body::TurnEnd { cost_usd: None, .. }));
                let framed = ev.frame(h);
                assert!(framed.is_ok());
                if let Ok(framed) = framed {
                    let split = frame::split(framed.as_slice());
                    assert!(matches!(split, Ok(Some((frame::T_EVENT, _, _)))));
                    if let Ok(Some((_, payload, _))) = split {
                        let back: Event<TestHeap> = decode(payload, h)?;
                        assert!(back == ev);
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn cbor_decode_rejects_non_finite_event_floats() {
        let h = TestHeap;
        for bad in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            let turn = blaze_data::value!(in h; {"ev": "turn_end", "ok": true, "stop": "end_turn", "cost_usd": bad, "ts": 1u64});
            assert!(decode::<Event<TestHeap>, _>(encode(&turn, h).as_slice(), h).is_err());
            let plan = blaze_data::value!(in h; {"ev": "plan", "ts": 1u64, "windows": [{"name": "5h", "used": bad}]});
            assert!(decode::<Event<TestHeap>, _>(encode(&plan, h).as_slice(), h).is_err());
        }
    }
}
