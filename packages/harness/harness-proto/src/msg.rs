//! The messages of a [`crate::frame::T_CBOR`] frame: [`Up`] from a client, [`Down`] from the daemon.
//!
//! A connection starts with the client's [`Up::Hello`]; the client may send its first request right behind it without
//! waiting. The daemon answers [`Down::Hello`] (or [`Down::Error`] naming both versions, and closes), then one [`Down`]
//! per request: [`Down::Reply`] or [`Down::Error`]. An `attach` or `watch` request turns the connection into a stream:
//! after its reply come terminal bytes ([`crate::frame::T_DATA`]) or chat events ([`crate::frame::T_EVENT`]),
//! [`Down::Exit`] when the session's process ends, [`Down::Changed`] on a watch; the client sends keys
//! ([`crate::frame::T_DATA`]), [`Up::Resize`], and [`Up::Detach`] to end it. A `ui_listen` request (the kernel's) turns
//! it into the feed of what the person does to the UI its cells drew: a [`Down::Ui`] per [`Request::UiEvent`] the app
//! sends for one of its cells.
//!
//! Each map is tagged by `t` (and a request by `op`, a reply by `reply`), so the kernel reads a reply as one flat map.
//! The parts whose shape another program owns stay open records ([`Value`], or a [`Map`] where the record's keys sit
//! beside the tags): a REPL cell as the kernel posts it, a tool call's input, an object API call's arguments and a
//! run's or an object's row (packages/harness/harness/src/runs.rs, object.rs and db.rs define those).
//!
//! Every type holds its text in the allocator `A` it was read into or built in; each implements
//! [`blaze_data::ToValue`] (into any allocator) and [`blaze_data::FromValue`] (crate::wire has the shapes).
#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_data::{Cursor, FromValue, Map, ShapeError, ToValue, Value};
use blaze_own::{BTreeMap, DefaultIn, String};
use crate::OwnedVec;

use crate::event::ModelChoice;
use crate::peek::{GhChecks, GhItem, GhRef, PageMeta};
use crate::wire::{self, Out, or_default, record, rest, tag, unknown_tag, value_or_null};

/// A client's message.
#[derive(Clone, PartialEq)]
pub enum Up<A: Allocator> {
    /// The first message on every connection: the schema the client speaks.
    Hello { schema: u32 },
    /// A request; one [`Down`] answers it.
    Req(Request<A>),
    /// On an attach stream: the client's terminal is this size now.
    Resize { cols: u16, rows: u16 },
    /// On an attach or watch stream: end it (the session keeps running).
    Detach,
}

/// The daemon's message.
#[derive(Clone, PartialEq)]
pub enum Down<A: Allocator> {
    /// The answer to [`Up::Hello`]: the schema this daemon speaks, and its pid.
    Hello { schema: u32, pid: u32 },
    /// A request's answer.
    Reply(Reply<A>),
    /// A request refused, or the hello's schema not this daemon's: why, naming the thing.
    Error { error: String<A> },
    /// On an attach stream: the session's process exited with this code.
    Exit { code: i32 },
    /// On a watch stream: what `list` or `runs` answers changed; the tree's generation now (`gen` on the wire).
    Changed { generation: u64 },
    /// On a `ui_listen` stream: the person did something to cell `cell`'s UI; run its handler `handler` with `value`
    /// (the [`Request::UiEvent`] as the app sent it).
    Ui { cell: String<A>, handler: String<A>, value: Value<A> },
}

/// A request (the `op` of an [`Up::Req`]).
#[derive(Clone, PartialEq)]
pub enum Request<A: Allocator> {
    /// Live sessions; with `all` also past ones from the index (status exited | lost), with `chats` every past chat.
    /// Each row says `past`: it ended before this daemon started.
    List { all: bool, chats: bool },
    /// The daemon's pid and socket.
    Info,
    /// The session last attached to, while it runs.
    Last,
    Spawn {
        kind: String<A>,
        args: OwnedVec<String<A>, A>,
        parent: Option<u64>,
        cwd: Option<String<A>>,
        prompt: Option<String<A>>,
        name: Option<String<A>>,
        cols: Option<u16>,
        rows: Option<u16>,
        /// `chat` (Claude's and Codex's default) or `tui` (a PTY).
        mode: Option<String<A>>,
        /// The model the agent starts on (a [`crate::event::ModelChoice::id`] its kind listed) and its reasoning effort:
        /// passed to the agent's launch, so it runs with them from its first turn. A model or effort its kind's list
        /// does not have is refused, naming it. Left out of the map when None.
        model: Option<String<A>>,
        effort: Option<String<A>>,
    },
    /// Hold the connection as session `id`'s stream. `events`: a chat session's events as [`crate::frame::T_EVENT`]
    /// frames (the app) instead of the conversation as text (the terminal client).
    Attach { id: u64, cols: Option<u16>, rows: Option<u16>, events: bool },
    /// The change feed: a [`Reply::Watching`], then a [`Down::Changed`] each time `list` or `runs` would answer
    /// differently, coalesced to at most 20 a second, until the client sends anything.
    Watch,
    /// Type into a session. `submit` (default true) presses Enter afterwards; text goes in as a bracketed paste so
    /// multi-line messages arrive as one input. `raw` writes bytes verbatim. A chat session takes it as a message, with
    /// `images` (absolute paths of PNG or JPEG files: the agent gets each as an image; left out when empty).
    Send { id: u64, text: String<A>, raw: bool, submit: Option<bool>, images: OwnedVec<String<A>, A> },
    /// Switch chat session `id`'s model (an id from its `models` event, else from the list its agent kind last gave,
    /// [`Reply::Sessions`]'s `models`) and/or reasoning effort (one that model takes) for its turns from here on. The
    /// daemon checks both against that list, records the choice in the chat's log (a `choice` event, so a resume keeps
    /// it) and, while the agent runs, asks it: claude over its control requests (`set_model`, `apply_flag_settings`),
    /// codex on its next `turn/start`; a chat whose agent is not running only records it, and its resume starts with it.
    /// Refused, naming the session and the value, when no agent of its kind has listed models yet or the list lacks it.
    SetModel { id: u64, model: Option<String<A>>, effort: Option<String<A>> },
    /// Name session `id` (its [`SessionInfo::label`], what the app shows for it): `title` trimmed; empty takes the name
    /// away, and the session is called what it was before (its `name`, else its kind and number). The daemon keeps it in
    /// the session's index row, so it outlives the daemon and the app. Refused, naming the session, for a title over a
    /// line.
    Rename { id: u64, title: String<A> },
    /// A "by the way" question about chat session `id`'s conversation that stays out of it: the daemon forks the
    /// conversation (claude's `--resume --fork-session`, never saved; codex's ephemeral `thread/fork`), runs `text` as
    /// one turn on the fork with the chat's model and effort, and discards the fork. Answered by [`Reply::Aside`] once
    /// the turn ends, within [`ASIDE_SECS`] (the fork is stopped past it); refused, naming the chat and why, when it is
    /// not a chat, its log never named the agent's id for the conversation, or the fork failed or did not answer. The
    /// chat's log and its agent are untouched.
    Aside { id: u64, text: String<A> },
    Screen { id: u64 },
    Resize { id: u64, cols: u16, rows: u16 },
    Kill { id: u64 },
    Forget { id: u64 },
    Shutdown,
    /// A REPL cell started or finished (posted by the kernel): indexed as a `repl` object; the cell as the kernel shapes
    /// it (mcp/src/tasks.ts), its keys beside `t` and `op`.
    ReplTask { task: Map<A> },
    /// The person did something to a cell's UI (the app sends it): cell `cell` (`<repl>.<task>`, a tool detail's `cell`)
    /// runs handler `handler` (the id the UI's node carries, `h3`) with `value` (a toggle's new state, a slider's number,
    /// a field's text; null for a press). The daemon hands it to the kernel listening for `<repl>`, or refuses naming the
    /// cell when none is.
    UiEvent { cell: String<A>, handler: String<A>, value: Value<A> },
    /// Hold the connection as kernel `repl`'s UI feed (the kernel sends it): a [`Reply::Listening`], then a [`Down::Ui`]
    /// per [`Request::UiEvent`] for one of its cells, until the client goes. A newer listener for the same `repl`
    /// replaces this one.
    UiListen { repl: String<A> },
    /// The object API (packages/harness/harness/src/object.rs): get-or-create any kind (its options beside `t` and `op`),
    /// one object's record, and RPC to it.
    SpawnObject { opts: Map<A> },
    Object { id: String<A> },
    Rpc { id: String<A>, method: String<A>, args: Value<A> },
    /// The embedded browser (packages/harness/harness-browser): start this daemon's host if it is not running, and say
    /// where it listens. Answered by [`Reply::Browser`] once the host is ready, or an error naming what failed (its app
    /// bundle missing, CEF failing to start), never a stand-in browser.
    Browser,
    /// The state of the pull requests and issues a chat's words name (the app's chips, harness-proto's peek.rs): one
    /// batched GitHub query for all of them, as `gh` is signed in. Answered from a short-lived cache unless `fresh` (the
    /// chat was just focused). At most [`crate::peek::REFS_MAX`] refs; each comes back as a [`crate::peek::GhItem`],
    /// with an error naming it when it could not be read.
    GithubStatus { refs: OwnedVec<GhRef<A>, A>, fresh: bool },
    /// A pull request's head commit's checks one by one (`pr`, a pull request's ref): each one's state, the step in
    /// progress of one that runs, when it started and ended, and its page, at most [`crate::peek::CHECKS_MAX`]. The app
    /// asks while the pull request's hover card shows and a check is unfinished; answered from a cache of a few seconds.
    /// A failure is a [`crate::peek::GhChecks`] whose error names the pull request.
    GithubChecks { pr: GhRef<A> },
    /// A web page's card for a hover (`url`, http or https): its OpenGraph title, description, site and image, fetched
    /// once and kept.
    PagePeek { url: String<A> },
    /// Shell runs with every pipeline stage's output stored (packages/harness/harness/src/runs.rs): an `op` none of the
    /// above has is read as one of these (serde's untagged variant, as before).
    Runs(RunReq<A>),
}

/// A shell run request (packages/harness/harness/src/runs.rs answers each).
#[derive(Clone, PartialEq)]
pub enum RunReq<A: Allocator> {
    /// Start a command; answers `{id}` at once.
    Run {
        cmd: String<A>,
        cwd: Option<String<A>>,
        /// Variables set on top of the daemon's environment (or instead of it with `clear_env`).
        env: BTreeMap<String<A>, String<A>, A>,
        clear_env: bool,
        session: Option<u64>,
        parent: Option<String<A>>,
        stdin: Option<String<A>>,
        /// The REPL (kernel) that started it, when it has no session; kept in meta as `repl`.
        repl: Option<String<A>>,
    },
    RunStatus { id: String<A> },
    /// The newest runs (of `session`), up to `limit`; with `before`, only runs numbered below it (the next page back);
    /// with `q`, only runs whose command or id (`r12`) holds it, case-insensitively (a search over all history).
    Runs { session: Option<u64>, limit: Option<usize>, before: Option<u64>, q: Option<String<A>> },
    /// `stage: None` reads the caller-visible streams (out = "final" stdout, err = final.err); `stream` is `out` when
    /// missing.
    RunRead {
        id: String<A>,
        stage: Option<usize>,
        stream: String<A>,
        offset: u64,
        max_bytes: Option<usize>,
        /// Long-poll: wait up to this long for new data when there's none yet.
        wait_ms: u64,
    },
    RunKill { id: String<A> },
    RunWait { id: String<A>, timeout_ms: Option<u64> },
    /// Write to a live run's stdin (runs started with `live_stdin`); `close` ends it (EOF).
    RunStdin { id: String<A>, data: Option<String<A>>, close: bool },
}

/// How long an aside's fork may take to answer ([`Request::Aside`]): the daemon stops it past this, and a client waits
/// this long and a little more for the reply.
pub const ASIDE_SECS: u64 = 600;

/// [`RunReq::RunRead`]'s `stream` when the request names none.
pub const DEFAULT_STREAM: &str = "out";

/// A request's answer (the `reply` of a [`Down::Reply`]).
#[derive(Clone, PartialEq)]
pub enum Reply<A: Allocator> {
    /// Done; nothing to say.
    Ok,
    /// `spawn`: the new session.
    Spawned { id: u64 },
    /// `list`. `models`: by agent kind (`claude`, `codex`), the models that kind last listed to this daemon (kept across
    /// its restarts), what a chat whose own log has no `models` event picks from; a kind that never listed is absent
    /// (and the key left out when none did).
    Sessions { sessions: OwnedVec<SessionInfo<A>, A>, models: BTreeMap<String<A>, OwnedVec<ModelChoice<A>, A>, A> },
    /// `info`.
    Daemon { pid: u32, sock: String<A> },
    /// `last`: the session last attached to, if it still runs.
    Last { id: Option<u64> },
    /// `screen`: its text and its row.
    Screen { text: String<A>, info: SessionInfo<A> },
    /// `attach`: the stream follows.
    Attached { info: SessionInfo<A> },
    /// `watch`: the change feed follows.
    Watching,
    /// `ui_listen`: the UI feed follows.
    Listening,
    /// `browser`: the host's pid, its socket for the kernel (`$HARNESS_HOME/browser/host.sock`) and the Mach service the
    /// app looks up (crate::browser).
    Browser { pid: u32, sock: String<A>, service: String<A> },
    /// `github_status`: one item a ref asked, in its order.
    Github { items: OwnedVec<GhItem<A>, A> },
    /// `github_checks`.
    GithubChecks { checks: GhChecks<A> },
    /// `page_peek`.
    Page { page: PageMeta<A> },
    /// `aside`: the fork's answer, its last words (markdown).
    Aside { text: String<A> },
    /// A run's or an object's answer, an open record whose shape runs.rs and object.rs define: its keys sit beside
    /// `reply` (and `t`), so it is a map, never another kind of value.
    Record(Map<A>),
}

/// The latest context event's fixed-size summary. Full provider breakdowns stay in the attached chat transcript.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub struct ContextSummary {
    pub used: u64,
    /// Zero when the provider did not report a window.
    pub window: u64,
    /// Timestamp of the authoritative context event in the existing chat log.
    pub updated_ms: u64,
}

/// One session as `list`, `screen` and `attach` describe it: a live one, or a past one from the index.
#[derive(Clone, PartialEq)]
pub struct SessionInfo<A: Allocator> {
    pub id: u64,
    /// `s<id>`.
    pub object: String<A>,
    /// claude | codex | cursor | shell.
    pub kind: String<A>,
    pub name: Option<String<A>>,
    /// What the person named it ([`Request::Rename`]), shown in place of its `name`; None until it is renamed (and
    /// left out of the map).
    pub label: Option<String<A>>,
    pub parent: Option<u64>,
    /// A chat's first user line, a terminal's title.
    pub title: String<A>,
    pub cwd: Option<String<A>>,
    pub argv: OwnedVec<String<A>, A>,
    pub created_ms: Option<u64>,
    pub ended_ms: Option<u64>,
    pub exit: Option<i64>,
    /// running | exited | killed | lost.
    pub status: Option<String<A>>,
    /// How many clients are attached.
    pub attached: u64,
    pub cols: Option<u16>,
    pub rows: Option<u16>,
    pub busy: bool,
    /// chat | tui.
    pub mode: String<A>,
    /// A chat's model, as its agent said.
    pub model: Option<String<A>>,
    /// A chat's reasoning effort, as its launch chose or its agent said (left out when None).
    pub effort: Option<String<A>>,
    /// Latest context usage without attaching the transcript. Absent on older daemons and before the first context
    /// event (left out when None).
    pub context: Option<ContextSummary>,
    /// It ended before this daemon started (set by `list`).
    pub past: bool,
}

/// An empty row (what `..Default::default()` filled before), nothing allocated.
impl<A: Allocator + Clone> DefaultIn<A> for SessionInfo<A> {
    fn try_default_in(alloc: A) -> Result<Self, blaze_own::AllocFailure> {
        Ok(Self {
            id: 0,
            object: String::new_in(alloc.clone()),
            kind: String::new_in(alloc.clone()),
            name: None,
            label: None,
            parent: None,
            title: String::new_in(alloc.clone()),
            cwd: None,
            argv: OwnedVec::new_in(alloc.clone()),
            created_ms: None,
            ended_ms: None,
            exit: None,
            status: None,
            attached: 0,
            cols: None,
            rows: None,
            busy: false,
            mode: String::new_in(alloc),
            model: None,
            effort: None,
            context: None,
            past: false,
        })
    }
}

impl<A: Allocator + Clone> Up<A> {
    /// A request as the message that carries it, encoded.
    #[must_use]
    pub fn req(r: Request<A>, alloc: A) -> crate::frame::Bytes<A> {
        crate::cbor::encode(&Self::Req(r), alloc)
    }
}

// ---------------------------------------------------------------- writing

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Up<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        match self {
            Self::Hello { schema } => _ = o.tag("t", "hello").field("schema", schema),
            Self::Req(r) => {
                o.tag("t", "req");
                r.put(&mut o);
            }
            Self::Resize { cols, rows } => _ = o.tag("t", "resize").field("cols", cols).field("rows", rows),
            Self::Detach => _ = o.tag("t", "detach"),
        }
        o.done()
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Down<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        match self {
            Self::Hello { schema, pid } => _ = o.tag("t", "hello").field("schema", schema).field("pid", pid),
            Self::Reply(r) => {
                o.tag("t", "reply");
                r.put(&mut o);
            }
            Self::Error { error } => _ = o.tag("t", "error").field("error", error),
            Self::Exit { code } => _ = o.tag("t", "exit").field("code", code),
            Self::Changed { generation } => _ = o.tag("t", "changed").field("gen", generation),
            Self::Ui { cell, handler, value } => {
                _ = o.tag("t", "ui").field("cell", cell).field("handler", handler).field("value", value);
            }
        }
        o.done()
    }
}

impl<A: Allocator> Request<A> {
    /// Its tag and fields into `o`.
    fn put<B: Allocator + Clone>(&self, o: &mut Out<B>) {
        match self {
            Self::List { all, chats } => _ = o.tag("op", "list").field("all", all).field("chats", chats),
            Self::Info => _ = o.tag("op", "info"),
            Self::Last => _ = o.tag("op", "last"),
            Self::Spawn { kind, args, parent, cwd, prompt, name, cols, rows, mode, model, effort } => {
                o.tag("op", "spawn")
                    .field("kind", kind)
                    .field("args", args)
                    .field("parent", parent)
                    .field("cwd", cwd)
                    .field("prompt", prompt)
                    .field("name", name)
                    .field("cols", cols)
                    .field("rows", rows)
                    .field("mode", mode)
                    .some("model", model)
                    .some("effort", effort);
            }
            Self::Attach { id, cols, rows, events } => {
                o.tag("op", "attach").field("id", id).field("cols", cols).field("rows", rows).field("events", events);
            }
            Self::Watch => _ = o.tag("op", "watch"),
            Self::Send { id, text, raw, submit, images } => {
                o.tag("op", "send")
                    .field("id", id)
                    .field("text", text)
                    .field("raw", raw)
                    .field("submit", submit)
                    .list_unless_empty("images", images.as_slice());
            }
            Self::SetModel { id, model, effort } => {
                o.tag("op", "set_model").field("id", id).field("model", model).field("effort", effort);
            }
            Self::Rename { id, title } => _ = o.tag("op", "rename").field("id", id).field("title", title),
            Self::Aside { id, text } => _ = o.tag("op", "aside").field("id", id).field("text", text),
            Self::Screen { id } => _ = o.tag("op", "screen").field("id", id),
            Self::Resize { id, cols, rows } => {
                o.tag("op", "resize").field("id", id).field("cols", cols).field("rows", rows);
            }
            Self::Kill { id } => _ = o.tag("op", "kill").field("id", id),
            Self::Forget { id } => _ = o.tag("op", "forget").field("id", id),
            Self::Shutdown => _ = o.tag("op", "shutdown"),
            Self::ReplTask { task } => _ = o.tag("op", "repl_task").entries(task),
            Self::UiEvent { cell, handler, value } => {
                o.tag("op", "ui_event").field("cell", cell).field("handler", handler).field("value", value);
            }
            Self::UiListen { repl } => _ = o.tag("op", "ui_listen").field("repl", repl),
            Self::SpawnObject { opts } => _ = o.tag("op", "spawn_object").entries(opts),
            Self::Object { id } => _ = o.tag("op", "object").field("id", id),
            Self::Rpc { id, method, args } => {
                o.tag("op", "rpc").field("id", id).field("method", method).field("args", args);
            }
            Self::Browser => _ = o.tag("op", "browser"),
            Self::GithubStatus { refs, fresh } => _ = o.tag("op", "github_status").field("refs", refs).field("fresh", fresh),
            Self::GithubChecks { pr } => _ = o.tag("op", "github_checks").field("pr", pr),
            Self::PagePeek { url } => _ = o.tag("op", "page_peek").field("url", url),
            // Untagged: the run request's own `op` and fields.
            Self::Runs(r) => r.put(o),
        }
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Request<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        self.put(&mut o);
        o.done()
    }
}

impl<A: Allocator> RunReq<A> {
    fn put<B: Allocator + Clone>(&self, o: &mut Out<B>) {
        match self {
            Self::Run { cmd, cwd, env, clear_env, session, parent, stdin, repl } => {
                let env = text_map(env, o.alloc());
                o.tag("op", "run")
                    .field("cmd", cmd)
                    .field("cwd", cwd)
                    .value("env", env)
                    .field("clear_env", clear_env)
                    .field("session", session)
                    .field("parent", parent)
                    .field("stdin", stdin)
                    .field("repl", repl);
            }
            Self::RunStatus { id } => _ = o.tag("op", "run_status").field("id", id),
            Self::Runs { session, limit, before, q } => {
                o.tag("op", "runs").field("session", session).field("limit", limit).field("before", before).field("q", q);
            }
            Self::RunRead { id, stage, stream, offset, max_bytes, wait_ms } => {
                o.tag("op", "run_read")
                    .field("id", id)
                    .field("stage", stage)
                    .field("stream", stream)
                    .field("offset", offset)
                    .field("max_bytes", max_bytes)
                    .field("wait_ms", wait_ms);
            }
            Self::RunKill { id } => _ = o.tag("op", "run_kill").field("id", id),
            Self::RunWait { id, timeout_ms } => _ = o.tag("op", "run_wait").field("id", id).field("timeout_ms", timeout_ms),
            Self::RunStdin { id, data, close } => {
                o.tag("op", "run_stdin").field("id", id).field("data", data).field("close", close);
            }
        }
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for RunReq<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        self.put(&mut o);
        o.done()
    }
}

impl<A: Allocator> Reply<A> {
    fn put<B: Allocator + Clone>(&self, o: &mut Out<B>) {
        match self {
            Self::Ok => _ = o.tag("reply", "ok"),
            Self::Spawned { id } => _ = o.tag("reply", "spawned").field("id", id),
            Self::Sessions { sessions, models } => {
                o.tag("reply", "sessions").field("sessions", sessions);
                if !models.is_empty() {
                    let mut m = Map::new_in(o.alloc());
                    for (kind, list) in models.iter() {
                        m.insert(wire::text(kind, o.alloc()), list.to_value(o.alloc()));
                    }
                    o.value("models", Value::Map(m));
                }
            }
            Self::Daemon { pid, sock } => _ = o.tag("reply", "daemon").field("pid", pid).field("sock", sock),
            Self::Last { id } => _ = o.tag("reply", "last").field("id", id),
            Self::Screen { text, info } => _ = o.tag("reply", "screen").field("text", text).field("info", info),
            Self::Attached { info } => _ = o.tag("reply", "attached").field("info", info),
            Self::Watching => _ = o.tag("reply", "watching"),
            Self::Listening => _ = o.tag("reply", "listening"),
            Self::Browser { pid, sock, service } => {
                o.tag("reply", "browser").field("pid", pid).field("sock", sock).field("service", service);
            }
            Self::Github { items } => _ = o.tag("reply", "github").field("items", items),
            Self::GithubChecks { checks } => _ = o.tag("reply", "github_checks").field("checks", checks),
            Self::Page { page } => _ = o.tag("reply", "page").field("page", page),
            Self::Aside { text } => _ = o.tag("reply", "aside").field("text", text),
            Self::Record(record) => _ = o.tag("reply", "record").entries(record),
        }
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Reply<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        self.put(&mut o);
        o.done()
    }
}

impl<B: Allocator + Clone> ToValue<B> for ContextSummary {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        o.field("used", &self.used).field("window", &self.window).field("updated_ms", &self.updated_ms);
        o.done()
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for SessionInfo<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        o.field("id", &self.id)
            .field("object", &self.object)
            .field("kind", &self.kind)
            .field("name", &self.name)
            .some("label", &self.label)
            .field("parent", &self.parent)
            .field("title", &self.title)
            .field("cwd", &self.cwd)
            .field("argv", &self.argv)
            .field("created_ms", &self.created_ms)
            .field("ended_ms", &self.ended_ms)
            .field("exit", &self.exit)
            .field("status", &self.status)
            .field("attached", &self.attached)
            .field("cols", &self.cols)
            .field("rows", &self.rows)
            .field("busy", &self.busy)
            .field("mode", &self.mode)
            .field("model", &self.model)
            .some("effort", &self.effort)
            .some("context", &self.context)
            .field("past", &self.past);
        o.done()
    }
}

/// A map of text to text as a value.
fn text_map<A: Allocator, B: Allocator + Clone>(m: &BTreeMap<String<A>, String<A>, A>, alloc: B) -> Value<B> {
    let mut out = Map::new_in(alloc.clone());
    for (k, v) in m.iter() {
        out.insert(wire::text(k, alloc.clone()), Value::Text(wire::text(v, alloc.clone())));
    }
    Value::Map(out)
}

// ---------------------------------------------------------------- reading

const UP: &[&str] = &["hello", "req", "resize", "detach"];
const DOWN: &[&str] = &["hello", "reply", "error", "exit", "changed", "ui"];
const REQUEST: &[&str] = &[
    "list", "info", "last", "spawn", "attach", "watch", "send", "set_model", "rename", "aside", "screen", "resize", "kill",
    "forget", "shutdown", "repl_task", "ui_event", "ui_listen", "spawn_object", "object", "rpc", "browser",
    "github_status", "github_checks", "page_peek",
];
const RUN_REQ: &[&str] = &["run", "run_status", "runs", "run_read", "run_kill", "run_wait", "run_stdin"];
const ALL_REQUESTS: [&str; REQUEST.len() + RUN_REQ.len()] = {
    let mut names = [""; REQUEST.len() + RUN_REQ.len()];
    let (requests, runs) = names.split_at_mut(REQUEST.len());
    requests.copy_from_slice(REQUEST);
    runs.copy_from_slice(RUN_REQ);
    names
};
const REPLY: &[&str] = &[
    "ok", "spawned", "sessions", "daemon", "last", "screen", "attached", "watching", "listening", "browser", "github",
    "github_checks", "page", "aside", "record",
];

impl<A: Allocator + Clone> FromValue<A> for Up<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        Ok(match tag(c, "t")? {
            "hello" => record(c, |f| Ok(Self::Hello { schema: f.take("schema")? }))?,
            "req" => Self::Req(Request::read(c, &["t", "op"])?),
            "resize" => record(c, |f| Ok(Self::Resize { cols: f.take("cols")?, rows: f.take("rows")? }))?,
            "detach" => Self::Detach,
            _ => return Err(unknown_tag(c, "t", UP)),
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for Down<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        Ok(match tag(c, "t")? {
            "hello" => record(c, |f| Ok(Self::Hello { schema: f.take("schema")?, pid: f.take("pid")? }))?,
            "reply" => Self::Reply(Reply::read(c, &["t", "reply"])?),
            "error" => record(c, |f| Ok(Self::Error { error: f.take("error")? }))?,
            "exit" => record(c, |f| Ok(Self::Exit { code: f.take("code")? }))?,
            "changed" => record(c, |f| Ok(Self::Changed { generation: f.take("gen")? }))?,
            "ui" => record(c, |f| {
                Ok(Self::Ui { cell: f.take("cell")?, handler: f.take("handler")?, value: value_or_null(f, "value")? })
            })?,
            _ => return Err(unknown_tag(c, "t", DOWN)),
        })
    }
}

impl<A: Allocator + Clone> Request<A> {
    /// The request at `c`, whose keys `consumed` (its `op`, and an outer message's tag) are no open record's.
    fn read(c: &Cursor<'_, '_, A>, consumed: &[&str]) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        let a = &a;
        Ok(match tag(c, "op")? {
            "list" => record(c, |f| Ok(Self::List { all: or_default(f, "all", a)?, chats: or_default(f, "chats", a)? }))?,
            "info" => Self::Info,
            "last" => Self::Last,
            "spawn" => record(c, |f| {
                Ok(Self::Spawn {
                    kind: f.take("kind")?,
                    args: or_default(f, "args", a)?,
                    parent: f.take_opt("parent")?,
                    cwd: f.take_opt("cwd")?,
                    prompt: f.take_opt("prompt")?,
                    name: f.take_opt("name")?,
                    cols: f.take_opt("cols")?,
                    rows: f.take_opt("rows")?,
                    mode: f.take_opt("mode")?,
                    model: f.take_opt("model")?,
                    effort: f.take_opt("effort")?,
                })
            })?,
            "attach" => record(c, |f| {
                Ok(Self::Attach {
                    id: f.take("id")?,
                    cols: f.take_opt("cols")?,
                    rows: f.take_opt("rows")?,
                    events: or_default(f, "events", a)?,
                })
            })?,
            "watch" => Self::Watch,
            "send" => record(c, |f| {
                Ok(Self::Send {
                    id: f.take("id")?,
                    text: f.take("text")?,
                    raw: or_default(f, "raw", a)?,
                    submit: f.take_opt("submit")?,
                    images: or_default(f, "images", a)?,
                })
            })?,
            "set_model" => record(c, |f| {
                Ok(Self::SetModel { id: f.take("id")?, model: f.take_opt("model")?, effort: f.take_opt("effort")? })
            })?,
            "rename" => record(c, |f| Ok(Self::Rename { id: f.take("id")?, title: f.take("title")? }))?,
            "aside" => record(c, |f| Ok(Self::Aside { id: f.take("id")?, text: f.take("text")? }))?,
            "screen" => record(c, |f| Ok(Self::Screen { id: f.take("id")? }))?,
            "resize" => record(c, |f| Ok(Self::Resize { id: f.take("id")?, cols: f.take("cols")?, rows: f.take("rows")? }))?,
            "kill" => record(c, |f| Ok(Self::Kill { id: f.take("id")? }))?,
            "forget" => record(c, |f| Ok(Self::Forget { id: f.take("id")? }))?,
            "shutdown" => Self::Shutdown,
            "repl_task" => Self::ReplTask { task: rest(c, consumed)? },
            "ui_event" => record(c, |f| {
                Ok(Self::UiEvent { cell: f.take("cell")?, handler: f.take("handler")?, value: value_or_null(f, "value")? })
            })?,
            "ui_listen" => record(c, |f| Ok(Self::UiListen { repl: f.take("repl")? }))?,
            "spawn_object" => Self::SpawnObject { opts: rest(c, consumed)? },
            "object" => record(c, |f| Ok(Self::Object { id: f.take("id")? }))?,
            "rpc" => record(c, |f| {
                Ok(Self::Rpc { id: f.take("id")?, method: f.take("method")?, args: value_or_null(f, "args")? })
            })?,
            "browser" => Self::Browser,
            "github_status" => {
                record(c, |f| Ok(Self::GithubStatus { refs: f.take("refs")?, fresh: or_default(f, "fresh", a)? }))?
            }
            "github_checks" => record(c, |f| Ok(Self::GithubChecks { pr: f.take("pr")? }))?,
            "page_peek" => record(c, |f| Ok(Self::PagePeek { url: f.take("url")? }))?,
            op if RUN_REQ.contains(&op) => Self::Runs(RunReq::from_value(c)?),
            _ => return Err(unknown_tag(c, "op", &ALL_REQUESTS)),
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for Request<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        Self::read(c, &["op"])
    }
}

impl<A: Allocator + Clone> FromValue<A> for RunReq<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        let a = &a;
        Ok(match tag(c, "op")? {
            "run" => record(c, |f| {
                Ok(Self::Run {
                    cmd: f.take("cmd")?,
                    cwd: f.take_opt("cwd")?,
                    env: match f.cursor_opt("env")? {
                        Some(env) if !env.is_null() => read_text_map(&env)?,
                        Some(_) | None => BTreeMap::new_in(a.clone()),
                    },
                    clear_env: or_default(f, "clear_env", a)?,
                    session: f.take_opt("session")?,
                    parent: f.take_opt("parent")?,
                    stdin: f.take_opt("stdin")?,
                    repl: f.take_opt("repl")?,
                })
            })?,
            "run_status" => record(c, |f| Ok(Self::RunStatus { id: f.take("id")? }))?,
            "runs" => record(c, |f| {
                Ok(Self::Runs {
                    session: f.take_opt("session")?,
                    limit: f.take_opt("limit")?,
                    before: f.take_opt("before")?,
                    q: f.take_opt("q")?,
                })
            })?,
            "run_read" => record(c, |f| {
                Ok(Self::RunRead {
                    id: f.take("id")?,
                    stage: f.take_opt("stage")?,
                    stream: match f.take_opt("stream")? {
                        Some(s) => s,
                        None => wire::try_text(DEFAULT_STREAM, a.clone())
                            .map_err(|_e| wire::alloc_error(a.clone(), "run_read stream"))?,
                    },
                    offset: or_default(f, "offset", a)?,
                    max_bytes: f.take_opt("max_bytes")?,
                    wait_ms: or_default(f, "wait_ms", a)?,
                })
            })?,
            "run_kill" => record(c, |f| Ok(Self::RunKill { id: f.take("id")? }))?,
            "run_wait" => record(c, |f| Ok(Self::RunWait { id: f.take("id")?, timeout_ms: f.take_opt("timeout_ms")? }))?,
            "run_stdin" => record(c, |f| {
                Ok(Self::RunStdin { id: f.take("id")?, data: f.take_opt("data")?, close: or_default(f, "close", a)? })
            })?,
            _ => return Err(unknown_tag(c, "op", RUN_REQ)),
        })
    }
}

impl<A: Allocator + Clone> Reply<A> {
    fn read(c: &Cursor<'_, '_, A>, consumed: &[&str]) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        let a = &a;
        Ok(match tag(c, "reply")? {
            "ok" => Self::Ok,
            "spawned" => record(c, |f| Ok(Self::Spawned { id: f.take("id")? }))?,
            "sessions" => record(c, |f| {
                let mut models = BTreeMap::new_in(a.clone());
                if let Some(m) = f.cursor_opt("models")?.filter(|m| !m.is_null()) {
                    m.entries(|kind, list| {
                        let key = wire::try_text(kind, a.clone())
                            .map_err(|_e| wire::alloc_error(a.clone(), "session model kind"))?;
                        let value = list.get()?;
                        models
                            .try_insert(key, value)
                            .map_err(|_refused| wire::alloc_error(a.clone(), "session model entry"))?;
                        Ok::<(), ShapeError<A>>(())
                    })?;
                }
                Ok(Self::Sessions { sessions: f.take("sessions")?, models })
            })?,
            "daemon" => record(c, |f| Ok(Self::Daemon { pid: f.take("pid")?, sock: f.take("sock")? }))?,
            "last" => record(c, |f| Ok(Self::Last { id: f.take_opt("id")? }))?,
            "screen" => record(c, |f| Ok(Self::Screen { text: f.take("text")?, info: f.take("info")? }))?,
            "attached" => record(c, |f| Ok(Self::Attached { info: f.take("info")? }))?,
            "watching" => Self::Watching,
            "listening" => Self::Listening,
            "browser" => record(c, |f| {
                Ok(Self::Browser { pid: f.take("pid")?, sock: f.take("sock")?, service: f.take("service")? })
            })?,
            "github" => record(c, |f| Ok(Self::Github { items: f.take("items")? }))?,
            "github_checks" => record(c, |f| Ok(Self::GithubChecks { checks: f.take("checks")? }))?,
            "page" => record(c, |f| Ok(Self::Page { page: f.take("page")? }))?,
            "aside" => record(c, |f| Ok(Self::Aside { text: f.take("text")? }))?,
            "record" => Self::Record(rest(c, consumed)?),
            _ => return Err(unknown_tag(c, "reply", REPLY)),
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for Reply<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        Self::read(c, &["reply"])
    }
}

impl<A: Allocator + Clone> FromValue<A> for ContextSummary {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        record(c, |f| {
            Ok(Self { used: f.take("used")?, window: f.take("window")?, updated_ms: or_default(f, "updated_ms", &a)? })
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for SessionInfo<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        let a = &a;
        record(c, |f| {
            Ok(Self {
                id: f.take("id")?,
                object: f.take("object")?,
                kind: f.take("kind")?,
                name: f.take_opt("name")?,
                label: f.take_opt("label")?,
                parent: f.take_opt("parent")?,
                title: f.take("title")?,
                cwd: f.take_opt("cwd")?,
                argv: f.take("argv")?,
                created_ms: f.take_opt("created_ms")?,
                ended_ms: f.take_opt("ended_ms")?,
                exit: f.take_opt("exit")?,
                status: f.take_opt("status")?,
                attached: f.take("attached")?,
                cols: f.take_opt("cols")?,
                rows: f.take_opt("rows")?,
                busy: f.take("busy")?,
                mode: f.take("mode")?,
                model: f.take_opt("model")?,
                effort: f.take_opt("effort")?,
                context: f.take_opt("context")?,
                past: or_default(f, "past", a)?,
            })
        })
    }
}

/// A map of text to text, as `env` is written.
fn read_text_map<A: Allocator + Clone>(c: &Cursor<'_, '_, A>) -> Result<BTreeMap<String<A>, String<A>, A>, ShapeError<A>> {
    let a = c.alloc().clone();
    let mut out = BTreeMap::new_in(a.clone());
    c.entries(|k, v| {
        let key = wire::try_text(k, a.clone()).map_err(|_e| wire::alloc_error(a.clone(), "environment key"))?;
        let val = wire::try_text(v.text()?, a.clone()).map_err(|_e| wire::alloc_error(a.clone(), "environment value"))?;
        out.try_insert(key, val).map_err(|_refused| wire::alloc_error(a.clone(), "environment entry"))?;
        Ok::<(), ShapeError<A>>(())
    })?;
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cbor::{decode, encode};
    use blaze_own::testing::{Counting, FailAt, TestHeap};

    #[test]
    fn open_record_entries_cannot_smuggle_envelope_tags() -> Result<(), crate::cbor::Error<TestHeap>> {
        let h = TestHeap;
        let mut smuggled = Map::new_in(h);
        smuggled.insert(wire::text("t", h), Value::Text(wire::text("hello", h)));
        smuggled.insert(wire::text("op", h), Value::Text(wire::text("shutdown", h)));
        smuggled.insert(wire::text("reply", h), Value::Text(wire::text("ok", h)));
        smuggled.insert(wire::text("id", h), Value::Text(wire::text("t1", h)));

        let repl = Up::Req(Request::ReplTask { task: smuggled.clone() });
        let decoded_repl: Up<TestHeap> = decode(encode(&repl, h).as_slice(), h)?;
        assert!(matches!(
            decoded_repl,
            Up::Req(Request::ReplTask { ref task })
                if task.get("id").and_then(Value::as_str) == Some("t1")
                    && task.get("t").is_none()
                    && task.get("op").is_none()
        ));

        let spawn = Up::Req(Request::SpawnObject { opts: smuggled.clone() });
        let decoded_spawn: Up<TestHeap> = decode(encode(&spawn, h).as_slice(), h)?;
        assert!(matches!(
            decoded_spawn,
            Up::Req(Request::SpawnObject { ref opts })
                if opts.get("id").and_then(Value::as_str) == Some("t1")
                    && opts.get("t").is_none()
                    && opts.get("op").is_none()
        ));

        let record = Down::Reply(Reply::Record(smuggled));
        let decoded_record: Down<TestHeap> = decode(encode(&record, h).as_slice(), h)?;
        assert!(matches!(
            decoded_record,
            Down::Reply(Reply::Record(ref rec))
                if rec.get("id").and_then(Value::as_str) == Some("t1")
                    && rec.get("t").is_none()
                    && rec.get("reply").is_none()
        ));
        Ok(())
    }

    #[test]
    fn map_decode_returns_error_on_allocation_failure() {
        let counting = Counting::new(TestHeap);
        let failing = FailAt::never(&counting);
        let env_val = blaze_data::value!(in &failing; {"A": "1", "B": "2"});
        // Single-shot failures: key allocation, value allocation, and BTreeMap node allocation without panicking or leaking.
        for offset in 0..3 {
            let start = failing.seen();
            failing.fail_at(start + offset);
            let res = read_text_map(&Cursor::root(&env_val, &failing));
            assert!(res.is_err());
        }
        failing.fail_at(usize::MAX);
        let ok = read_text_map(&Cursor::root(&env_val, &failing));
        assert!(ok.is_ok());
        drop(ok);
        drop(env_val);
        counting.assert_empty();

        // Persistent exhaustion: every allocation after the budget fails, so error construction must not allocate.
        let pool = blaze_own::Inline::<4096>::new();
        let persistent_env = blaze_data::value!(in &pool; {"A": "1", "B": "2"});
        for budget in 0usize..=2 {
            let exhausted = blaze_own::Inline::<4096>::new();
            let _fill = blaze_own::Vec::<u8, _>::with_capacity_in(4096 - budget, &exhausted);
            assert_eq!(exhausted.remaining(), budget);
            let res = read_text_map(&Cursor::root(&persistent_env, &exhausted));
            assert!(matches!(res, Err(ref err) if matches!(err.shape, blaze_data::Shape::Invalid { .. })));
        }
    }
}
