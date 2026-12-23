//! harness-native's world: what the daemons hold, as flecs entities, components and relations. The UI is a view over this.
//!
//! - A [`Device`] is a daemon (the tree's root; one today, several later), its link state the exclusive `(Link, Up |
//!   Connecting | Down)`.
//! - An [`Object`] is one of its sessions: `(Kind, Claude | Codex | ...)`, `(Status, Running | Exited | Lost)`, [`Name`],
//!   [`Title`], [`Cwd`], [`ExitCode`] once it ended, and flecs's own `ChildOf` to its parent object or its device.
//! - A shell run (`r12`) is an entity with [`Run`], `(Kind, Proc)`, [`Name`] (its command), `(Status, Running | Exited |
//!   Killed | Lost)`, [`ExitCode`], [`Created`] / [`Ended`], and `ChildOf` its session (or the device). A run split into
//!   pipeline stages has one child per stage: [`StageNo`], `(Kind, Stage)`, its text, its own status, exit code and times.
//! - A run goes under its session, else under the session that owns its REPL (the daemon's `owner`), else on the device.
//!   One whose session or owner the daemon no longer lists is an [`Orphan`].
//! - A session or run starts folded: the tree shows none of its children but the selected one, so nothing opens because
//!   work started under it. [`Unfolded`] on one (its chevron opened by the person) shows its live children: running,
//!   with something running under them, ended less than [`Linger`] ago (their done mark shows), or selected; so what
//!   finished leaves on its own for the Archive. What runs under a folded one is counted on its row ([`hidden_active`]).
//! - [`Archived`] on an object takes it out of the tree and into the Archive pane. The `ArchiveRule` system sets it from
//!   tags and relations alone: [`Closed`] (cmd+W) always, [`Pinned`] never, else a finished object whose parent session
//!   ended or left the tree, an [`Orphan`] run, a finished run on the device [`ArchiveAfter`] it ended, and a finished
//!   top-level session `done_ms` after it ended. Only what runs stays on its own.
//! - The Archive pane shows the [`ArchiveView`] entity ([`ARCHIVE`]); older runs come a page at a time ([`Paged`],
//!   [`History`]) rather than all at once.
//! - `(Selected, object)` on the app entity is the selection (exclusive). Each pane node of the view holds the exclusive
//!   `(Shows, object)`: what it draws. The focused pane's `Shows` follows `Selected`; a second pane is a second node.
//! - An attached object has [`Term`]: its grid's size and how far it is scrolled back; the terminal (harness-vt) itself is the
//!   host's, in [`Terms`] by session id (a parser is no plain data a component can hold).
//!
//! The daemon link (a thread in the app) posts [`Msg`]s to a [`Mailbox`]; the `DaemonInbox` system applies them to the
//! world each frame.
//!
//! Apple only, as harness-vt (its terminals) is: off Apple targets the crate is empty.
#![cfg(target_vendor = "apple")]
#![feature(allocator_api)]
pub use harness_chat as chat;

use core::cell::RefCell;
// The app shares these with the inbox system (`Terms`, `Chats`) and the link threads (`Mailbox`): they stay std until
// harness-native hands them a field and a bstd channel (the report's gaps).
use std::collections::HashMap;
use std::collections::VecDeque;
use std::collections::hash_map::Entry;
use std::rc::Rc;
use std::sync::{Arc, Mutex};

use blaze_data::Value;
use blaze_hash::{FixedState, Fnv1a64, MapOpts, SetOpts};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, SharedAlloc, cap, replace_linear};
use harness_native_api::APP;
use harness_native_flecs::prelude::*;

mod bridge;
#[cfg(test)]
mod tests;

/// One record of a daemon answer (a session of `list`, a run of `runs`), as blaze-data reads it.
pub type Record = Value<Alloc<'static>>;

/// The inbox can skip a duplicate answer or return during reconciliation. Keep the
/// grant with the guard so all scratch buffers are released on either path.
pub struct Scratch<'a, T> {
    values: cap::Vec<T>,
    grant: Alloc<'a>,
}

impl<'a, T> Scratch<'a, T> {
    fn new(capacity: usize, grant: Alloc<'a>) -> Self {
        let values = with alloc = grant { cap::Vec::with_capacity(capacity) };
        Self { values, grant }
    }

    fn push(&mut self, value: T) {
        with alloc = self.grant { self.values.push(value) }
    }

    fn try_push(&mut self, value: T) -> Result<(), AllocFailure> {
        with alloc = self.grant { self.values.try_push(value).map_err(|r| r.why) }
    }

    fn empty(grant: Alloc<'a>) -> Self {
        Self { values: cap::Vec::new(), grant }
    }

    pub fn as_slice(&self) -> &[T] {
        self.values.as_slice()
    }

    fn sorted(&mut self) -> &[T]
    where
        T: Ord,
    {
        self.values.as_mut_slice().sort_unstable();
        self.as_slice()
    }
}

impl<T> Drop for Scratch<'_, T> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.values, cap::Vec::new()).drop_with(self.grant);
    }
}

/// Daemon ids to entity ids.
type IdMap<K> = blaze_hash::HashMap<K, u64, Alloc<'static>>;
/// The ids one answer named.
type IdSet<K> = blaze_hash::HashSet<K, Alloc<'static>>;

fn id_map<K>(alloc: Alloc<'static>) -> IdMap<K> {
    blaze_hash::Map::new(MapOpts { hasher: FixedState, alloc, capacity: None })
}

fn id_set<K>(alloc: Alloc<'static>) -> IdSet<K> {
    blaze_hash::Set::new(SetOpts { hasher: FixedState, alloc, capacity: None })
}

/// Field `k` of a record (none when it is absent or the record is no map).
fn field<'v, A: core::alloc::Allocator>(v: &'v Value<A>, k: &str) -> Option<&'v Value<A>> {
    v.get(k)
}

fn text<'v, A: core::alloc::Allocator>(v: &'v Value<A>, k: &str) -> Option<&'v str> {
    field(v, k).and_then(Value::as_str)
}

/// Numeric cursor of a daemon run record, shared by the link and reconciliation.
pub fn run_number<A: core::alloc::Allocator>(row: &Value<A>) -> Option<u64> {
    let digits = text(row, "id")?.strip_prefix('r')?;
    if digits.starts_with('0') || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    match digits.parse() {
        Ok(n) => Some(n),
        Err(_) => None,
    }
}

fn uint<A: core::alloc::Allocator>(v: &Value<A>, k: &str) -> Option<u64> {
    field(v, k).and_then(Value::as_u64)
}

fn int<A: core::alloc::Allocator>(v: &Value<A>, k: &str) -> Option<i64> {
    field(v, k).and_then(Value::as_i64)
}

fn flag<A: core::alloc::Allocator>(v: &Value<A>, k: &str) -> Option<bool> {
    field(v, k).and_then(Value::as_bool)
}

/// A daemon: where its socket is.
#[derive(Component, Clone, Default, PartialEq)]
pub struct Device {
    pub host: ScriptString,
    pub sock: ScriptString,
}

/// `(Link, state)`: whether the app is connected to the device.
#[derive(Component, Clone, Copy, Debug, Default)]
pub struct Link;
#[derive(Component, Clone, Copy, Debug, Default)]
pub struct Up;
#[derive(Component, Clone, Copy, Default)]
pub struct Connecting;
#[derive(Component, Clone, Copy, Debug, Default)]
pub struct Down;
/// A daemon took the connection but the app cannot speak to it (no hello in time: an older daemon; another schema). The
/// device's [`LinkError`] says which daemon and what to do.
#[derive(Component, Clone, Copy, Default)]
pub struct Refused;

/// On the device while its link is [`Refused`]: the link's error, naming the daemon's pid and socket and `harness stop`.
#[derive(Component, Clone, Default, PartialEq)]
pub struct LinkError {
    pub text: ScriptString,
}

/// A daemon session, by its id there.
#[derive(Component, Clone, Copy, Default, PartialEq, Eq)]
pub struct Object {
    pub id: u64,
}

/// `(Kind, kind)`: what runs in it.
#[derive(Component, Clone, Copy, Debug, Default)]
pub struct Kind;
#[derive(Component, Clone, Copy, Default)]
pub struct Claude;
#[derive(Component, Clone, Copy, Debug, Default)]
pub struct Codex;
#[derive(Component, Clone, Copy, Default)]
pub struct CursorAgent;
#[derive(Component, Clone, Copy, Default)]
pub struct Shell;
#[derive(Component, Clone, Copy, Default)]
pub struct Proc;
#[derive(Component, Clone, Copy, Default)]
pub struct Stage;

/// `(Status, status)`.
#[derive(Component, Clone, Copy, Default)]
pub struct Status;
#[derive(Component, Clone, Copy, Default)]
pub struct Running;
#[derive(Component, Clone, Copy, Default)]
pub struct Exited;
#[derive(Component, Clone, Copy, Default)]
pub struct Lost;
/// A run or a session ended by a signal.
#[derive(Component, Clone, Copy, Default)]
pub struct Killed;
/// A stage that has not started yet.
#[derive(Component, Clone, Copy, Default)]
pub struct Pending;
/// A stage its run ended without starting (`&&` / `||`).
#[derive(Component, Clone, Copy, Default)]
pub struct Skipped;

/// What an object is called where it shows (its row, the window's title, the palette): a session's rename, else what it
/// is about ([`session_name`]: a sub-agent's spawn name, a chat's title from its first message), never its kind and
/// number; a run's command.
#[derive(Component, Clone, Debug, Default, PartialEq)]
pub struct Name {
    pub s: ScriptString,
}

/// The title the program set (OSC 0/2).
#[derive(Component, Clone, Default, PartialEq)]
pub struct Title {
    pub s: ScriptString,
}

#[derive(Component, Clone, Default, PartialEq)]
pub struct Cwd {
    pub s: ScriptString,
}

#[derive(Component, Clone, Copy, Default, PartialEq)]
pub struct ExitCode {
    pub code: i32,
}

/// A daemon shell run (`r12`), by its number.
#[derive(Component, Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Run {
    pub n: u64,
}

/// A pipeline stage of the run it is a child of, by its index there (`r12.0`).
#[derive(Component, Clone, Copy, Default, PartialEq, Eq)]
pub struct StageNo {
    pub k: u32,
}

/// When it ended (ms since the epoch).
#[derive(Component, Clone, Copy, Default, PartialEq)]
pub struct Ended {
    pub ms: u64,
}

/// On a session or run: the person opened its chevron, so its live children show ([`rows_in`]). Without it (every node
/// starts so) the tree shows none of its children but the selected one: work starting under a row never opens it.
#[derive(Component, Clone, Copy, Default)]
pub struct Unfolded;

/// On a device: its header is collapsed. Ephemeral view state, independent of session folds; devices start expanded.
#[derive(Component, Clone, Copy, Default)]
pub struct DeviceCollapsed;

/// On an object: the user killed it with cmd+W (or the palette's or menu's Kill). It leaves the tree for the sidebar's
/// Archive, where it stays selectable; an object that ended on its own stays in the tree.
#[derive(Component, Clone, Copy, Debug, Default)]
pub struct Archived;

/// On an object: the user closed it (cmd+W, Kill); it is archived whatever else holds. The host keeps these.
#[derive(Component, Clone, Copy, Default)]
pub struct Closed;

/// On an object: "Keep in tree" (or Unarchive): the rule never archives it. The host keeps these.
#[derive(Component, Clone, Copy, Default)]
pub struct Pinned;

/// On a session: it ended before the daemon started (the daemon's `past`: a chat from before a restart, listed from its
/// index). The rule treats it as any finished session of this daemon's; resumed, it runs again where it is.
#[derive(Component, Clone, Copy, Default)]
pub struct Past;

/// On a run: it names a session (its own or its REPL's owner) that the daemon no longer lists.
#[derive(Component, Clone, Copy, Default)]
pub struct Orphan;

/// On a session: its program wrote output lately (the daemon's `busy`; a daemon that does not say counts as busy), so
/// a band of light sweeps through its tree row's title (a Sheen). A live shell sitting at its prompt is not busy, and draws nothing.
#[derive(Component, Clone, Copy, Default)]
pub struct Busy;

/// On a session: it runs in chat mode (the daemon's `mode`): its agent speaks structured events, not a terminal, and a chat
/// pane draws it from its [`Chats`] transcript.
#[derive(Component, Clone, Copy, Default)]
pub struct ChatMode;

/// On a chat session: the model its agent said it runs (the daemon's `model`).
#[derive(Component, Clone, Debug, Default, PartialEq)]
pub struct AgentModel {
    pub s: ScriptString,
    /// The reasoning effort it runs with (the daemon's `effort`; empty when unknown).
    pub effort: ScriptString,
}

/// A session's latest context usage, supplied by the daemon's list without subscribing to full chat events.
#[derive(Component, Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AgentContext {
    pub used: u64,
    pub window: u64,
    pub updated_ms: u64,
}

/// On a run: it came from a page of older history (the Archive's), so the poll's window does not drop it.
#[derive(Component, Clone, Copy, Default)]
pub struct Paged;

/// `(Kind, ArchiveView)`: the Archive pane's entity, selected and shown like an object.
#[derive(Component, Clone, Copy, Default)]
pub struct ArchiveView;

/// The Archive pane's entity.
pub const ARCHIVE: &str = "views::archive";

/// Singleton: how long after they ended finished objects with nothing above them leave the tree (the scene's tokens).
#[derive(Component, Clone, Copy, Default, PartialEq)]
pub struct ArchiveAfter {
    /// A finished run on the device (no session).
    pub ms: u64,
    /// A finished top-level session.
    pub done_ms: u64,
}

impl ArchiveAfter {
    /// Ten minutes for a run, an hour for a session.
    pub const DEFAULT: Self = Self { ms: 600_000, done_ms: 3_600_000 };
}

/// Singleton: how long a finished child stays among a folded node's rows after it ended (the scene's `tree_linger`
/// token), so its done mark shows before it folds away.
#[derive(Component, Clone, Copy, Default, PartialEq)]
pub struct Linger {
    pub ms: u64,
}

impl Linger {
    /// Five seconds.
    pub const DEFAULT: Self = Self { ms: 5_000 };
}

/// Singleton tracking the contiguous unfiltered history, independent of sparse search hits.
#[derive(Component, Clone, Copy, Default, PartialEq)]
pub struct History(pub Paging);

#[derive(Layout, Clone, Copy, Default, PartialEq)]
pub enum Paging {
    #[default]
    AwaitingPoll,
    /// Follow the moving poll window until the first page is requested.
    Recent(Option<u64>),
    Ready(u64),
    Loading(u64),
    Retry(u64),
    Exhausted,
}

/// When it was made (ms since the epoch): the tree's order among siblings.
#[derive(Component, Clone, Copy, Default, PartialEq)]
pub struct Created {
    pub ms: u64,
}

/// `(Selected, object)` on the app entity: the selected object (exclusive). The focused pane shows it.
#[derive(Component, Clone, Copy, Default)]
pub struct Selected;

/// `(Shows, object)` on a pane node of the view: the object that pane draws (exclusive). Every pane draws from its own.
#[derive(Component, Clone, Copy, Default)]
pub struct Shows;

/// Which pane prefab draws an object, by its Kind.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PaneKind {
    /// A terminal (Claude, Codex, CursorAgent, Shell, and a session of a kind the model does not know).
    Term,
    /// A run's or stage's output (Proc, Stage).
    Run,
    /// The Archive (ArchiveView).
    Archive,
    /// A chat session's transcript and its input ([`ChatMode`]).
    Chat,
}

/// The pane kind for `e`. A session whose kind the daemon named something unknown is `(Kind, Proc)` too, but it is a
/// terminal: Proc picks the run pane only for a run.
#[must_use]
pub fn pane_kind(e: EntityView<'_>) -> PaneKind {
    let w = e.world();
    let k = e.target(Kind::id(), 0).map_or(0, |t| t.id().0);
    if k == w.component_id::<ArchiveView>().0 {
        PaneKind::Archive
    } else if e.has(ChatMode::id()) {
        PaneKind::Chat
    } else if k == w.component_id::<Stage>().0 || (k == w.component_id::<Proc>().0 && !e.has(Object::id())) {
        PaneKind::Run
    } else {
        PaneKind::Term
    }
}

/// An attached object's terminal: its grid in cells, how many rows it is scrolled back, and a count that moves whenever
/// its screen changed (what the view redraws on).
#[derive(Component, Clone, Copy, Default, PartialEq)]
pub struct Term {
    pub cols: u16,
    pub rows: u16,
    pub scroll: u32,
    pub seq: u32,
}

/// The inbox singleton: frames of daemon messages applied so far.
#[derive(Component, Clone, Copy, Default, PartialEq)]
pub struct Inbox {
    pub applied: u32,
}

/// The terminals of attached objects, by session id.
pub type Terms = Rc<RefCell<HashMap<u64, harness_vt::Term>>>;

/// The transcripts of attached chat sessions, by session id.
pub type Chats = Rc<RefCell<HashMap<u64, chat::Transcript<SharedAlloc<'static>>>>>;

/// Rows of scrollback a terminal keeps.
pub const SCROLLBACK: usize = 10_000;

/// What the daemon link sends the world. Each daemon record list arrives as [`Msg::Rows`] (blaze-data values in the
/// link's heap), copied into the inbox's heap by [`bridge::mail_of`] on arrival.
pub enum Msg {
    Link(LinkState),
    /// A page request failed. Keep the cursor available for an explicit retry.
    RunsPageFailed { before: u64 },
    /// The daemon took the connection but the app cannot speak to it: the link is [`Refused`] for this reason.
    Refused(String),
    /// The attach stream's bytes (the snapshot first).
    Data { id: u64, bytes: Vec<u8> },
    Exit { id: u64, code: i32 },
    /// The attach stream ended.
    Detached { id: u64 },
    /// Output of run `r{run}` (of its stage `stage`, or the caller-visible streams), as `run_read` returned it.
    RunData { run: u64, stage: Option<u32>, err: bool, bytes: Vec<u8> },
    /// A daemon answer's records (`list`, `runs`, a runs page or a runs search) as the link decoded them (blaze-data, in
    /// the link's heap). Made by [`Msg::rows`].
    Rows { answer: Answer, rows: Rows },
}

/// Which daemon answer a [`Msg::Rows`] carries.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Answer {
    /// Every session the daemon has (`list`).
    List,
    /// The recent shell runs (`runs`, newest first).
    Runs,
    /// A page of older runs (`runs` with `before`), and whether it was a full page (more may be older).
    RunsPage { full: bool },
    /// Runs from all of history matching a search (`runs` with `q`).
    RunsFound,
}

impl blaze_text::DebugForm for Answer {
    fn debug_form(&self, out: &mut dyn blaze_text::Put) {
        use blaze_text::Writes as _;
        match self {
            Answer::List => { out.str("Answer::List"); }
            Answer::Runs => { out.str("Answer::Runs"); }
            Answer::RunsPage { full } => {
                out.debug_struct("Answer::RunsPage", |s| s.field("full", full));
            }
            Answer::RunsFound => { out.str("Answer::RunsFound"); }
        }
    }
}

/// A daemon answer's records: a blaze-data list in the link's heap, checked to be one by [`Msg::rows`].
pub struct Rows {
    records: cap::Vec<Value<SharedAlloc<'static>>>,
    heap: SharedAlloc<'static>,
}

impl Drop for Rows {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.records, cap::Vec::new()).drop_with(self.heap.local());
    }
}

impl Rows {
    /// The records, in the order the daemon sent them.
    #[must_use]
    pub fn as_slice(&self) -> &[Value<SharedAlloc<'static>>] {
        self.records.as_slice()
    }
}

/// Why the daemon's answer could not enter the mailbox.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RowsError {
    NotAList { answer: Answer },
    Storage { answer: Answer, cause: AllocFailure },
}

impl blaze_text::Show for RowsError {
    fn show<P: blaze_text::Put + ?Sized>(&self, out: &mut P) {
        use blaze_text::{PutDisplay, Writes};
        let answer = match self {
            Self::NotAList { answer } | Self::Storage { answer, .. } => answer,
        };
        let answer = match answer {
            Answer::List => "list",
            Answer::Runs => "runs",
            Answer::RunsPage { .. } => "runs (a page before a run)",
            Answer::RunsFound => "runs (a search)",
        };
        out.str("harness-native-model: the daemon's ").str(answer);
        match self {
            Self::NotAList { .. } => { out.str(" answer's records are not a list"); }
            Self::Storage { cause, .. } => { out.str(" answer could not be stored: ").put_display(cause); }
        }
    }
}

impl Msg {
    /// `answer`'s records as the world reads them: `list` must be a blaze-data list (one record per session or run).
    pub fn rows(answer: Answer, mut list: Value<SharedAlloc<'static>>) -> Result<Msg, RowsError> {
        let records = list.as_list_mut().ok_or(RowsError::NotAList { answer })?;
        let heap = *records.allocator();
        Self::from_records(answer, records.drain(..), heap)
    }

    /// Build the mailbox payload directly when the producer already has a sequence of records.
    ///
    /// # Errors
    /// Returns the storage failure together with the answer that could not be posted.
    pub fn from_records(
        answer: Answer,
        records: impl IntoIterator<Item = Value<SharedAlloc<'static>>>,
        heap: SharedAlloc<'static>,
    ) -> Result<Msg, RowsError> {
        let mut rows = Rows { records: cap::Vec::new(), heap };
        with alloc = heap.local() { rows.records.try_extend_from_iter(records) }
            .map_err(|cause| RowsError::Storage { answer, cause })?;
        Ok(Msg::Rows { answer, rows })
    }

    /// Which waiting slot of the [`Mailbox`] this replaces: a whole-tree answer (`list`, `runs`), or none.
    fn slot(&self) -> Slot {
        match self {
            Msg::Rows { answer: Answer::List, .. } => Slot::List,
            Msg::Rows { answer: Answer::Runs, .. } => Slot::Runs,
            Msg::Rows { answer: Answer::RunsPage { .. } | Answer::RunsFound, .. }
            | Msg::Link(_) | Msg::Refused(_) | Msg::Data { .. } | Msg::Exit { .. }
            | Msg::Detached { .. } | Msg::RunData { .. } | Msg::RunsPageFailed { .. } => Slot::None,
        }
    }
}

/// A [`Mailbox`] slot a message takes ([`Msg::slot`]).
enum Slot {
    List,
    Runs,
    None,
}

/// Where the daemon link's threads post [`Msg`]s for the `DaemonInbox` system to take, in the order posted, except that
/// a [`Msg::Rows`] for [`Answer::List`] or [`Answer::Runs`] is the whole tree as the daemon tells it: a new one replaces
/// the one still waiting (in its place), since applying the older first would change nothing the newer does not. So
/// however long nothing takes (a window the display link stopped drawing), at most one of each waits, not one per change
/// the daemon announced (up to 20 a second, each a copy of every session and the last 100 runs).
#[derive(Clone, Default)]
pub struct Mailbox(Arc<Mutex<Waiting>>);

#[derive(Default)]
struct Waiting {
    msgs: VecDeque<Msg>,
    stream_bytes: usize,
    /// Where in `msgs` the waiting `List` and `Runs` are.
    list: Option<usize>,
    runs: Option<usize>,
}

impl Mailbox {
    /// Reader threads keep the unsent frame and pause socket reads until the UI drains the queue.
    /// A single wire-bounded frame may exceed the byte budget, so admit it when no bytes wait.
    pub fn try_send_stream(&self, msg: Msg) -> Result<(), Msg> {
        const MAX_MESSAGES: usize = 4096;
        const MAX_BYTES: usize = 16 << 20;
        let size = match &msg {
            Msg::Data { bytes, .. } | Msg::RunData { bytes, .. } => bytes.capacity(),
            Msg::Exit { .. } => 0,
            Msg::Rows { .. } | Msg::Link(_) | Msg::Refused(_) | Msg::Detached { .. } | Msg::RunsPageFailed { .. } => {
                self.send(msg);
                return Ok(());
            }
        };
        let mut w = self.0.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        if w.msgs.len() >= MAX_MESSAGES || (w.stream_bytes != 0 && w.stream_bytes.saturating_add(size) > MAX_BYTES) {
            return Err(msg);
        }
        w.stream_bytes += size;
        w.msgs.push_back(msg);
        Ok(())
    }

    pub fn send(&self, msg: Msg) {
        let mut w = self.0.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        let slot = msg.slot();
        let waiting = match slot {
            Slot::List => w.list,
            Slot::Runs => w.runs,
            Slot::None => None,
        };
        if let Some(pending) = waiting.and_then(|i| w.msgs.get_mut(i)) {
            *pending = msg;
            return;
        }
        let i = w.msgs.len();
        match slot {
            Slot::List => w.list = Some(i),
            Slot::Runs => w.runs = Some(i),
            Slot::None => {}
        }
        w.msgs.push_back(msg);
    }

    /// Every message waiting, oldest first.
    pub fn take(&self) -> VecDeque<Msg> {
        let mut w = self.0.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        (w.list, w.runs) = (None, None);
        w.stream_bytes = 0;
        core::mem::take(&mut w.msgs)
    }

    /// How many messages wait.
    pub fn len(&self) -> usize {
        self.0.lock().unwrap_or_else(std::sync::PoisonError::into_inner).msgs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// A [`Msg`] as the inbox applies it: the daemon's records read into blaze-data values ([`bridge::mail_of`]).
enum Mail {
    /// Link, Refused, Data, Exit, Detached and RunData: no records.
    Plain(Msg),
    List(Scratch<'static, Record>),
    Runs(Scratch<'static, Record>),
    RunsPage { runs: Scratch<'static, Record>, full: bool },
    RunsFound(Scratch<'static, Record>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LinkState {
    Up,
    Connecting,
    Down,
    /// See [`Refused`]; sent as [`Msg::Refused`] with its reason.
    Refused,
}

pub fn register(world: &World) {
    world.component::<Device>().writable();
    world.component::<LinkError>().writable();
    world.component::<Link>().add_trait(flecs::TraitKind::Exclusive);
    for_tags(world);
    world.component::<Object>().writable();
    world.component::<Kind>().add_trait(flecs::TraitKind::Exclusive);
    world.component::<Status>().add_trait(flecs::TraitKind::Exclusive);
    world.component::<Name>().writable();
    world.component::<Title>().writable();
    world.component::<Cwd>().writable();
    world.component::<ExitCode>().writable();
    world.component::<Created>().writable();
    world.component::<Run>().writable();
    world.component::<StageNo>().writable();
    world.component::<Ended>().writable();
    world.component::<Unfolded>();
    world.component::<DeviceCollapsed>();
    world.component::<Archived>();
    world.component::<Closed>();
    world.component::<Pinned>();
    world.component::<Orphan>();
    world.component::<Busy>();
    world.component::<Past>();
    world.component::<ChatMode>();
    world.component::<AgentModel>().writable();
    world.component::<AgentContext>().writable();
    world.component::<Paged>();
    world.component::<ArchiveView>();
    world.component::<ArchiveAfter>().writable();
    world.component::<Linger>().writable();
    world.component::<History>().writable();
    world.set(ArchiveAfter::DEFAULT);
    world.set(Linger::DEFAULT);
    world.set(History::default());
    world.component::<Selected>().add_trait(flecs::TraitKind::Exclusive).on_delete_target(flecs::Cleanup::Remove);
    world.component::<Shows>().add_trait(flecs::TraitKind::Exclusive).on_delete_target(flecs::Cleanup::Remove);
    world.component::<Term>().writable();
    world.component::<Inbox>().writable();
    world.set(Inbox::default());
}

fn for_tags(world: &World) {
    world.component::<Up>();
    world.component::<Connecting>();
    world.component::<Down>();
    world.component::<Refused>();
    world.component::<Claude>();
    world.component::<Codex>();
    world.component::<CursorAgent>();
    world.component::<Shell>();
    world.component::<Proc>();
    world.component::<Stage>();
    world.component::<Running>();
    world.component::<Exited>();
    world.component::<Lost>();
    world.component::<Killed>();
    world.component::<Pending>();
    world.component::<Skipped>();
}

/// The kind tag's id for the daemon's kind string.
fn kind_id(w: WorldRef<'_>, kind: &str) -> u64 {
    match kind {
        "claude" => w.component_id::<Claude>().0,
        "codex" => w.component_id::<Codex>().0,
        "cursor" | "cursor-agent" => w.component_id::<CursorAgent>().0,
        "shell" | "sh" | "zsh" | "bash" | "fish" | "nu" => w.component_id::<Shell>().0,
        "stage" => w.component_id::<Stage>().0,
        _ => w.component_id::<Proc>().0,
    }
}

/// A grid side as vt100 takes it (at least 1).
#[must_use]
pub fn nz(n: u16) -> core::num::NonZeroU16 {
    core::num::NonZeroU16::new(n.max(1)).unwrap_or(core::num::NonZeroU16::MIN)
}

/// The local device: the one daemon on this machine.
pub const LOCAL: &str = "devices::local";

/// Make the local device and install the inbox: each frame it drains `mail` into the world. Returns the terminal parsers:
/// the sessions' (by session id) and the runs' and stages' (by entity id), and the chat sessions' transcripts.
///
/// `heap` is the app's long-lived heap (`Heap::shared()`): the inbox system (a flecs callback, with no place to pass one)
/// captures it for the daemon ids' index, the records it reads and the terminal parsers, which start in `look`.
///
/// The archive rule reads the wall clock ambiently ([`now_ms`]): [`install_on`] is the form that takes `main`'s clock;
/// this one goes when harness-native's `install` call passes it.
pub fn install(world: WorldRef<'_>, host: &str, sock: &str, mail: Mailbox, heap: SharedAlloc<'static>, look: TermLook) -> (Terms, Terms, Chats) {
    install_with(world, host, sock, mail, heap, look, now_ms)
}

/// [`install`], with the archive rule reading `clock` (`main`'s `Clock` grant) for the time a finished object is archived
/// at, not the process's wall clock.
pub fn install_on(
    world: WorldRef<'_>,
    host: &str,
    sock: &str,
    mail: Mailbox,
    heap: SharedAlloc<'static>,
    look: TermLook,
    clock: bstd::clock::Clock,
) -> (Terms, Terms, Chats) {
    install_with(world, host, sock, mail, heap, look, move || now_ms_on(&clock))
}

/// Milliseconds since the epoch on `clock`: what [`now_ms`] reads, from a handed clock.
#[must_use]
pub fn now_ms_on(clock: &bstd::clock::Clock) -> u64 {
    u64::try_from(clock.wall().since_epoch().as_millis()).unwrap_or(u64::MAX)
}

fn install_with(
    world: WorldRef<'_>,
    host: &str,
    sock: &str,
    mail: Mailbox,
    heap: SharedAlloc<'static>,
    look: TermLook,
    now: impl Fn() -> u64 + 'static,
) -> (Terms, Terms, Chats) {
    let dev = world.entity_named(LOCAL);
    dev.set(Device { host: host.into(), sock: sock.into() });
    dev.add((Link::id(), Connecting::id()));
    let dev = dev.id().0;
    let terms: Terms = Rc::default();
    let run_terms: Terms = Rc::default();
    let chats: Chats = Rc::default();
    let parsers = (terms.clone(), run_terms.clone(), chats.clone());
    let view = world.entity_named(ARCHIVE);
    view.add((Kind::id(), world.component_id::<ArchiveView>().0));
    view.set(Name { s: "Archive".into() });
    install_rule(world, now);
    let mut idx = Index::new(heap, look);
    // The last list and runs answers applied, as fingerprints of what reconciling reads: an answer that changes none of
    // it is dropped, so a daemon telling the same tree again costs no frame.
    let (mut last_list, mut last_runs) = (None::<u64>, None::<u64>);
    world.system_named::<&mut Inbox>("DaemonInbox").each_iter(move |it, _, inbox| {
        let w = it.world();
        // Consecutive output for one session goes to its parser as one feed (the daemon sends ~1 KB frames).
        let mut data: Option<(u64, Vec<u8>)> = None;
        let flush = |data: &mut Option<(u64, Vec<u8>)>, idx: &mut Index, inbox: &mut Inbox| {
            if let Some((id, bytes)) = data.take() {
                inbox.applied = inbox.applied.wrapping_add(1);
                apply_plain(w, dev, idx, &parsers, Msg::Data { id, bytes });
            }
        };
        for msg in mail.take() {
            if let Msg::Data { id, bytes } = msg {
                match &mut data {
                    Some((d, buf)) if *d == id => buf.extend_from_slice(&bytes),
                    Some(_) | None => {
                        flush(&mut data, &mut idx, inbox);
                        data = Some((id, bytes));
                    }
                }
                continue;
            }
            let mail = bridge::mail_of(msg, idx.alloc);
            let mut list_fingerprint = None;
            match &mail {
                Mail::List(s) => {
                    let f = fingerprint(s.as_slice(), LIST_KEYS, &[]);
                    if last_list == Some(f) {
                        continue;
                    }
                    list_fingerprint = Some(f);
                }
                Mail::Runs(r) => {
                    let f = fingerprint(r.as_slice(), RUN_KEYS, STAGE_KEYS);
                    if last_runs == Some(f) {
                        continue;
                    }
                    last_runs = Some(f);
                }
                Mail::Plain(Msg::Link(_)) => (last_list, last_runs) = (None, None),
                Mail::Plain(Msg::Refused(_) | Msg::Data { .. } | Msg::Exit { .. } | Msg::Detached { .. }
                    | Msg::RunData { .. } | Msg::Rows { .. } | Msg::RunsPageFailed { .. })
                | Mail::RunsPage { .. } | Mail::RunsFound(_) => {}
            }
            flush(&mut data, &mut idx, inbox);
            if let Err(cause) = apply(w, dev, &mut idx, &parsers, mail) {
                eprintln!("harness-native-model: could not apply session list: {cause}");
                continue;
            }
            inbox.applied = inbox.applied.wrapping_add(1);
            if let Some(f) = list_fingerprint {
                last_list = Some(f);
                // Runs hang under sessions: a changed list reconciles the next runs answer too.
                last_runs = None;
            }
        }
        flush(&mut data, &mut idx, inbox);
    });
    (terms, run_terms, chats)
}

/// The session fields [`reconcile`] reads.
const LIST_KEYS: &[&str] = &["id", "kind", "status", "exit", "name", "label", "title", "cwd", "created_ms", "ended_ms", "parent", "busy", "mode", "model", "effort", "context", "past"];
/// The run fields [`reconcile_runs`] reads, and each stage's.
const RUN_KEYS: &[&str] = &["id", "status", "exit_code", "cmd", "cwd", "start_ms", "end_ms", "session", "owner"];
const STAGE_KEYS: &[&str] = &["status", "exit_code", "text", "start_ms", "end_ms"];

/// A hash of `keys` of each item (and `stage_keys` of each of its `stages`), in order. An in-process change test (the same
/// answer gives the same hash in one run), so its value is free to change between builds.
fn fingerprint<A: core::alloc::Allocator>(items: &[Value<A>], keys: &[&str], stage_keys: &[&str]) -> u64 {
    let fields = |mut h: Fnv1a64, v: &Value<A>, keys: &[&str]| {
        for k in keys {
            h = hash_value(h, field(v, k));
        }
        h
    };
    let mut h = Fnv1a64::new();
    for v in items {
        h = fields(h, v, keys);
        if !stage_keys.is_empty() {
            for s in field(v, "stages").and_then(Value::as_list).unwrap_or(&[]) {
                h = fields(h, s, stage_keys);
            }
        }
        h = h.byte(0xff);
    }
    h.get()
}

/// `v` into `h` by its structure: a tag a kind, lengths before contents, a map's entries by key (so key order is not a
/// change). An absent field hashes as `null`, as the old text form (`null`) did.
fn hash_value<A: core::alloc::Allocator>(h: Fnv1a64, v: Option<&Value<A>>) -> Fnv1a64 {
    let length = |n: usize| u64::try_from(n).unwrap_or(u64::MAX);
    match v {
        None | Some(Value::Null) => h.byte(0),
        Some(Value::Bool(b)) => h.byte(1).byte(u8::from(*b)),
        Some(Value::Int(n)) => h.byte(2).bytes(&n.as_i128().to_le_bytes()),
        Some(Value::Float(f)) => h.byte(3).u64_le(f.to_bits()),
        Some(Value::Text(t)) => h.byte(4).u64_le(length(t.len())).str(t.as_str()),
        Some(Value::Bytes(b)) => h.byte(5).u64_le(length(b.len())).bytes(b),
        Some(Value::List(l)) => l.iter().fold(h.byte(6).u64_le(length(l.len())), |h, x| hash_value(h, Some(x))),
        Some(Value::Map(m)) => {
            m.sorted().fold(h.byte(7).u64_le(length(m.len())), |h, (k, x)| hash_value(h.u64_le(length(k.len())).str(k), Some(x)))
        }
    }
}

/// Milliseconds since the epoch: the app's one wall-clock read (a driver site; bstd's clock capability replaces it, see
/// the report's gaps). The core functions take `now_ms` as a value; this is what their callers pass.
#[must_use]
pub fn now_ms() -> u64 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| u64::try_from(d.as_millis()).unwrap_or(u64::MAX))
}

/// The `ArchiveRule` system: each session and run (not a stage) gets [`Archived`] exactly when the rule holds.
/// - [`Closed`]: archived. [`Pinned`]: kept.
/// - Running: kept.
/// - Finished, under a session: archived once that session ended or left the tree (its runs go with it).
/// - A finished run that is an [`Orphan`]: archived; one on the device: archived [`ArchiveAfter`] it ended.
/// - A finished top-level session (of this daemon or from before it started): archived [`ArchiveAfter`]'s `done_ms`
///   after it ended, so the tree keeps what runs and what just ended and files the rest on its own.
///
/// One level a frame: a session archived this frame takes its runs with it the next.
fn install_rule(world: WorldRef<'_>, now_ms: impl Fn() -> u64 + 'static) {
    let running = world.component_id::<Running>().0;
    world.system_named::<&Created>("ArchiveRule").with((Status::id(), flecs::Wildcard::ID)).without(StageNo::id()).each_entity(move |e, _| {
        if !e.has(Object::id()) && !e.has(Run::id()) {
            return;
        }
        let is_running = |x: EntityView<'_>| x.target(Status::id(), 0).is_some_and(|t| t.id().0 == running);
        let want = if e.has(Closed::id()) {
            true
        } else if e.has(Pinned::id()) || is_running(e) {
            false
        } else {
            let after = e.world().try_get::<&ArchiveAfter>(|a| *a).unwrap_or(ArchiveAfter::DEFAULT);
            let ended = || e.try_cloned::<&Ended>().map(|t| t.ms).or_else(|| e.try_cloned::<&Created>().map(|c| c.ms)).unwrap_or(0);
            match e.parent().filter(|p| p.has(Object::id())) {
                Some(p) => p.has(Archived::id()) || !is_running(p),
                None if e.has(Run::id()) => e.has(Orphan::id()) || ended().saturating_add(after.ms) <= now_ms(),
                None => ended().saturating_add(after.done_ms) <= now_ms(),
            }
        };
        if e.has(Archived::id()) != want {
            if want {
                e.add(Archived::id());
            } else {
                e.remove(Archived::id());
            }
        }
    });
}

/// Daemon ids to entities: sessions by id, runs by number, stages by (run number, index).
struct Index {
    sessions: IdMap<u64>,
    runs: IdMap<u64>,
    stages: IdMap<(u64, u32)>,
    /// The heap the index, each answer's records and reconcile's scratch live in.
    alloc: Alloc<'static>,
    /// The same heap, as the kind a terminal parser takes (it may cross threads).
    heap: SharedAlloc<'static>,
    look: TermLook,
}

impl Index {
    fn new(heap: SharedAlloc<'static>, look: TermLook) -> Self {
        let alloc = heap.local();
        Index { sessions: id_map(alloc), runs: id_map(alloc), stages: id_map(alloc), alloc, heap, look }
    }

    /// A parser for an object of `t`'s size, in the look the app handed in.
    fn term(&self, t: &Term) -> Result<harness_vt::Term, harness_vt::TermError> {
        harness_vt::Term::new(
            harness_vt::TermOpts { cols: t.cols, rows: t.rows, scrollback: SCROLLBACK, theme: &self.look.theme, dark: self.look.dark },
            self.heap,
        )
    }
}

/// The colours and appearance a new terminal parser starts in (OSC 4/10/11/12 and `CSI ? 996 n` answer from them).
/// A parser made earlier keeps its look until the app calls `harness_vt::Term::set_theme`/`set_dark` on it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct TermLook {
    pub theme: harness_vt::ghostty_config::Theme,
    pub dark: bool,
}

/// An object whose parser could not be made: the heap refused, so its output is not read (named on the object, not
/// dropped quietly).
fn refuse_term(e: EntityView<'_>) {
    e.set(LinkError { text: "the heap refused this object's terminal parser; its output is not shown".into() });
}

fn apply(w: WorldRef<'_>, dev: u64, idx: &mut Index, parsers: &(Terms, Terms, Chats), mail: Mail) -> Result<(), AllocFailure> {
    let alloc = idx.alloc;
    match mail {
        Mail::Plain(msg) => apply_plain(w, dev, idx, parsers, msg),
        Mail::List(sessions) => reconcile(w, dev, &mut idx.sessions, sessions.as_slice(), alloc)?,
        Mail::Runs(runs) => {
            // Polls can move the initial cursor but must never overwrite an older page or a pending retry.
            let paging = w.try_get::<&History>(|h| h.0).unwrap_or_default();
            if matches!(paging, Paging::AwaitingPoll | Paging::Recent(_)) {
                let next = Paging::Recent(runs.as_slice().last().and_then(run_number).filter(|&n| n > 1));
                if paging != next {
                    w.set(History(next));
                }
            }
            reconcile_runs(w, dev, idx, runs.as_slice(), false);
        }
        Mail::RunsPage { runs, full } => {
            reconcile_runs(w, dev, idx, runs.as_slice(), true);
            w.set(History(match runs.as_slice().last().and_then(run_number) {
                Some(n) if full && n > 1 => Paging::Ready(n),
                Some(_) | None => Paging::Exhausted,
            }));
        }
        Mail::RunsFound(runs) => reconcile_runs(w, dev, idx, runs.as_slice(), true),
    }
    Ok(())
}

fn apply_plain(w: WorldRef<'_>, dev: u64, idx: &mut Index, (terms, run_terms, chats): &(Terms, Terms, Chats), msg: Msg) {
    let alloc = idx.alloc;
    let by_id = &mut idx.sessions;
    match msg {
        Msg::RunsPageFailed { before } => {
            if w.try_get::<&History>(|h| h.0 == Paging::Loading(before)) == Some(true) {
                w.set(History(Paging::Retry(before)));
            }
        }
        Msg::Link(s) => {
            let tag = match s {
                LinkState::Up => w.component_id::<Up>().0,
                LinkState::Connecting => w.component_id::<Connecting>().0,
                LinkState::Down => w.component_id::<Down>().0,
                LinkState::Refused => w.component_id::<Refused>().0,
            };
            let d = w.entity_from_id(dev);
            d.add((Link::id(), tag));
            if s != LinkState::Refused && d.has(LinkError::id()) {
                d.remove(LinkError::id());
            }
        }
        Msg::Refused(why) => {
            let d = w.entity_from_id(dev);
            d.add((Link::id(), Refused::id()));
            d.set(LinkError { text: why.as_str().into() });
        }
        // Read into records by `bridge::mail_of`: never here.
        Msg::Rows { .. } => {}
        Msg::Data { id, bytes } => {
            let Some(e) = by_id.get(&id).map(|&e| w.entity_from_id(e)).filter(|e| e.is_alive()) else { return };
            if e.has(ChatMode::id()) {
                let Ok(mut transcripts) = chats.try_borrow_mut() else {
                    e.set(LinkError { text: "chat is busy; could not apply the stream frame".into() });
                    return;
                };
                let fed = transcripts.entry(id).or_insert_with(|| chat::Transcript::new_in(idx.heap)).feed(&bytes);
                drop(transcripts);
                // A frame that is not an event, or a refused header (the rest of its bytes dropped), is named on the
                // object, not passed over: the first of them, and how many were skipped.
                if !fed.skipped.is_empty() || fed.dropped.is_some() {
                    use blaze_text::Writes;
                    let said = blaze_text::text_in(alloc, |o| {
                        o.str("the chat stream: ");
                        if let Some(first) = fed.skipped.first() {
                            o.int(fed.skipped.len()).str(" event frame(s) skipped, the first: ").show(first);
                        }
                        if let Some(header) = &fed.dropped {
                            if !fed.skipped.is_empty() {
                                o.str("; ");
                            }
                            o.str("a refused header dropped the rest: ").show(header);
                        }
                        o
                    });
                    e.set(LinkError { text: said.as_str().into() });
                }
                return;
            }
            let mut t = e.try_cloned::<&Term>().unwrap_or(Term { cols: 80, rows: 24, scroll: 0, seq: 0 });
            let Ok(mut map) = terms.try_borrow_mut() else {
                e.set(LinkError { text: "terminal is busy; could not apply the stream frame".into() });
                return;
            };
            let p = match map.entry(id) {
                Entry::Occupied(entry) => entry.into_mut(),
                Entry::Vacant(entry) => match idx.term(&t) {
                    Ok(p) => entry.insert(p),
                    Err(harness_vt::TermError::Alloc(_)) => return refuse_term(e),
                },
            };
            p.feed(&bytes);
            drop(map);
            t.seq = t.seq.wrapping_add(1);
            e.set(t);
        }
        Msg::Exit { id, code } => {
            if let Some(e) = by_id.get(&id).map(|&e| w.entity_from_id(e)).filter(|e| e.is_alive()) {
                e.set(ExitCode { code });
                e.add((Status::id(), Exited::id()));
            }
        }
        // The stream ended (the program exited, or the daemon went): the last screen stays to read; the host attaches
        // again (on a fresh parser) when it wants the live one.
        Msg::Detached { .. } => {}
        Msg::RunData { run, stage, err, bytes } => {
            let ent = match stage {
                Some(k) => idx.stages.get(&(run, k)),
                None => idx.runs.get(&run),
            };
            let Some(e) = ent.map(|&e| w.entity_from_id(e)).filter(|e| e.is_alive()) else { return };
            let mut t = e.try_cloned::<&Term>().unwrap_or(Term { cols: 80, rows: 24, scroll: 0, seq: 0 });
            let Ok(mut map) = run_terms.try_borrow_mut() else {
                e.set(LinkError { text: "run terminal is busy; could not apply the stream frame".into() });
                return;
            };
            let key = e.id().0;
            let p = match map.entry(key) {
                Entry::Occupied(entry) => entry.into_mut(),
                Entry::Vacant(entry) => match idx.term(&t) {
                    Ok(mut p) => {
                        // Read-only output: no cursor.
                        p.feed(b"\x1b[?25l");
                        entry.insert(p)
                    }
                    Err(harness_vt::TermError::Alloc(_)) => return refuse_term(e),
                },
            };
            p.feed(plain_output(&bytes, err, alloc).as_slice());
            drop(map);
            t.seq = t.seq.wrapping_add(1);
            e.set(t);
        }
    }
}

/// A run's output for a terminal parser: it is a program's plain output, not a terminal's, so a bare newline also
/// returns the carriage; stderr is tinted red.
fn plain_output<'a>(bytes: &[u8], err: bool, alloc: Alloc<'a>) -> Scratch<'a, u8> {
    let mut out = Scratch::new(bytes.len().min(64 * 1024) + 32, alloc);
    if err {
        with alloc = alloc { out.values.extend_from_slice(b"\x1b[38;2;235;107;107m") }
    }
    let mut prev = 0u8;
    for &b in bytes {
        if b == b'\n' && prev != b'\r' {
            out.push(b'\r');
        }
        out.push(b);
        prev = b;
    }
    if err {
        with alloc = alloc { out.values.extend_from_slice(b"\x1b[39m") }
    }
    out
}

/// Set the exclusive `(rel, tag)` when it is not already the target.
fn set_pair(e: EntityView<'_>, rel: u64, tag: u64) {
    if e.target(rel, 0).map_or(true, |t| t.id().0 != tag) {
        e.add((rel, tag));
    }
}

fn set_name(e: EntityView<'_>, name: &str) {
    if e.try_cloned::<&Name>().map_or(true, |n| n.s.as_str() != name) {
        e.set(Name { s: name.into() });
    }
}

fn set_times(e: EntityView<'_>, start: Option<u64>, end: Option<u64>) {
    let created = Created { ms: start.unwrap_or(0) };
    if e.try_cloned::<&Created>() != Some(created) {
        e.set(created);
    }
    match end {
        Some(ms) => {
            if e.try_cloned::<&Ended>() != Some(Ended { ms }) {
                e.set(Ended { ms });
            }
        }
        None => {
            if e.has(Ended::id()) {
                e.remove(Ended::id());
            }
        }
    }
}

fn set_code(e: EntityView<'_>, code: Option<i64>) {
    match code.map(i32::try_from) {
        Some(Ok(code)) => {
            if e.try_cloned::<&ExitCode>() != Some(ExitCode { code }) {
                e.set(ExitCode { code });
            }
        }
        None | Some(Err(_)) => {
            if e.has(ExitCode::id()) {
                e.remove(ExitCode::id());
            }
        }
    }
}

/// Bring the runs in line with the daemon's `runs` answer: each a child of its session (else its REPL's owner, else the
/// device), its stages children of it when it was split into more than one. A `paged` answer (older history) only adds:
/// runs it does not name stay, and the runs it brings are [`Paged`], kept when the poll's window does not name them.
fn reconcile_runs(w: WorldRef<'_>, dev: u64, idx: &mut Index, runs: &[Record], paged: bool) {
    let (kind, status) = (w.component_id::<Kind>().0, w.component_id::<Status>().0);
    let proc_ = w.component_id::<Proc>().0;
    let stage_kind = w.component_id::<Stage>().0;
    let tag = |s: &str| match s {
        "running" => w.component_id::<Running>().0,
        "killed" => w.component_id::<Killed>().0,
        "lost" | "unknown" => w.component_id::<Lost>().0,
        "pending" => w.component_id::<Pending>().0,
        "skipped" => w.component_id::<Skipped>().0,
        _ => w.component_id::<Exited>().0,
    };
    let mut seen: IdSet<u64> = id_set(idx.alloc);
    let mut seen_stages: IdSet<(u64, u32)> = id_set(idx.alloc);
    for r in runs {
        let Some(n) = run_number(r) else { continue };
        seen.insert(n);
        let e = match idx.runs.get(&n).map(|&e| w.entity_from_id(e)).filter(|e| e.is_alive()) {
            Some(e) => e,
            None => {
                let e = w.entity();
                e.set(Run { n });
                idx.runs.insert(n, e.id().0);
                e
            }
        };
        // A search hit may already be in the recent window when it becomes a retained result.
        if paged && !e.has(Paged::id()) {
            e.add(Paged::id());
        }
        set_pair(e, kind, proc_);
        set_pair(e, status, tag(text(r, "status").unwrap_or("")));
        set_code(e, int(r, "exit_code"));
        set_name(e, text(r, "cmd").unwrap_or("").trim());
        let cwd = text(r, "cwd").unwrap_or("");
        if e.try_cloned::<&Cwd>().map_or(true, |c| c.s.as_str() != cwd) {
            e.set(Cwd { s: cwd.into() });
        }
        set_times(e, uint(r, "start_ms"), uint(r, "end_ms"));
        // Its session, else the session its REPL's cells ran under; a named one the daemon no longer lists orphans it.
        let named = uint(r, "session").or_else(|| uint(r, "owner"));
        let listed = named.and_then(|s| idx.sessions.get(&s).copied()).filter(|&p| w.entity_from_id(p).is_alive());
        let parent = listed.unwrap_or(dev);
        if (named.is_some() && listed.is_none()) != e.has(Orphan::id()) {
            if listed.is_none() {
                e.add(Orphan::id());
            } else {
                e.remove(Orphan::id());
            }
        }
        if e.parent().map_or(true, |p| p.id().0 != parent) {
            e.child_of(parent);
        }
        let stages = field(r, "stages").and_then(Value::as_list).unwrap_or(&[]);
        if stages.len() < 2 {
            continue;
        }
        for (k, s) in (0..=u32::MAX).zip(stages.iter()) {
            seen_stages.insert((n, k));
            let c = match idx.stages.get(&(n, k)).map(|&c| w.entity_from_id(c)).filter(|c| c.is_alive()) {
                Some(c) => c,
                None => {
                    let c = w.entity();
                    c.set(StageNo { k });
                    c.child_of(e.id().0);
                    idx.stages.insert((n, k), c.id().0);
                    c
                }
            };
            set_pair(c, kind, stage_kind);
            set_pair(c, status, tag(text(s, "status").unwrap_or("")));
            set_code(c, int(s, "exit_code"));
            set_name(c, text(s, "text").unwrap_or("").trim());
            set_times(c, uint(s, "start_ms"), uint(s, "end_ms"));
        }
    }
    // Gone runs go with their stages (ChildOf deletes them).
    if paged {
        return;
    }
    // Once paging starts, runs rolling off the poll window bridge the gap to the first older page.
    let paging = w.try_get::<&History>(|h| h.0).unwrap_or_default();
    let floor = runs.last().and_then(run_number)
        .filter(|_| !matches!(paging, Paging::AwaitingPoll | Paging::Recent(_)));
    // Destruction feeds the world's reusable IDs. Keep hash bucket order out of that sequence.
    let mut gone = Scratch::new(0, idx.alloc);
    idx.runs.retain(|n, e| {
        let keep = seen.contains(n) || w.entity_from_id(*e).has(Paged::id()) || floor.is_some_and(|b| *n < b);
        if !keep {
            gone.push(*e);
        }
        keep
    });
    idx.stages.retain(|key, c| {
        let keep = seen_stages.contains(key) || (idx.runs.contains_key(&key.0) && !seen.contains(&key.0));
        if !keep {
            gone.push(*c);
        }
        keep
    });
    for &id in gone.sorted() {
        let e = w.entity_from_id(id);
        if e.is_alive() {
            e.destruct();
        }
    }
}

/// Bring the objects in line with the daemon's list: new sessions made, gone ones deleted, each one's components and
/// relations written only where they changed.
fn reconcile(w: WorldRef<'_>, dev: u64, by_id: &mut IdMap<u64>, sessions: &[Record], alloc: Alloc<'static>) -> Result<(), AllocFailure> {
    // Stage fallible work before changing the world. Dropping the scratch also
    // drops every name guard if a later name or reservation is refused.
    let mut seen: IdSet<u64> = id_set(alloc);
    seen.try_reserve(sessions.len())?;
    let mut prepared = Scratch::empty(alloc);
    let mut additional = 0;
    for s in sessions {
        let Some(id) = uint(s, "id") else { continue };
        if seen.insert(id) && !by_id.contains_key(&id) {
            additional += 1;
        }
        let name = with alloc = alloc { session_name(s) }?;
        prepared.try_push((id, s, LinearGuard::new(name, |s| s.drop_with(alloc))))?;
    }
    let mut gone = Scratch::empty(alloc);
    for id in by_id.keys() {
        if !seen.contains(id) {
            gone.try_push(*id)?;
        }
    }
    by_id.try_reserve(additional)?;
    // Two passes: every object exists before any parent is pointed at.
    for &(id, s, ref name) in prepared.as_slice() {
        let e = match by_id.get(&id).map(|&e| w.entity_from_id(e)).filter(|e| e.is_alive()) {
            Some(e) => e,
            None => {
                let e = w.entity();
                e.set(Object { id });
                by_id.insert(id, e.id().0);
                e
            }
        };
        let kind = kind_id(w, text(s, "kind").unwrap_or(""));
        if e.target(Kind::id(), 0).map_or(true, |t| t.id().0 != kind) {
            e.add((Kind::id(), kind));
        }
        let status = match (text(s, "status"), int(s, "exit")) {
            (Some("lost"), _) => w.component_id::<Lost>().0,
            (Some("killed"), _) => w.component_id::<Killed>().0,
            (_, Some(_)) => w.component_id::<Exited>().0,
            (Some("exited"), _) => w.component_id::<Exited>().0,
            (Some(_) | None, None) => w.component_id::<Running>().0,
        };
        if e.target(Status::id(), 0).map_or(true, |t| t.id().0 != status) {
            e.add((Status::id(), status));
        }
        if let Some(code) = int(s, "exit") {
            set_code(e, Some(code));
        }
        set_name(e, name.as_str());
        let title = text(s, "title").unwrap_or("");
        if e.try_cloned::<&Title>().map_or(true, |n| n.s.as_str() != title) {
            e.set(Title { s: title.into() });
        }
        let cwd = text(s, "cwd").unwrap_or("");
        if e.try_cloned::<&Cwd>().map_or(true, |n| n.s.as_str() != cwd) {
            e.set(Cwd { s: cwd.into() });
        }
        let chat = text(s, "mode") == Some("chat");
        if chat != e.has(ChatMode::id()) {
            if chat {
                e.add(ChatMode::id());
            } else {
                e.remove(ChatMode::id());
            }
        }
        let model = text(s, "model").unwrap_or("");
        let effort = text(s, "effort").unwrap_or("");
        if e.try_cloned::<&AgentModel>().map_or(true, |m| m.s.as_str() != model || m.effort.as_str() != effort) {
            e.set(AgentModel { s: model.into(), effort: effort.into() });
        }
        let context = field(s, "context").and_then(|c| Some(AgentContext {
            used: uint(c, "used")?, window: uint(c, "window")?,
            updated_ms: uint(c, "updated_ms").unwrap_or(0),
        }));
        match context {
            Some(context) if e.try_cloned::<&AgentContext>() != Some(context) => { e.set(context); }
            None if e.has(AgentContext::id()) => { e.remove(AgentContext::id()); }
            Some(_) | None => {}
        }
        let past = flag(s, "past").unwrap_or(false);
        if e.has(Past::id()) != past {
            if past {
                e.add(Past::id());
            } else {
                e.remove(Past::id());
            }
        }
        let busy = flag(s, "busy").unwrap_or(true);
        if e.has(Busy::id()) != busy {
            if busy {
                e.add(Busy::id());
            } else {
                e.remove(Busy::id());
            }
        }
        // When it ended (the daemon's `ended_ms`): where the Archive files it.
        set_times(e, uint(s, "created_ms"), uint(s, "ended_ms"));
    }
    for s in sessions {
        let Some(e) = uint(s, "id").and_then(|id| by_id.get(&id)).map(|&e| w.entity_from_id(e)) else { continue };
        let parent = uint(s, "parent").and_then(|p| by_id.get(&p).copied()).filter(|&p| p != e.id().0).unwrap_or(dev);
        if e.parent().map_or(true, |p| p.id().0 != parent) {
            e.child_of(parent);
        }
    }
    for &id in gone.sorted() {
        if let Some(e) = by_id.remove(&id) {
            let e = w.entity_from_id(e);
            if e.is_alive() {
                // Its children go back to the device rather than with it.
                // each_child snapshots the IDs before invoking the callback.
                e.each_child(|c| { c.child_of(dev); });
                e.destruct();
            }
        }
    }
    Ok(())
}

/// What a chat nothing was asked in yet is called: such a chat is no row in the sidebar (only the one in front shows).
pub const UNTITLED_CHAT: &str = "New chat";

/// What a session is called ([`Name`]), from the daemon's record of it: what the person renamed it to (`label`); a
/// sub-agent (one with a parent) the name it was spawned with; a chat the title of its first message (harness-chat's
/// `title_of`); else its spawn name, else the title its program gave its terminal; else what it is ("New chat",
/// "Shell"). Never its kind and number: the row's icon says the kind, and its tooltip the number.
#[must_use]
pub fn session_name<A: core::alloc::Allocator>(s: &Value<A>) -> Result<cap::String, AllocFailure> using alloc: Alloc<'_> {
    let named = |k: &str| text(s, k).map(str::trim).filter(|v| !v.is_empty());
    let chat = text(s, "mode") == Some("chat");
    let sub = uint(s, "parent").is_some();
    let order: [&str; 3] = match (sub, chat) {
        (true, _) => ["label", "name", "title"],
        (false, true) => ["label", "title", "name"],
        (false, false) => ["label", "name", "title"],
    };
    if let Some(n) = order.into_iter().find_map(named) {
        // Its words, each run of white space one space.
        let mut out = LinearGuard::new(cap::String::try_with_capacity(n.len().min(4096))?, |s| s.drop_with(alloc));
        for (i, word) in n.split_whitespace().enumerate() {
            if i > 0 {
                out.try_push_str(" ")?;
            }
            out.try_push_str(word)?;
        }
        return Ok(LinearGuard::dismiss(out));
    }
    let kind = text(s, "kind").unwrap_or("");
    let name = match kind {
        _ if chat => UNTITLED_CHAT,
        "claude" => "Claude",
        "codex" => "Codex",
        "cursor" => "Cursor",
        "shell" => "Shell",
        _ => "Session",
    };
    cap::String::try_from_str(name)
}

/// The objects in tree order (depth first, siblings by creation), each with its depth under the device.
///
/// `alloc` holds the answer and the walk's per-level scratch.
#[must_use]
pub fn tree_in<'b>(world: WorldRef<'_>, alloc: Alloc<'b>) -> Result<Scratch<'b, (u64, usize)>, AllocFailure> {
    fn walk(w: WorldRef<'_>, e: EntityView<'_>, depth: usize, out: &mut Scratch<'_, (u64, usize)>) -> Result<(), AllocFailure> {
        let mut kids = Scratch::empty(out.grant);
        let mut status = Ok(());
        each_live_kid(e, &mut |c| {
            if c.has(Object::id()) {
                status = kids.try_push((c.try_cloned::<&Created>().map_or(0, |c| c.ms), c.id().0));
            }
            status.is_ok()
        });
        status?;
        for &(_, k) in kids.sorted() {
            out.try_push((k, depth))?;
            walk(w, w.entity_from_id(k), depth + 1, out)?;
        }
        Ok(())
    }
    let mut out = Scratch::empty(alloc);
    let dev = world.lookup(LOCAL);
    if dev.is_alive() && dev.id().0 != 0 {
        walk(world, dev, 0, &mut out)?;
    }
    Ok(out)
}

/// The tree's walk ([`rows_in`]): what is selected, which status is running and since when a finished child lingers.
struct Walk<'a> {
    w: WorldRef<'a>,
    sel: Option<u64>,
    sel_parent: Option<u64>,
    running: u64,
    /// Ended after this (ms since the epoch): still lingering.
    since: u64,
}
impl<'a> Walk<'a> {
    fn new(world: WorldRef<'a>, now_ms: u64) -> Self {
        let sel = selected(world);
        Walk {
            w: world,
            sel: sel.map(|s| s.id().0),
            sel_parent: sel.and_then(|s| s.parent()).map(|p| p.id().0),
            running: world.component_id::<Running>().0,
            since: now_ms.saturating_sub(linger(world)),
        }
    }
    fn running(&self, c: EntityView<'_>) -> bool {
        c.target(Status::id(), 0).is_some_and(|t| t.id().0 == self.running)
    }
    /// Running, or something under it is.
    fn active(&self, c: EntityView<'_>) -> bool {
        self.running(c) || any_live_kid(c, |k| self.active(k))
    }
    fn live(&self, c: EntityView<'_>) -> bool {
        let id = c.id().0;
        self.sel == Some(id)
            || self.sel_parent == Some(id)
            || self.active(c)
            || c.try_cloned::<&Ended>().is_some_and(|t| t.ms > self.since)
    }
    fn walk(&self, e: EntityView<'_>, depth: usize, out: &mut Scratch<'_, Row>) -> Result<(), AllocFailure> {
        // A device's fold hides the whole group, including the selected session and its agents. Its own header is
        // outside this walk, and all objects keep their individual fold and runtime state.
        if e.has(Device::id()) && folded(e) { return Ok(()); }
        let all = depth == 0;
        let folded = !all && !e.has(Unfolded::id());
        let mut kids = Scratch::empty(out.grant);
        let mut status = Ok(());
        each_live_kid(e, &mut |c| {
            let id = Some(c.id().0);
            let shown = if folded { self.sel == id || self.sel_parent == id } else { all || self.live(c) };
            if shown {
                let key = match c.try_cloned::<&StageNo>() {
                    Some(s) => u64::from(s.k),
                    None => c.try_cloned::<&Created>().map_or(0, |c| c.ms),
                };
                // A sub-agent that is up but idle ([`sleeping`]) goes after the ones at work.
                status = kids.try_push((u8::from(depth > 0 && sleeping(c, self.running)), key, c.id().0));
            }
            status.is_ok()
        });
        status?;
        for &(_, _, k) in kids.sorted() {
            out.try_push(Row { e: k, depth })?;
            self.walk(self.w.entity_from_id(k), depth + 1, out)?;
        }
        Ok(())
    }
}

/// A row of the sidebar's tree: a session, run or stage at its depth under the device.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row {
    pub e: u64,
    pub depth: usize,
}

/// The sidebar's rows: sessions, their runs and stages in tree order (siblings by start, stages by index, a sub-agent
/// that sleeps after those at work). An expanded device shows its sessions; a collapsed device shows no descendants.
/// Under a session or run only the selected one
/// (and its parent) until the person opens it ([`Unfolded`]), then the live ones: running, with something running under
/// them, ended less than [`Linger`] ago, and the selected one. So what finished shows its mark a moment, then folds
/// away, and the tree lists what is live.
///
/// `now_ms` is the wall clock ([`now_ms`]); `alloc` holds the rows and the walk's per-level scratch.
#[must_use]
pub fn rows_in<'b>(world: WorldRef<'_>, now_ms: u64, alloc: Alloc<'b>) -> Result<Scratch<'b, Row>, AllocFailure> {
    let walk = Walk::new(world, now_ms);
    let mut out = Scratch::empty(alloc);
    let dev = world.lookup(LOCAL);
    if dev.is_alive() && dev.id().0 != 0 {
        walk.walk(dev, 0, &mut out)?;
    }
    Ok(out)
}

/// A session that is up (running) but not at work (no [`Busy`]): a sub-agent done with its turn, waiting.
fn sleeping(c: EntityView<'_>, running: u64) -> bool {
    c.has(Object::id()) && !c.has(Run::id()) && c.target(Status::id(), 0).is_some_and(|t| t.id().0 == running) && !c.has(Busy::id())
}

/// The [`Linger`] the scene set (ms).
fn linger(world: WorldRef<'_>) -> u64 {
    world.try_get::<&Linger>(|l| l.ms).unwrap_or(Linger::DEFAULT.ms)
}

/// How long until the soonest lingering child's linger runs out (ms; None: none lingers), so an idle app wakes then and
/// [`rows_in`] folds it away.
#[must_use]
pub fn linger_due(world: WorldRef<'_>) -> Option<u64> {
    linger_due_at(world, now_ms())
}

/// [`linger_due`] at `now` (ms since the epoch).
#[must_use]
pub fn linger_due_at(world: WorldRef<'_>, now: u64) -> Option<u64> {
    let ms = linger(world);
    let mut due: Option<u64> = None;
    world.query::<&Ended>().without(Archived::id()).build().each(|t| {
        let end = t.ms.saturating_add(ms);
        if end > now {
            due = Some(due.map_or(end - now, |d| d.min(end - now)));
        }
    });
    due
}

/// `e`'s children in the tree: those with a Kind that are not archived, and in place of an archived one, what under it
/// is still in the tree (a run still running under a closed session floats up to where its session was). Each goes to
/// `visit` in child order until it answers false; the answer is whether the visit ran to the end. Allocates nothing.
fn each_live_kid(e: EntityView<'_>, visit: &mut dyn FnMut(EntityView<'_>) -> bool) -> bool {
    let mut going = true;
    e.each_child(|c| {
        if !going || c.target(Kind::id(), 0).is_none() {
            return;
        }
        going = if c.has(Archived::id()) {
            each_live_kid(c, &mut |k| k.has(StageNo::id()) || visit(k))
        } else {
            visit(c)
        };
    });
    going
}

/// Whether any of [`each_live_kid`]'s children of `e` satisfies `pred`, stopping at the first.
fn any_live_kid(e: EntityView<'_>, mut pred: impl FnMut(EntityView<'_>) -> bool) -> bool {
    !each_live_kid(e, &mut |k| !pred(k))
}

/// The sessions and runs in the Archive (not stages), oldest first by when they ended (else began), in `alloc`.
#[must_use]
pub fn archived_in<'b>(world: WorldRef<'_>, alloc: Alloc<'b>) -> Result<Scratch<'b, u64>, AllocFailure> {
    let mut by_end = Scratch::empty(alloc);
    let mut status = Ok(());
    world.query::<&Created>().with(Archived::id()).build().each_entity(|e, c| {
        if status.is_ok() && (e.has(Object::id()) || e.has(Run::id())) {
            status = by_end.try_push((e.try_cloned::<&Ended>().map_or(c.ms, |t| t.ms), e.id().0));
        }
    });
    status?;
    let mut out = Scratch::empty(alloc);
    with alloc = alloc { out.values.try_extend_from_iter(by_end.sorted().iter().map(|&(_, e)| e)) }?;
    Ok(out)
}

/// When `e` ended, else when it began (ms since the epoch): where the Archive files it.
#[must_use]
pub fn when(e: EntityView<'_>) -> u64 {
    e.try_cloned::<&Ended>().map(|t| t.ms).or_else(|| e.try_cloned::<&Created>().map(|c| c.ms)).unwrap_or(0)
}

/// The Archive pane's entity.
#[must_use]
pub fn archive_view(world: WorldRef<'_>) -> u64 {
    world.lookup(ARCHIVE).id().0
}

/// Fold `e` or open it. A device fold hides its entire group, independent of descendant folds; sessions and runs
/// keep the selected child visible when folded and show their live children when opened.
pub fn set_folded(world: WorldRef<'_>, e: u64, folded: bool) {
    let e = world.entity_from_id(e);
    if e.has(Device::id()) {
        if folded { e.add(DeviceCollapsed::id()); }
        else if e.has(DeviceCollapsed::id()) { e.remove(DeviceCollapsed::id()); }
    } else if !folded {
        e.add(Unfolded::id());
    } else if e.has(Unfolded::id()) {
        e.remove(Unfolded::id());
    }
}

/// Whether `e` is folded: devices start expanded; sessions and runs start folded until their chevron is opened.
#[must_use]
pub fn folded(e: EntityView<'_>) -> bool {
    if e.has(Device::id()) { e.has(DeviceCollapsed::id()) } else { !e.has(Unfolded::id()) }
}

/// How many of folded `e`'s children are at work (running and not a sub-agent asleep between turns, or with something
/// running under them) and kept out of the tree by the fold: what its row counts quietly instead of opening. 0 when `e`
/// is open.
#[must_use]
pub fn hidden_active(world: WorldRef<'_>, e: u64) -> usize {
    hidden_active_at(world, e, now_ms())
}

/// [`hidden_active`] at `now_ms` (ms since the epoch).
#[must_use]
pub fn hidden_active_at(world: WorldRef<'_>, e: u64, now_ms: u64) -> usize {
    let o = world.entity_from_id(e);
    if !folded(o) {
        return 0;
    }
    let walk = Walk::new(world, now_ms);
    let mut count = 0;
    each_live_kid(o, &mut |c| {
        let id = Some(c.id().0);
        let at_work = (walk.running(c) && !sleeping(c, walk.running)) || any_live_kid(c, |k| walk.active(k));
        if walk.sel != id && walk.sel_parent != id && at_work {
            count += 1;
        }
        true
    });
    count
}

/// Whether `e` has live children ([`rows_in`]'s: running, active under, lingering or selected): what its chevron opens
/// and folds, so a row whose children have all finished has none.
#[must_use]
pub fn has_live_kids(world: WorldRef<'_>, e: u64) -> bool {
    has_live_kids_at(world, e, now_ms())
}

/// [`has_live_kids`] at `now_ms` (ms since the epoch).
#[must_use]
pub fn has_live_kids_at(world: WorldRef<'_>, e: u64, now_ms: u64) -> bool {
    let walk = Walk::new(world, now_ms);
    any_live_kid(world.entity_from_id(e), |c| walk.live(c))
}

/// The selected object, if any.
#[must_use]
pub fn selected(world: WorldRef<'_>) -> Option<EntityView<'_>> {
    world.lookup(APP).target(Selected::id(), 0).filter(|e| e.is_alive())
}

/// What pane node `pane` shows, if anything.
#[must_use]
pub fn shows(world: WorldRef<'_>, pane: u64) -> Option<EntityView<'_>> {
    world.entity_from_id(pane).target(Shows::id(), 0).filter(|e| e.is_alive())
}

/// Point pane node `pane` at `obj` (or at nothing).
pub fn show(world: WorldRef<'_>, pane: u64, obj: Option<u64>) {
    let p = world.entity_from_id(pane);
    match obj {
        Some(o) if p.target(Shows::id(), 0).map_or(true, |t| t.id().0 != o) => {
            p.add((Shows::id(), o));
        }
        None if p.target(Shows::id(), 0).is_some() => {
            p.remove((Shows::id(), flecs::Wildcard::ID));
        }
        Some(_) | None => {}
    }
}

/// Select `obj` (or nothing).
pub fn select(world: WorldRef<'_>, obj: Option<u64>) {
    let app = world.lookup(APP);
    match obj {
        Some(o) => {
            app.add((Selected::id(), o));
        }
        None => {
            app.remove((Selected::id(), flecs::Wildcard::ID));
        }
    }
}

/// The kind's short name, for the palette and the window title.
#[must_use]
pub fn kind_name(e: EntityView<'_>) -> &'static str {
    let w = e.world();
    let k = e.target(Kind::id(), 0).map_or(0, |t| t.id().0);
    [(w.component_id::<Claude>().0, "claude"), (w.component_id::<Codex>().0, "codex"), (w.component_id::<CursorAgent>().0, "cursor"), (w.component_id::<Shell>().0, "shell"), (w.component_id::<Stage>().0, "stage")].into_iter().find(|(id, _)| *id == k).map_or("proc", |(_, n)| n)
}

