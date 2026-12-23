//! harnessd: owns every agent PTY, mirrors each into a blaze-vt terminal (harness-vt) (so a re-attaching client or
//! the web view can redraw the current screen), records the parent/child tree, and serves the
//! socket API plus the web UI. Survives client exit like a tmux server. A driver (tasks, PTYs, std fs and
//! threads); the terminal and query filter it runs are cores (harness-vt, [`crate::queries`]).
use crate::err::{Context, Error, Result, panic_text};
use blaze_own::{DropWith, LinearGuard, cap};
use crate::frame_io;
use crate::json::{self, J};
use crate::proto::{self, Body, Down, H, List, Reply, Request as Req, SessionInfo, Up, Value};
use crate::runs::now_ms;
use crate::sync::Mutex;
use crate::{archive, chat, db, messages, paths, profiles, queries, runs};
use blaze_data::value;
use harness_proto::frame::{T_CBOR, T_DATA};
use blaze_sys::WindowSize;
use std::os::unix::process::ExitStatusExt;
use std::collections::BTreeMap;
use std::io::{Read, Write};
use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{SystemTime, UNIX_EPOCH};
use blaze_tasks::net::{UnixListener, UnixStream};
use blaze_tasks::sync::broadcast;
use blaze_tasks::{Turn, Winner::{First, Second}};

// Serialize process setup, never a child wait.
pub(crate) static PTY_EXEC: Mutex<()> = Mutex::new(());

/// Only a run started in its own process group may address an entire group.
#[derive(Clone, Copy)]
pub(crate) enum SignalTarget {
    Process(u32),
    Group(u32),
}

impl SignalTarget {
    pub(crate) fn send(self, signal: i32) -> std::io::Result<()> {
        // kill(0, ...) targets our group and kill(-1, ...) broadcasts.
        let checked_pid = |pid: u32| {
            i32::try_from(pid).map_err(|e| std::io::Error::new(
                std::io::ErrorKind::InvalidInput, format!("invalid signal target {pid}: {e}"),
            ))
        };
        let target = match self {
            Self::Process(0) | Self::Group(0 | 1) => {
                return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "invalid signal target"));
            }
            Self::Process(pid) => checked_pid(pid)?,
            Self::Group(pid) => -checked_pid(pid)?,
        };
        loop {
            match blaze_sys::posix::signal::kill(target, signal) {
                Ok(()) => return Ok(()),
                Err(blaze_sys::Errno::Intr) => continue,
                Err(error) => return Err(std::io::Error::from_raw_os_error(i32::from(error.raw()))),
            }
        }
    }
}

/// std does not reap a child on drop. Keep ownership across
/// every fallible setup step, including moving into a failed thread spawn.
pub(crate) struct WatchedChild(pub(crate) Box<std::process::Child>);

impl Drop for WatchedChild {
    fn drop(&mut self) {
        // Child caches a completed wait. Never signal a reaped PID.
        loop {
            match self.0.try_wait() {
                Ok(Some(_)) => return,
                Ok(None) => break,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => {
                    eprintln!("checking child during cleanup: {e}");
                    return;
                }
            }
        }
        if let Err(e) = self.0.kill() {
            eprintln!("stopping child during cleanup: {e}");
        }
        loop {
            match self.0.wait() {
                Ok(_) => return,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => {
                    eprintln!("reaping child during cleanup: {e}");
                    return;
                }
            }
        }
    }
}

/// The tree's generation: bumped whenever a session or run comes, goes, or changes what `list`/`runs` say of it that a
/// client draws (status, title, busy). `watch` clients get an event per change (coalesced), instead of polling.
fn changes() -> &'static blaze_tasks::sync::watch::Sender<u64> {
    static CHANGES: std::sync::OnceLock<blaze_tasks::sync::watch::Sender<u64>> = std::sync::OnceLock::new();
    CHANGES.get_or_init(|| blaze_tasks::sync::watch::channel(0).0)
}

/// Something `list` or `runs` reports changed: tell the `watch` clients.
pub fn changed() {
    changes().send_modify(|g| *g = g.wrapping_add(1));
}

/// A session is busy while its program wrote output in the last this many milliseconds.
const BUSY_MS: u64 = 1500;

/// Rows of history a PTY session's terminal keeps.
const SCROLLBACK_ROWS: usize = 10_000;

/// Bound each axis as well as the screen. Scrollback storage scales with width alone.
fn validate_grid(cols: u16, rows: u16) -> Result<()> {
    if harness_vt::bounded_grid(cols, rows) != (cols.max(1), rows.max(1)) {
        return Err(Error::msg(format!("terminal grid {cols}x{rows} exceeds the session limit")));
    }
    Ok(())
}

/// A fresh terminal in `heap` with the builtin theme (a [`Look`] puts the user's on before the first query).
fn new_term(cols: u16, rows: u16, scrollback: usize, heap: &'static blaze_own::Heap) -> Result<harness_vt::Term> {
    let theme = harness_ghostty_config::builtin();
    let opts = harness_vt::TermOpts { cols, rows, scrollback, theme: &theme, dark: true };
    harness_vt::Term::new(opts, heap.shared()).map_err(|e| Error::msg(blaze_text::Shown(&e).to_string()))
}

/// The user's Ghostty theme and the system appearance, which a session's terminal answers colour queries (OSC
/// 4/10/11/12, `CSI ? 996 n`) from. One per PTY reader thread, made on it: its `Live` holds a thread-bound `Alloc`.
/// It re-reads the config files when one changes ([`harness_ghostty_config::Cadence::CONFIG`]) and asks the
/// appearance at most every [`harness_ghostty_config::Cadence::APPEARANCE`].
struct Look {
    live: harness_ghostty_config::Live<'static>,
    appearance: harness_ghostty_config::Appearance,
    /// What the terminal was last given.
    given: Option<(bool, harness_ghostty_config::Theme)>,
}

impl Look {
    fn new(heap: &'static blaze_own::Heap) -> Result<Look> {
        let live = harness_ghostty_config::Live::new(heap.alloc()).map_err(|e| Error::msg(blaze_text::Shown(&e).to_string()))?;
        Ok(Look { live, appearance: harness_ghostty_config::Appearance::from_env(), given: None })
    }

    /// Gives `term` the current theme and appearance when either changed since the last call. A config or appearance
    /// that cannot be read is said on stderr, naming why, and the terminal keeps what it was last given.
    fn apply(&mut self, term: &mut harness_vt::Term, now_ns: u64) {
        if let Err(e) = self.live.poll(now_ns) {
            eprintln!("harnessd: re-reading the Ghostty config: {}", blaze_text::Shown(&e));
        }
        let dark = match self.appearance.dark(now_ns) {
            Ok(d) => d,
            Err(e) => {
                eprintln!("harnessd: {}", blaze_text::Shown(&e));
                return;
            }
        };
        let now = (dark, self.live.config().theme(dark));
        if self.given != Some(now) {
            term.set_theme(&now.1);
            term.set_dark(dark);
            self.given = Some(now);
        }
    }
}

/// Nanoseconds since the Unix epoch: the `now` the cores take.
fn now_ns() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX))
}

#[derive(Clone, Debug)]
pub enum Ev {
    /// A terminal session's output.
    Data(Arc<[u8]>),
    /// A chat session's event: its whole T_EVENT frame, the bytes its log holds (chat/mod.rs).
    Event(Arc<[u8]>),
    Exit(i32),
}

pub struct Session {
    pub id: u64,
    pub kind: String,
    /// Unique among running objects; how a get-or-create spawn finds it again.
    pub name: Option<String>,
    /// What the person renamed it to (`rename`), kept in its index row's meta as `label`.
    label: Mutex<Option<String>>,
    pub parent: Option<u64>,
    pub cwd: String,
    pub argv: Vec<String>,
    pub created_ms: u64,
    /// The agent process (for `signal`); a chat's changes when it is resumed, and is None while its agent is not running.
    pid: Mutex<Option<u32>>,
    pub term: Mutex<harness_vt::Term>,
    /// The process heap the daemon was handed at its entry: what the terminal's reads are made in.
    heap: &'static blaze_own::Heap,
    /// The PTY's input, or a chat child's stdin.
    writer: Mutex<Box<dyn Write + Send>>,
    /// None for a chat session (no PTY).
    master: Mutex<Option<blaze_process_terminal::Master>>,
    pub tx: broadcast::Sender<Ev>,
    pub exit: Mutex<Option<i32>>,
    /// How and when it ended, once it has: `exited` or `killed` (by a signal), ms since the epoch.
    pub ended: Mutex<Option<(&'static str, u64)>>,
    /// `kill` was asked for (a shell that catches SIGHUP exits with a plain code, not by the signal).
    killed: AtomicBool,
    pub attached: AtomicUsize,
    /// When its program last wrote output (ms since the epoch), and whether `list` last said it was busy.
    last_out: AtomicU64,
    busy: AtomicBool,
    /// A chat session's conversation (chat/mod.rs): it has no PTY, and its terminal mirror stays blank.
    pub chat: Option<Arc<chat::Chat>>,
    /// Held while a chat's agent is being resumed, so two messages at once start it once.
    resuming: Mutex<()>,
}

/// A session with no live child has no input pipe or signal target.
#[derive(Debug, Clone, Copy)]
struct NoAgent;

impl Write for NoAgent {
    fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
        Err(std::io::Error::other("this session's process is not running"))
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// When this daemon started (ms since the epoch): a session that ended before it is past (`list`'s `past`).
static STARTED_MS: std::sync::OnceLock<u64> = std::sync::OnceLock::new();

/// Each kernel's UI feed (ui_feed.rs): where the app's `ui_event`s go.
fn feeds() -> &'static Mutex<crate::ui_feed::Feeds<FeedSink>> {
    static FEEDS: std::sync::OnceLock<Mutex<crate::ui_feed::Feeds<FeedSink>>> = std::sync::OnceLock::new();
    FEEDS.get_or_init(|| Mutex::new(crate::ui_feed::Feeds::default()))
}

/// A `ui_listen` connection's queue, [`crate::ui_feed::FEED_CAP`] deep.
struct FeedSink(blaze_tasks::sync::mpsc::Sender<crate::ui_feed::UiEv>);

impl crate::ui_feed::Sink for FeedSink {
    fn offer(&self, ev: crate::ui_feed::UiEv) -> Result<(), crate::ui_feed::Refused> {
        use blaze_tasks::sync::mpsc::error::TrySendError;
        self.0.try_send(ev).map_err(|e| match e {
            TrySendError::Full(_) => crate::ui_feed::Refused::Full,
            TrySendError::Closed(_) => crate::ui_feed::Refused::Closed,
        })
    }
}

impl Session {
    /// A chat session around `chat`, its agent not running yet (a new chat starts it next; a restored one when resumed).
    fn chat(
        id: u64, kind: &str, name: Option<String>, label: Option<String>, parent: Option<u64>, cwd: String, argv: Vec<String>,
        created_ms: u64, chat: Arc<chat::Chat>, ended: Option<(&'static str, u64)>, exit: Option<i32>,
        heap: &'static blaze_own::Heap,
    ) -> Result<Self> {
        let (tx, _) = broadcast::channel(16384);
        Ok(Self {
            id, kind: kind.into(), name, label: Mutex::new(label), parent, cwd, argv, created_ms, pid: Mutex::new(None),
            term: Mutex::new(new_term(80, 24, 0, heap)?), heap,
            writer: Mutex::new(Box::new(NoAgent)), master: Mutex::new(None),
            tx, exit: Mutex::new(exit), ended: Mutex::new(ended), killed: AtomicBool::new(false), attached: AtomicUsize::new(0),
            last_out: AtomicU64::new(0), busy: AtomicBool::new(chat.busy.load(Ordering::Relaxed)), chat: Some(chat),
            resuming: Mutex::new(()),
        })
    }

    pub fn pid(&self) -> Option<u32> {
        *self.pid.lock()
    }

    pub fn signal(&self, signal: i32) -> Result<()> {
        let target = self.pid.lock();
        let pid = (*target).ok_or_else(|| Error::msg(format!("s{} has no pid", self.id)))?;
        SignalTarget::Process(pid).send(signal).with_context(|| format!("signal s{} (pid {pid})", self.id))
    }

    /// Observe exit without reaping. The kernel reserves the PID until the
    /// subsequent child.wait(), so a signal holding the same lock finishes
    /// before the PID can be recycled.
    fn retire_pid(&self, pid: u32) {
        use blaze_sys::posix::proc::{WaitFlags, wait_id};
        let flags = WaitFlags::EXITED | WaitFlags::NO_WAIT;
        loop {
            match i32::try_from(pid).map_err(|_| blaze_sys::Errno::Inval).and_then(|id| wait_id(id, flags)) {
                Ok(_) => break,
                Err(blaze_sys::Errno::Intr) => continue,
                Err(error) => {
                    let e = std::io::Error::from_raw_os_error(i32::from(error.raw()));
                    eprintln!("session {}: observing child {pid}: {e}; disabling signals before wait", self.id);
                    break;
                }
            }
        }
        *self.pid.lock() = None;
    }

    pub fn write(&self, bytes: &[u8]) -> Result<()> {
        let mut w = self.writer.lock();
        w.write_all(bytes)?;
        w.flush()?;
        Ok(())
    }

    pub fn resize(&self, cols: u16, rows: u16) -> Result<()> {
        if cols == 0 || rows == 0 {
            return Ok(());
        }
        let master = self.master.lock();
        let Some(master) = master.as_ref() else { return Ok(()) };
        validate_grid(cols, rows)?;
        master.resize(WindowSize { rows, cols })?;
        self.term.lock().resize(cols, rows);
        Ok(())
    }

    /// Escape codes that redraw the current screen on a fresh terminal, plus a receiver for
    /// everything after it. Taken under the emulator lock so nothing is lost or doubled.
    pub fn snapshot_and_subscribe(&self) -> Result<(Vec<u8>, broadcast::Receiver<Ev>)> {
        let term = self.term.lock();
        let rx = self.tx.subscribe();
        // The snapshot goes out on the socket as std bytes: the driver's edge (harness-proto's frames are std).
        let snap = term
            .vt_snapshot_in(self.heap.alloc(), <[u8]>::to_vec)
            .map_err(|e| Error::msg(format!("session {}: the attach snapshot: {}", self.id, blaze_text::Shown(&e))))?;
        Ok((snap, rx))
    }

    pub fn screen_text(&self) -> String {
        if let Some(c) = &self.chat {
            return c.screen();
        }
        let term = self.term.lock();
        match term.text_in(self.heap.alloc()) {
            Ok(t) => LinearGuard::new(t, |s: cap::String| s.drop_with(self.heap.alloc())).as_str().to_owned(),
            // The screen is a reply's field: the reason in its place, so the asker sees why.
            Err(e) => format!("harnessd: the screen could not be read: {}", blaze_text::Shown(&e)),
        }
    }

    pub fn size(&self) -> (u16, u16) {
        self.term.lock().size()
    }

    /// Its `list` row, in `a`.
    pub fn info(&self, a: H) -> SessionInfo {
        let (cols, rows) = self.size();
        let title = match &self.chat {
            Some(c) => proto::text(&c.title(), a),
            None => proto::text(&String::from_utf8_lossy(self.term.lock().title_bytes()), a),
        };
        let ended = *self.ended.lock();
        SessionInfo {
            id: self.id,
            object: proto::text(&format!("s{}", self.id), a),
            kind: proto::text(&self.kind, a),
            name: proto::opt_text(self.name.as_deref(), a),
            label: proto::opt_text(self.label.lock().as_deref(), a),
            parent: self.parent,
            title,
            cwd: Some(proto::text(&self.cwd, a)),
            argv: proto::texts(&self.argv, a),
            created_ms: Some(self.created_ms),
            ended_ms: ended.map(|(_, ms)| ms),
            exit: self.exit.lock().map(i64::from),
            status: Some(proto::text(ended.map_or("running", |(s, _)| s), a)),
            attached: u64::try_from(self.attached.load(Ordering::Relaxed)).unwrap_or(u64::MAX),
            cols: Some(cols),
            rows: Some(rows),
            busy: self.busy.load(Ordering::Relaxed),
            mode: proto::text(if self.chat.is_some() { "chat" } else { "tui" }, a),
            model: self.chat.as_ref().map(|c| proto::text(&c.model(), a)),
            effort: self.chat.as_ref().map(|c| c.effort()).filter(|e| !e.is_empty()).map(|e| proto::text(&e, a)),
            context: self.chat.as_ref().and_then(|c| c.context_summary()),
            past: false,
        }
    }

    /// Output came: busy now (a change when it was not).
    fn wrote(&self) {
        self.last_out.store(now_ms(), Ordering::Relaxed);
        if !self.busy.swap(true, Ordering::Relaxed) {
            changed();
        }
    }

    /// No output for [`BUSY_MS`]: not busy any more (a change when it was).
    fn settle(&self, now: u64) {
        if self.chat.is_none() && self.busy.load(Ordering::Relaxed) && now.saturating_sub(self.last_out.load(Ordering::Relaxed)) >= BUSY_MS && self.busy.swap(false, Ordering::Relaxed) {
            changed();
        }
    }

    /// A chat session's message, its words and the pictures at `images`: its user lines to the agent (Err: not a chat
    /// session, or one of `images` is not a picture an agent takes).
    pub fn chat_send(&self, text: &str, images: &[String]) -> Result<()> {
        let c = self.chat.as_ref().ok_or_else(|| Error::msg(format!("session {} is not a chat session", self.id)))?;
        chat::check_pictures(images).with_context(|| format!("sending to chat s{}", self.id))?;
        let untitled = c.title().is_empty();
        let lines = c.user_lines(text, images, &self.tx)?;
        if untitled && !c.title().is_empty() {
            // The index keeps the title, so `list` names a past chat without reading its log.
            let a = self.heap.shared();
            db::set_meta(&format!("s{}", self.id), "title", &value!(in a; c.title()), a);
        }
        self.busy.store(true, Ordering::Relaxed);
        changed();
        self.write_lines(&lines)
    }

    /// Switch a chat session's model and/or effort for its turns from here on ([`chat::Chat::choose`]): recorded, and asked
    /// of its agent when it runs (else its resume starts with it).
    pub fn chat_choose(&self, model: Option<&str>, effort: Option<&str>) -> Result<()> {
        let c = self.chat.as_ref().ok_or_else(|| Error::msg(format!("session {} is not a chat session, so it has no model to set", self.id)))?;
        // An ended chat only records the choice (nothing runs to tell); its resume starts the agent with it.
        let live = self.ended.lock().is_none();
        let lines = c.choose(&self.kind, model, effort, live, &self.tx)?;
        changed();
        self.write_lines(&lines)
    }

    /// Name it `title` (trimmed; empty: its name taken away), in its index row too, so a restart and `list`'s past rows
    /// keep it. Refused, naming the session, for a title over a line.
    pub fn rename(&self, title: &str) -> Result<()> {
        let title = title.trim();
        if title.contains(['\n', '\r']) {
            return Err(Error::msg(format!("session {}: {title:?} is not a name: a name is one line", self.id)));
        }
        let label = (!title.is_empty()).then(|| title.to_owned());
        let a = self.heap.shared();
        db::set_meta(&format!("s{}", self.id), "label", &value!(in a; label), a);
        *self.label.lock() = label;
        changed();
        Ok(())
    }

    /// Stop a chat session's turn in flight.
    pub fn chat_interrupt(&self) -> Result<()> {
        let c = self.chat.as_ref().ok_or_else(|| Error::msg(format!("session {} is not a chat session", self.id)))?;
        self.write_lines(&c.interrupt_lines())
    }

    /// Protocol lines to a chat child's stdin, each with its newline.
    fn write_lines(&self, lines: &[String]) -> Result<()> {
        for l in lines {
            self.write(format!("{l}\n").as_bytes())?;
        }
        Ok(())
    }

    pub fn kill(&self) {
        let target = self.pid.lock();
        let Some(pid) = *target else { return };
        let signal = if self.chat.is_some() { blaze_sys::posix::signal::SIGTERM } else { blaze_sys::posix::signal::SIGHUP };
        match SignalTarget::Process(pid).send(signal) {
            Ok(()) => self.killed.store(true, Ordering::Relaxed),
            Err(e) => eprintln!("session {}: stopping child: {e}", self.id),
        }
    }

    fn release_child(&self) {
        // Never hold a session lock across EOF delivery.
        let writer = core::mem::replace(&mut *self.writer.lock(), Box::new(NoAgent));
        let master = self.master.lock().take();
        if let Some(mut master) = master {
            if let Err(e) = master.send_eof() {
                eprintln!("session {}: PTY EOF: {e}", self.id);
            }
        }
        drop(writer);
    }
}

pub struct Daemon {
    /// The process heap, handed down from the program's entry ([`run`]).
    heap: &'static blaze_own::Heap,
    pub sessions: Mutex<BTreeMap<u64, Arc<Session>>>,
    next: AtomicU64,
    pub last: Mutex<Option<u64>>,
}

impl Daemon {
    /// Session `id`: a live one, else a chat from before this daemon started, restored from its log (chat/mod.rs) and kept
    /// from then on as a session whose agent is not running.
    pub fn get(&self, id: u64) -> Result<Arc<Session>> {
        if let Some(s) = self.sessions.lock().get(&id).cloned() {
            return Ok(s);
        }
        let row = db::session(id, self.heap.shared()).ok_or_else(|| Error::msg(format!("no session {id}")))?;
        if row.mode != "chat" {
            return Err(Error::msg(format!("no session {id}: it ended before this daemon started, and only a chat can be opened again")));
        }
        // A new chat has an index row before its waiter and reader are ready.
        // Restoring that row would open a second writer on the same log.
        if row.status.as_deref() == Some("running") {
            return self.sessions.lock().get(&id).cloned().ok_or_else(|| Error::msg(format!("chat {id} is still starting")));
        }
        let s = Arc::new(Self::restore_chat(id, &row, self.heap)?);
        Ok(self.sessions.lock().entry(id).or_insert(s).clone())
    }

    /// A past chat (`row` its index row) as a session: its conversation folded back from its log.
    fn restore_chat(id: u64, row: &SessionInfo, heap: &'static blaze_own::Heap) -> Result<Session> {
        let oid = format!("s{id}");
        let dir = db::object_dir(&oid);
        let c = chat::Chat::open(&oid, &dir, Box::new(chat::NoAdapter), heap.shared())
            .with_context(|| format!("restoring chat {oid} from {}", dir.join("chat").display()))?;
        let status: &'static str = match row.status.as_deref() {
            Some("killed") => "killed",
            Some("exited") => "exited",
            Some(_) | None => "lost",
        };
        let ended = row.ended_ms.or(row.created_ms).unwrap_or(0);
        Session::chat(
            id, &row.kind, row.name.as_deref().map(str::to_owned), row.label.as_deref().map(str::to_owned), row.parent,
            row.cwd.as_deref().unwrap_or("/").to_owned(), proto::owned_all(row.argv.as_slice()), row.created_ms.unwrap_or(0),
            Arc::new(c), Some((status, ended)), row.exit.map(i32::try_from).transpose().context("invalid session exit code")?, heap,
        )
    }

    /// The live sessions' rows, in `a`.
    pub fn list(&self, a: H) -> List<SessionInfo> {
        // Reading a session's title may wait on its chat log or terminal.
        let sessions: Vec<Arc<Session>> = self.sessions.lock().values().cloned().collect();
        let mut out = List::with_capacity_in(sessions.len().min(1024), a);
        for s in sessions {
            out.push(s.info(a));
        }
        out
    }

    pub fn spawn(
        self: &Arc<Self>, kind: &str, args: &[String], parent: Option<u64>, cwd: Option<String>, prompt: Option<&str>,
        cols: u16, rows: u16,
    ) -> Result<u64> {
        self.spawn_named(kind, args, parent, cwd, prompt, None, &BTreeMap::new(), cols, rows)
    }

    pub fn spawn_named(
        self: &Arc<Self>, kind: &str, args: &[String], parent: Option<u64>, cwd: Option<String>, prompt: Option<&str>,
        name: Option<String>, env: &BTreeMap<String, String>, cols: u16, rows: u16,
    ) -> Result<u64> {
        self.spawn_full(kind, args, parent, cwd, prompt, name, env, cols, rows, None)
    }

    /// [`Self::spawn_named`], a Codex chat starting on `codex_choice` (its model and effort, on its thread/start and every
    /// turn; recorded as the chat's choice, so a resume keeps them).
    pub fn spawn_full(
        self: &Arc<Self>, kind: &str, args: &[String], parent: Option<u64>, cwd: Option<String>, prompt: Option<&str>,
        name: Option<String>, env: &BTreeMap<String, String>, cols: u16, rows: u16,
        codex_choice: Option<(Option<String>, Option<String>)>,
    ) -> Result<u64> {
        if let Some(n) = &name {
            db::check_name(n)?;
        }
        let id = self.next.fetch_add(1, Ordering::Relaxed);
        let sock = paths::sock();
        let cwd = cwd.unwrap_or_else(|| std::env::var("HOME").unwrap_or_else(|_| "/".into()));
        let created_ms = now_ms();
        let a = self.heap.shared();
        // A known Claude session id ties this object to its transcript (the messages stream).
        let mut args = args.to_vec();
        let mut meta = value!(in a; { "session": id, "cwd": cwd, "created_ms": created_ms });
        // Claude and Codex run as a chat (stream-json, app-server; drawn by the app) unless `--tui` asks for their
        // terminal UI.
        let tui = args.iter().position(|a| a == "--tui").map(|i| args.remove(i)).is_some();
        let chat = matches!(kind, "claude" | "codex") && !tui;
        if chat {
            json::set(&mut meta, "mode", "chat", a);
            // Its log is written in this schema from the start: nothing for a later start to convert.
            json::set(&mut meta, "chat_log", &harness_proto::SCHEMA, a);
            // What the person asked for (a model, flags): a resume launches with them again.
            json::set(&mut meta, "user_args", &args, a);
        }
        let resumes = args.iter().any(|a| matches!(a.as_str(), "-r" | "--resume" | "-c" | "--continue" | "--session-id"));
        if kind == "claude" && !resumes {
            let uuid = uuid_v4()?;
            args.splice(0..0, ["--session-id".to_string(), uuid.clone()]);
            json::set(&mut meta, "claude_session", &uuid, a);
        }
        let launch = profiles::launch(
            kind, &profiles::Ctx { session: id, cwd: &cwd, sock: &sock, user_args: &args, prompt: if chat { None } else { prompt }, chat, a },
        )?;
        if chat {
            return self.spawn_chat(id, kind, launch, parent, cwd, prompt, name, env, meta, created_ms, codex_choice);
        }
        let cols = if cols == 0 { 80 } else { cols };
        let rows = if rows == 0 { 24 } else { rows };
        validate_grid(cols, rows)?;
        let mut cmd = std::process::Command::new(&launch.program);
        if std::env::var_os("SHELL").is_none() {
            cmd.env("SHELL", profiles::login_shell()?);
        }
        cmd.args(&launch.args);
        cmd.current_dir(&cwd);
        // The profile's own variables are set below, over the daemon's less another agent's markers.
        for (k, _) in std::env::vars_os() {
            if agent_marker(&k) {
                cmd.env_remove(&k);
            }
        }
        for (k, v) in launch.env.iter().chain(env) {
            cmd.env(k, v);
        }
        if let Some(p) = parent {
            cmd.env("HARNESS_PARENT", p.to_string());
        }
        let (tx, _) = broadcast::channel(4096);
        let mut argv = vec![launch.program.clone()];
        argv.extend(launch.args.iter().cloned());
        let raw_path = db::object_dir(&format!("s{id}")).join("pty");
        std::fs::create_dir_all(raw_path.parent().context("session stream path has no parent")?)?;
        let mut raw = std::fs::OpenOptions::new().create(true).append(true).open(&raw_path)?;
        let term = new_term(cols, rows, SCROLLBACK_ROWS, self.heap)?;
        let blaze_process_terminal::Session { child, master, mut reader, writer } = {
            let _guard = PTY_EXEC.lock();
            blaze_process_terminal::spawn(cmd, WindowSize { cols, rows })
                .with_context(|| format!("spawn {} on PTY", launch.program))?
        };
        let mut child = WatchedChild(Box::new(child));
        let pid = child.0.id();
        db::session_start(&db::SessionRow {
            id, kind, name: name.as_deref(), parent, cwd: &cwd, argv: &argv, created_ms, meta, stream: "pty",
        }, a);
        let session = Arc::new(Session {
            id, kind: kind.into(), name, label: Mutex::new(None), parent, cwd, argv, created_ms, pid: Mutex::new(Some(pid)),
            term: Mutex::new(term),
            heap: self.heap,
            writer: Mutex::new(Box::new(writer)), master: Mutex::new(Some(master)),
            tx, exit: Mutex::new(None), ended: Mutex::new(None), killed: AtomicBool::new(false), attached: AtomicUsize::new(0),
            last_out: AtomicU64::new(0), busy: AtomicBool::new(false), chat: None, resuming: Mutex::new(()),
        });
        let s = session.clone();
        let heap = self.heap;
        let rollback = |e: std::io::Error| {
            session.release_child();
            db::session_end(id, -1, "exited", now_ms());
            Error::msg(format!("session {id}: starting PTY thread: {e}"))
        };
        // Do not let a reader outlive failed waiter setup, even if another
        // process inherited the slave as its terminal.
        let (start, ready) = std::sync::mpsc::channel::<()>();
        let reader_thread = std::thread::Builder::new().name(format!("pty-read-{id}")).spawn(move || {
            if ready.recv().is_err() {
                return;
            }
            // Made here: the `Look` and the chunk allocator are this thread's (an `Alloc` is not `Send`).
            let alloc = heap.alloc();
            let mut look = match Look::new(heap) {
                Ok(l) => Some(l),
                Err(e) => {
                    eprintln!("session {id}: the Ghostty config: {e:#}; keeping the built-in theme");
                    None
                }
            };
            let mut buf = vec![0u8; 64 * 1024];
            loop {
                let n = match reader.read(&mut buf) {
                    Ok(0) => break,
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) => {
                        eprintln!("session {id}: reading PTY: {e}");
                        s.kill();
                        break;
                    }
                    Ok(n) => n,
                };
                // Every byte the PTY produced, so the transcript outlives the daemon.
                let Some(chunk) = buf.get(..n) else {
                    eprintln!("session {id}: PTY read exceeded buffer");
                    s.kill();
                    break;
                };
                if let Err(e) = raw.write_all(chunk) {
                    eprintln!("session {id} pty stream: {e}");
                }
                // An OSC in the chunk may set the title `list` reports: compare it around the feed (only then).
                let osc = chunk.windows(2).any(|w| w == b"\x1b]");
                let (f, retitled) = {
                    let mut term = s.term.lock();
                    let before = osc.then(|| term.title_bytes().to_vec());
                    if let Some(look) = &mut look {
                        look.apply(&mut term, now_ns());
                    }
                    let f = match queries::filter(chunk, &mut term, alloc) {
                        Ok(f) => f,
                        Err(e) => {
                            eprintln!("session {id}: the PTY's output could not be held: {e:?}; the PTY is not read further");
                            s.kill();
                            break;
                        }
                    };
                    if !f.out.is_empty() {
                        let _ = s.tx.send(Ev::Data(Arc::from(f.out.as_slice())));
                    }
                    let retitled = before.is_some_and(|b| b.as_slice() != term.title_bytes());
                    (f, retitled)
                };
                s.wrote();
                if retitled {
                    changed();
                }
                if !f.replies.is_empty() {
                    if let Err(e) = s.write(&f.replies) {
                        eprintln!("session {id}: writing PTY replies: {e}");
                    }
                }
            }
        }).map_err(&rollback)?;
        let s = session.clone();
        std::thread::Builder::new().name(format!("pty-wait-{id}")).spawn(move || {
            s.retire_pid(pid);
            let st = child.0.wait();
            if let Err(e) = &st {
                eprintln!("session {id}: waiting for PTY child: {e}");
            }
            // Preserve the generic failure code for signal deaths.
            let code = st.as_ref().map(|st| st.code().unwrap_or(1)).unwrap_or(-1);
            let signalled = st.as_ref().is_ok_and(|st| st.signal().is_some());
            let status = if signalled || s.killed.load(Ordering::Relaxed) { "killed" } else { "exited" };
            let ended = now_ms();
            *s.ended.lock() = Some((status, ended));
            *s.exit.lock() = Some(code);
            changed();
            let _ = s.tx.send(Ev::Exit(code));
            db::session_end(s.id, code, status, ended);
            // A descendant may hold the slave open. Reap and publish exit
            // promptly, but never compact while the reader can still append.
            s.release_child();
            if let Err(p) = reader_thread.join() {
                eprintln!("session {id}: PTY reader panicked: {}", panic_text(&*p));
            }
            archive::compact_bg(format!("s{}", s.id), s.heap.shared());
        }).map_err(rollback)?;
        start.send(()).context("starting PTY reader")?;
        self.sessions.lock().insert(id, session);
        changed();
        eprintln!("spawned session {id}: {kind} (parent {parent:?})");
        Ok(id)
    }

    /// A chat session (chat/mod.rs): its log opened, its agent started ([`Daemon::start_agent`]); `prompt`, if any, sent
    /// as its first message.
    fn spawn_chat(
        self: &Arc<Self>, id: u64, kind: &str, launch: profiles::Launch, parent: Option<u64>, cwd: String,
        prompt: Option<&str>, name: Option<String>, env: &BTreeMap<String, String>, meta: Value, created_ms: u64,
        codex_choice: Option<(Option<String>, Option<String>)>,
    ) -> Result<u64> {
        let a = self.heap.shared();
        let adapter: Box<dyn chat::Adapter> = match kind {
            "claude" => Box::new(chat::claude::Claude::new(&launch, a)),
            "codex" => Box::new(chat::codex::Codex::new(&cwd, a).with_choice(codex_choice.clone().unwrap_or_default())),
            other => return Err(Error::msg(format!("{other} has no chat adapter (chat/mod.rs); spawn it with mode \"tui\""))),
        };
        let oid = format!("s{id}");
        let mut argv = vec![launch.program.clone()];
        argv.extend(launch.args.iter().cloned());
        db::session_start(&db::SessionRow {
            id, kind, name: name.as_deref(), parent, cwd: &cwd, argv: &argv, created_ms, meta, stream: "chat",
        }, a);
        let session = chat::Chat::open(&oid, &db::object_dir(&oid), Box::new(chat::NoAdapter), a)
            .and_then(|c| Session::chat(id, kind, name, None, parent, cwd, argv, created_ms, Arc::new(c), None, None, self.heap))
            .map(Arc::new)
            .map_err(|e| {
                db::session_end(id, -1, "exited", now_ms());
                e
            })?;
        if let (Some((model, effort)), Some(c)) = (codex_choice, &session.chat) {
            let choice = Body::Choice { model: proto::opt_text(model.as_deref(), a), effort: proto::opt_text(effort.as_deref(), a) };
            c.record(choice, &session.tx);
        }
        self.start_agent(&session, &launch, adapter, env)?;
        self.sessions.lock().insert(id, session.clone());
        changed();
        if let Some(p) = prompt.filter(|p| !p.trim().is_empty()) {
            session.chat_send(p, &[])?;
        }
        eprintln!("spawned chat session {id}: {kind} (parent {parent:?})");
        Ok(id)
    }

    /// Start chat `s`'s agent: `launch` run with stdin and stdout piped, each line it writes recorded through `adapter`
    /// (chat/claude.rs, chat/codex.rs) into the chat's log, until it exits. The same for a new chat and a resumed one.
    fn start_agent(
        &self, s: &Arc<Session>, launch: &profiles::Launch, adapter: Box<dyn chat::Adapter>, env: &BTreeMap<String, String>,
    ) -> Result<()> {
        let c = s.chat.clone().ok_or_else(|| Error::msg(format!("session {} is not a chat session", s.id)))?;
        let (id, oid) = (s.id, format!("s{}", s.id));
        let setup_failed = |e: Error| {
            db::session_end(id, -1, "exited", now_ms());
            e
        };
        let dir = db::object_dir(&oid);
        db::index_stream(&oid, "chat", &dir.join("chat"));
        let mut cmd = agent_command(s, launch, env);
        let stderr = std::fs::OpenOptions::new().create(true).append(true).open(dir.join("stderr"))
            .with_context(|| format!("{oid}: open agent stderr")).map_err(&setup_failed)?;
        cmd.stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).stderr(stderr);
        let child = {
            let _guard = PTY_EXEC.lock();
            cmd.spawn()
        }.with_context(|| format!("{oid}: spawn {}", launch.program)).map_err(&setup_failed)?;
        let mut child = WatchedChild(Box::new(child));
        let stdin = child.0.stdin.take().ok_or_else(|| setup_failed(Error::msg(format!("{oid}: no stdin pipe"))))?;
        let stdout = child.0.stdout.take().ok_or_else(|| setup_failed(Error::msg(format!("{oid}: no stdout pipe"))))?;
        let pid = child.0.id();
        c.set_adapter(&dir, adapter).map_err(setup_failed)?;
        *s.writer.lock() = Box::new(stdin);
        s.killed.store(false, Ordering::Relaxed);
        let rollback = |e: std::io::Error| {
            s.release_child();
            c.ended(&s.tx);
            let ended = now_ms();
            *s.exit.lock() = Some(-1);
            *s.ended.lock() = Some(("exited", ended));
            db::session_end(id, -1, "exited", ended);
            Error::msg(format!("{oid}: starting agent thread: {e}"))
        };
        *s.exit.lock() = None;
        *s.ended.lock() = None;
        let (start, ready) = std::sync::mpsc::channel::<()>();
        let reader = {
            let (s, c) = (s.clone(), c.clone());
            std::thread::Builder::new().name(format!("chat-read-{id}")).spawn(move || {
                if ready.recv().is_err() {
                    return;
                }
                let mut r = std::io::BufReader::new(stdout);
                let mut line = String::new();
                loop {
                    match read_agent_line(&mut r, &mut line) {
                        Ok(0) => break,
                        Err(e) => {
                            eprintln!("chat session {id}: reading from the agent: {e}");
                            // The waiter joins this reader only after the child exits. Close
                            // both pipes so an agent awaiting another request sees EOF.
                            drop(r);
                            *s.writer.lock() = Box::new(NoAgent);
                            c.record(chat::error(&format!("reading from the agent: {e}"), s.heap.shared()), &s.tx);
                            break;
                        }
                        Ok(_) => {}
                    }
                    let (flipped, replies) = c.agent_line(&line, &s.tx);
                    if flipped {
                        s.busy.store(c.busy.load(Ordering::Relaxed), Ordering::Relaxed);
                        changed();
                    }
                    if let Err(e) = s.write_lines(&replies) {
                        eprintln!("chat session {id}: writing to the agent: {e}");
                    }
                }
            }).map_err(&rollback)?
        };
        let s2 = s.clone();
        // A resumed chat is already visible. Publish only once the waiter
        // owns the child, and serialize publication with immediate exit.
        let mut publish = s.pid.lock();
        std::thread::Builder::new().name(format!("chat-wait-{id}")).spawn(move || {
            let s = s2;
            s.retire_pid(pid);
            let st = child.0.wait();
            s.release_child();
            if let Err(e) = &st {
                eprintln!("chat session {id}: waiting for agent: {e}");
            }
            // Every line it wrote is recorded before the chat says it ended (and before a resume can start another).
            if let Err(p) = reader.join() {
                eprintln!("chat session {id}: reader panicked: {}", panic_text(&*p));
            }
            let code = st.as_ref().ok().and_then(std::process::ExitStatus::code).unwrap_or(-1);
            let signalled = st.as_ref().is_ok_and(|st| std::os::unix::process::ExitStatusExt::signal(st).is_some());
            let status = if signalled || s.killed.load(Ordering::Relaxed) { "killed" } else { "exited" };
            let ended = now_ms();
            if let Some(c) = &s.chat {
                c.ended(&s.tx);
            }
            s.busy.store(false, Ordering::Relaxed);
            // Publishing ended permits resume. Finish the old generation's
            // database and exit writes before another agent can replace it.
            db::session_end(s.id, code, status, ended);
            *s.exit.lock() = Some(code);
            *s.ended.lock() = Some((status, ended));
            changed();
            let _ = s.tx.send(Ev::Exit(code));
        }).map_err(rollback)?;
        *publish = Some(pid);
        drop(publish);
        start.send(()).context("starting chat reader")?;
        if let Err(e) = s.write_lines(&c.start_lines()) {
            s.kill();
            return Err(e);
        }
        Ok(())
    }

    /// A message to chat `s`: sent to its agent, which is resumed first when it is not running.
    fn chat_send(self: &Arc<Self>, s: &Arc<Session>, text: &str, images: &[String]) -> Result<()> {
        {
            let _one = s.resuming.lock();
            if s.ended.lock().is_some() {
                if let Err(e) = self.resume(s) {
                    if let Some(c) = &s.chat {
                        let why = format!("Can't resume this chat: {e:#}. The message was not sent.");
                        c.record(Body::Error { text: proto::text(&why, self.heap.shared()) }, &s.tx);
                    }
                    return Err(e.context(format!("resuming chat s{}", s.id)));
                }
            }
        }
        s.chat_send(text, images)
    }

    /// Start chat `s`'s agent again on its log, continuing its conversation by the agent's own id for it (from the log):
    /// Claude with `--resume`, Codex with `thread/resume`. An error names why it cannot; it never starts a fresh one.
    fn resume(self: &Arc<Self>, s: &Arc<Session>) -> Result<()> {
        if let Some(n) = &s.name {
            db::check_name(n)?;
        }
        let Relaunch { launch, session, chosen, meta } = relaunch(s, false)?;
        // Claude's adapter says the effort its launch passed, so it is made after the launch.
        let adapter: Box<dyn chat::Adapter> = if s.kind == "claude" {
            Box::new(chat::claude::Claude::new(&launch, self.heap.shared()))
        } else {
            Box::new(chat::codex::Codex::resume(&s.cwd, &session, self.heap.shared()).with_choice(chosen))
        };
        let mut argv = vec![launch.program.clone()];
        argv.extend(launch.args.iter().cloned());
        db::session_start(&db::SessionRow {
            id: s.id, kind: &s.kind, name: s.name.as_deref(), parent: s.parent, cwd: &s.cwd, argv: &argv, created_ms: s.created_ms,
            meta, stream: "chat",
        }, self.heap.shared());
        self.start_agent(s, &launch, adapter, &BTreeMap::new())?;
        changed();
        eprintln!("resumed chat session {}: {} {session}", s.id, s.kind);
        Ok(())
    }

    /// `req`'s answer, in `a`.
    fn handle(self: &Arc<Self>, req: Req, a: H) -> Result<Reply> {
        #[cfg(test)]
        if tests::PANIC_NEXT.swap(false, Ordering::SeqCst) {
            // The planted panic of `tests::a_panicking_request_fails_only_itself`, holding the lock every request takes.
            let _held = self.sessions.lock();
            panic!("planted panic");
        }
        Ok(match req {
            Req::List { all, chats } => {
                let mut v = self.list(a);
                if all || chats {
                    let live: std::collections::HashSet<u64> = v.iter().map(|s| s.id).collect();
                    db::sessions(a, &mut v, |s| !live.contains(&s.id) && (all || s.mode == "chat"));
                    v.as_mut_slice().sort_by_key(|s| s.id);
                }
                let started = STARTED_MS.get().copied().unwrap_or(0);
                for s in v.iter_mut() {
                    s.past = s.ended_ms.is_some_and(|e| e < started);
                }
                Reply::Sessions { sessions: v, models: (*chat::models::snapshot()).clone() }
            }
            Req::ReplTask { task } => {
                db::repl_task(&task, a)?;
                // A cell a chat session's tool call ran: that call's card (chat/mod.rs `tool_detail`).
                if let (Some(call), Some(sid)) =
                    (task.get("call").and_then(|v| v.as_str()), task.get("session").and_then(|v| v.as_u64()))
                {
                    if let Ok(s) = self.get(sid) {
                        if let Some(c) = &s.chat {
                            c.record(chat::tool_detail(call, &task, a), &s.tx);
                        }
                    }
                }
                changed();
                Reply::Ok
            }
            // The app's chips and hover cards (github.rs, page.rs): gh's token and curl stay in their own processes.
            Req::GithubStatus { refs, fresh } => Reply::Github { items: crate::github::status(refs.as_slice(), fresh, a)? },
            Req::GithubChecks { pr } => Reply::GithubChecks { checks: crate::github::checks(&pr, a) },
            Req::PagePeek { url } => Reply::Page { page: crate::page::peek(&url, a) },
            Req::Info => Reply::Daemon { pid: std::process::id(), sock: proto::text(&paths::sock().display().to_string(), a) },
            Req::Last => {
                let last = *self.last.lock();
                let alive = last.and_then(|id| self.get(id).ok()).filter(|s| s.exit.lock().is_none()).map(|s| s.id);
                Reply::Last { id: alive }
            }
            Req::SpawnObject { opts } => Reply::Record(crate::object::spawn(self, &opts, a)?),
            Req::Object { id } => Reply::Record(crate::object::info(self, &id, a)?),
            Req::Rpc { id, method, args } => crate::object::rpc(self, &id, &method, &args, |r| self.handle(r, a), a)?,
            Req::Spawn { kind, args, parent, cwd, prompt, name, cols, rows, mode, model, effort } => {
                // The spawn's launch is std (profiles.rs, the PTY, the index): its text leaves the protocol here.
                let kind = proto::owned(&kind);
                let mut args = proto::owned_all(args.as_slice());
                let tui = mode.as_deref() == Some("tui");
                let (model, effort) = (model.as_ref().map(proto::owned), effort.as_ref().map(proto::owned));
                let choice = launch_choice(&kind, &mut args, model, effort, tui)?;
                let id = self.spawn_full(
                    &kind, &args, parent, cwd.as_ref().map(proto::owned), prompt.as_deref(), name.as_ref().map(proto::owned),
                    &BTreeMap::new(), cols.unwrap_or(120), rows.unwrap_or(40), choice,
                )?;
                Reply::Spawned { id }
            }
            Req::Send { id, text, raw, submit, images } => {
                let s = self.get(id)?;
                if !images.is_empty() && (raw || s.chat.is_none()) {
                    return Err(Error::msg(format!("session {id} takes no pictures: only a chat message carries them")));
                }
                if raw {
                    s.write(text.as_bytes())?;
                } else if s.chat.is_some() {
                    self.chat_send(&s, &text, &proto::owned_all(images.as_slice()))?;
                } else {
                    crate::inject::send(&s, &text, submit.unwrap_or(true))?;
                }
                Reply::Ok
            }
            Req::SetModel { id, model, effort } => {
                self.get(id)?.chat_choose(model.as_deref(), effort.as_deref())?;
                Reply::Ok
            }
            Req::Rename { id, title } => {
                self.get(id)?.rename(&title)?;
                Reply::Ok
            }
            // Its one turn may take minutes: it holds only this request's connection and blocking thread (each request
            // has its own) and no lock, so every other request goes on.
            Req::Aside { id, text } => {
                let s = self.get(id)?;
                Reply::Aside { text: proto::text(&aside(&s, &text)?, a) }
            }
            Req::Screen { id } => {
                let s = self.get(id)?;
                Reply::Screen { text: proto::text(&s.screen_text(), a), info: s.info(a) }
            }
            Req::Resize { id, cols, rows } => {
                self.get(id)?.resize(cols, rows)?;
                Reply::Ok
            }
            Req::Kill { id } => {
                self.get(id)?.kill();
                Reply::Ok
            }
            Req::Forget { id } => {
                let s = self.get(id)?;
                if s.exit.lock().is_none() {
                    s.kill();
                }
                self.sessions.lock().remove(&id);
                changed();
                Reply::Ok
            }
            Req::Shutdown => {
                for s in self.sessions.lock().values() {
                    s.kill();
                }
                crate::browser::stop();
                let sock = paths::sock();
                if let Err(e) = std::fs::remove_file(&sock) {
                    if e.kind() != std::io::ErrorKind::NotFound {
                        eprintln!("remove daemon socket {} on shutdown: {e}", sock.display());
                    }
                }
                std::process::exit(0);
            }
            Req::Runs(r) => Reply::Record(runs::handle(r, a)?),
            Req::Browser => crate::browser::request(a)?,
            Req::UiEvent { cell, handler, value } => {
                feeds().lock().deliver(crate::ui_feed::UiEv { cell, handler, value }).map_err(Error::msg)?;
                Reply::Ok
            }
            Req::Attach { .. } | Req::Watch | Req::UiListen { .. } => {
                return Err(Error::msg("attach, watch and ui_listen hold the connection: send them as a connection's request, not through rpc"))
            }
        })
    }
}

/// A variable another agent sets in its sessions (Claude Code's, Codex's, an agent marker): the daemon inherits whatever
/// environment first started it (often another agent's shell), and never passes these on to an agent it starts.
fn agent_marker(k: &std::ffi::OsStr) -> bool {
    use std::os::unix::ffi::OsStrExt;
    let bytes = k.as_bytes();
    bytes == b"CLAUDECODE" || bytes == b"AI_AGENT" || bytes.starts_with(b"CLAUDE_CODE_") || bytes.starts_with(b"CODEX_")
}

/// The command that runs `launch` for chat `s` in its directory: the daemon's environment less [`agent_marker`]s, the
/// profile's variables and `env` over it, its parent named. A chat's agent and an aside's fork start alike.
fn agent_command(s: &Session, launch: &profiles::Launch, env: &BTreeMap<String, String>) -> std::process::Command {
    let mut cmd = std::process::Command::new(&launch.program);
    cmd.args(&launch.args).current_dir(&s.cwd);
    for (k, _) in std::env::vars_os() {
        if agent_marker(&k) {
            cmd.env_remove(&k);
        }
    }
    cmd.envs(launch.env.iter().chain(env));
    if let Some(p) = s.parent {
        cmd.env("HARNESS_PARENT", p.to_string());
    }
    cmd
}

/// How chat `s`'s agent starts again on its conversation, for a resume or an aside's fork ([`relaunch`]): the launch,
/// the agent's own id for the conversation, the model and effort the chat chose since it started (each None when never
/// chosen), and its index row's meta.
struct Relaunch {
    launch: profiles::Launch,
    session: String,
    chosen: (Option<String>, Option<String>),
    meta: Value,
}

/// [`Relaunch`] for chat `s`, the one place its launch is built again: the person's own args from its first launch (a
/// model, flags), less any that chose a conversation and less a model or effort the chat has chosen since (`choice`
/// events), which it runs with instead. Claude takes `--resume <id>` and the choice as flags, and with `fork` also
/// `--fork-session --no-session-persistence` (a new conversation from the old one's history, never written: an aside);
/// Codex's choice and thread ride on its adapter (chat/codex.rs `resume`, `fork`, `with_choice`).
///
/// The flags that pick Claude's conversation `session` on a relaunch. One the agent spoke in is on disk: `--resume`, and
/// for an aside (`fork`) a copy never written. One no turn ever reached (a new chat left empty, then lost with its
/// daemon) was never written, and `--resume` of it fails with "No conversation found with session ID": it starts under
/// the same id instead, and an aside of it starts from nothing, unwritten.
fn claude_conversation(session: &str, spoke: bool, fork: bool) -> Vec<String> {
    let flags: &[&str] = match (spoke, fork) {
        (true, false) => &["--resume", session],
        (true, true) => &["--resume", session, "--fork-session", "--no-session-persistence"],
        (false, false) => &["--session-id", session],
        (false, true) => &["--no-session-persistence"],
    };
    flags.iter().map(|f| (*f).to_owned()).collect()
}

/// # Errors
/// Not a chat; its log never named the agent's id for the conversation; a kind with no chat adapter; the launch's.
fn relaunch(s: &Session, fork: bool) -> Result<Relaunch> {
    let a = s.heap.shared();
    let c = s.chat.clone().ok_or_else(|| Error::msg(format!("session {} is not a chat session", s.id)))?;
    let oid = format!("s{}", s.id);
    let meta = db::object_kind_meta(&oid, a).map(|(_, m)| m).unwrap_or_else(|| json::empty(a));
    // A Claude chat recorded before `session` events carried its id was started with `--session-id` set to the id
    // the index keeps (spawn_named): the same id, from where it was written then.
    let session = c.session_id().or_else(|| (s.kind == "claude").then(|| J::of(&meta).k("claude_session").str().map(str::to_owned)).flatten());
    let Some(session) = session else {
        return Err(Error::msg(format!("its log never named {}'s id for the conversation (it predates harness recording it), so there is nothing to resume or fork", s.kind)));
    };
    let chosen = c.chosen();
    let mut args = Vec::new();
    let mut user = J::of(&meta).k("user_args").list().iter().filter_map(Value::as_str);
    while let Some(a) = user.next() {
        match a {
            "-r" | "--resume" | "--session-id" => {
                let _ = user.next();
            }
            "-m" | "--model" if chosen.0.is_some() => {
                let _ = user.next();
            }
            "--effort" if chosen.1.is_some() => {
                let _ = user.next();
            }
            a if chosen.0.is_some() && a.starts_with("--model=") => {}
            a if chosen.1.is_some() && a.starts_with("--effort=") => {}
            "-c" | "--continue" | "--fork-session" | "--no-session-persistence" => {}
            a => args.push(a.to_owned()),
        }
    }
    match s.kind.as_str() {
        "claude" => {
            args.extend(claude_conversation(&session, c.agent_spoke(), fork));
            if let Some(m) = &chosen.0 {
                args.extend(["--model".to_owned(), m.clone()]);
            }
            if let Some(e) = &chosen.1 {
                args.extend(["--effort".to_owned(), e.clone()]);
            }
        }
        // Codex's choice rides on its thread/resume (or thread/fork) and every turn/start (chat/codex.rs `with_choice`).
        "codex" => {}
        other => return Err(Error::msg(format!("{other} has no chat adapter to resume with"))),
    }
    let launch = profiles::launch(
        &s.kind, &profiles::Ctx { session: s.id, cwd: &s.cwd, sock: &paths::sock(), user_args: &args, prompt: None, chat: true, a },
    )?;
    Ok(Relaunch { launch, session, chosen, meta })
}

/// Stop before an unterminated agent record can grow past the wire budget.
fn read_agent_line(r: &mut impl std::io::BufRead, line: &mut String) -> std::io::Result<usize> {
    use std::io::BufRead;
    let limit = harness_proto::frame::MAX_FRAME;
    line.clear();
    let budget = u64::try_from(limit).ok().and_then(|n| n.checked_add(1))
        .ok_or_else(|| std::io::Error::new(std::io::ErrorKind::InvalidInput, "agent frame limit overflow"))?;
    let n = r.take(budget).read_line(line)?;
    if n > limit {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "agent line exceeds the frame limit"));
    }
    Ok(n)
}

/// An aside's fork driven through its turn: the adapter's opening lines and `text` as its one message written, then each
/// line it writes read into `turn` (the adapter's replies written back), until the turn ends (its answer) or its stdout
/// does (None: it exited, or the aside's watch stopped it). The events are read into `a`.
fn ask_fork(
    adapter: &mut dyn chat::Adapter, turn: &mut chat::aside::Turn, stdin: &mut impl Write, stdout: impl Read, text: &str,
    a: H,
) -> std::io::Result<Option<chat::aside::Answer>> {
    send_lines(stdin, &adapter.start())?;
    send_lines(stdin, &adapter.user(text, &[]))?;
    let mut r = std::io::BufReader::new(stdout);
    let mut line = String::new();
    loop {
        if read_agent_line(&mut r, &mut line)? == 0 {
            return Ok(None);
        }
        let l = line.trim_end_matches(['\r', '\n']);
        if l.is_empty() {
            continue;
        }
        for b in adapter.events(l, a) {
            if let Some(answer) = turn.see(b) {
                return Ok(Some(answer));
            }
        }
        send_lines(stdin, &adapter.replies())?;
    }
}

/// Protocol lines to an agent's stdin, each with its newline, flushed.
fn send_lines(w: &mut impl Write, lines: &[String]) -> std::io::Result<()> {
    for l in lines {
        w.write_all(l.as_bytes())?;
        w.write_all(b"\n")?;
    }
    w.flush()
}

/// An aside to chat `s` (`Request::Aside`): `text` (trimmed) asked of a fork of its conversation as one turn, and the
/// fork's last words. The fork is a one-shot process of its agent, launched as a resume is ([`relaunch`], so with the
/// chat's model and effort) but forked (claude's `--fork-session`, never saved; codex's ephemeral `thread/fork`), read
/// through the chat's own adapter into a [`chat::aside::Turn`] and stopped once the turn ends. Nothing it says reaches
/// the chat's log, and the chat's agent, running or not, is not touched. Its stderr goes to `aside.stderr` in the chat's
/// object directory, written anew each aside.
///
/// # Errors
/// Each names the chat: an aside with no words; the [`relaunch`]'s; the fork failing to start, failing its turn (the
/// error it reported), exiting before answering (naming its stderr), or not answering within
/// [`harness_proto::msg::ASIDE_SECS`] (it is stopped).
fn aside(s: &Session, text: &str) -> Result<String> {
    use harness_proto::msg::ASIDE_SECS;
    let oid = format!("s{}", s.id);
    let text = text.trim();
    if text.is_empty() {
        return Err(Error::msg(format!("an aside to chat {oid} asks nothing")));
    }
    let r = relaunch(s, true).with_context(|| format!("forking chat {oid} for an aside"))?;
    let mut adapter: Box<dyn chat::Adapter> = if s.kind == "claude" {
        Box::new(chat::claude::Claude::new(&r.launch, s.heap.shared()))
    } else {
        Box::new(chat::codex::Codex::fork(&s.cwd, &r.session, s.heap.shared()).with_choice(r.chosen))
    };
    let dir = db::object_dir(&oid);
    std::fs::create_dir_all(&dir).with_context(|| format!("{oid}: making {}", dir.display()))?;
    let err_path = dir.join("aside.stderr");
    let stderr = std::fs::File::create(&err_path).with_context(|| format!("{oid}: opening {} for an aside", err_path.display()))?;
    let mut cmd = agent_command(s, &r.launch, &BTreeMap::new());
    cmd.stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).stderr(stderr);
    let mut child = {
        let _guard = PTY_EXEC.lock();
        WatchedChild(Box::new(cmd.spawn().with_context(|| format!("{oid}: spawning {} for an aside", r.launch.program))?))
    };
    let mut stdin = child.0.stdin.take().ok_or_else(|| Error::msg(format!("{oid}: the aside's fork has no stdin pipe")))?;
    let stdout = child.0.stdout.take().ok_or_else(|| Error::msg(format!("{oid}: the aside's fork has no stdout pipe")))?;
    let pid = child.0.id();
    // The bound: past ASIDE_SECS the fork is stopped, its stdout ends, and the aside fails saying so. The watch ends as
    // soon as `done` goes (the aside is over).
    let late = Arc::new(AtomicBool::new(false));
    let (done, over) = std::sync::mpsc::channel::<()>();
    let watch = {
        let late = late.clone();
        std::thread::Builder::new().name(format!("aside-wait-{}", s.id)).spawn(move || {
            if over.recv_timeout(core::time::Duration::from_secs(ASIDE_SECS)) == Err(std::sync::mpsc::RecvTimeoutError::Timeout) {
                late.store(true, Ordering::Relaxed);
                if let Err(e) = SignalTarget::Process(pid).send(blaze_sys::posix::signal::SIGKILL) {
                    eprintln!("stopping overdue aside {pid}: {e}");
                }
            }
        })?
    };
    let mut turn = chat::aside::Turn::default();
    let said = ask_fork(adapter.as_mut(), &mut turn, &mut stdin, stdout, text, s.heap.shared());
    // Stop the watch before reaping so it can never signal a recycled PID.
    drop(stdin);
    drop(done);
    watch.join().map_err(|p| Error::msg(format!("{oid}: aside timer panicked: {}", panic_text(&*p))))?;
    if child.0.try_wait()?.is_none() {
        child.0.kill().with_context(|| format!("{oid}: stop aside"))?;
        child.0.wait().with_context(|| format!("{oid}: reap aside"))?;
    }
    let kind = &s.kind;
    if late.load(Ordering::Relaxed) {
        return Err(Error::msg(format!("{kind}'s fork of chat {oid} did not answer the aside within {ASIDE_SECS}s, so it was stopped")));
    }
    let why = |what: String| match turn.error() {
        Some(e) => format!("{what} (it last said: {e}); its stderr is in {}", err_path.display()),
        None => format!("{what}; its stderr is in {}", err_path.display()),
    };
    match said {
        Ok(Some(Ok(words))) => Ok(words),
        Ok(Some(Err(e))) => Err(Error::msg(format!("{kind}'s fork of chat {oid} could not answer the aside: {e}"))),
        Ok(None) => Err(Error::msg(why(format!("{kind}'s fork of chat {oid} exited before answering the aside")))),
        Err(e) => Err(Error::msg(why(format!("talking to {kind}'s fork of chat {oid} for an aside: {e}")))),
    }
}

/// The daemon, every buffer the cores fill made in `heap` (the process heap `main` was handed).
pub async fn run(heap: &'static blaze_own::Heap) -> Result<()> {
    // Every agent's MCP server is the kernel: without it no spawn can work, so say where it was looked for now.
    let kernel = paths::root().context("harnessd refuses to start")?;
    eprintln!("harnessd kernel {}", kernel.display());
    std::fs::create_dir_all(paths::home())?;
    let sock = paths::sock();
    // Serialize stale-socket removal and bind. Two concurrent starters can
    // otherwise both see ConnectionRefused and unlink the winner's listener.
    let guard = std::fs::OpenOptions::new().create(true).truncate(false).write(true)
        .open(sock.with_extension("lock"))?;
    guard.try_lock().with_context(|| format!("lock daemon socket {}", sock.display()))?;
    match UnixStream::connect(&sock).await {
        Ok(_) => return Err(Error::msg(format!("harnessd already running at {}", sock.display()))),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) if e.kind() == std::io::ErrorKind::ConnectionRefused => {
            use std::os::unix::fs::FileTypeExt;
            if !std::fs::symlink_metadata(&sock)?.file_type().is_socket() {
                return Err(Error::msg(format!("not a socket: {}", sock.display())));
            }
            std::fs::remove_file(&sock)?;
        }
        Err(e) => return Err(Error::msg(format!("connect {}: {e}", sock.display()))),
    }
    let listener = UnixListener::bind(&sock).with_context(|| format!("bind {}", sock.display()))?;
    let a = heap.shared();
    // Old chat logs move to this schema before anyone can attach to one (chat/mod.rs `migrate_logs`).
    chat::migrate_logs(a);
    // The models each agent kind last listed (chat/models.rs): what a chat with none of its own picks from.
    chat::models::restore(a);
    // The object index: session ids continue after the last one ever used; sessions the last daemon
    // left running are lost; older runs get indexed, finished objects compacted, transcripts mirrored.
    STARTED_MS.get_or_init(now_ms);
    db::mark_lost_sessions();
    let next = db::max_session_id().context("reading the last session id")?.checked_add(1).context("session IDs exhausted")?;
    std::thread::spawn(move || {
        runs::backfill(a);
        archive::compact_pending(a);
        chat::backfill_titles(a);
    });
    std::thread::spawn(move || messages::poll(a));
    let d = Arc::new(Daemon { heap, sessions: Mutex::new(BTreeMap::new()), next: AtomicU64::new(next), last: Mutex::new(None) });
    // What no event marks: a session going quiet (busy after BUSY_MS without output), and a live run's pipeline stages
    // starting and ending (their tee helpers write the stage files, not this process): looked at in memory here, and
    // `watch` clients told only when something did change (stages: while a run is live).
    {
        let d = d.clone();
        blaze_tasks::spawn(async move {
            let mut tick = blaze_tasks::time::interval(core::time::Duration::from_millis(250));
            let mut n = 0u64;
            loop {
                tick.tick().await;
                n += 1;
                let now = now_ms();
                let sessions: Vec<Arc<Session>> = d.sessions.lock().values().cloned().collect();
                for s in sessions {
                    s.settle(now);
                }
                if n % 2 == 0 && runs::any_live() {
                    changed();
                }
            }
        });
    }
    std::fs::write(paths::info(), json::line(&value!(in a; { "pid": std::process::id(), "sock": sock }), a))?;
    eprintln!("harnessd pid {} socket {}", std::process::id(), sock.display());
    let connections = Arc::new(blaze_tasks::sync::Semaphore::new(256));
    loop {
        let (stream, _) = match listener.accept().await {
            Ok(pair) => pair,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e.into()),
        };
        // Reject overload before spawning tasks or duplicating socket handles.
        match connections.clone().try_acquire_owned() {
            Ok(permit) => {
                let d = d.clone();
                blaze_tasks::spawn(async move {
                    guarded(d, stream).await;
                    drop(permit);
                });
            }
            Err(e) => eprintln!("harnessd: refusing connection at capacity: {e}"),
        }
    }
}

/// One connection in its own task: a panic in it (outside a request, which [`blocking`] already turns into that
/// request's error) ends only this connection, and its client gets an error frame naming the panic.
async fn guarded(d: Arc<Daemon>, stream: UnixStream) {
    use std::os::fd::AsFd;
    // A second handle on the socket, to report a panic on once the task (and its handle) is gone.
    let report = stream.as_fd().try_clone_to_owned();
    let a = d.heap.shared();
    match blaze_tasks::spawn(conn(d, stream)).await {
        Ok(Ok(())) => {}
        Ok(Err(e)) => eprintln!("connection error: {e:#}"),
        Err(blaze_tasks::task::JoinError::Panic(payload)) => {
            let error = format!("harnessd panicked serving this connection: {}; it keeps serving others", panic_text(&*payload));
            eprintln!("{error}");
            match report {
                Ok(fd) => {
                    if let Err(e) = blaze_tasks::task::spawn_blocking(move || report_panic(fd, &error, a)).await {
                        eprintln!("connection panic report task: {e}");
                    }
                }
                Err(e) => eprintln!("duplicate connection for panic report: {e}"),
            }
        }
        Err(e) => eprintln!("connection task cancelled: {e}"),
    }
}

/// An error frame to a client whose connection task panicked, on a blocking copy of its socket (bounded by a write
/// timeout, so a client that reads nothing cannot hold the thread). The frame is made in `a` and sent as one write.
fn report_panic(fd: std::os::fd::OwnedFd, error: &str, a: H) {
    let mut s = std::os::unix::net::UnixStream::from(fd);
    let message = proto::encode(&Down::Error { error: proto::text(error, a) }, a);
    let frame = match harness_proto::frame::frame(T_CBOR, message.as_slice(), a) {
        Ok(frame) => frame,
        Err(e) => {
            eprintln!("framing a connection's panic report: {e}");
            return;
        }
    };
    let sent = s
        .set_nonblocking(false)
        .and_then(|()| s.set_write_timeout(Some(core::time::Duration::from_secs(1))))
        .and_then(|()| s.write_all(frame.as_slice()))
        .and_then(|()| s.flush());
    if let Err(e) = sent {
        eprintln!("reporting a connection's panic to its client: {e}");
    }
}

/// `f` on the blocking pool; a panic in it is the error of `what` (the request it served), never the connection's or
/// the daemon's (rule panics-fail-one-job: `crate::sync::Mutex` does not poison, so the next request finds locks usable).
async fn blocking<T: Send + 'static>(what: &str, f: impl FnOnce() -> Result<T> + Send + 'static) -> Result<T> {
    match blaze_tasks::task::spawn_blocking(f).await {
        Ok(r) => r,
        Err(blaze_tasks::task::JoinError::Panic(payload)) => {
            let error = Error::msg(format!("harnessd panicked handling {what}: {}; it keeps serving", panic_text(&*payload)));
            eprintln!("{error}");
            Err(error)
        }
        Err(e) => Err(Error::msg(format!("harnessd cancelled {what}: {e}"))),
    }
}

/// A request, named for an error: its first 120 characters (as JSON: the protocol types have no `Debug`).
fn request_name(req: &Req, a: H) -> String {
    proto::describe(req, a).chars().take(120).collect()
}

/// One message to a client, its bytes made in `a`.
async fn send<W: blaze_tasks::io::AsyncWrite + Unpin>(w: &mut W, m: &Down, a: H) -> std::io::Result<()> {
    frame_io::write(w, T_CBOR, proto::encode(m, a).as_slice(), a).await
}

/// The client's next message, read into `a`: None when it closed the connection.
///
/// # Errors
/// The socket's, or a frame that is not a T_CBOR [`Up`] (named).
async fn recv<R: blaze_tasks::io::AsyncRead + Unpin>(r: &mut R, a: H) -> Result<Option<Up>> {
    let Some((t, payload)) = frame_io::read(r, a).await? else { return Ok(None) };
    if t != T_CBOR {
        return Err(Error::msg(format!("a frame of type {t} where a message (type {T_CBOR}) belongs")));
    }
    Ok(Some(proto::decode::<Up>(payload.as_slice(), a)?))
}

/// A connection: the client's hello (its schema must be this daemon's, else an error naming both and the connection
/// closes), then one answer per request, until an `attach` or `watch` turns it into a stream. Every message it reads
/// and writes is in the daemon's heap.
async fn conn(d: Arc<Daemon>, stream: UnixStream) -> Result<()> {
    let a = d.heap.shared();
    let (mut r, mut w) = stream.into_split();
    match recv(&mut r, a).await {
        Ok(Some(Up::Hello { schema })) if schema == harness_proto::SCHEMA => {
            send(&mut w, &Down::Hello { schema, pid: std::process::id() }, a).await?;
        }
        other => {
            let error = match other {
                Ok(Some(Up::Hello { schema })) => {
                    format!("this client speaks harness schema {schema}, this daemon {}: update the older side", harness_proto::SCHEMA)
                }
                Ok(Some(m)) => format!(
                    "the connection must start with a hello naming the schema (harness schema {}), not {}",
                    harness_proto::SCHEMA,
                    proto::describe(&m, a)
                ),
                Err(e) => format!("{e:#}"),
                Ok(None) => return Ok(()),
            };
            send(&mut w, &Down::Error { error: proto::text(&error, a) }, a).await?;
            return Err(Error::msg(format!("refused a client: {error}")));
        }
    }
    loop {
        let req = match recv(&mut r, a).await {
            Ok(Some(Up::Req(req))) => req,
            Ok(None) => return Ok(()),
            Ok(Some(m)) => {
                let error = format!("{} belongs on an attach or watch stream, not as a request", proto::describe(&m, a));
                send(&mut w, &Down::Error { error: proto::text(&error, a) }, a).await?;
                continue;
            }
            Err(e) => {
                send(&mut w, &Down::Error { error: proto::text(&format!("bad request: {e:#}"), a) }, a).await?;
                return Err(e);
            }
        };
        if let Req::Attach { id, cols, rows, events } = req {
            let got = {
                let d = d.clone();
                blocking(&format!("attach to s{id}"), move || d.get(id)).await
            };
            let s = match got {
                Ok(s) => s,
                Err(e) => {
                    send(&mut w, &Down::Error { error: proto::text(&format!("{e:#}"), a) }, a).await?;
                    continue;
                }
            };
            if let (Some(c), Some(rw)) = (cols, rows) {
                s.resize(c, rw)?;
            }
            *d.last.lock() = Some(id);
            send(&mut w, &Down::Reply(Reply::Attached { info: s.info(a) }), a).await?;
            if let Some(c) = s.chat.clone() {
                return attach_chat(s, c, events, r, w, a).await;
            }
            return attach(s, r, w, a).await;
        }
        if let Req::Watch = req {
            send(&mut w, &Down::Reply(Reply::Watching), a).await?;
            return watch(r, w, a).await;
        }
        if let Req::UiListen { repl } = req {
            send(&mut w, &Down::Reply(Reply::Listening), a).await?;
            return ui_listen(repl, r, w, a).await;
        }
        let d2 = d.clone();
        let what = request_name(&req, a);
        let resp = blocking(&what, move || d2.handle(req, a)).await;
        let m = match resp {
            Ok(reply) => Down::Reply(reply),
            Err(e) => Down::Error { error: proto::text(&format!("{e:#}"), a) },
        };
        send(&mut w, &m, a).await?;
    }
}

/// A `watch` connection: an event per change of the tree's generation, at most one each 50 ms (a burst of changes is
/// one event, sent after the burst's first), until the client sends anything or goes.
async fn watch(mut r: blaze_tasks::net::unix::OwnedReadHalf, mut w: blaze_tasks::net::unix::OwnedWriteHalf, a: H) -> Result<()> {
    let mut rx = changes().subscribe();
    let mut closed = core::pin::pin!(frame_io::read(&mut r, a));
    let mut turn = Turn::default();
    loop {
        match turn.select(rx.changed(), closed.as_mut()).await {
            First(c) => {
                if c.is_err() {
                    return Ok(());
                }
                let generation = *rx.borrow_and_update();
                send(&mut w, &Down::Changed { generation }, a).await?;
                blaze_tasks::time::sleep(core::time::Duration::from_millis(50)).await;
            }
            Second(_) => return Ok(()),
        }
    }
}

/// A `ui_listen` connection: kernel `repl`'s UI feed, a [`Down::Ui`] per event the app sends for one of its cells, until
/// the kernel sends anything or goes, or a newer listener for `repl` replaces it (its queue's sender is dropped).
async fn ui_listen(
    repl: proto::Str, mut r: blaze_tasks::net::unix::OwnedReadHalf, mut w: blaze_tasks::net::unix::OwnedWriteHalf, a: H,
) -> Result<()> {
    let (tx, mut rx) = blaze_tasks::sync::mpsc::channel(crate::ui_feed::FEED_CAP);
    let id = feeds().lock().listen(&repl, FeedSink(tx));
    let out = async {
        let mut closed = core::pin::pin!(frame_io::read(&mut r, a));
        let mut turn = Turn::default();
        loop {
            match turn.select(rx.recv(), closed.as_mut()).await {
                First(ev) => match ev {
                    Some(crate::ui_feed::UiEv { cell, handler, value }) => send(&mut w, &Down::Ui { cell, handler, value }, a).await?,
                    None => return Ok::<(), Error>(()),
                },
                Second(_) => return Ok(()),
            }
        }
    }
    .await;
    feeds().lock().gone(&repl, id);
    out
}

/// Count the connection even while taking its snapshot. Release the count
/// on a snapshot error, a normal hangup or cancellation during replay.
struct Attachment<'a>(&'a AtomicUsize);

impl<'a> Attachment<'a> {
    fn new(count: &'a AtomicUsize) -> Self {
        count.fetch_add(1, Ordering::Relaxed);
        Self(count)
    }
}

impl Drop for Attachment<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::Relaxed);
    }
}

async fn attach(
    s: Arc<Session>, mut r: blaze_tasks::net::unix::OwnedReadHalf, mut w: blaze_tasks::net::unix::OwnedWriteHalf, a: H,
) -> Result<()> {
    let _attachment = Attachment::new(&s.attached);
    let (snap, mut rx) = s.snapshot_and_subscribe()?;
    let exited = *s.exit.lock();
    let out = {
        let s = s.clone();
        blaze_tasks::spawn(async move {
            frame_io::write(&mut w, T_DATA, &snap, a).await?;
            if let Some(code) = exited {
                send(&mut w, &Down::Exit { code }, a).await?;
                return Ok::<_, Error>(());
            }
            loop {
                match rx.recv().await {
                    Ok(Ev::Data(b)) => frame_io::write(&mut w, T_DATA, &b, a).await?,
                    Ok(Ev::Event(_)) => {}
                    Ok(Ev::Exit(code)) => {
                        send(&mut w, &Down::Exit { code }, a).await?;
                        return Ok(());
                    }
                    Err(broadcast::error::RecvError::Lagged(_)) => {
                        let (snap, new_rx) = s.snapshot_and_subscribe()?;
                        rx = new_rx;
                        frame_io::write(&mut w, T_DATA, &snap, a).await?;
                    }
                    Err(broadcast::error::RecvError::Closed) => return Ok(()),
                }
            }
        })
    };
    let input = async {
        while let Some((t, payload)) = frame_io::read(&mut r, a).await? {
            match t {
                T_DATA => {
                    let s = s.clone();
                    blocking("keys to an attached session", move || s.write(payload.as_slice())).await?;
                }
                T_CBOR => match proto::decode::<Up>(payload.as_slice(), a) {
                    Ok(Up::Resize { cols, rows }) => s.resize(cols, rows)?,
                    Ok(Up::Detach) => break,
                    Ok(m) => return Err(Error::msg(format!("{} on an attach stream (it takes keys, resize and detach)", proto::describe(&m, a)))),
                    Err(e) => return Err(Error::msg(format!("on an attach stream: {e:#}"))),
                },
                t => return Err(Error::msg(format!("a frame of type {t} on an attach stream (it takes keys and messages)"))),
            }
        }
        Ok::<_, Error>(())
    };
    match Turn::default().select(input, out.abort_on_drop()).await {
        First(r) => r,
        Second(r) => r.map_err(Error::from).and_then(|x| x),
    }
}

/// A chat session's attach: its history, then its events live; as T_EVENT frames exactly as its log holds them
/// (`events`, the app), or as the conversation's text in T_DATA frames (the terminal client). Its agent's exit is a
/// `Down::Exit`: the terminal client's stream ends there, the app's stays open (the chat outlives its agent, and a
/// resume's events come on it). Detached by `Up::Detach` (or the client going); a client that falls behind the broadcast
/// is dropped, and attaches again for a fresh history.
async fn attach_chat(
    s: Arc<Session>, c: Arc<chat::Chat>, events: bool, mut r: blaze_tasks::net::unix::OwnedReadHalf,
    mut w: blaze_tasks::net::unix::OwnedWriteHalf, a: H,
) -> Result<()> {
    let _attachment = Attachment::new(&s.attached);
    let (history, mut rx) = c.history_and_subscribe(&s.tx);
    let exited = *s.exit.lock();
    let sid = s.id;
    let out = blaze_tasks::spawn(async move {
        send_history(&mut w, &history, events, a).await?;
        if let Some(code) = exited {
            send(&mut w, &Down::Exit { code }, a).await?;
            if !events {
                return Ok::<_, Error>(());
            }
        }
        loop {
            match rx.recv().await {
                Ok(Ev::Event(f)) => send_events(&mut w, &f, events, a).await?,
                Ok(Ev::Data(_)) => {}
                Ok(Ev::Exit(code)) => {
                    send(&mut w, &Down::Exit { code }, a).await?;
                    if !events {
                        return Ok(());
                    }
                }
                Err(broadcast::error::RecvError::Lagged(n)) => {
                    return Err(Error::msg(format!("chat attach to s{sid} fell {n} events behind; attach again")));
                }
                Err(broadcast::error::RecvError::Closed) => return Ok(()),
            }
        }
    });
    let input = async {
        while let Some((t, payload)) = frame_io::read(&mut r, a).await? {
            if t == T_CBOR && matches!(proto::decode::<Up>(payload.as_slice(), a), Ok(Up::Detach)) {
                break;
            }
        }
        Ok::<_, Error>(())
    };
    match Turn::default().select(input, out.abort_on_drop()).await {
        First(r) => r,
        Second(r) => r.map_err(Error::from).and_then(|x| x),
    }
}

/// Whole T_EVENT frames to a chat attach: as they are (`events`), or as their text in one T_DATA frame (the events
/// read and the frame made in `a`).
async fn send_events(w: &mut blaze_tasks::net::unix::OwnedWriteHalf, frames: &[u8], events: bool, a: H) -> Result<()> {
    if events {
        frame_io::write_frames(w, frames).await?;
    } else {
        let text = chat::text_of_frames([frames], a).replace('\n', "\r\n");
        if !text.is_empty() {
            frame_io::write(w, T_DATA, text.as_bytes(), a).await?;
        }
    }
    Ok(())
}

/// A chat's history to an attach, about 256 KB of frames at a time.
async fn send_history(w: &mut blaze_tasks::net::unix::OwnedWriteHalf, history: &[Arc<[u8]>], events: bool, a: H) -> Result<()> {
    let bytes = with alloc = a.local() { cap::Vec::try_with_capacity(256 * 1024) }?;
    let mut buf = LinearGuard::new(bytes, move |v: cap::Vec<u8>| v.drop_with(a.local()));
    for f in history {
        with alloc = a.local() { buf.try_extend_from_slice(f) }?;
        if buf.len() >= 256 * 1024 {
            send_events(w, &buf, events, a).await?;
            buf.clear();
        }
    }
    if !buf.is_empty() {
        send_events(w, &buf, events, a).await?;
    }
    Ok(())
}

/// Random RFC 4122 v4 UUID (for Claude's --session-id).
fn uuid_v4() -> Result<String> {
    let mut b = [0u8; 16];
    std::fs::File::open("/dev/urandom")?.read_exact(&mut b)?;
    let [_, _, _, _, _, _, version, _, variant, ..] = &mut b;
    *version = (*version & 0x0f) | 0x40;
    *variant = (*variant & 0x3f) | 0x80;
    let mut uuid = String::with_capacity(36);
    for (i, byte) in b.iter().enumerate() {
        if matches!(i, 4 | 6 | 8 | 10) {
            uuid.push('-');
        }
        uuid.push_str(&format!("{byte:02x}"));
    }
    Ok(uuid)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::client::{recv, send};

    #[test]
    fn reject_broadcast_and_truncated_signal_targets() {
        use SignalTarget::{Group, Process};
        for target in [Process(0), Process(u32::MAX), Group(0), Group(1), Group(1 << 31), Group(u32::MAX)] {
            assert!(target.send(0).is_err_and(|e| e.kind() == std::io::ErrorKind::InvalidInput));
        }
    }

    /// A Claude chat no turn ever reached has no conversation on disk, so its relaunch starts it under its id; `--resume`
    /// of it is what failed with "No conversation found with session ID". One the agent spoke in resumes.
    #[test]
    fn a_chat_never_spoken_in_starts_instead_of_resuming() {
        assert_eq!(claude_conversation("id", false, false), ["--session-id", "id"]);
        assert_eq!(claude_conversation("id", true, false), ["--resume", "id"]);
        assert_eq!(claude_conversation("id", true, true), ["--resume", "id", "--fork-session", "--no-session-persistence"]);
        assert_eq!(claude_conversation("id", false, true), ["--no-session-persistence"]);
    }

    /// Set: the next request panics while holding the sessions lock.
    pub(super) static PANIC_NEXT: AtomicBool = AtomicBool::new(false);

    /// A request that panics fails alone: its client gets an error frame naming the panic, and the next request on the
    /// same connection (and on a new one) is answered. Remove the cause (no planted panic) and the first answer is a
    /// reply; with std's poisoning locks the second request panicked too and the connection closed.
    #[test]
    fn a_panicking_request_fails_only_itself() -> Result<()> {
        blaze_tasks::runtime::Runtime::new()?.block_on(check_request_isolation())
    }

    async fn check_request_isolation() -> Result<()> {
        let d = Arc::new(Daemon {
            heap: blaze_own::testing::heap(),
            sessions: Mutex::new(BTreeMap::new()),
            next: AtomicU64::new(1),
            last: Mutex::new(None),
        });
        let a = blaze_own::testing::heap().shared();
        let list = || Up::Req(Req::List { all: false, chats: false });
        let open = |d: Arc<Daemon>| async move {
            let (client, server) = UnixStream::pair().context("socket pair")?;
            blaze_tasks::spawn(guarded(d, server));
            let mut client = client;
            send(&mut client, &Up::Hello { schema: harness_proto::SCHEMA }, a).await.context("hello")?;
            assert!(matches!(recv(&mut client, a).await.context("hello back")?, Down::Hello { .. }));
            Ok::<_, Error>(client)
        };
        let mut c = open(d.clone()).await?;
        PANIC_NEXT.store(true, Ordering::SeqCst);
        send(&mut c, &list(), a).await.context("send")?;
        match recv(&mut c, a).await.context("an answer to the panicking request")? {
            Down::Error { error } => assert!(error.contains("panicked") && error.contains("planted panic"), "{error}"),
            m => return Err(Error::msg(format!("the planted panic was not reported: {}", proto::describe(&m, a)))),
        }
        send(&mut c, &list(), a).await.context("send")?;
        assert!(matches!(recv(&mut c, a).await.context("the next request answered")?, Down::Reply(Reply::Sessions { .. })));
        let mut c2 = open(d).await?;
        send(&mut c2, &list(), a).await.context("send")?;
        assert!(matches!(recv(&mut c2, a).await.context("a new connection answered")?, Down::Reply(Reply::Sessions { .. })));
        Ok(())
    }
}

/// What a launch of `kind` starts on: `model` and `effort` checked against its kind's list, then its launch's own flags
/// (claude's and cursor's `--model`, claude's `--effort`), or for a Codex chat the choice its thread/start carries
/// (returned). `tui` adds `--tui`. The one home for both spawn requests (`spawn` and `spawn_object`).
///
/// # Errors
/// A model or effort its kind does not list, or an effort for a kind that takes none at launch.
pub fn launch_choice(
    kind: &str, args: &mut Vec<String>, model: Option<String>, effort: Option<String>, tui: bool,
) -> Result<Option<(Option<String>, Option<String>)>> {
    let codex_chat = kind == "codex" && !tui;
    chat::models::check(kind, model.as_deref(), effort.as_deref())?;
    if !codex_chat {
        if let Some(m) = &model {
            args.extend(["--model".to_owned(), m.clone()]);
        }
        if let Some(e) = &effort {
            if kind != "claude" {
                return Err(Error::msg(format!("{kind} takes no effort at launch, so effort {e:?} is refused")));
            }
            args.extend(["--effort".to_owned(), e.clone()]);
        }
    }
    if tui {
        args.push("--tui".into());
    }
    Ok(if codex_chat && (model.is_some() || effort.is_some()) { Some((model, effort)) } else { None })
}
