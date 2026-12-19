//! `blaze journal-helper [folder]`: the checkout's journal helper, the driver of journal_wire
//! helper.rs's [`Helper`] (end-state.md D168 mechanism 4). It holds ONE journal stream of the
//! checkout open for its life (bstd `Dir::hold_changes`), so a command's ask (journal_ask.rs)
//! costs one socket round trip and one flush of a stream already in place: never a stream's
//! start, its history, its `HistoryDone` (tempo, binary c0340wave89: 159.1 to 160.8 ms on three
//! of twelve edits) or its end.
//!
//! **Its life** (rule 70: a helper has an expiry and holds only what the journal rebuilds):
//! the stream started and caught up, the core made with its first place issued behind a flush,
//! then the socket (`<HOME>/.blaze/journal/<16 hex of the checkout's key>.sock`, in a
//! folder made the user's alone: journal_wire/helper.rs `SOCKET_FOLDER`, `socket_path`) bound:
//! a command that connects finds a helper that can answer. Then, one connection at a time
//! (an ask is one flush; commands of one checkout seldom overlap, and one waiting is bounded
//! by its own `ASK_DEADLINE`): hello, the ask, the core's step (a flush when it says), the
//! answer with its names, the connection ended. Between asks, a tick a second takes what the
//! stream told and the core's expiry. It ends when the core says ([`Death`]: idle 30 min, held
//! 12 h, a blaze of another build asked, the checkout gone, the stream failed or dropped
//! changes): the socket closed, the stream ended, why printed.
//!
//! **Nothing starts it yet.** It is run by hand (`blaze journal-helper` in the checkout) until
//! the coordinator has run it on tempo: journal_ask.rs `HelperStart` has the one value `None`.
//!
//! **What it is told.** With the stream held, the helper seeds its source tree once, then
//! reconciles changes from the first flush before serving asks. Each later batch reads only its
//! reported paths and drains their source deltas. The checkout's own entry (`""`) is skipped.
//! The core keeps tool-directory names for the wire protocol, while the source tree excludes
//! `.git`, `.blaze` and `target`. Losing the names in a source subtree ends the helper, since
//! its source tree no longer has a complete differential. A named directory change ends it
//! too: the stream does not prove that it named every child of a moved directory.
//! Losing the whole checkout also ends
//! it, as [`Fault::RootChanged`], [`Fault::Overflowed`] or [`Fault::WatchFailed`].
//!
//! **Memory.** The core's tables are made once in a frame of their own (its `Config`: 64 Ki
//! names of 8 MiB at most, twice reserved); each connection's bytes live in a second frame
//! reset after it ([`Frame::scope`]). The live source tree holds checkout bytes and item digests.

use core::fmt;
use core::time::Duration;
use std::sync::Arc;

use blaze_own::Vec;
use blaze_proc_macro::script_sandbox::RootUnresolved;
use blaze_text::{Put, Show, Writes as _, adapt::PutDisplay as _};
use bstd::Stopped;
use bstd::args::Args;
use bstd::clock::{Clock, Instant};
use bstd::cx::Cx;
use bstd::entry::Status;
use bstd::fs::{
    Changes, Cursor, Dir, EntryKind, Fs, FsError, FsKind, HeldChanges, HomeError, JournalError,
    Lost, PrivateError, ReadOnly, ReadWrite, Stamp, WalkError, WalkLimits,
};
use bstd::host::{BuildId, build_id_in};
use bstd::local::Local;
use bstd::mem::{Bytes, Frame, MemError, Tag};
use bstd::net::{Conn, Listener, NetError, NetKind};
use bstd::out::Out;
use bstd::path::{Path, PathError};

use crate::CliError;
use crate::journal_ask::{Me, ReadFail, SocketFits, read_frame};
use crate::journal_wire::Nanos;
use crate::journal_wire::helper::{self, Ask, Helper, JournalAt};
use crate::journal_wire::since::{self, Answer, AskId, Death, Fault, SinceError, Step};
use crate::source_tree::{Lookup, LtHash, SourceError, SourceTree};

// A cursor's bytes fit a journal place, so `journal_at` never refuses one.
const _: () = assert!(Cursor::BYTES <= JournalAt::MOST);

/// The stream's start, to its history caught up: a fresh stream's history is empty, so this
/// waits for one delivery (the ~160 ms quantum at most, measured) with room.
const START_WAIT: Duration = Duration::from_secs(5);

/// One flush of the held stream: its cookie written and heard (0.3 to 12.2 ms measured on
/// tempo); past this the stream is taken as failed and the helper ends.
const FLUSH_WAIT: Duration = Duration::from_secs(2);

/// How long an accept waits before the helper takes what the stream told and ticks its expiry.
const TICK: Duration = Duration::from_secs(1);

/// One connection's reads and writes: a command gives up at `helper::ASK_DEADLINE` (50 ms);
/// a little more, so its hang-up is seen as one.
const CONN_WAIT: Duration = Duration::from_millis(100);

/// The socket closed and the stream ended, at the helper's end.
const END_WAIT: Duration = Duration::from_secs(2);

/// Flushes one call of the core may ask in a row (each completes the last): past this the core
/// is in a loop, a bug said as one (rule 18).
const FLUSHES_MOST: u32 = 4;

/// Bound the initial checkout walk. Journal batches use only the names reported by the stream.
const SOURCE_WALK: WalkLimits = WalkLimits { folders: 65_536, entries: 1_048_576, depth: 128 };

/// Why the helper could not start, or stopped other than by its core's word.
#[derive(Debug)]
pub(crate) enum HelperError {
    Usage,
    /// The checkout's root has no absolute path (engine_script_reads.rs `Served::at_edge`).
    Root(RootUnresolved),
    /// The socket's folder is not the user's alone: nothing is bound in it.
    Folder(PrivateError),
    Memory(MemError),
    /// The stream did not start (Linux keeps no journal yet: `NoJournal`).
    Stream(JournalError),
    /// The socket's path does not fit a socket's address under this home (journal_ask.rs
    /// `SocketFits`): checked from the home's text before the stream starts.
    SocketTooLong(SocketFits),
    /// Its own executable could not be looked at, at its start ([`OwnExe::open`]).
    OwnExe {
        exe: Arc<str>,
        why: OwnExeWhy,
    },
    /// The socket was not bound: another helper answers there.
    Listen(NetError),
    Accept(NetError),
    /// The core refused a call: the driver's bug.
    Core(SinceError),
    /// The core asked flushes in a loop, or gave no answer to an ask it took.
    Loop {
        asks: u64,
    },
    SourceWalk(Arc<str>),
    SourceEdit {
        path: Arc<str>,
        error: SourceError,
    },
    SourceSubtree {
        path: Arc<str>,
    },
}

impl fmt::Display for HelperError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let at = "journal_helper.rs";
        match self {
            HelperError::Usage => {
                f.write_str("`blaze journal-helper` takes one folder, the checkout's, or none")
            }
            HelperError::Root(error) => {
                write!(f, "the journal helper: the checkout's root: {error} ({at})")
            }
            HelperError::Folder(error) => write!(
                f,
                "the journal helper: its socket's folder, the home's {}/{}: {error} ({at})",
                crate::store::HOME_FOLDER,
                helper::SOCKET_FOLDER
            ),
            HelperError::Memory(error) => {
                write!(f, "the journal helper: its frames: {error} ({at})")
            }
            HelperError::Stream(error) => write!(
                f,
                "the journal helper: the checkout's stream did not start: {error} ({at}; bstd `Dir::hold_changes`)"
            ),
            HelperError::SocketTooLong(fits) => {
                write!(f, "the journal helper: {fits}: nothing bound ({at})")
            }
            HelperError::OwnExe { exe, why } => write!(
                f,
                "the journal helper: its own executable {exe}, watched for a replacement: {why} ({at} `OwnExe::open`)"
            ),
            HelperError::Listen(error) => write!(
                f,
                "the journal helper: its socket in the home's {}/{} not bound (another helper answers there): {error} ({at})",
                crate::store::HOME_FOLDER,
                helper::SOCKET_FOLDER
            ),
            HelperError::Accept(error) => {
                write!(f, "the journal helper: accepting an ask: {error} ({at})")
            }
            HelperError::Core(error) => write!(
                f,
                "the journal helper: its core refused a call, the driver's bug: {error} ({at}; journal_wire/helper.rs)"
            ),
            HelperError::Loop { asks } => write!(
                f,
                "the journal helper: after {asks} ask(s), its core asked flushes past {FLUSHES_MOST} in a row or kept an answer: the driver's bug ({at})"
            ),
            HelperError::SourceWalk(error) => {
                write!(f, "the journal helper: seeding the checkout source tree: {error} ({at})")
            }
            HelperError::SourceEdit { path, error } => write!(
                f,
                "the journal helper: updating the checkout source tree at {path}: {error} ({at})"
            ),
            HelperError::SourceSubtree { path } => write!(
                f,
                "the journal helper: a directory changed at {path}; its children's changes are not proven complete, so the source overlay stopped ({at})"
            ),
        }
    }
}

/// `blaze journal-helper [folder]`: the helper of the checkout at `folder` (or here), until its
/// core ends it.
#[expect(
    clippy::too_many_arguments,
    reason = "the journal helper's edge: each argument one specific capability"
)]
pub(crate) fn run(
    cx: &Cx,
    fs: &bstd::fs::Fs,
    clock: &Clock,
    host: &bstd::host::Host,
    rng: &mut bstd::rng::Rng,
    env: Option<&bstd::env::Env>,
    args: &Args,
    out: &Out,
    heap: &'static blaze_own::Heap,
) -> Result<Status, CliError> {
    let mut dir = None;
    for word in args.each().skip(2) {
        match word {
            _ if word.starts_with('-') || dir.is_some() => return Err(HelperError::Usage.into()),
            folder => dir = Some(folder),
        }
    }
    let frame = cx.frame();
    // The checkout as `check` resolves it (engine_check.rs `edge`): the workspace's root, and
    // its absolute path by the one realpath; the key a command computes from the same call.
    let checkout = crate::checkout::checkout(dir, frame)?;
    let located = crate::run_package::locate(cx, fs, &checkout, frame)?;
    let build = host.build_id()?;
    let served = crate::engine_script_reads::Served::at_edge(cx.is_simulated(), located.at, frame)
        .map_err(HelperError::Root)?;
    // `BLAZE_HOME` / `HOME` as the program's start read it (rule 75): the socket is under blaze's
    // root, as a command's ask reaches it (journal_ask.rs `Me::of`, engine_check.rs).
    let home_root = crate::home::HomeRoot::from_env(env)?;
    let home = crate::store::Home::of(cx, fs, home_root)?;
    let me = Me::of(&build, served.root_text(), home_root, frame);
    let socket_text = core::str::from_utf8(&me.socket_path).unwrap_or("");
    if let SocketFits::TooLong { .. } = me.socket {
        // The whole path named on its own line: the error says the counts and the limit.
        let full_socket = home_root.map(|root| root.format_subpath(socket_text, frame));
        out.line(
            cx,
            format_args!(
                "journal helper: {} cannot be a socket's path",
                full_socket.as_ref().map_or(socket_text, |s| s.as_str()),
            ),
        )?;
        return Err(HelperError::SocketTooLong(me.socket).into());
    }
    // Its own executable, looked at on each tick: a replaced build ends it.
    let exe = host.exe()?;
    let mut own = OwnExe::open(cx, fs, &exe, build)
        .map_err(|why| HelperError::OwnExe { exe: Arc::clone(&exe), why })?;
    // A new instance per start: a place another helper issued is refused by it (since.rs
    // `CannotVouch::OtherInstance`).
    let instance = rng.next_u64();
    let paths = (Path::new(helper::SOCKET_FOLDER)?, me.socket_beneath_home()?);
    let death = serve(
        cx,
        &located.root,
        home.dir(),
        clock,
        me,
        instance,
        (&paths.0, &paths.1),
        &mut own,
        out,
        heap,
    )?;
    out.line(cx, format_args!("journal helper: ended: {death}"))?;
    Ok(Status::OK)
}

/// The helper's life, from its stream's start to its core's [`Death`]: the stream of the
/// checkout at `root`, the socket in blaze's folder in the home, `home`.
fn serve(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    home: &Dir<ReadWrite>,
    clock: &Clock,
    me: Me,
    instance: u64,
    (folder, socket): (&Path, &Path),
    own: &mut OwnExe,
    out: &Out,
    heap: &'static blaze_own::Heap,
) -> Result<Death, CliError> {
    let cx = cx.span("journal helper: its life");
    let born = clock.now();
    // The folder is checked (made, or found the user's alone) before anything is bound in it;
    // the socket is bound through blaze's folder in the home, beneath it.
    let _folder = home.make_private(&cx, folder).map_err(HelperError::Folder)?;
    let tables = Frame::new(Tag::Other).map_err(HelperError::Memory)?;
    let mut conns = Frame::new(Tag::Other).map_err(HelperError::Memory)?;
    let mut core = Helper::new_in(
        since::Config::new(),
        me.version,
        me.checkout,
        instance,
        nanos(clock, born),
        &tables,
    )
    .map_err(HelperError::Core)?;
    let root_ro = root.read_only();
    let mut held =
        root_ro.hold_changes(&cx.until(clock.after(START_WAIT))).map_err(HelperError::Stream)?;
    // The core is made with its first flush out (helper.rs `Helper::new_in`).
    // Open the stream before seeding, so the first flush reconciles edits made during the walk.
    let lived = match Driver::new(&cx, root, &mut held, clock, born, heap) {
        Ok(mut driver) => {
            serve_driver(&cx, home, socket, &mut driver, &mut core, &mut conns, instance, own, out)
        }
        Err(error) => Err(error),
    };
    let ended = {
        let cx = cx.span("journal helper: its stream ended");
        held.end(&cx.until(clock.after(END_WAIT)))
    };
    let death = lived?;
    if let Err(error) = ended {
        out.line(&cx, format_args!("journal helper: ending the stream: {error}"))?;
    }
    Ok(death)
}

/// Reconcile the initial workspace with the journal before binding the socket.
fn serve_driver(
    cx: &Cx,
    home: &Dir<ReadWrite>,
    socket: &Path,
    driver: &mut Driver<'_, '_>,
    core: &mut Helper<&Frame>,
    conns: &mut Frame,
    instance: u64,
    own: &mut OwnExe,
    out: &Out,
) -> Result<Death, CliError> {
    match driver.steps(cx, core, Step { flush: true, exit: None }) {
        Ok(Some(death)) => Ok(death),
        Err(error) => Err(error),
        Ok(None) => match Local::beneath(home).listen(cx, socket) {
            Err(error) => Err(HelperError::Listen(error).into()),
            Ok(mut listener) => {
                // The listener is linear: its life is one call that returns, and it is closed
                // after, whatever that call returned.
                let lived = live(cx, &mut listener, driver, core, conns, instance, own, out);
                let closed = {
                    let cx = cx.span("journal helper: its socket closed");
                    listener.close(&cx.until(driver.clock.after(END_WAIT)))
                };
                // The close's refusal is said, and the saying's own failure returned, only after
                // the life's result is had: a `?` here dropped `lived` (its must-handle error).
                // A life that failed is the error returned; the output's then is not.
                let said = match closed {
                    Ok(()) => Ok(()),
                    Err(error) => out.line(
                        cx,
                        format_args!(
                            "journal helper: closing the home's {}/{}: {error}",
                            crate::store::HOME_FOLDER,
                            socket.as_str()
                        ),
                    ),
                };
                match lived {
                    Err(error) => Err(error),
                    Ok(death) => {
                        said?;
                        Ok(death)
                    }
                }
            }
        },
    }
}

/// The helper's life on its bound socket, to its core's [`Death`]: each turn, what the stream
/// told and the expiry, then one accept (a tick a second) and its ask answered. A connection is
/// open only between its accept and its `finish`, with nothing between that can return.
fn live(
    cx: &Cx,
    listener: &mut Listener,
    driver: &mut Driver<'_, '_>,
    core: &mut Helper<&Frame>,
    conns: &mut Frame,
    instance: u64,
    own: &mut OwnExe,
    out: &Out,
) -> Result<Death, CliError> {
    out.line(
        cx,
        format_args!(
            "journal helper: answering in the home's {}/{} (instance {instance:016x})",
            crate::store::HOME_FOLDER,
            helper::SOCKET_FOLDER
        ),
    )?;
    let tick_ns = as_ns(TICK);
    let mut last_exe_check_ns = 0u64;
    loop {
        let told = driver.take(cx, core)?;
        if let Some(death) = driver.steps(cx, core, told)? {
            return Ok(death);
        }
        let now = driver.now();
        let ticked = core.tick(now).map_err(HelperError::Core)?;
        if let Some(death) = driver.steps(cx, core, ticked)? {
            return Ok(death);
        }
        // Its own executable, checked at most once per tick (1 s) so rapid back-to-back asks
        // avoid redundant `stat` syscalls while a replaced build still ends promptly (`Death::Replaced`).
        if now.0.saturating_sub(last_exe_check_ns) >= tick_ns {
            last_exe_check_ns = now.0;
            if let Some(change) = conns.scope(|frame| own.look(cx, frame)) {
                out.line(cx, format_args!("journal helper: its executable {change}"))?;
                let replaced = core.binary_replaced().map_err(HelperError::Core)?;
                if let Some(death) = driver.steps(cx, core, replaced)? {
                    return Ok(death);
                }
            }
        }
        let accepted = {
            let cx = cx.span("journal helper: waiting for an ask (a tick a second)");
            listener.accept(&cx.until(driver.clock.after(TICK)))
        };
        let conn = match accepted {
            Ok(conn) => conn,
            // The tick's own deadline: no ask this second. Only that: a stall, a cancel or an
            // arena out of room ends the helper (rule 3). `continue` on any `Stopped` could
            // turn a stall or an arena out of room (each returned before the tick's second is
            // up) into a loop with no wait in it, a tick's work again and again until the idle
            // expiry 30 minutes later (rule 18); a cancel ended at the next turn's take, said
            // as the stream failing, which it had not. A connection refused by its
            // peer's uid never comes here: every driver's accept skips it (blaze-core net.rs
            // `peer_is`).
            Err(error) if matches!(error.kind, NetKind::Stopped(Stopped::Deadline { .. })) => {
                continue;
            }
            Err(error) => return Err(HelperError::Accept(error).into()),
        };
        driver.asks += 1;
        let id = AskId(driver.asks);
        let began = driver.clock.now();
        let answered = conns.scope(|frame| driver.answer(cx, core, &conn, id, frame));
        let finished = conn.finish(&cx.until(driver.clock.after(CONN_WAIT)));
        let took = driver.clock.now().since(began).map_or(0, as_ns);
        let Answered { said, death } = answered?;
        let flush_ms = crate::metric(driver.last_flush_ns) / 1e6;
        let overlay = OverlayStatus { driver, current: death.is_none() };
        out.line_with(cx, |line| {
            line.str("journal helper: ask ").int(id.0).str(": ").put_display(&said);
            match &finished {
                Ok(()) => line.str("; ").float_fixed(crate::metric(took) / 1e6, 2)
                    .str(" ms (its flush ").float_fixed(flush_ms, 2).str(" ms); "),
                Err(error) => line.str("; its hang-up failed: ").put_display(error).str("; "),
            }
            .show(&overlay)
        })?;
        if let Some(death) = death {
            return Ok(death);
        }
    }
}

/// What one connection came to.
struct Answered {
    said: Said,
    death: Option<Death>,
}

/// One connection's line: what was answered, or how the connection failed.
enum Said {
    Answered {
        vouched: bool,
        names: usize,
    },
    Failed(ConnFault),
    /// The core gave the answer, but the frame did not reach the command.
    Unsent {
        vouched: bool,
        error: NetError,
    },
}

enum ConnFault {
    Hello(NetError),
    Ask(ReadFail),
    AskForm(helper::WireError),
    Encode(helper::WireError),
}

impl fmt::Display for Said {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let kind = |vouched: bool| if vouched { "vouched" } else { "did not vouch" };
        match self {
            Said::Answered { vouched, names } => write!(f, "{}, {names} name(s)", kind(*vouched)),
            Said::Failed(ConnFault::Encode(error)) => write!(f, "cannot encode outgoing frame: {error}"),
            Said::Failed(ConnFault::Hello(error)) => write!(f, "its hello not sent: {error}"),
            Said::Failed(ConnFault::Ask(error)) => write!(f, "its ask not read: {error}"),
            Said::Failed(ConnFault::AskForm(error)) => write!(f, "its ask did not parse: {error}"),
            Said::Unsent { vouched, error } => {
                write!(f, "{}, but its answer was not sent: {error}", kind(*vouched))
            }
        }
    }
}

struct OverlayStatus<'a, 'h, 'd> {
    driver: &'a Driver<'h, 'd>,
    current: bool,
}

impl Show for OverlayStatus<'_, '_, '_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        if !self.current {
            out.put_str("source overlay stopped");
            return;
        }
        let driver = self.driver;
        out.str("LtHash ").hex_bytes(&driver.last_lthash.checksum()[..4])
            .str(", ").int(driver.overlay_delta_hits)
            .str(" overlay delta hit(s), ").int(driver.last_delta_files)
            .str(" file delta(s), ").int(driver.last_delta_items)
            .str(" item delta(s)");
    }
}

/// The driver's state beside the core: the stream, clock, and live checkout.
struct Driver<'h, 'd> {
    held: &'h mut HeldChanges<'d, ReadOnly>,
    root: &'h Dir<ReadWrite>,
    clock: &'h Clock,
    born: Instant,
    asks: u64,
    /// The last flush's time, for the ask's line.
    last_flush_ns: u64,
    source_tree: Arc<SourceTree>,
    source_scratch: Frame,
    last_lthash: LtHash,
    last_delta_files: usize,
    last_delta_items: usize,
    overlay_delta_hits: u64,
}

impl<'h, 'd> Driver<'h, 'd> {
    fn new(
        cx: &Cx,
        root: &'h Dir<ReadWrite>,
        held: &'h mut HeldChanges<'d, ReadOnly>,
        clock: &'h Clock,
        born: Instant,
        heap: &'static blaze_own::Heap,
    ) -> Result<Self, CliError> {
        let mut source_scratch = Frame::new(Tag::Other).map_err(HelperError::Memory)?;
        let source_tree = SourceTree::new_virtual(heap);
        source_scratch.scope(|frame| {
            let mut bytes = Bytes::new_in(frame, "the journal helper's source file");
            root.walk(cx, None, SOURCE_WALK, frame, |entries, enter| -> Result<(), CliError> {
                for (idx, (name, kind)) in entries.iter().enumerate() {
                    if entries.folder().is_none() && !source_path(name) {
                        continue;
                    }
                    match kind {
                        EntryKind::Dir => enter.enter(idx),
                        EntryKind::File | EntryKind::Unknown => {
                            let path = entries.path(idx)?;
                            read_source_file(cx, root, &source_tree, &path, &mut bytes)?;
                        }
                        EntryKind::Gone | EntryKind::Link | EntryKind::Other => {}
                    }
                }
                Ok(())
            })
            .map_err(|error| match error {
                WalkError::Visit(error) => error,
                other => HelperError::SourceWalk(Arc::from(std::format!("{other}"))).into(),
            })
        })?;
        source_tree.drain_deltas(|_| {});
        let last_lthash = source_tree.workspace_lthash();
        Ok(Self {
            held,
            root,
            clock,
            born,
            asks: 0,
            last_flush_ns: 0,
            source_tree: Arc::new(source_tree),
            source_scratch,
            last_lthash,
            last_delta_files: 0,
            last_delta_items: 0,
            overlay_delta_hits: 0,
        })
    }

    /// The core's time: since the helper's start.
    fn now(&self) -> Nanos {
        nanos(self.clock, self.born)
    }

    /// What the stream told since the last take, told to the core; a failed take ends it.
    fn take(&mut self, cx: &Cx, core: &mut Helper<&Frame>) -> Result<Step, CliError> {
        let cx = cx.span("journal helper: what the stream told, taken");
        match self.held.take(&cx) {
            Ok(changes) => self.heard(&cx, core, &changes),
            Err(_) => Ok(core.failed(Fault::WatchFailed).map_err(HelperError::Core)?),
        }
    }

    /// The core's `step` carried out: a flush while it asks one (each completed with what it
    /// told and its journal place), and its death when it says.
    fn steps(
        &mut self,
        cx: &Cx,
        core: &mut Helper<&Frame>,
        step: Step,
    ) -> Result<Option<Death>, CliError> {
        let mut step = step;
        for _ in 0..FLUSHES_MOST {
            if let Some(death) = step.exit {
                return Ok(Some(death));
            }
            if !step.flush {
                return Ok(None);
            }
            step = self.flush(cx, core)?;
        }
        Err(HelperError::Loop { asks: self.asks }.into())
    }

    /// One flush of the held stream: what came before its cookie heard, then the place.
    fn flush(&mut self, cx: &Cx, core: &mut Helper<&Frame>) -> Result<Step, CliError> {
        let began = self.clock.now();
        let flushed = self.held.flush(&cx.until(self.clock.after(FLUSH_WAIT)));
        self.last_flush_ns = self.clock.now().since(began).map_or(0, as_ns);
        let changes = match flushed {
            Ok(changes) => changes,
            // No barrier, no place: nothing can be vouched for from here (rule 3).
            Err(_) => return Ok(core.failed(Fault::WatchFailed).map_err(HelperError::Core)?),
        };
        let step = self.heard(cx, core, &changes)?;
        if step.exit.is_some() {
            return Ok(step);
        }
        let journal = JournalAt::of(&self.held.cursor().to_bytes())
            .ok_or_else(|| CliError::Text { what: "journal cursor exceeds the helper wire limit" })?;
        let placed = core.flushed(journal).map_err(HelperError::Core)?;
        Ok(Step { flush: step.flush || placed.flush, exit: placed.exit })
    }

    /// Apply only the journal's named edits, with no subtree listing or reread of the baseline.
    fn apply_journal_changes(&mut self, cx: &Cx, changes: &Changes) -> Result<(), CliError> {
        let root = self.root;
        let tree = &self.source_tree;
        self.source_scratch.scope(|frame| -> Result<(), CliError> {
            let mut bytes = Bytes::new_in(frame, "the journal helper's source file");
            for name in changes.files().filter(|name| source_path(name)) {
                let path = Path::new(name)?;
                let kind = root.look(cx, &path)?.look.kind;
                // FSEvents can name a directory rename without naming its children. The
                // previous tree detects a removed/replaced directory; the look detects a
                // new one. Neither is a single-file edit we can safely reconcile here.
                if matches!(tree.stat(name), Lookup::Hit(Some(meta)) if meta.dir)
                {
                    return Err(HelperError::SourceSubtree { path: Arc::from(name) }.into());
                }
                match kind {
                    EntryKind::File | EntryKind::Unknown => {
                        read_source_file(cx, root, tree, &path, &mut bytes)?
                    }
                    EntryKind::Gone | EntryKind::Link | EntryKind::Other => {
                        delete_source_file(tree, &path)?
                    }
                    EntryKind::Dir => return Err(HelperError::SourceSubtree { path: Arc::from(name) }.into()),
                }
            }
            Ok(())
        })?;
        let mut items = 0;
        self.last_delta_files = tree.drain_deltas(|file| items += file.items.len());
        self.last_delta_items = items;
        self.overlay_delta_hits += bstd::int::Cast::<usize, u64>::widen(self.last_delta_files);
        self.last_lthash = tree.workspace_lthash();
        Ok(())
    }

    /// Tell the core the names only after the live source state has consumed the same batch.
    fn heard(
        &mut self,
        cx: &Cx,
        core: &mut Helper<&Frame>,
        changes: &Changes,
    ) -> Result<Step, CliError> {
        if let Some((_, whole)) = changes.lost().find(|(name, _)| name.is_empty()) {
            let step = match whole {
                Lost::RootChanged => core.checkout_gone(),
                Lost::Dropped | Lost::Rescan | Lost::Unnamed => core.failed(Fault::Overflowed),
                Lost::Reset | Lost::Truncated | Lost::NoJournal => core.failed(Fault::WatchFailed),
            };
            return Ok(step.map_err(HelperError::Core)?);
        }
        if changes.lost().any(|(name, _)| source_path(name)) {
            return Ok(core.failed(Fault::Overflowed).map_err(HelperError::Core)?);
        }
        self.apply_journal_changes(cx, changes)?;
        let names = changes.files().filter(|name| !name.is_empty());
        let subtrees = changes.lost().map(|(name, _)| name).filter(|name| !name.is_empty());
        Ok(core.heard(names.chain(subtrees), false).map_err(HelperError::Core)?)
    }

    /// One connection: hello, the ask, the core's steps, the answer. A connection's failure is
    /// its line, never the helper's end; the core's and the stream's are.
    fn answer(
        &mut self,
        cx: &Cx,
        core: &mut Helper<&Frame>,
        conn: &Conn,
        id: AskId,
        frame: &Frame,
    ) -> Result<Answered, CliError> {
        let cx = cx.span("journal helper: one ask (hello, the ask read, a flush, the answer)");
        let net = cx.until(self.clock.after(CONN_WAIT));
        let mut bytes = Vec::new_in(frame);
        if let Err(error) = core.hello().encode(&mut bytes) {
            return Ok(Answered { said: Said::Failed(ConnFault::Encode(error)), death: None });
        }
        if let Err(error) = conn.send_all(&net, &bytes) {
            return Ok(Answered { said: Said::Failed(ConnFault::Hello(error)), death: None });
        }
        let mut buf = Bytes::new_in(frame, "the journal helper's ask");
        let ask = match read_frame(&net, conn, &mut buf) {
            Ok(body) => match Ask::decode(body) {
                Ok(ask) => ask,
                Err(error) => {
                    return Ok(Answered {
                        said: Said::Failed(ConnFault::AskForm(error)),
                        death: None,
                    });
                }
            },
            Err(error) => {
                return Ok(Answered { said: Said::Failed(ConnFault::Ask(error)), death: None });
            }
        };
        let step = core.asked(id, &ask, nanos(self.clock, self.born)).map_err(HelperError::Core)?;
        let death = self.steps(&cx, core, step)?;
        // One connection at a time: the answer taken is this ask's (any other is a bug).
        let mut answer = None;
        while let Some((of, told)) = core.take_answer() {
            if of != id {
                return Err(HelperError::Loop { asks: self.asks }.into());
            }
            answer = Some(told);
        }
        let Some(answer) = answer else {
            return Err(HelperError::Loop { asks: self.asks }.into());
        };
        let mut names = blaze_build_script::guarded::GuardedVec::new_in(blaze_own::Alloc::of(frame));
        let vouched = match answer {
            Answer::Vouched { since, .. } => {
                names.extend_from_iter(core.names_since(since));
                names.sort_unstable();
                names.dedup();
                true
            }
            Answer::CannotVouch { .. } => false,
        };
        bytes.clear();
        if let Err(error) = helper::encode_answer(&mut bytes, answer, core.journal(), &names) {
            return Ok(Answered { said: Said::Failed(ConnFault::Encode(error)), death });
        }
        let said = match conn.send_all(&net, &bytes) {
            Ok(()) => Said::Answered { vouched, names: names.len() },
            Err(error) => Said::Unsent { vouched, error },
        };
        Ok(Answered { said, death })
    }
}

fn source_path(path: &str) -> bool {
    !matches!(path.split('/').next().unwrap_or(""), "" | ".git" | ".blaze" | "target")
}

fn read_source_file(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    tree: &SourceTree,
    path: &Path,
    bytes: &mut Bytes<'_>,
) -> Result<(), CliError> {
    bytes.clear();
    match root.read_all_confined(cx, path, bytes) {
        Ok(_) => {
            tree.apply_workspace_edit(path.as_str(), bytes.as_slice(), None).map_err(|error| {
                HelperError::SourceEdit { path: Arc::from(path.as_str()), error }
            })?;
            Ok(())
        }
        Err(error)
            if matches!(
                error.kind,
                FsKind::NotFound | FsKind::NotADirectory | FsKind::IsADirectory
            ) =>
        {
            delete_source_file(tree, path)
        }
        Err(error) => Err(error.into()),
    }
}

fn delete_source_file(tree: &SourceTree, path: &Path) -> Result<(), CliError> {
    tree.try_mark_deleted(path.as_str())
        .map_err(|error| HelperError::SourceEdit { path: Arc::from(path.as_str()), error }.into())
}

/// The helper's own executable, looked at on each tick (rule 70: a helper outlives no install
/// of its build; journal_wire/helper.rs `binary_replaced`, its plant `SurvivesReplace`). Each
/// tick takes the file's stamp (inode, device, times, length: one `stat` of one name, about a
/// microsecond); only a moved stamp reads the file's head for its linker id (bstd
/// `build_id_in`, the first [`crate::roster::EXE_HEAD`] bytes, as the roster reads them). The
/// same build at a new inode (reinstalled whole) is no replacement: the stamp is kept and the
/// helper goes on. A file gone, of another build, or one whose id cannot be read, is: the
/// command of the new build is refused by this helper's hello anyway (`OtherVersion`), so the
/// tick only frees the checkout's stream and socket a second after the install, not an ask
/// later.
pub(crate) struct OwnExe {
    folder: Dir<ReadWrite>,
    leaf: Path,
    build: BuildId,
    stamp: Stamp,
}

/// Why its executable could not be looked at, at the helper's start.
#[derive(Debug)]
pub(crate) enum OwnExeWhy {
    /// The host named a path that is not absolute, or one directly in `/`.
    NotAPath,
    Path(PathError),
    Home(HomeError),
    Fs(FsError),
    /// No file at the path this process was started from.
    Gone,
}

impl fmt::Display for OwnExeWhy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            OwnExeWhy::NotAPath => f.write_str("not an absolute path to a file in a folder"),
            OwnExeWhy::Path(error) => write!(f, "{error}"),
            OwnExeWhy::Home(error) => write!(f, "its folder: {error}"),
            OwnExeWhy::Fs(error) => write!(f, "{error}"),
            OwnExeWhy::Gone => f.write_str("no file there"),
        }
    }
}

/// Why the executable at its path is no longer the build this helper runs.
pub(crate) enum ExeChange {
    Gone,
    OtherBuild {
        now: BuildId,
    },
    /// A file whose head carries no linker id this reader knows.
    NoBuildId,
    Unreadable(FsError),
}

impl fmt::Display for ExeChange {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ExeChange::Gone => f.write_str("is gone from its path: the helper ends"),
            ExeChange::OtherBuild { now } => {
                write!(f, "is another build now ({now:?}): the helper ends")
            }
            ExeChange::NoBuildId => {
                f.write_str("carries no linker id it can read now: the helper ends")
            }
            ExeChange::Unreadable(error) => {
                write!(f, "could not be read: {error}: the helper ends")
            }
        }
    }
}

/// What one look found (sans-IO: [`look_at`]).
#[derive(PartialEq, Eq, Debug)]
pub(crate) enum Looked {
    /// Its stamp is the one kept.
    Same,
    /// Its stamp moved, its build did not: the new stamp is kept.
    Moved(Stamp),
    /// It is no longer this build.
    Replaced,
}

/// A planted bug for [`look_at`]'s test: a moved stamp taken as the same file.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum LookPlant {
    None,
    StampOnly,
}

/// The decision of one look: `was` the stamp kept, `now` the file's stamp (`None`: no file),
/// `read` its head's build id, called only when the stamp moved.
pub(crate) fn look_at<E>(
    own: BuildId,
    was: Stamp,
    now: Option<Stamp>,
    read: impl FnOnce() -> Result<Option<BuildId>, E>,
    plant: LookPlant,
) -> (Looked, Option<Result<Option<BuildId>, E>>) {
    let Some(now) = now else { return (Looked::Replaced, None) };
    if now == was || plant == LookPlant::StampOnly {
        return (Looked::Same, None);
    }
    let read = read();
    let looked = match &read {
        Ok(Some(id)) if *id == own => Looked::Moved(now),
        Ok(_) | Err(_) => Looked::Replaced,
    };
    (looked, Some(read))
}

impl OwnExe {
    /// The executable at `exe` (absolute, from `Host::exe`), this process's build `build`:
    /// its folder opened as a second tree (`Fs::home`, as the roster does) and its stamp taken.
    pub(crate) fn open(cx: &Cx, fs: &Fs, exe: &str, build: BuildId) -> Result<OwnExe, OwnExeWhy> {
        let (folder, leaf) = exe
            .strip_prefix('/')
            .and_then(|rest| rest.rsplit_once('/'))
            .ok_or(OwnExeWhy::NotAPath)?;
        let folder = Path::new(folder).map_err(OwnExeWhy::Path)?;
        let leaf = Path::new(leaf).map_err(OwnExeWhy::Path)?;
        let folder = fs.home(cx, "/", &folder).map_err(OwnExeWhy::Home)?;
        let stamp = folder.stat(cx, &leaf).map_err(OwnExeWhy::Fs)?.ok_or(OwnExeWhy::Gone)?.stamp;
        Ok(OwnExe { folder, leaf, build, stamp })
    }

    /// One look ([`look_at`]): `None` while it is this build (a moved stamp kept), else why not.
    pub(crate) fn look(&mut self, cx: &Cx, frame: &Frame) -> Option<ExeChange> {
        let cx = cx.span("journal helper: its own executable looked at (a stat; its head read when the stat moved)");
        let now = match self.folder.stat(&cx, &self.leaf) {
            Ok(meta) => meta.map(|meta| meta.stamp),
            Err(error) => return Some(ExeChange::Unreadable(error)),
        };
        let read = || -> Result<Option<BuildId>, FsError> {
            let file = self.folder.open_read(&cx, &self.leaf)?;
            let mut head = Bytes::new_in(frame, "the journal helper's executable's head");
            file.read_at(&cx, 0, crate::roster::EXE_HEAD, &mut head)?;
            Ok(build_id_in(head.as_slice()))
        };
        match look_at(self.build, self.stamp, now, read, LookPlant::None) {
            (Looked::Same, _) => None,
            (Looked::Moved(stamp), _) => {
                self.stamp = stamp;
                None
            }
            (Looked::Replaced, None) => Some(ExeChange::Gone),
            (Looked::Replaced, Some(Ok(Some(now)))) => Some(ExeChange::OtherBuild { now }),
            (Looked::Replaced, Some(Ok(None))) => Some(ExeChange::NoBuildId),
            (Looked::Replaced, Some(Err(error))) => Some(ExeChange::Unreadable(error)),
        }
    }
}

fn nanos(clock: &Clock, born: Instant) -> Nanos {
    Nanos(clock.now().since(born).map_or(0, as_ns))
}

fn as_ns(took: Duration) -> u64 {
    u64::try_from(took.as_nanos()).unwrap_or(u64::MAX)
}

#[cfg(test)]
#[path = "tests/journal_helper_tests.rs"]
mod tests;
