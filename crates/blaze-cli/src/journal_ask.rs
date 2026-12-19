//! The command's side of the checkout's journal helper (end-state.md D168 mechanism 4; the
//! helper is journal_helper.rs, its session and wire journal_wire/helper.rs): the two
//! instantiations of journal_sweep.rs's [`ChangedSince`] seam that ask it, beside `Replay`.
//!
//! **Why a helper.** A replay makes, replays, flushes and stops a stream per command, and the
//! stream's own setup is the cost, not the changes: tempo, twelve edits in a row on binary
//! c0340wave89 (one path per stream, the cookie under the checkout), "journal replayed" 14.5 to
//! 176.4 ms, three of twelve paying "HistoryDone 159.1 / 160.1 / 160.8 ms" with places 2.6 s
//! old while a 196 s old place was fast, and "cookie heard" 0.3 to 3.6 ms or 10.5 to 12.2 ms (7
//! of 13 pay about 11 ms). Neither the paths, the volume nor the place's age decides it: it is
//! fseventsd's own delivery. A stream held open across commands pays neither its start nor its
//! history; what a command pays is one socket round trip and the helper's barrier (one flush of
//! a stream already in place). The row's target: the whole `journal` phase in well under 1 ms
//! plus that barrier, which the `sweep:` line prints ([`HelperRow`]).
//!
//! **The strategies** (rule 78: one seam, each a complete answer):
//!
//! - [`Asked`]: ask the helper; vouched, the unit's names are its names and the places saved
//!   are its pair (its place, and the journal's place of the flush that issued it). Not vouched
//!   (no socket, a stale one, another checkout or build, a deadline, a frame that does not
//!   parse, a folder not the user's alone, or the helper's own `CannotVouch`): the journal is
//!   replayed from the place kept beside the helper's, and the line says why.
//! - [`Both`] (shipped until the switch): ask the helper FIRST, then replay, mark by the union
//!   of the two (so a wrong helper costs stats, never a stale answer), save the helper's pair,
//!   and print where the two differ ([`differ`]): the acceptance on tempo is twelve edits with
//!   both counts 0 on every one.
//!
//! **Why the order and the pair are sound.** A place saved is sound when every row this request
//! reads is read after it: then a write after it is named by the next replay from it (or by the
//! helper's names since the paired place). The ask and the replay both come before any file of
//! the checkout is read, so either's place is sound to save; the helper's place is saved only
//! with ITS journal place (journal_wire/helper.rs `AskAnswer`), never with the replay's end, so a
//! later replay from the journal place and the helper's names from its place answer the same
//! question. Under `Both` the ask comes first, so the replay ends after the helper's journal
//! place, and the union covers every write from the stored place to the place saved.
//!
//! **No helper is started here.** [`HelperStart`] has one value, `None`, until the coordinator
//! has run a helper by hand (`blaze journal-helper`, journal_helper.rs) on tempo: an ask that
//! finds none prints that one would be started, and replays.
//!
//! **What `Both` cannot tell apart.** A write made between the helper's barrier and the
//! replay's (a few ms, the command's own window) is the replay's alone: an only-replay name in
//! that window is not a helper's miss. Its names are printed, so a reader can tell.

use core::time::Duration;

use blaze_build_script::guarded::GuardedVec;
use blaze_own::Vec;
use bstd::clock::{Clock, Instant};
use bstd::cx::Cx;
use bstd::fs::{Cursor, Dir, FsError, PrivateError, ReadWrite};
use bstd::local::Local;
use bstd::mem::{Bytes, Frame};
use bstd::net::{Conn, NetError, NetKind};
use bstd::path::Path;

use crate::CliError;
use crate::home::HomeRoot;
use crate::journal_sweep::{ChangedSince, HELPER_PLACE, HelperRow, JOURNAL_WAIT, Said, Stored, Taken};
use crate::journal_wire::Nanos;
use crate::journal_wire::helper::{self, AskAnswer, AskNext, AskStep, Asking, CheckoutKey, Hello, JournalAt, NotAsked, Version, WireError};
use crate::journal_wire::since::{self, Place};

// The stored form keeps a helper's place in journal_sweep.rs's bytes: one size.
const _: () = assert!(HELPER_PLACE == Place::BYTES);

/// The digest's domain of a [`CheckoutKey`].
const CHECKOUT_DOMAIN: &str = "blaze-cli journal helper checkout 1";

/// Most bytes one receive asks for: a frame's head and a small answer in one.
const RECV_MOST: usize = 16 << 10;

/// Steps of one ask at most: connect, hello, ask, answer.
const STEPS_MOST: u32 = 8;

/// How long a connection's hang-up is waited for once its ask ended (its deadline may have
/// passed): a Unix socket's close is immediate.
const HANGUP_WAIT: Duration = Duration::from_millis(10);

/// Arguments passed to the detached `blaze` child: `journal-helper` alone (cwd is set to the
/// checkout root, since `blaze journal-helper` takes a relative bstd `Path` or defaults to cwd).
const HELPER_ARGS: [&str; 1] = ["journal-helper"];

/// Whether a command whose ask found no helper (or a dead one) starts one.
pub(crate) enum HelperStart<'a> {
    /// No helper is started: the line says one would be.
    None,
    /// Starts `blaze journal-helper` (with cwd set to `root`) detached in its own session
    /// (`/dev/null` stdio, zero inherited descriptors) when no live helper answered.
    Detached {
        spawner: bstd::procs::Spawner,
        exe: &'a str,
        root: &'a str,
        home_root: Option<HomeRoot<'a>>,
    },
}

impl<'a> HelperStart<'a> {
    /// Detached helper start when this host offers a native spawner and knows its own executable
    /// and the checkout's resolved root; otherwise [`HelperStart::None`].
    pub(crate) fn detached(host: &bstd::host::Host, exe: Option<&'a str>, root: Option<&'a str>, home_root: Option<HomeRoot<'a>>) -> HelperStart<'a> {
        match (host.spawner(), exe, root) {
            (Ok(spawner), Some(exe), Some(root)) => HelperStart::Detached { spawner, exe, root, home_root },
            (Err(_), _, _) | (Ok(_), None, _) | (Ok(_), Some(_), None) => HelperStart::None,
        }
    }

    /// Starts a detached helper if `outcome` indicates no live helper is serving this checkout.
    fn maybe_start(&self, cx: &Cx, outcome: &Outcome<'_>) -> StartedHelper {
        let wanted = match outcome {
            Outcome::NotAsked { start: true, .. } => true,
            Outcome::Answered { answer: AskAnswer::CannotVouch { why, .. }, .. } => {
                matches!(why, since::CannotVouch::Dead(_) | since::CannotVouch::NoHelper)
            }
            Outcome::NotAsked { start: false, .. } | Outcome::NotPrivate(_) | Outcome::TooLong(_)
            | Outcome::Answered { answer: AskAnswer::Vouched { .. }, .. } => false,
        };
        if !wanted {
            return StartedHelper::NotWanted;
        }
        match self {
            HelperStart::None => StartedHelper::None,
            HelperStart::Detached { spawner, exe, root, home_root } => {
                let env_pair = home_root.map(|home_root| match home_root {
                    HomeRoot::BlazeHome(bh) => [("BLAZE_HOME", bh)],
                    HomeRoot::UserHome(uh) => [("HOME", uh)],
                });
                let env: &[(&str, &str)] = match &env_pair {
                    Some(pair) => pair.as_slice(),
                    None => &[],
                };
                let spec = bstd::procs::DetachedSpec {
                    program: exe,
                    args: &HELPER_ARGS,
                    env,
                    dir: root,
                };
                match spawner.start_detached(cx, &spec) {
                    Ok(pid) => StartedHelper::Started(pid),
                    Err(error) => StartedHelper::Failed(error),
                }
            }
        }
    }
}

/// Outcome of attempting to start a detached helper after an unanswered ask.
enum StartedHelper {
    NotWanted,
    None,
    Started(bstd::procs::ProcId),
    Failed(bstd::procs::RunError),
}

/// This command as a helper sees it: its build and its checkout.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Me {
    pub(crate) version: Version,
    pub(crate) checkout: CheckoutKey,
    /// The checkout's socket, relative to blaze's folder in the home (journal_wire/helper.rs
    /// `socket_path`: `v2/journal/<16 hex of the key>.sock`).
    pub(crate) socket_path: [u8; helper::SOCKET_PATH_BYTES],
    /// Whether that socket's absolute path fits a socket's address: a command does not
    /// connect, and a helper does not bind, where it does not.
    pub(crate) socket: SocketFits,
}

impl Me {
    /// This build (`host.build_id()`) in the checkout whose root the command's edge resolved
    /// (engine_script_reads.rs `Served::at_edge`, `root_text`; `None` in a simulated world),
    /// with `home_root` as the program's start read it (`None`: no home, no socket to fit).
    pub(crate) fn of(build: &bstd::host::BuildId, root: Option<&str>, home_root: Option<HomeRoot<'_>>, frame: &Frame) -> Me {
        let version = *build;
        let checkout = checkout_key(root, frame);
        Me { version, checkout, socket_path: helper::socket_path(&checkout), socket: SocketFits::of(home_root) }
    }

    /// [`Me::socket_path`] as a path beneath blaze's folder in the home.
    pub(crate) fn socket_beneath_home(&self) -> Result<Path, CliError> {
        let text = core::str::from_utf8(&self.socket_path).map_err(|_| CliError::Text { what: "the helper's socket's name is not UTF-8 (journal_wire/helper.rs `socket_path`)" })?;
        Ok(Path::new(text)?)
    }
}

/// Whether `<HOME>/.blaze/journal/<16 hex>.sock` (journal_wire/helper.rs `socket_path`,
/// under store.rs `HOME_FOLDER`), its NUL counted, fits a local socket's path
/// (`bstd::local::SOCKET_PATH_MOST`: `sun_path`, 104 bytes on macOS). Its length is the home's
/// plus a constant ([`PAST_HOME`]: 40 bytes and the NUL), whatever the checkout's depth: a home
/// of 63 bytes or fewer fits (a macOS home is 7 bytes and the name). Checked from the home's text before any connect or bind, both sides by this one
/// function: a home too long for one is said as itself (`TooLong`, naming the path and the
/// limit), never as "no socket" or "a stale socket", which is what the connect's failure would
/// look like, and no helper is offered, since none could listen there.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum SocketFits {
    Fits,
    /// The socket's absolute path would be `bytes` long with its NUL; the home is `home` bytes.
    TooLong { bytes: usize, home: usize },
}

/// Bytes of a socket's absolute path past the user home's own: `/`, blaze's folder, `/`, the socket
/// beneath it, the NUL.
const PAST_HOME: usize = 1 + crate::store::HOME_FOLDER.len() + 1 + helper::SOCKET_PATH_BYTES + 1;

/// Bytes of a socket's absolute path past `$BLAZE_HOME`'s own: `/`, the socket beneath it, the NUL.
const PAST_BLAZE_ROOT: usize = 1 + helper::SOCKET_PATH_BYTES + 1;

impl SocketFits {
    /// The fit under `home_root` (`None`: no home, no path to fit).
    pub(crate) fn of(home_root: Option<HomeRoot<'_>>) -> SocketFits {
        let Some(home_root) = home_root else { return SocketFits::Fits };
        let (home, past) = match home_root {
            HomeRoot::BlazeHome(bh) => (bh.trim_end_matches('/').len(), PAST_BLAZE_ROOT),
            HomeRoot::UserHome(uh) => (uh.trim_end_matches('/').len(), PAST_HOME),
        };
        let bytes = home + past;
        match bytes <= bstd::local::SOCKET_PATH_MOST {
            true => SocketFits::Fits,
            false => SocketFits::TooLong { bytes, home },
        }
    }
}

impl core::fmt::Display for SocketFits {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            SocketFits::Fits => write!(f, "the helper's socket under the home's {}/{} fits a socket's path", crate::store::HOME_FOLDER, helper::SOCKET_FOLDER),
            SocketFits::TooLong { bytes, home } => write!(
                f,
                "the helper's socket <HOME>/{}/{}/<{} bytes>, under a home of {home} bytes, is {bytes} bytes with its NUL, over the {} a local socket's path may hold (`sun_path`; journal_ask.rs `SocketFits`)",
                crate::store::HOME_FOLDER,
                helper::SOCKET_FOLDER,
                helper::SOCKET_NAME_BYTES,
                bstd::local::SOCKET_PATH_MOST
            ),
        }
    }
}

/// Allocation-free checkout key computation matching [`checkout_key`], shared by the pre-runtime
/// `clean.rs`.
pub(crate) fn checkout_key_of(root: &str) -> CheckoutKey {
    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(CHECKOUT_DOMAIN.as_bytes());
    hasher.update(b"\n");
    hasher.update(root.as_bytes());
    CheckoutKey(hasher.finalize())
}

/// The key a helper and a command both compute for one checkout: the digest of its root as one
/// `realpath` resolved it (the helper's edge and the command's make the same call), so a socket
/// reached through a link to another checkout is refused by its hello. `None` (a simulated
/// world, or a root that is not UTF-8): the key of no root.
pub(crate) fn checkout_key(root: Option<&str>, _frame: &Frame) -> CheckoutKey {
    checkout_key_of(root.unwrap_or(""))
}

/// The helper's place the stored answer kept, when it kept the journal place it pairs with
/// (the checkout unit's): else none is asked from (an ask from no place is refused `NoPlace`
/// and issues one).
fn paired_place(stored: Stored<'_>) -> Option<Place> {
    let checkout = stored.units().any(|(at, name, _)| at == crate::journal_sweep::Where::Checkout.byte() && name.is_empty());
    checkout.then(|| stored.helper_place()).flatten().and_then(|bytes| Place::decode(&bytes))
}

/// Maximum stored leaf-table rows for which a direct batched `getattrlistbulk` sweep
/// (~0.25–0.5 µs/leaf -> ~3–6 ms at 10k leaves) is strictly faster than waiting on an
/// `fseventsd` sync cookie (11–12 ms per warm ask, or 160–956 ms on a cold `FSEventStream`
/// `HistoryDone`). Covers small, medium, and large workspaces (`ripgrep`, `tempo`, `blaze` at
/// ~7k+ source/manifest leaves) with 100% soundness across renames, creates, deletes, in-place
/// edits, and restarts; above this count, the warm `journal-helper` beats statting every leaf.
pub(crate) const SMALL_CHECKOUT_LEAVES: usize = 16_384;

/// Maximum stored leaf-table rows for which a direct batched `getattrlistbulk` sweep (~15–30 ms)
/// beats opening a cold fallback `FSEventStream` `FullHistory` replay (160–956 ms waiting on
/// `HistoryDone`) when `journal-helper` did not vouch (e.g. cold start, binary rebuild, or
/// `CannotVouch`). Checkouts in `(SMALL_CHECKOUT_LEAVES..=FALLBACK_DIRECT_SWEEP_LEAVES]` still
/// use the warm `journal-helper` on steady-state runs while avoiding the 833–956 ms cold
/// `HistoryDone` cliff whenever the helper restarts.
pub(crate) const FALLBACK_DIRECT_SWEEP_LEAVES: usize = 65_536;

/// Whether a fallback OS journal replay (`FSEventStream`) should be skipped in favor of a direct
/// batched stat sweep when the journal helper did not vouch.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ReplayPolicy {
    /// Always replay on fallback (simulated worlds and explicit replay tests).
    Always,
    /// Real OS checkout: `Some(n)` stored leaves from the loaded pointer, or `None` on a cold
    /// check with no stored pointer yet.
    Auto { stored_leaves: Option<usize> },
}

impl ReplayPolicy {
    /// Pure sans-IO decision: whether this checkout is small enough (`<= SMALL_CHECKOUT_LEAVES`)
    /// that a direct batched stat sweep (`getattrlistbulk` / `fstatat`) beats BOTH connecting to /
    /// spawning `journal-helper` (11–12 ms `fseventsd` sync-cookie wait) and replaying an OS
    /// journal stream. Returns `Some(leaves)` on the direct-sweep fast path; `None` for large
    /// checkouts, cold checkouts without a stored leaf count, and [`ReplayPolicy::Always`].
    pub(crate) fn use_direct_sweep(self) -> Option<usize> {
        match self {
            ReplayPolicy::Always => None,
            ReplayPolicy::Auto { stored_leaves: Some(leaves) } if leaves <= SMALL_CHECKOUT_LEAVES => Some(leaves),
            ReplayPolicy::Auto { .. } => None,
        }
    }

    /// Pure sans-IO decision: whether to skip `Taken::replay_checkout` when the helper did not
    /// vouch.
    pub(crate) fn skip_fallback_replay(self, has_stored_cursor: bool, started_helper: bool) -> bool {
        match self {
            ReplayPolicy::Always => false,
            ReplayPolicy::Auto { stored_leaves: Some(leaves) } => leaves <= FALLBACK_DIRECT_SWEEP_LEAVES,
            ReplayPolicy::Auto { stored_leaves: None } => !has_stored_cursor && started_helper,
        }
    }
}

/// The command asks the helper ([`ChangedSince`]): the module's `Asked`.
pub(crate) struct Asked<'a> {
    pub(crate) me: Me,
    pub(crate) start: HelperStart<'a>,
    pub(crate) replay: ReplayPolicy,
}

/// The command asks the helper, then replays, and compares: the module's `Both`.
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) struct Both<'a> {
    pub(crate) me: Me,
    pub(crate) start: HelperStart<'a>,
}

/// The strategy the command ships with: ask the detached helper directly, falling back to a
/// replay only when no helper vouches and the checkout is large enough to beat a direct sweep.
pub(crate) type Shipped<'a> = Asked<'a>;

impl ChangedSince for Asked<'_> {
    const NAME: &'static str = "asked";

    fn changed_since<'f>(
        &self, cx: &Cx, fs: &bstd::fs::Fs, root: &Dir<ReadWrite>, home: &Dir<ReadWrite>, clock: &Clock, stored: Stored<'_>, frame: &'f Frame,
    ) -> Result<Taken<'f>, CliError> {
        let cx = cx.span("sweep: the changes since the stored answer's place, asked of the journal helper");
        let cx = cx.until(clock.after(JOURNAL_WAIT));
        if let Some(leaves) = self.replay.use_direct_sweep() {
            // Small checkout fast path: skip `Taken::begin_for` (`.blaze/.gitignore`,
            // `target/CACHEDIR.TAG`, and linked-worktree external `.git` probes) as well as
            // connecting to or spawning `journal-helper`, and go straight to the direct batched
            // stat sweep (`getattrlistbulk` / `fstatat`).
            let mut taken = Taken::direct_sweep(clock, frame);
            taken.said(HelperRow {
                by: Self::NAME,
                ask_ns: 0,
                names: None,
                differ: None,
                said: Said::of(format_args!(
                    "skipped helper and replay (direct sweep; {leaves} <= {SMALL_CHECKOUT_LEAVES} leaves)"
                )),
            });
            return Ok(taken);
        }
        let mut taken = Taken::begin_for(&cx, fs, root, clock, stored, frame)?;
        let asked = ask(&cx, home, clock, self.me, paired_place(stored), frame)?;
        // Spawn a detached helper before any fallback replay so helper startup overlaps with the
        // replay instead of running serially after it.
        let started = self.start.maybe_start(&cx, &asked.outcome);
        let started_helper = matches!(started, StartedHelper::Started(_));
        let skip_replay = self.replay.skip_fallback_replay(stored.has_checkout_cursor(), started_helper);
        let mut replayed = false;
        let names = match asked.outcome {
            Outcome::Answered { answer: AskAnswer::Vouched { place, journal, .. }, names } => match Cursor::decode(journal.as_bytes()) {
                Some(cursor) => {
                    taken.vouched(stored, names, cursor);
                    taken.pair_with_helper(cursor, place.encode());
                    Some(names)
                }
                None => {
                    // A journal place that is not a cursor: the answer cannot be paired.
                    if skip_replay {
                        taken.refused_without_replay();
                    } else {
                        taken.replay_checkout(&cx, clock, root, stored);
                        replayed = true;
                    }
                    None
                }
            },
            Outcome::Answered { answer: AskAnswer::CannotVouch { place, journal, .. }, .. } => {
                // When no checkout cursor was stored (or the checkout is small enough that a
                // direct batched stat sweep beats a 26–160 ms FSEvents stream) and the helper
                // already flushed its stream to a valid `(place, cursor)` pair, save that pair
                // directly without opening a redundant OS journal stream.
                if let (true, Some(place), Some(cursor)) =
                    (!stored.has_checkout_cursor() || skip_replay, place, Cursor::decode(journal.as_bytes()))
                {
                    taken.refused_with_helper_place(cursor, place.encode());
                } else if skip_replay {
                    taken.refused_without_replay();
                } else {
                    taken.replay_checkout(&cx, clock, root, stored);
                    replayed = true;
                    pair_refused(&mut taken, place, journal);
                }
                None
            }
            Outcome::NotAsked { .. } | Outcome::NotPrivate(_) | Outcome::TooLong(_) => {
                if skip_replay {
                    taken.refused_without_replay();
                } else {
                    taken.replay_checkout(&cx, clock, root, stored);
                    replayed = true;
                }
                None
            }
        };
        let counted = names.map(|names| u32::try_from(names.len()).unwrap_or(u32::MAX));
        taken.said(HelperRow { by: Self::NAME, ask_ns: asked.ns, names: counted, differ: None, said: said_of(&asked, &started, None, replayed) });
        Ok(taken)
    }
}

impl ChangedSince for Both<'_> {
    const NAME: &'static str = "both: asked, then replayed";

    fn changed_since<'f>(
        &self, cx: &Cx, fs: &bstd::fs::Fs, root: &Dir<ReadWrite>, home: &Dir<ReadWrite>, clock: &Clock, stored: Stored<'_>, frame: &'f Frame,
    ) -> Result<Taken<'f>, CliError> {
        let cx = cx.span("sweep: the changes since the stored answer's place, asked of the journal helper and replayed");
        let cx = cx.until(clock.after(JOURNAL_WAIT));
        let mut taken = Taken::begin_for(&cx, fs, root, clock, stored, frame)?;
        // The ask FIRST: the replay then ends after the helper's journal place (the module's
        // doc), so the union covers every write up to the place saved.
        let asked = ask(&cx, home, clock, self.me, paired_place(stored), frame)?;
        taken.replay_checkout(&cx, clock, root, stored);
        let started = self.start.maybe_start(&cx, &asked.outcome);
        // The differential is read before the helper's names join the unit: it borrows the
        // replay's names from `taken`.
        let vouched = match asked.outcome {
            Outcome::Answered { answer: AskAnswer::Vouched { .. }, names } => Some(names),
            Outcome::NotAsked { .. } | Outcome::NotPrivate(_) | Outcome::TooLong(_)
            | Outcome::Answered { answer: AskAnswer::CannotVouch { .. }, .. } => None,
        };
        let (differ_counts, said) = {
            let differs = vouched.zip(taken.replayed_names()).map(|(names, replayed)| differ(names, replayed, frame));
            let counts = differs.as_ref().map(|it| (u32::try_from(it.only_helper.len()).unwrap_or(u32::MAX), u32::try_from(it.only_replay.len()).unwrap_or(u32::MAX)));
            (counts, said_of(&asked, &started, differs.as_ref(), true))
        };
        match asked.outcome {
            Outcome::Answered { answer: AskAnswer::Vouched { place, journal, .. }, names } => {
                taken.add_helper_names(names);
                if let Some(cursor) = Cursor::decode(journal.as_bytes()) {
                    taken.pair_with_helper(cursor, place.encode());
                }
            }
            Outcome::Answered { answer: AskAnswer::CannotVouch { place, journal, .. }, .. } => pair_refused(&mut taken, place, journal),
            Outcome::NotAsked { .. } | Outcome::NotPrivate(_) | Outcome::TooLong(_) => {}
        }
        let counted = vouched.map(|names| u32::try_from(names.len()).unwrap_or(u32::MAX));
        taken.said(HelperRow { by: Self::NAME, ask_ns: asked.ns, names: counted, differ: differ_counts, said });
        Ok(taken)
    }
}

/// A refusal that issued a place: it is saved with ITS journal place (never the replay's end).
fn pair_refused(taken: &mut Taken<'_>, place: Option<Place>, journal: JournalAt) {
    if let (Some(place), Some(cursor)) = (place, Cursor::decode(journal.as_bytes())) {
        taken.pair_with_helper(cursor, place.encode());
    }
}

/// What came of one ask.
enum Outcome<'f> {
    /// The helper answered; `names` (vouched) in the request's frame.
    Answered { answer: AskAnswer, names: &'f [&'f str] },
    /// No helper answered ([`NotAsked`]); `start`: one would be started.
    NotAsked { why: NotAsked, start: bool },
    /// The socket's folder is not the user's alone: nothing in it is trusted.
    NotPrivate(PrivateError),
    /// The socket's path does not fit a socket's address under this checkout ([`SocketFits`]):
    /// nothing was connected to, and no helper is offered.
    TooLong(SocketFits),
}

/// What the driver saw beyond the outcome: the error under a [`NotAsked`], for the line.
enum Detail {
    None,
    Net(NetError),
    Wire(WireError),
    Fs(FsError),
}

/// One ask, timed.
struct AskedOnce<'f> {
    outcome: Outcome<'f>,
    detail: Detail,
    /// The connection's hang-up, when there was a connection and it failed.
    hangup: Option<NetError>,
    ns: u64,
}

/// The ask's driver (journal_wire/helper.rs `Asking`, sans-IO, decides each step): the socket's
/// folder under blaze's folder in the home (`home`) made the user's alone, connect, hello,
/// ask, answer, all under `helper::ASK_DEADLINE`. Never an error: every way it ends is an
/// [`Outcome`] the line prints, and the caller replays. `Err` only for the socket's path, made
/// from a constant and the checkout's key.
fn ask<'f>(cx: &Cx, home: &Dir<ReadWrite>, clock: &Clock, me: Me, since: Option<Place>, frame: &'f Frame) -> Result<AskedOnce<'f>, CliError> {
    let folder = Path::new(helper::SOCKET_FOLDER)?;
    let socket = me.socket_beneath_home()?;
    let outer = cx;
    let cx = cx.span("journal: the helper asked (its folder checked, connect, hello, ask, answer)");
    let born = clock.now();
    let cx = cx.until(clock.after(Duration::from_nanos(helper::ASK_DEADLINE.0)));
    let took = |clock: &Clock| clock.now().since(born).map_or(0, |took| u64::try_from(took.as_nanos()).unwrap_or(u64::MAX));
    if let SocketFits::TooLong { .. } = me.socket {
        return Ok(AskedOnce { outcome: Outcome::TooLong(me.socket), detail: Detail::None, hangup: None, ns: took(clock) });
    }
    let (mut asking, _connect) = Asking::new(me.version, me.checkout, since, Nanos(0));
    if let Err(why) = home.make_private(&cx, &folder) {
        return Ok(AskedOnce { outcome: Outcome::NotPrivate(why), detail: Detail::None, hangup: None, ns: took(clock) });
    }
    let conn = match Local::beneath(home).connect(&cx, &socket) {
        Ok(conn) => conn,
        Err(error) => {
            let (why, detail) = if matches!(error.kind, NetKind::Stopped(_)) {
                (NotAsked::Deadline { at: AskStep::Connect }, Detail::Net(error))
            } else {
                match home.stat(&cx, &socket) {
                    Ok(None) => (NotAsked::NoSocket, Detail::None),
                    Ok(Some(_)) => (NotAsked::Stale, Detail::Net(error)),
                    Err(stat) => (NotAsked::Broken { at: AskStep::Connect }, Detail::Fs(stat)),
                }
            };
            let outcome = match asking.connected(Err(why)) {
                AskNext::Replay { why, start } => Outcome::NotAsked { why, start },
                AskNext::Connect | AskNext::Read | AskNext::Send(_) | AskNext::Answered(_) => Outcome::NotAsked { why, start: true },
            };
            return Ok(AskedOnce { outcome, detail, hangup: None, ns: took(clock) });
        }
    };
    let (outcome, detail) = converse(&cx, &conn, &mut asking, clock, born, frame);
    // The connection ends on every path (it is linear), under a short deadline of its own: the
    // ask's may have passed.
    let hangup = conn.finish(&outer.until(clock.after(HANGUP_WAIT))).err();
    Ok(AskedOnce { outcome, detail, hangup, ns: took(clock) })
}

/// The ask on an open connection, step by step as [`Asking`] says.
fn converse<'f>(cx: &Cx, conn: &Conn, asking: &mut Asking, clock: &Clock, born: Instant, frame: &'f Frame) -> (Outcome<'f>, Detail) {
    let now = || Nanos(clock.now().since(born).map_or(0, |took| u64::try_from(took.as_nanos()).unwrap_or(u64::MAX)));
    let mut buf = Bytes::new_in(frame, "the journal helper's frames");
    let mut next = asking.connected(Ok(()));
    let mut hello_read = false;
    let mut names: &'f [&'f str] = &[];
    let mut detail = Detail::None;
    for _ in 0..STEPS_MOST {
        next = match next {
            // Only the first step connects, and it did.
            AskNext::Connect => asking.broke(),
            AskNext::Read => match read_frame(cx, conn, &mut buf) {
                Err(ReadFail::Stopped(error)) => {
                    detail = Detail::Net(error);
                    asking.tick(now()).unwrap_or_else(|| asking.broke())
                }
                Err(ReadFail::Net(error)) => {
                    detail = Detail::Net(error);
                    asking.broke()
                }
                Err(ReadFail::Wire(error)) => {
                    detail = Detail::Wire(error);
                    asking.broke()
                }
                Err(ReadFail::HungUp) => asking.broke(),
                Ok(body) if !hello_read => {
                    hello_read = true;
                    match Hello::decode(body) {
                        Ok(hello) => asking.hello(&hello),
                        Err(error) => {
                            detail = Detail::Wire(error);
                            asking.broke()
                        }
                    }
                }
                Ok(body) => {
                    // The names borrow the body: kept in the request's frame.
                    let body: &'f [u8] = frame.alloc_slice_copy(body);
                    match helper::decode_answer(body, frame) {
                        Ok((answer, told)) => {
                            names = told;
                            asking.answered(answer)
                        }
                        Err(error) => {
                            detail = Detail::Wire(error);
                            asking.broke()
                        }
                    }
                }
            },
            AskNext::Send(ask) => {
                let mut out = Vec::new_in(frame);
                if let Err(error) = ask.encode(&mut out) {
                    next = asking.broke();
                    detail = Detail::Wire(error);
                    continue;
                }
                match conn.send_all(cx, &out) {
                    Ok(()) => AskNext::Read,
                    Err(error) => {
                        let stopped = matches!(error.kind, NetKind::Stopped(_));
                        detail = Detail::Net(error);
                        match stopped {
                            true => asking.tick(now()).unwrap_or_else(|| asking.broke()),
                            false => asking.broke(),
                        }
                    }
                }
            }
            AskNext::Answered(answer) => return (Outcome::Answered { answer, names }, detail),
            AskNext::Replay { why, start } => return (Outcome::NotAsked { why, start }, detail),
        };
    }
    // More steps than an ask has: the driver's own bug, said as a broken ask (rule 18).
    match asking.broke() {
        AskNext::Replay { why, start } => (Outcome::NotAsked { why, start }, detail),
        AskNext::Connect | AskNext::Read | AskNext::Send(_) | AskNext::Answered(_) => (Outcome::NotAsked { why: NotAsked::Broken { at: AskStep::Answer }, start: false }, detail),
    }
}

/// Why a frame was not read (here, and by the helper's driver, journal_helper.rs).
pub(crate) enum ReadFail {
    /// The connection's deadline passed.
    Stopped(NetError),
    Net(NetError),
    Wire(WireError),
    /// The other end hung up before the frame was whole, or sent more than one frame.
    HungUp,
}

impl core::fmt::Display for ReadFail {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ReadFail::Stopped(error) | ReadFail::Net(error) => write!(f, "{error}"),
            ReadFail::Wire(error) => write!(f, "{error}"),
            ReadFail::HungUp => f.write_str("the other end hung up before its frame was whole, or sent more than one"),
        }
    }
}

/// One frame read whole (its length word, then its body): the body. Each side sends one frame
/// and waits for the other's, so bytes past it are refused.
pub(crate) fn read_frame<'b>(cx: &Cx, conn: &Conn, buf: &'b mut Bytes<'_>) -> Result<&'b [u8], ReadFail> {
    buf.clear();
    let mut want = 4;
    let mut whole = false;
    loop {
        if !whole {
            if let Some(len) = helper::frame_len(buf.as_slice()) {
                want = 4 + len.map_err(ReadFail::Wire)?;
                whole = true;
            }
        }
        if whole && buf.len() >= want {
            break;
        }
        let most = (want - buf.len()).max(RECV_MOST);
        match conn.recv(cx, most, buf) {
            Ok(0) => return Err(ReadFail::HungUp),
            Ok(_) => {}
            Err(error) if matches!(error.kind, NetKind::Stopped(_)) => return Err(ReadFail::Stopped(error)),
            Err(error) => return Err(ReadFail::Net(error)),
        }
    }
    // The helper sends one frame and waits for the next ask: bytes past it are not of this
    // form.
    if buf.len() != want {
        return Err(ReadFail::HungUp);
    }
    buf.as_slice().get(4..want).ok_or(ReadFail::HungUp)
}

/// Where the helper's names and the replay's differ (`Both`), each side's names that no name of
/// the other covers (journal_wire/since.rs `covers`: a name, or a folder above it). Left out of
/// both: the checkout's own entry (`""`) and blaze's cookie and socket folders, which each
/// side writes for itself.
pub(crate) struct Differ<'a, 'f> {
    pub(crate) only_helper: GuardedVec<'f, &'a str>,
    pub(crate) only_replay: GuardedVec<'f, &'a str>,
}

/// Names of blaze's own traffic, compared by neither side: the replay's and the helper's cookies
/// (blaze-core fsevents.rs `COOKIE_AREA`). The helper's socket is under the home since
/// 2026-11-21 (journal_wire/helper.rs `SOCKET_FOLDER`), no name of the checkout's.
#[cfg_attr(not(test), allow(dead_code))]
const OWN_TRAFFIC: [&str; 1] = [blaze_paths::checkout::FSEVENTS];

#[cfg_attr(not(test), allow(dead_code))]
fn compared(name: &str) -> bool {
    !name.is_empty() && !OWN_TRAFFIC.iter().any(|own| since::covers(own, name))
}

/// A bug planted in [`differ`] for its test's control (tests/journal_ask_tests.rs).
#[cfg_attr(not(test), allow(dead_code))]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum DifferPlant {
    None,
    /// A name is covered only by itself, not by a folder above it.
    NamesOnly,
}

/// [`Differ`] of the helper's `helper` and the replay's `replay` (sans-IO).
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn differ<'a, 'f>(helper: &[&'a str], replay: impl Iterator<Item = &'a str>, frame: &'f Frame) -> Differ<'a, 'f> {
    differ_planted(helper, replay, frame, DifferPlant::None)
}

#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn differ_planted<'a, 'f>(helper: &[&'a str], replay: impl Iterator<Item = &'a str>, frame: &'f Frame, plant: DifferPlant) -> Differ<'a, 'f> {
    let is_covered = |sorted: &[&str], path: &str| match plant {
        DifferPlant::None => covered(sorted, path),
        DifferPlant::NamesOnly => sorted.binary_search(&path).is_ok(),
    };
    let scratch = blaze_own::Alloc::of(frame);
    let mut theirs = GuardedVec::new_in(scratch);
    theirs.extend_from_iter(helper.iter().copied().filter(|name| compared(name)));
    theirs.sort_unstable();
    theirs.dedup();
    let mut ours = GuardedVec::new_in(scratch);
    ours.extend_from_iter(replay.filter(|name| compared(name)));
    ours.sort_unstable();
    ours.dedup();
    let mut only_helper = GuardedVec::new_in(scratch);
    only_helper.extend_from_iter(theirs.iter().copied().filter(|name| !is_covered(&ours, name)));
    let mut only_replay = GuardedVec::new_in(scratch);
    only_replay.extend_from_iter(ours.iter().copied().filter(|name| !is_covered(&theirs, name)));
    Differ { only_helper, only_replay }
}

/// Whether `path`, or a folder above it, is in `sorted`.
#[cfg_attr(not(test), allow(dead_code))]
fn covered(sorted: &[&str], path: &str) -> bool {
    sorted.binary_search(&path).is_ok() || path.char_indices().filter(|(_, c)| *c == '/').any(|(at, _)| sorted.binary_search(&&path[..at]).is_ok())
}

/// Names of each side printed at most.
const SHOWN: usize = 3;

/// What the line says of one ask.
fn said_of(asked: &AskedOnce<'_>, started: &StartedHelper, differs: Option<&Differ<'_, '_>>, replayed: bool) -> Said {
    let mut said = Said::of(format_args!(""));
    let _cut = write_said(&mut said, asked, started, differs, replayed);
    said
}

fn write_said(out: &mut Said, asked: &AskedOnce<'_>, started: &StartedHelper, differs: Option<&Differ<'_, '_>>, replayed: bool) -> core::fmt::Result {
    use core::fmt::Write as _;
    let fallback = if replayed { "replayed" } else { "skipped replay (direct sweep)" };
    match &asked.outcome {
        Outcome::Answered { answer: AskAnswer::Vouched { since: from, place, journal }, .. } => {
            write!(out, "from place {from} to {place} (its journal's place {} bytes)", journal.as_bytes().len())?
        }
        Outcome::Answered { answer: AskAnswer::CannotVouch { why, place, .. }, .. } => {
            if replayed {
                write!(out, "{why}; replayed from the journal's place kept beside the helper's")?;
            } else {
                write!(out, "{why}; skipped replay (direct sweep)")?;
            }
            if let Some(place) = place {
                write!(out, "; saved its new place {place}")?;
            }
        }
        Outcome::NotAsked { why, .. } => {
            write!(out, "not asked: {why}; {fallback}")?;
        }
        Outcome::NotPrivate(why) => write!(out, "not asked: {why}; {fallback}")?,
        Outcome::TooLong(fits) => write!(out, "not asked: {fits}; {fallback} (no helper can listen there)")?,
    }
    match started {
        StartedHelper::NotWanted => {}
        StartedHelper::None => out.write_str("; a helper would be started (HelperStart::None: none is; `blaze journal-helper` runs one)")?,
        StartedHelper::Started(pid) => write!(out, "; started detached journal helper (pid {pid})")?,
        StartedHelper::Failed(error) => write!(out, "; starting detached journal helper failed: {error}")?,
    }
    match &asked.detail {
        Detail::None => {}
        Detail::Net(error) => write!(out, " ({error})")?,
        Detail::Wire(error) => write!(out, " ({error})")?,
        Detail::Fs(error) => write!(out, " ({error})")?,
    }
    if let Some(error) = &asked.hangup {
        write!(out, "; its hang-up failed: {error}")?;
    }
    if let Some(differs) = differs {
        for (side, names) in [("only the helper's", &differs.only_helper), ("only the replay's", &differs.only_replay)] {
            if names.is_empty() {
                continue;
            }
            write!(out, "; {side}:")?;
            for name in names.iter().take(SHOWN) {
                write!(out, " {name}")?;
            }
            if names.len() > SHOWN {
                write!(out, " and {} more", names.len() - SHOWN)?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
#[path = "tests/journal_ask_tests.rs"]
mod tests;

#[cfg(test)]
mod replay_policy_tests {
    use super::{
        Asked, ChangedSince, FALLBACK_DIRECT_SWEEP_LEAVES, Frame, HelperStart, Me, Path, ReplayPolicy,
        SMALL_CHECKOUT_LEAVES, Stored, Taken, Vec,
    };

    #[test]
    fn small_checkouts_skip_fallback_replay_while_large_and_simulated_keep_it() {
        assert!(!ReplayPolicy::Always.skip_fallback_replay(false, true));
        assert!(!ReplayPolicy::Always.skip_fallback_replay(true, false));

        let small = ReplayPolicy::Auto { stored_leaves: Some(SMALL_CHECKOUT_LEAVES) };
        assert!(small.skip_fallback_replay(true, false));
        assert!(small.skip_fallback_replay(false, false));

        // Medium-large checkouts (> SMALL_CHECKOUT_LEAVES, <= FALLBACK_DIRECT_SWEEP_LEAVES)
        // still use the warm helper on steady-state runs (`use_direct_sweep() == None`), while
        // skipping the 160–956 ms cold FSEvents `HistoryDone` replay when the helper did not vouch.
        let mid = ReplayPolicy::Auto { stored_leaves: Some(FALLBACK_DIRECT_SWEEP_LEAVES) };
        assert_eq!(mid.use_direct_sweep(), None);
        assert!(mid.skip_fallback_replay(true, false));
        assert!(mid.skip_fallback_replay(false, true));

        let huge = ReplayPolicy::Auto { stored_leaves: Some(FALLBACK_DIRECT_SWEEP_LEAVES + 1) };
        assert!(!huge.skip_fallback_replay(true, false));
        assert!(!huge.skip_fallback_replay(false, true));

        let cold = ReplayPolicy::Auto { stored_leaves: None };
        assert!(cold.skip_fallback_replay(false, true));
        assert!(!cold.skip_fallback_replay(false, false));
        assert!(!cold.skip_fallback_replay(true, true));
    }

    #[test]
    fn refused_without_replay_leaves_empty_cursor_and_refused_journal() {
        let frame = Frame::with_reserve(crate::engine_check::REQUEST_FRAME, bstd::mem::Tag::Other).expect("frame");
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(17, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 4 << 20).expect("root cx");
        let fs = io.need_fs().expect("fs");
        let root = fs.root();
        let clock = io.need_clock().expect("clock");
        let mut taken = Taken::begin(&cx, &fs, &root, &clock, &frame).expect("begin");
        taken.refused_without_replay();
        assert!(matches!(taken.journal, crate::journal_sweep::JournalUse::Refused(crate::journal_sweep::Refused::NoCursor)));
        let mut out = Vec::new_in(&frame);
        taken.encode(&mut out);
        let stored = Stored::of(&out).expect("encoded");
        assert!(!stored.has_checkout_cursor());
    }

    #[test]
    fn small_checkout_takes_direct_sweep_before_helper_ask() {
        assert_eq!(ReplayPolicy::Always.use_direct_sweep(), None);
        assert_eq!(ReplayPolicy::Auto { stored_leaves: None }.use_direct_sweep(), None);
        assert_eq!(ReplayPolicy::Auto { stored_leaves: Some(0) }.use_direct_sweep(), Some(0));
        assert_eq!(ReplayPolicy::Auto { stored_leaves: Some(1249) }.use_direct_sweep(), Some(1249));
        assert_eq!(ReplayPolicy::Auto { stored_leaves: Some(3000) }.use_direct_sweep(), Some(3000));
        assert_eq!(ReplayPolicy::Auto { stored_leaves: Some(SMALL_CHECKOUT_LEAVES) }.use_direct_sweep(), Some(SMALL_CHECKOUT_LEAVES));
        assert_eq!(ReplayPolicy::Auto { stored_leaves: Some(SMALL_CHECKOUT_LEAVES + 1) }.use_direct_sweep(), None);

        let frame = Frame::with_reserve(crate::engine_check::REQUEST_FRAME, bstd::mem::Tag::Other).expect("frame");
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(23, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 4 << 20).expect("root cx");
        let fs = io.need_fs().expect("fs");
        let root = fs.root();
        let clock = io.need_clock().expect("clock");
        let build = bstd::host::BuildId::of(b"test-build").expect("build id");
        let me = Me::of(&build, Some("/checkout/small"), Some(HomeRoot::UserHome("/home/u")), &frame);
        let small = Asked {
            me,
            start: HelperStart::None,
            replay: ReplayPolicy::Auto { stored_leaves: Some(SMALL_CHECKOUT_LEAVES) },
        };
        let taken = small.changed_since(&cx, &fs, &root, &root, &clock, Stored::NONE, &frame).expect("direct sweep");
        assert!(matches!(taken.journal, crate::journal_sweep::JournalUse::Refused(crate::journal_sweep::Refused::NoCursor)));
        let helper = taken.helper.as_ref().expect("helper row recorded");
        assert_eq!(helper.ask_ns, 0, "direct sweep must skip helper connect/ask");
        assert!(helper.said.as_str().contains("skipped helper and replay (direct sweep"));
    }

    /// Causal regression test (Rule 23): on the direct-sweep fast path (`<= SMALL_CHECKOUT_LEAVES`),
    /// `Asked::changed_since` bypasses `Taken::begin_for` completely — skipping `.blaze/.gitignore`
    /// creation/reads, `target/CACHEDIR.TAG` probes, and linked-worktree external `.git` probes —
    /// whereas the non-direct-sweep control (`ReplayPolicy::Always`) runs `Taken::begin_for`.
    #[test]
    fn direct_sweep_skips_begin_for_fs_probes_and_worktree_git_checks() {
        let frame = Frame::with_reserve(crate::engine_check::REQUEST_FRAME, bstd::mem::Tag::Other).expect("frame");
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(29, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 4 << 20).expect("root cx");
        let fs = io.need_fs().expect("fs");
        let root = fs.root();
        let clock = io.need_clock().expect("clock");
        // Seed a linked-worktree `.git` pointer file (no `.blaze/.gitignore` yet).
        root.publish(
            &cx,
            &Path::new(crate::sweep::GIT).expect(".git"),
            bstd::fs::Content::bytes(b"gitdir: /external/repo/.git/worktrees/wt1\n"),
            bstd::fs::Durable::No,
        )
        .expect("write .git file");
        let ignore_path = Path::new(crate::sweep::HOME_IGNORE).expect("ignore path");
        assert!(root.stat(&cx, &ignore_path).expect("stat").is_none());

        let build = bstd::host::BuildId::of(b"test-build").expect("build id");
        let me = Me::of(&build, Some("/checkout/small"), Some(HomeRoot::UserHome("/home/u")), &frame);
        let direct = Asked {
            me,
            start: HelperStart::None,
            replay: ReplayPolicy::Auto { stored_leaves: Some(1545) },
        };
        let taken = direct.changed_since(&cx, &fs, &root, &root, &clock, Stored::NONE, &frame).expect("direct sweep");
        assert!(taken.is_direct_sweep(), "must mark direct_sweep = true");
        assert_eq!(taken.helper.as_ref().expect("helper").ask_ns, 0);
        assert!(
            root.stat(&cx, &ignore_path).expect("stat").is_none(),
            "direct sweep must skip Taken::begin_for (must not touch or create .blaze/.gitignore)"
        );
        assert_eq!(
            taken.counts(0, 0).git,
            crate::journal_sweep::GitCheck::NONE,
            "direct sweep must skip worktree_git_needs_check (direct sweep stats every leaf anyway)"
        );

        // Control: non-direct-sweep (`ReplayPolicy::Always`) runs `Taken::begin_for`, creating
        // `.blaze/.gitignore` and setting `git.forced = true` for the linked worktree `.git` file.
        let non_direct = Asked { me, start: HelperStart::None, replay: ReplayPolicy::Always };
        let control = non_direct.changed_since(&cx, &fs, &root, &root, &clock, Stored::NONE, &frame).expect("control");
        assert!(!control.is_direct_sweep());
        assert!(root.stat(&cx, &ignore_path).expect("stat").is_some(), "control must run Taken::begin_for");
        assert!(control.counts(0, 0).git.forced, "control must detect linked-worktree external .git");
    }
}
