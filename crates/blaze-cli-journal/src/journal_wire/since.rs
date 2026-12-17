//! What changed in a checkout since a request's saved place, on a system that keeps no journal
//! of changes (Linux): the core of the change watcher a request leaves behind (plan row S1;
//! rule 70: a helper with an expiry that holds only what records rebuild).
//!
//! **The seam this answers** is the one the macOS sweep already takes (bstd `Dir::changes_since`,
//! blaze-cli journal_sweep.rs): `since(place) -> Changes | CannotVouch { why }`, where asking
//! from no place is `place now`. `Changes` is complete for the interval: every path whose bytes
//! or existence moved after the place is named, or a folder above it is (a named folder covers
//! everything under it, as journal_sweep's `touched` reads it). `CannotVouch` is never a quiet
//! fallback (rule 3): it is a typed why, printed, and every path is statted that request. Both
//! sources fit it: FSEvents' place is (volume store UUID, event id), this one's is [`Place`]
//! (helper instance, sequence number); a place of another store, or another instance, cannot be
//! vouched for.
//!
//! **Why a helper, on Linux.** The honest options, and what each cannot see:
//!
//! - fanotify with `FAN_REPORT_DFID_NAME` marks a whole mount in one call, but needs
//!   `CAP_SYS_ADMIN`: a plain user has none. It is a live watch too, so it needs a process as
//!   inotify does; blaze-core's watch (watch.rs) already takes it where it is granted.
//! - inotify watches one folder each, and only while a process holds the descriptor. Nothing of
//!   it outlives that process: no replay from a saved place exists. So "since the last request"
//!   needs a process alive between requests: this helper, which the owner allows (2026-11-17:
//!   "a live process is allowed, but a restart must not re-index"). It holds only the set of
//!   names heard since the places it issued; when it is gone (expired, killed, a reboot) or
//!   cannot vouch (the queue overflowed: `IN_Q_OVERFLOW`; the root moved; the watch limit
//!   `fs.inotify.max_user_watches` refused a folder), the answer is [`CannotVouch`] and the
//!   request stats every path, then starts a new helper. What it cannot see: a change made
//!   before its first flush (no place exists before it, so none is vouched for), and changes on
//!   another mount under the checkout made by another namespace (out of scope).
//! - Folder mtimes need no process, but a folder's mtime moves when an entry is made, removed
//!   or renamed in it, not when a file's bytes are written: they cannot vouch for an edit, and
//!   statting every file is what this avoids.
//!
//! So the helper. The tree already has the inotify (and fanotify) watch with its hard parts:
//! a folder made after the start is watched by a walk that adds the watch before it lists, so a
//! file made in the race is listed or heard (blaze-core watch.rs, `Grow`, tested by its control
//! `GROW_DROPS_FOUND`); a full queue is `lost`; a refused watch names
//! `fs.inotify.max_user_watches` and the count. And it has the barrier: `Effect::Flush`
//! completes once every change queued when it was asked has been told. This core is the part
//! above that watch, sans-IO (rule 14): it takes what the watch tells, the requests' asks and
//! the flushes' completions, and decides places and answers. One concept, one home (rule 30):
//! inotify's cookies and watch descriptors stay in watch.rs.
//!
//! **Places and tags.** A place is issued when a flush completes, numbered from 1 within an
//! instance and never reused (the instance id is random, passed in: rule 75). A name heard while
//! `seq` was the newest place issued is kept with tag `seq`: it happened after the flush that
//! issued `seq` was asked or later. `since(P)` names every kept name tagged `>= P.seq`. Why this
//! is complete: a change made after place `P` was issued is heard after it, so tagged `>= P.seq`;
//! a change made before the request asked is queued before the request's flush is asked, so it
//! is heard before that flush completes, before the answer. A change heard before `P` was issued
//! but made after it cannot be: issuing is the flush's completion, which a request's reads come
//! after (the place is taken before the files are read, journal_sweep.rs). Some changes are
//! named twice over (made between a flush's ask and its completion): more statted, never fewer.
//!
//! **One flush per ask, asked after it arrived.** An ask that comes while a flush is out waits
//! for the next one: the flush out was asked before the ask, so changes made between the two
//! may still be queued when it completes.
//!
//! **Memory is fixed when the core is made** (rule 18): at most `most_paths` names of
//! `most_bytes` bytes, `most_asks` asks waiting. When the names are full they are compacted
//! (each name once, its newest tag); then the places older than the newest one a request came
//! back with are forgotten ([`CannotVouch::Forgotten`]); then all are. A forgotten place is a
//! typed refusal, never a silent miss.
//!
//! **Expiry** (rule 70), by the time the driver passes in (rule 75): at the first tick `idle`
//! after the last ask, or `held_most` after the start, whatever is waiting.

use core::alloc::Allocator;
use core::fmt;

use blaze_own::{AllocFailure, Vec};

use super::Nanos;

/// The most bytes of one name: Linux's `PATH_MAX`.
pub(crate) const MOST_NAME: usize = 4096;

/// A place in one helper's stream of changes: a later `Watcher` ask from it is answered with
/// every change made after it, or refused.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Place {
    /// The helper's instance, random per start: a place of another is refused.
    pub instance: u64,
    /// The place's number in that instance, from 1, never reused.
    pub seq: u64,
}

impl Place {
    /// Bytes of [`Place::encode`].
    pub const BYTES: usize = 16;

    /// Little-endian, as a pointer keeps it.
    pub fn encode(&self) -> [u8; Place::BYTES] {
        let mut out = [0; Place::BYTES];
        out[..8].copy_from_slice(&self.instance.to_le_bytes());
        out[8..].copy_from_slice(&self.seq.to_le_bytes());
        out
    }

    /// Of [`Place::encode`]'s bytes; `None` for fewer than `BYTES` or a seq of 0 (no place).
    pub fn decode(bytes: &[u8]) -> Option<Place> {
        let instance = u64::from_le_bytes(bytes.get(..8)?.try_into().ok()?);
        let seq = u64::from_le_bytes(bytes.get(8..16)?.try_into().ok()?);
        (seq > 0).then_some(Place { instance, seq })
    }
}

impl fmt::Display for Place {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:016x}:{}", self.instance, self.seq)
    }
}

/// Why the watch can no longer vouch for anything: the helper is to exit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fault {
    /// The system dropped changes (inotify's `IN_Q_OVERFLOW`; the watch's `lost`).
    Overflowed,
    /// The root itself was named: moved, replaced, removed or unmounted.
    RootChanged,
    /// The watch refused a folder: `watched` folders were watched, `limit` is
    /// `fs.inotify.max_user_watches` where the driver read it.
    WatchRefused { watched: u64, limit: Option<u64> },
    /// The watch, or a flush of it, failed otherwise; the driver's log names the error.
    WatchFailed,
}

impl fmt::Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Fault::Overflowed => f.write_str("the system dropped changes (inotify's queue overflowed)"),
            Fault::RootChanged => f.write_str("the checkout's folder was moved, replaced or unmounted"),
            Fault::WatchRefused { watched, limit: Some(limit) } => write!(
                f,
                "the system refused a watch after {watched} folders (fs.inotify.max_user_watches is {limit}; raise it with sysctl)"
            ),
            Fault::WatchRefused { watched, limit: None } => {
                write!(f, "the system refused a watch after {watched} folders (fs.inotify.max_user_watches)")
            }
            Fault::WatchFailed => f.write_str("the watch failed"),
        }
    }
}

/// Why the helper ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Death {
    /// Its expiry passed (rule 70).
    Expired,
    /// Its binary was replaced: its file changed, or a blaze of another build asked
    /// (helper.rs: the version is in every hello and every ask). What it holds is only what
    /// the journal rebuilds, so the new build's helper starts from nothing.
    Replaced,
    Fault(Fault),
}

impl fmt::Display for Death {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Death::Expired => f.write_str("the change watcher expired"),
            Death::Replaced => f.write_str("the change watcher's binary was replaced (its file changed, or a blaze of another build asked)"),
            Death::Fault(fault) => write!(f, "{fault}"),
        }
    }
}

/// Why an answer cannot name what changed: every path is statted that request.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CannotVouch {
    /// Nothing answered on the helper's socket (none started, expired, killed, a reboot): the
    /// request's side says it, and starts one.
    NoHelper,
    /// The request saved no place (its first, or the last one could not be vouched for).
    NoPlace,
    /// The place is of another instance: the helper that issued it is gone, and what changed
    /// after it died is unknown.
    OtherInstance { asked: u64, here: u64 },
    /// The place was never issued here.
    NotIssued { seq: u64, newest: u64 },
    /// The place is older than what the names kept reach (`Watcher`'s memory).
    Forgotten { seq: u64, from: u64 },
    /// The helper is ending, for this.
    Dead(Death),
    /// More asks wait than the helper holds.
    TooManyAsks { most: usize },
}

impl fmt::Display for CannotVouch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the change watcher cannot vouch for what changed since the saved place (")?;
        match self {
            CannotVouch::NoHelper => f.write_str("no watcher answered; one is started"),
            CannotVouch::NoPlace => f.write_str("no place was saved"),
            CannotVouch::OtherInstance { asked, here } => {
                write!(f, "the place is of watcher {asked:016x}, which is gone; this one is {here:016x}")
            }
            CannotVouch::NotIssued { seq, newest } => write!(f, "place {seq} was never issued; the newest is {newest}"),
            CannotVouch::Forgotten { seq, from } => {
                write!(f, "place {seq} is older than the names kept, which reach back to place {from}")
            }
            CannotVouch::Dead(death) => write!(f, "{death}"),
            CannotVouch::TooManyAsks { most } => write!(f, "more than {most} asks wait"),
        }?;
        f.write_str("): every path is statted this request")
    }
}

/// An ask, as the driver numbers it (its connection).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct AskId(pub u64);

/// The answer to an ask.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answer {
    /// Every change since `since` is named by `Watcher::names_since` (or a folder above it
    /// is); `place` is the place to save, issued after those were heard.
    Vouched { since: Place, place: Place },
    /// Nothing is named; `place` is the place to save where one was issued.
    CannotVouch { why: CannotVouch, place: Option<Place> },
}

/// What the driver does after a call.
#[must_use]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Step {
    /// Ask the watch for a flush now (`Watcher::flushed` when it completes).
    pub flush: bool,
    /// Write the answers waiting (`Watcher::take_answer`), then exit, for this.
    pub exit: Option<Death>,
}

/// A call the driver should not have made.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SinceError {
    /// The tables could not be had when the core was made.
    NoMemory(AllocFailure),
    /// A flush completed that the core did not ask for.
    FlushNotAsked,
    /// The answers were not taken before the next call: at most `most` wait.
    AnswersNotTaken { most: usize },
}

impl fmt::Display for SinceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SinceError::NoMemory(why) => write!(f, "the change watcher's tables: {why}"),
            SinceError::FlushNotAsked => f.write_str("the change watcher heard a flush it did not ask for"),
            SinceError::AnswersNotTaken { most } => {
                write!(f, "the change watcher's driver left {most} answers untaken (since.rs `take_answer`)")
            }
        }
    }
}

impl core::error::Error for SinceError {}

/// The core's sizes and times.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Config {
    /// The most names kept.
    pub(crate) most_paths: usize,
    /// The most bytes of names kept (twice this is reserved: compaction copies).
    pub(crate) most_bytes: usize,
    /// The most asks waiting for a flush, and answers waiting to be taken.
    pub(crate) most_asks: usize,
    /// The helper exits this long after the last ask.
    pub(crate) idle: Nanos,
    /// And this long after its start, whatever.
    pub(crate) held_most: Nanos,
}

impl Config {
    /// An edit loop's pauses are minutes; a request after the expiry costs one full sweep
    /// and a new helper's walk. 64 Ki names of 8 MiB is a rebase's worth of changes.
    pub const fn new() -> Config {
        Config { most_paths: 1 << 16, most_bytes: 8 << 20, most_asks: 64, idle: super::helper::IDLE, held_most: Nanos::secs(12 * 3600) }
    }
}

/// A planted bug, for the simulation's controls (rule 53): always compiled, a value passed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum SincePlant {
    None,
    /// An ask is answered at once, without a flush (and before the first flush too).
    NoFlush,
    /// An ask that comes while a flush is out is answered by that flush.
    JoinOutstandingFlush,
    /// A batch the watch says lost changes in is taken as whole.
    OverflowIgnored,
    /// A place of another instance is taken as this one's.
    OtherInstanceAccepted,
    /// Names are dropped to make room without forgetting the places they served.
    ForgetSilently,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum State {
    /// The first flush is out: the watch is not known to be in place.
    Starting,
    Live,
    Dead(Death),
}

/// A name kept: bytes `at..at + len` of the names, heard while place `tag` was the newest.
#[derive(Clone, Copy)]
struct Kept {
    at: u32,
    len: u32,
    tag: u64,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Kept>() == 16);

/// Keep the coverage flag beside the place discriminant. A covered ask arrived
/// before the outstanding flush was requested and can use its completion.
#[derive(Clone, Copy)]
enum WaitingSince {
    WithPlace { since: Place, covered: bool },
    WithoutPlace { covered: bool },
}

#[derive(Clone, Copy)]
struct Waiting {
    id: AskId,
    since: WaitingSince,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Waiting>() == 32);

/// The change watcher's core (the module's doc).
pub(crate) struct Watcher<A: Allocator + Copy> {
    config: Config,
    instance: u64,
    state: State,
    /// The newest place issued; 0 before the first.
    seq: u64,
    /// The oldest place the names kept vouch for.
    vouch_from: u64,
    /// The newest place a request came back with and was vouched for.
    newest_asked: u64,
    kept: Vec<Kept, A>,
    names: Vec<u8, A>,
    /// Where a compaction copies the names it keeps.
    spare: Vec<u8, A>,
    waiting: Vec<Waiting, A>,
    answers: Vec<(AskId, Answer), A>,
    flush_out: bool,
    born: Nanos,
    last_ask: Nanos,
    plant: SincePlant,
}

impl<A: Allocator + Copy> Watcher<A> {
    /// A core for instance `instance` (random: rule 75), made at `now`, its tables in `alloc`
    /// (all of them, once). Made with its first flush out: the driver starts the watch of the
    /// checkout and asks a flush of it, whose completion is the first place.
    pub(crate) fn new_in(config: Config, instance: u64, now: Nanos, alloc: A) -> Result<Watcher<A>, SinceError> {
        Watcher::planted_in(config, instance, now, alloc, SincePlant::None)
    }

    pub(crate) fn planted_in(config: Config, instance: u64, now: Nanos, alloc: A, plant: SincePlant) -> Result<Watcher<A>, SinceError> {
        // A name's offset is a u32.
        let bytes = config.most_bytes.min(usize::try_from(u32::MAX).unwrap_or(usize::MAX));
        Ok(Watcher {
            config: Config { most_bytes: bytes, ..config },
            instance,
            state: State::Starting,
            seq: 0,
            vouch_from: 1,
            newest_asked: 0,
            kept: Vec::try_with_capacity_in(config.most_paths, alloc).map_err(SinceError::NoMemory)?,
            names: Vec::try_with_capacity_in(bytes, alloc).map_err(SinceError::NoMemory)?,
            spare: Vec::try_with_capacity_in(bytes, alloc).map_err(SinceError::NoMemory)?,
            waiting: Vec::try_with_capacity_in(config.most_asks, alloc).map_err(SinceError::NoMemory)?,
            answers: Vec::try_with_capacity_in(config.most_asks, alloc).map_err(SinceError::NoMemory)?,
            flush_out: true,
            born: now,
            last_ask: now,
            plant,
        })
    }

    /// Whether the helper is ending (the answers left to write, then exit).
    pub(crate) fn is_dead(&self) -> bool {
        matches!(self.state, State::Dead(_))
    }

    /// The watch told `names` (relative to the checkout, `""` the checkout itself); `lost`: it
    /// dropped some it cannot name.
    pub(crate) fn heard<'n>(&mut self, names: impl IntoIterator<Item = &'n str>, lost: bool) -> Result<Step, SinceError> {
        if self.is_dead() {
            // Every ask is refused from here: nothing heard can be used.
            return Ok(Step::default());
        }
        if lost && self.plant != SincePlant::OverflowIgnored {
            return self.die(Death::Fault(Fault::Overflowed));
        }
        for name in names {
            if name.is_empty() {
                return self.die(Death::Fault(Fault::RootChanged));
            }
            self.keep(name);
        }
        Ok(Step::default())
    }

    /// The watch, or a flush of it, failed.
    pub(crate) fn failed(&mut self, fault: Fault) -> Result<Step, SinceError> {
        if self.is_dead() {
            return Ok(Step::default());
        }
        self.die(Death::Fault(fault))
    }

    /// The helper's binary was replaced ([`Death::Replaced`]): every ask waiting, and every
    /// later one, is refused for it, and the helper exits.
    pub(crate) fn replaced(&mut self) -> Result<Step, SinceError> {
        if self.is_dead() {
            return Ok(Step::default());
        }
        self.die(Death::Replaced)
    }

    /// A request asks what changed since `since` (`None`: it saved no place), at `now`.
    pub(crate) fn asked(&mut self, id: AskId, since: Option<Place>, now: Nanos) -> Result<Step, SinceError> {
        self.last_ask = now;
        if let State::Dead(death) = self.state {
            self.answer(id, Answer::CannotVouch { why: CannotVouch::Dead(death), place: None })?;
            return Ok(Step::default());
        }
        if self.plant == SincePlant::NoFlush {
            // The planted bug: no barrier, so changes still queued are not yet heard.
            let place = self.issue();
            let answer = self.answer_for(since, place);
            self.answer(id, answer)?;
            return Ok(Step::default());
        }
        if self.waiting.len() == self.config.most_asks {
            let most = self.config.most_asks;
            self.answer(id, Answer::CannotVouch { why: CannotVouch::TooManyAsks { most }, place: None })?;
            return Ok(Step::default());
        }
        let covered = !self.flush_out || self.plant == SincePlant::JoinOutstandingFlush;
        let since = match since {
            Some(since) => WaitingSince::WithPlace { since, covered },
            None => WaitingSince::WithoutPlace { covered },
        };
        // Within the capacity reserved when made: checked above.
        self.waiting.push(Waiting { id, since });
        if self.flush_out {
            return Ok(Step::default());
        }
        self.flush_out = true;
        Ok(Step { flush: true, exit: None })
    }

    /// The flush asked last completed: every change queued when it was asked has been heard.
    pub(crate) fn flushed(&mut self) -> Result<Step, SinceError> {
        if !self.flush_out {
            return Err(SinceError::FlushNotAsked);
        }
        self.flush_out = false;
        if self.is_dead() {
            return Ok(Step::default());
        }
        self.state = State::Live;
        let place = self.issue();
        // Compact in arrival order. Even after backpressure, keep exactly the
        // deferred asks and the suffix we have not examined yet.
        let mut kept = 0;
        let count = self.waiting.len();
        for at in 0..count {
            let mut ask = self.waiting[at];
            let (since, covered) = match &mut ask.since {
                WaitingSince::WithPlace { since, covered } => (Some(*since), covered),
                WaitingSince::WithoutPlace { covered } => (None, covered),
            };
            if !*covered {
                *covered = true;
                self.waiting[kept] = ask;
                kept += 1;
                continue;
            }
            let answer = self.answer_for(since, place);
            if let Err(error) = self.answer(ask.id, answer) {
                self.waiting.as_mut_slice().copy_within(at + 1.., kept);
                self.waiting.truncate(kept + (count - at - 1));
                return Err(error);
            }
        }
        self.waiting.truncate(kept);
        self.flush_out = kept != 0;
        Ok(Step { flush: self.flush_out, exit: None })
    }

    /// The time is `now`: past the expiry the helper ends.
    pub(crate) fn tick(&mut self, now: Nanos) -> Result<Step, SinceError> {
        if self.is_dead() {
            return Ok(Step::default());
        }
        if now >= self.last_ask.after(self.config.idle) || now >= self.born.after(self.config.held_most) {
            return self.die(Death::Expired);
        }
        Ok(Step::default())
    }

    /// The next answer to write, in the order decided. Taken before the next call, and its
    /// names ([`Watcher::names_since`]) read before the next call too.
    pub(crate) fn take_answer(&mut self) -> Option<(AskId, Answer)> {
        match self.answers.is_empty() {
            true => None,
            false => Some(self.answers.remove_shift(0)),
        }
    }

    /// The names heard since `since` (an [`Answer::Vouched`]'s): unsorted, a name possibly more
    /// than once, a folder covering what is under it.
    pub(crate) fn names_since(&self, since: Place) -> impl Iterator<Item = &str> + '_ {
        self.kept.iter().filter(move |kept| kept.tag >= since.seq).map(|kept| name_of(&self.names, kept))
    }

    /// The answer to an ask from `since`, once `place` is issued.
    fn answer_for(&mut self, since: Option<Place>, place: Place) -> Answer {
        let refuse = |why| Answer::CannotVouch { why, place: Some(place) };
        let Some(since) = since else { return refuse(CannotVouch::NoPlace) };
        if since.instance != self.instance && self.plant != SincePlant::OtherInstanceAccepted {
            return refuse(CannotVouch::OtherInstance { asked: since.instance, here: self.instance });
        }
        // The place just issued is newer than any a request can hold.
        if since.seq == 0 || since.seq >= place.seq {
            return refuse(CannotVouch::NotIssued { seq: since.seq, newest: place.seq - 1 });
        }
        if since.seq < self.vouch_from {
            return refuse(CannotVouch::Forgotten { seq: since.seq, from: self.vouch_from });
        }
        self.newest_asked = self.newest_asked.max(since.seq);
        Answer::Vouched { since: Place { instance: self.instance, seq: since.seq }, place }
    }

    fn answer(&mut self, id: AskId, answer: Answer) -> Result<(), SinceError> {
        if self.answers.len() == self.config.most_asks {
            return Err(SinceError::AnswersNotTaken { most: self.config.most_asks });
        }
        self.answers.push((id, answer));
        Ok(())
    }

    fn issue(&mut self) -> Place {
        self.seq += 1;
        Place { instance: self.instance, seq: self.seq }
    }

    /// The helper ends for `death`: every ask waiting is refused for it.
    fn die(&mut self, death: Death) -> Result<Step, SinceError> {
        self.state = State::Dead(death);
        while let Some(ask) = self.waiting.pop() {
            self.answer(ask.id, Answer::CannotVouch { why: CannotVouch::Dead(death), place: None })?;
        }
        self.kept.clear();
        self.names.clear();
        Ok(Step { flush: false, exit: Some(death) })
    }

    /// `name`, heard now, kept with the newest place's tag, room made first.
    fn keep(&mut self, name: &str) {
        // No place it could serve: none issued yet, or all forgotten since the newest.
        if self.seq < self.vouch_from {
            return;
        }
        if name.len() > MOST_NAME {
            // Longer than any path the system makes: its folder stands for it (a `/` is a
            // character's boundary).
            let cut = name.as_bytes()[..MOST_NAME].iter().rposition(|byte| *byte == b'/').unwrap_or(0);
            return self.keep_cut(&name[..cut]);
        }
        self.keep_cut(name);
    }

    fn keep_cut(&mut self, name: &str) {
        if name.is_empty() {
            // The checkout itself stands for it: nothing can be vouched for.
            self.forget(self.seq + 1);
            return;
        }
        if !self.room(name.len()) {
            self.make_room(name.len());
            if self.seq < self.vouch_from {
                return;
            }
        }
        let at = u32::try_from(self.names.len()).unwrap_or(u32::MAX);
        let len = u32::try_from(name.len()).unwrap_or(u32::MAX);
        // Within the capacities reserved when made: `room` said so.
        self.names.extend_from_slice(name.as_bytes());
        self.kept.push(Kept { at, len, tag: self.seq });
    }

    fn room(&self, len: usize) -> bool {
        self.kept.len() < self.config.most_paths && self.names.len() + len <= self.config.most_bytes
    }

    /// Room for a name of `len` bytes: each name once; then the places before the newest one a
    /// request came back with forgotten; then all of them.
    fn make_room(&mut self, len: usize) {
        self.compact(self.vouch_from);
        if self.room(len) {
            return;
        }
        let floor = self.newest_asked.max(self.vouch_from);
        if floor > self.vouch_from {
            self.raise(floor);
            self.compact(floor);
            if self.room(len) {
                return;
            }
        }
        self.forget(self.seq + 1);
    }

    /// Every place before `floor` is no longer vouched for.
    fn raise(&mut self, floor: u64) {
        if self.plant != SincePlant::ForgetSilently {
            self.vouch_from = self.vouch_from.max(floor);
        }
    }

    /// Nothing kept serves a place before `floor`: all dropped.
    fn forget(&mut self, floor: u64) {
        self.raise(floor);
        self.kept.clear();
        self.names.clear();
    }

    /// The names tagged `floor` or later, each once with its newest tag, copied down.
    fn compact(&mut self, floor: u64) {
        let names = &self.names;
        self.kept.retain(|kept| kept.tag >= floor);
        self.kept.sort_unstable_by(|a, b| name_of(names, a).cmp(name_of(names, b)).then(b.tag.cmp(&a.tag)));
        // The first of each name, its newest tag, is kept.
        self.kept.dedup_by(|later, first| name_of(names, later) == name_of(names, first));
        self.spare.clear();
        for kept in self.kept.iter_mut() {
            let at = u32::try_from(self.spare.len()).unwrap_or(u32::MAX);
            // At most the bytes `names` held: within the capacity reserved when made.
            self.spare.extend_from_slice(name_of(&self.names, kept).as_bytes());
            kept.at = at;
        }
        core::mem::swap(&mut self.names, &mut self.spare);
    }
}

/// A kept name's text: its bytes were a `&str` when kept.
fn name_of<'n, A: Allocator>(names: &'n Vec<u8, A>, kept: &Kept) -> &'n str {
    let start = usize::try_from(kept.at).unwrap_or(usize::MAX);
    let end = start.saturating_add(usize::try_from(kept.len).unwrap_or(usize::MAX));
    // Kept whole from a `&str` (`keep_cut`), so in range and UTF-8.
    names.get(start..end).and_then(|bytes| core::str::from_utf8(bytes).ok()).unwrap_or("")
}

/// Whether `path` is `name` or under it: what a name told covers.
pub fn covers(name: &str, path: &str) -> bool {
    match path.strip_prefix(name) {
        Some(rest) => rest.is_empty() || rest.starts_with('/'),
        None => false,
    }
}

#[cfg(test)]
mod tests {
    //! The change watcher's simulation (rules 43 and 64; since.rs): a model checkout changed by a
    //! tape (files written, made and removed, folders made, removed and renamed, nested), two
    //! requests that ask what changed since their saved place, read the checkout some steps later
    //! and save the place they were given, and a source of changes between them.
    //!
    //! Two sources behind one seam, each tested against the same oracle (rule 78):
    //!
    //! - the helper ([`Watcher`] under a simulated watch): the watch tells each change's names in
    //!   order, in batches whenever the tape says (one descriptor's events are ordered: nothing is
    //!   reordered); a flush completes only once what was queued when it was asked is told; changes
    //!   before the first flush may go unheard (the watch's start); the queue overflows when full
    //!   or when the tape says; the helper is killed, refused a watch (the watch limit) or expires,
    //!   and the next ask starts a new one with a new instance;
    //! - an FSEvents-shaped journal: one log that outlives every request, reset or truncated by the
    //!   tape.
    //!
    //! **The oracle**: when an answer vouches for what changed since place `P`, every path whose
    //! existence, kind or bytes differ between the checkout as the request read it (after it saved
    //! `P`) and the checkout when it asked is named, or a folder above it is. An answer that cannot
    //! vouch is correct by construction (every path is statted) and is not checked.
    //!
    //! The controls plant one bug each and must be caught: no flush before an answer, an ask joined
    //! to a flush asked before it, an overflow taken as whole, a place of a dead instance accepted,
    //! names dropped without forgetting the places they served.

    use core::fmt::Write as _;

    use blaze_own::{FixedString, FixedVec, Inline};
    use blaze_sim::{Broke, Config as SimConfig, Tape, check, control};

    use crate::journal_wire::since::{self, Answer, AskId, CannotVouch, Fault, Place, SincePlant, Step, Watcher};
    use crate::journal_wire::{Nanos, harness};

    /// A path of the model checkout: at most three folders deep, one letter a part.
    type Name = FixedString<24>;

    /// The most entries of the model checkout.
    const MOST_ENTRIES: usize = 40;
    /// The most names one answer carries here.
    const MOST_TOLD: usize = 32;
    /// The most names the simulated watch queues before it overflows.
    const QUEUE: usize = 12;
    /// The most helpers one case starts: each takes its tables from the case's buffer once.
    const MOST_HELPERS: u64 = 12;

    type Heap = Inline<65536>;

    #[derive(Clone, Copy)]
    struct Entry {
        path: Name,
        dir: bool,
        version: u32,
    }

    /// The model checkout.
    #[derive(Clone)]
    struct Tree {
        entries: FixedVec<Entry, MOST_ENTRIES>,
        next_version: u32,
    }

    fn name(text: &str) -> Name {
        let mut out = Name::new();
        let _fits = out.try_push_str(text);
        out
    }

    fn joined(parent: &str, leaf: &str) -> Option<Name> {
        let mut out = Name::new();
        if !parent.is_empty() {
            out.try_push_str(parent).ok()?;
            out.try_push_str("/").ok()?;
        }
        out.try_push_str(leaf).ok()?;
        Some(out)
    }

    impl Tree {
        fn new() -> Tree {
            Tree { entries: FixedVec::new(), next_version: 1 }
        }

        fn find(&self, path: &str) -> Option<&Entry> {
            self.entries.iter().find(|entry| entry.path.as_str() == path)
        }

        /// A folder to make something in: the root (`""`) or one of depth below 3.
        fn pick_dir(&self, tape: &Tape, avoid: Option<&str>) -> Name {
            let mut dirs: FixedVec<Name, { MOST_ENTRIES + 1 }> = FixedVec::new();
            let _root = dirs.push(Name::new());
            for entry in self.entries.iter().filter(|entry| entry.dir) {
                let shallow = entry.path.as_str().matches('/').count() < 2;
                let moved = avoid.is_some_and(|avoid| since::covers(avoid, entry.path.as_str()));
                if shallow && !moved {
                    let _room = dirs.push(entry.path);
                }
            }
            dirs[tape.index(dirs.len(), "folder")]
        }

        fn bump(&mut self) -> u32 {
            self.next_version += 1;
            self.next_version
        }

        /// One change the tape draws; the names a watch tells of it.
        fn change(&mut self, tape: &Tape) -> FixedVec<Name, 2> {
            let mut told = FixedVec::new();
            match tape.below(4, "change") {
                0 => {
                    let parent = self.pick_dir(tape, None);
                    let leaf = *tape.pick(&["x", "y"], "file").unwrap_or(&"x");
                    let Some(path) = joined(parent.as_str(), leaf) else { return told };
                    let version = self.bump();
                    match self.entries.iter().position(|entry| entry.path == path) {
                        Some(at) if self.entries[at].dir => return told,
                        Some(at) => self.entries[at].version = version,
                        None if self.entries.is_full() => return told,
                        None => {
                            let _room = self.entries.push(Entry { path, dir: false, version });
                        }
                    }
                    let _room = told.push(path);
                }
                1 => {
                    let parent = self.pick_dir(tape, None);
                    let leaf = *tape.pick(&["a", "b"], "folder name").unwrap_or(&"a");
                    let Some(path) = joined(parent.as_str(), leaf) else { return told };
                    if self.find(path.as_str()).is_some() || self.entries.is_full() {
                        return told;
                    }
                    let version = self.bump();
                    let _room = self.entries.push(Entry { path, dir: true, version });
                    let _room = told.push(path);
                }
                2 => {
                    let Some(gone) = self.entries.get(tape.index(self.entries.len(), "removed")).map(|entry| entry.path) else {
                        return told;
                    };
                    self.entries.retain(|entry| !since::covers(gone.as_str(), entry.path.as_str()));
                    let _room = told.push(gone);
                }
                _ => {
                    let Some(from) = self.entries.get(tape.index(self.entries.len(), "renamed")).map(|entry| entry.path) else {
                        return told;
                    };
                    let parent = self.pick_dir(tape, Some(from.as_str()));
                    let leaf = *tape.pick(&["a", "b", "x", "y"], "new name").unwrap_or(&"a");
                    let Some(to) = joined(parent.as_str(), leaf) else { return told };
                    if self.find(to.as_str()).is_some() || since::covers(from.as_str(), to.as_str()) {
                        return told;
                    }
                    // Every path under `from` moves under `to`; a path too long is refused whole.
                    let mut moved: FixedVec<(usize, Name), MOST_ENTRIES> = FixedVec::new();
                    for (at, entry) in self.entries.iter().enumerate() {
                        if since::covers(from.as_str(), entry.path.as_str()) {
                            let rest = &entry.path.as_str()[from.len()..];
                            let mut path = to;
                            if path.try_push_str(rest).is_err() {
                                return told;
                            }
                            let _room = moved.push((at, path));
                        }
                    }
                    for (at, path) in moved.iter() {
                        self.entries[*at].path = *path;
                    }
                    let _room = told.push(from);
                    let _room = told.push(to);
                }
            }
            told
        }
    }

    /// An answer as a request receives it: the names copied out.
    struct Reply {
        id: AskId,
        answer: Answer,
        names: FixedVec<Name, MOST_TOLD>,
    }

    type Replies = FixedVec<Reply, 8>;

    /// The seam as the simulation drives it: a change happens, the source takes a step of its own,
    /// a request asks.
    trait Source {
        fn told(&mut self, tape: &Tape, names: &[Name]);
        fn step(&mut self, tape: &Tape, now: Nanos, out: &mut Replies) -> Result<(), Broke>;
        fn ask(&mut self, tape: &Tape, id: AskId, since: Option<Place>, now: Nanos, out: &mut Replies) -> Result<(), Broke>;
    }

    fn reply(out: &mut Replies, id: AskId, answer: Answer, names: FixedVec<Name, MOST_TOLD>) -> Result<(), Broke> {
        out.push(Reply { id, answer, names }).map_err(|_| harness("more replies than asks"))
    }

    /// One helper: the core, the watch's queue, the flush out.
    struct Helper<'h> {
        core: Watcher<&'h Heap>,
        queue: FixedVec<Name, QUEUE>,
        /// Names the watch was told, and names delivered or dropped: the queue is the difference.
        enqueued: u64,
        delivered: u64,
        /// The queue overflowed: the next delivery says lost.
        overflowed: bool,
        /// The flush out: `enqueued` when it was asked.
        barrier: Option<u64>,
        /// The first flush completed: the watch is in place.
        started: bool,
        /// Asks not answered yet.
        asked: FixedVec<AskId, 4>,
    }

    impl Helper<'_> {
        /// The first `n` names queued, told as one batch.
        fn deliver(&mut self, n: usize, out: &mut Replies) -> Result<bool, Broke> {
            let mut batch: FixedVec<Name, QUEUE> = FixedVec::new();
            for _ in 0..n.min(self.queue.len()) {
                let _room = batch.push(self.queue.remove_shift(0));
                self.delivered += 1;
            }
            let lost = core::mem::take(&mut self.overflowed);
            let step = self.core.heard(batch.iter().map(|name| name.as_str()), lost).map_err(harness)?;
            self.handle(step, out)
        }

        /// The answers taken, the flush asked: `true` when the helper is to exit.
        fn handle(&mut self, step: Step, out: &mut Replies) -> Result<bool, Broke> {
            while let Some((id, answer)) = self.core.take_answer() {
                let mut names = FixedVec::new();
                if let Answer::Vouched { since, .. } = answer {
                    for told in self.core.names_since(since) {
                        names.push(name(told)).map_err(|_| harness("more names than an answer here carries"))?;
                    }
                }
                self.asked.retain(|it| *it != id);
                reply(out, id, answer, names)?;
            }
            if step.flush {
                self.barrier = Some(self.enqueued);
            }
            Ok(step.exit.is_some())
        }
    }

    struct HelperSource<'h> {
        heap: &'h Heap,
        helper: Option<Helper<'h>>,
        started: u64,
        plant: SincePlant,
    }

    /// Small tables, so compaction and forgetting happen within a case.
    fn sim_config() -> since::Config {
        since::Config { most_paths: 6, most_bytes: 40, most_asks: 4, idle: Nanos::secs(60), held_most: Nanos::secs(600) }
    }

    impl HelperSource<'_> {
        /// The helper gone: what it had not answered is answered by the broken socket.
        fn end(&mut self, out: &mut Replies) -> Result<(), Broke> {
            if let Some(helper) = self.helper.take() {
                for id in helper.asked.iter() {
                    reply(out, *id, Answer::CannotVouch { why: CannotVouch::NoHelper, place: None }, FixedVec::new())?;
                }
            }
            Ok(())
        }

        fn start(&mut self, tape: &Tape, now: Nanos) -> Result<(), Broke> {
            if self.started == MOST_HELPERS {
                return Ok(());
            }
            self.started += 1;
            // Random, as the driver draws it; the count in the top bits keeps two apart.
            let instance = (self.started << 48) | (tape.next_u64("instance") & 0xffff_ffff_ffff);
            let core = Watcher::planted_in(sim_config(), instance, now, self.heap, self.plant).map_err(harness)?;
            // Made with its first flush out.
            self.helper = Some(Helper { core, queue: FixedVec::new(), enqueued: 0, delivered: 0, overflowed: false, barrier: Some(0), started: false, asked: FixedVec::new() });
            Ok(())
        }
    }

    impl Source for HelperSource<'_> {
        fn told(&mut self, tape: &Tape, names: &[Name]) {
            let Some(helper) = self.helper.as_mut() else { return };
            for told in names {
                // Before the first flush completes the watch may not be in place: a change then
                // may go unheard (Effect::Watch's contract), and no place is issued before it.
                if !helper.started && tape.coin("unheard before the start") {
                    continue;
                }
                helper.enqueued += 1;
                if helper.queue.push(*told).is_err() {
                    helper.delivered += 1;
                    helper.overflowed = true;
                }
            }
        }

        fn step(&mut self, tape: &Tape, now: Nanos, out: &mut Replies) -> Result<(), Broke> {
            let Some(helper) = self.helper.as_mut() else { return Ok(()) };
            let exit = match tape.weighted(&[6, 5, 1, 1, 1, 2], "helper step") {
                0 => {
                    let n = 1 + tape.index(helper.queue.len().max(1), "delivered");
                    helper.deliver(n, out)?
                }
                1 => {
                    let Some(barrier) = helper.barrier else { return Ok(()) };
                    // What was queued when the flush was asked is told before it completes.
                    let owed = usize::try_from(barrier.saturating_sub(helper.delivered)).unwrap_or(usize::MAX);
                    if (owed > 0 || helper.overflowed) && helper.deliver(owed, out)? {
                        return self.end(out);
                    }
                    let Some(helper) = self.helper.as_mut() else { return Ok(()) };
                    helper.barrier = None;
                    helper.started = true;
                    let step = helper.core.flushed().map_err(harness)?;
                    helper.handle(step, out)?
                }
                2 => {
                    helper.delivered = helper.enqueued;
                    helper.queue.clear();
                    helper.overflowed = true;
                    helper.deliver(0, out)?
                }
                3 => true,
                4 => {
                    let step = helper.core.failed(Fault::WatchRefused { watched: 7, limit: Some(8192) }).map_err(harness)?;
                    helper.handle(step, out)?
                }
                _ => {
                    let step = helper.core.tick(now).map_err(harness)?;
                    helper.handle(step, out)?
                }
            };
            if exit {
                self.end(out)?;
            }
            Ok(())
        }

        fn ask(&mut self, tape: &Tape, id: AskId, since: Option<Place>, now: Nanos, out: &mut Replies) -> Result<(), Broke> {
            let Some(helper) = self.helper.as_mut() else {
                // Nothing answers on the socket: the request stats all and starts a helper.
                reply(out, id, Answer::CannotVouch { why: CannotVouch::NoHelper, place: None }, FixedVec::new())?;
                return self.start(tape, now);
            };
            helper.asked.push(id).map_err(|_| harness("more asks in flight than requests"))?;
            let step = helper.core.asked(id, since, now).map_err(harness)?;
            if helper.handle(step, out)? {
                self.end(out)?;
            }
            Ok(())
        }
    }

    /// The macOS source's contract: a journal that outlives every request, reset or truncated.
    struct JournalSource {
        id: u64,
        resets: u64,
        /// The oldest change kept, and the next change's number.
        first: u64,
        next: u64,
        log: FixedVec<(u64, Name), MOST_TOLD>,
    }

    impl Source for JournalSource {
        fn told(&mut self, _tape: &Tape, names: &[Name]) {
            for told in names {
                if self.log.is_full() {
                    // Truncated: the oldest change is no longer reached.
                    self.log.remove_shift(0);
                    self.first = self.log.first().map_or(self.next, |(seq, _)| *seq);
                }
                let _room = self.log.push((self.next, *told));
                self.next += 1;
            }
        }

        fn step(&mut self, tape: &Tape, _now: Nanos, _out: &mut Replies) -> Result<(), Broke> {
            if tape.one_in(12, "journal reset") {
                self.resets += 1;
                self.id = (self.resets << 48) | (tape.next_u64("journal id") & 0xffff_ffff_ffff);
                self.log.clear();
                self.first = 1;
                self.next = 1;
            }
            Ok(())
        }

        fn ask(&mut self, _tape: &Tape, id: AskId, since: Option<Place>, _now: Nanos, out: &mut Replies) -> Result<(), Broke> {
            let place = Place { instance: self.id, seq: self.next };
            let refuse = |why| Answer::CannotVouch { why, place: Some(place) };
            let answer = match since {
                None => refuse(CannotVouch::NoPlace),
                Some(since) if since.instance != self.id => refuse(CannotVouch::OtherInstance { asked: since.instance, here: self.id }),
                Some(since) if since.seq > self.next => refuse(CannotVouch::NotIssued { seq: since.seq, newest: self.next }),
                Some(since) if since.seq < self.first => refuse(CannotVouch::Forgotten { seq: since.seq, from: self.first }),
                Some(since) => Answer::Vouched { since, place },
            };
            let mut names = FixedVec::new();
            if let Answer::Vouched { since, .. } = answer {
                for (_, told) in self.log.iter().filter(|(seq, _)| *seq >= since.seq) {
                    let _room = names.push(*told);
                }
            }
            reply(out, id, answer, names)
        }
    }

    /// A request between its asks.
    #[derive(Clone)]
    enum Client {
        /// It read `read` after saving `saved`.
        Idle { saved: Option<Place>, read: Tree },
        /// It asked as `id`, the checkout then `at_ask`.
        Waiting { id: AskId, read: Tree, at_ask: Tree },
        /// Answered; it reads at a later step and saves `place`.
        ToRead { place: Option<Place> },
    }

    /// The oracle (the module's doc).
    fn vouched(read: &Tree, at_ask: &Tree, names: &[Name], from: Place) -> Result<(), Broke> {
        let named = |path: &str| names.iter().any(|told| since::covers(told.as_str(), path));
        let moved = |entry: &Entry, now: Option<&Entry>| now.map_or(true, |now| now.dir != entry.dir || now.version != entry.version);
        let before = read.entries.iter().filter(|entry| moved(entry, at_ask.find(entry.path.as_str())));
        let made = at_ask.entries.iter().filter(|entry| read.find(entry.path.as_str()).is_none());
        for entry in before.chain(made) {
            if !named(entry.path.as_str()) {
                let mut why: FixedString<160> = FixedString::new();
                let _fits = write!(why, "{} changed after place {from} but was not named ({} names told)", entry.path, names.len());
                // blaze-sim's finding is a `String`: made only when the oracle fails.
                return Err(Broke::Oracle(why.as_str().into()));
            }
        }
        Ok(())
    }

    fn run_with(tape: &Tape, source: &mut dyn Source) -> Result<(), Broke> {
        let mut world = Tree::new();
        let mut clients = [Client::Idle { saved: None, read: world.clone() }, Client::Idle { saved: None, read: world.clone() }];
        let mut now = Nanos(0);
        let mut next_id = 0;
        let mut replies = Replies::new();
        let steps = tape.range(1..240, "steps");
        for _ in 0..steps {
            now = now.after(Nanos::secs(tape.below(8, "seconds")));
            match tape.weighted(&[5, 5, 2, 2], "step") {
                0 => {
                    let told = world.change(tape);
                    source.told(tape, &told);
                }
                1 => source.step(tape, now, &mut replies)?,
                2 => {
                    let at = tape.index(clients.len(), "asker");
                    let asking = match &clients[at] {
                        Client::Idle { saved, read } => Some((*saved, read.clone())),
                        Client::Waiting { .. } | Client::ToRead { .. } => None,
                    };
                    if let Some((since, read)) = asking {
                        next_id += 1;
                        let id = AskId(next_id);
                        clients[at] = Client::Waiting { id, read, at_ask: world.clone() };
                        source.ask(tape, id, since, now, &mut replies)?;
                    }
                }
                _ => {
                    let at = tape.index(clients.len(), "reader");
                    if let Client::ToRead { place } = clients[at] {
                        clients[at] = Client::Idle { saved: place, read: world.clone() };
                    }
                }
            }
            while let Some(reply) = replies.pop() {
                let Some(at) = clients.iter().position(|client| matches!(client, Client::Waiting { id, .. } if *id == reply.id)) else {
                    return Err(harness("an answer to an ask no request made"));
                };
                let Client::Waiting { read, at_ask, .. } = &clients[at] else { return Err(harness("not waiting")) };
                let place = match reply.answer {
                    Answer::Vouched { since, place } => {
                        vouched(read, at_ask, &reply.names, since)?;
                        Some(place)
                    }
                    Answer::CannotVouch { place, .. } => place,
                };
                clients[at] = Client::ToRead { place };
            }
        }
        Ok(())
    }

    fn run_helper(tape: &Tape, plant: SincePlant) -> Result<(), Broke> {
        let heap = Heap::new();
        let mut source = HelperSource { heap: &heap, helper: None, started: 0, plant };
        run_with(tape, &mut source)
    }

    fn run_journal(tape: &Tape) -> Result<(), Broke> {
        let mut source = JournalSource { id: 1 << 48, resets: 1, first: 1, next: 1, log: FixedVec::new() };
        run_with(tape, &mut source)
    }

    /// The invariant: the change watcher names every change since a valid saved place after a flush barrier or refuses to vouch on overflow, dead instance, or forgotten place.
    #[test]
    fn the_helper_names_every_change_since_a_place_or_cannot_vouch() {
        check(SimConfig::cases(3000), |tape| run_helper(tape, SincePlant::None));
    }

    #[test]
    fn the_journal_source_meets_the_same_oracle() {
        check(SimConfig::cases(1000), |tape| run_journal(tape));
    }

    #[test]
    fn the_oracle_catches_an_answer_with_no_flush() {
        control(SimConfig::cases(4000), SincePlant::None, SincePlant::NoFlush, "not named", |tape, plant| run_helper(tape, plant));
    }

    #[test]
    fn the_oracle_catches_an_ask_joined_to_an_earlier_flush() {
        control(SimConfig::cases(6000), SincePlant::None, SincePlant::JoinOutstandingFlush, "not named", |tape, plant| run_helper(tape, plant));
    }

    #[test]
    fn the_oracle_catches_an_overflow_taken_as_whole() {
        control(SimConfig::cases(4000), SincePlant::None, SincePlant::OverflowIgnored, "not named", |tape, plant| run_helper(tape, plant));
    }

    #[test]
    fn the_oracle_catches_a_place_of_a_dead_instance_accepted() {
        control(SimConfig::cases(6000), SincePlant::None, SincePlant::OtherInstanceAccepted, "not named", |tape, plant| run_helper(tape, plant));
    }

    #[test]
    fn the_oracle_catches_names_dropped_without_forgetting_their_places() {
        control(SimConfig::cases(6000), SincePlant::None, SincePlant::ForgetSilently, "not named", |tape, plant| run_helper(tape, plant));
    }

    /// The walk through one quiet interval, by hand: the first flush issues place 1; an ask with
    /// no place is refused with place 2; a name heard after it is named since place 2; an ask from
    /// another instance is refused; a place survives its bytes.
    #[test]
    fn a_quiet_interval_is_vouched_for_by_name() {
        let heap = Heap::new();
        let config = sim_config();
        let Ok(mut core) = Watcher::new_in(config, 7, Nanos(0), &heap) else { panic!("tables in the buffer") };
        assert_eq!(core.flushed(), Ok(Step::default()));
        assert_eq!(core.asked(AskId(1), None, Nanos(1)), Ok(Step { flush: true, exit: None }));
        assert_eq!(core.flushed(), Ok(Step::default()));
        let first = Place { instance: 7, seq: 2 };
        assert_eq!(core.take_answer(), Some((AskId(1), Answer::CannotVouch { why: CannotVouch::NoPlace, place: Some(first) })));
        assert_eq!(core.heard(["src/lib.rs"], false), Ok(Step::default()));
        assert_eq!(core.asked(AskId(2), Some(first), Nanos(2)), Ok(Step { flush: true, exit: None }));
        assert_eq!(core.flushed(), Ok(Step::default()));
        let second = Place { instance: 7, seq: 3 };
        assert_eq!(core.take_answer(), Some((AskId(2), Answer::Vouched { since: first, place: second })));
        {
            // In its own block: the iterator borrows the core, which the asks below change.
            let mut names = core.names_since(first);
            assert_eq!(names.next(), Some("src/lib.rs"));
            assert_eq!(names.next(), None);
        }
        assert_eq!(core.names_since(second).count(), 0);
        let stranger = Place { instance: 8, seq: 2 };
        assert_eq!(core.asked(AskId(3), Some(stranger), Nanos(3)), Ok(Step { flush: true, exit: None }));
        assert_eq!(core.flushed(), Ok(Step::default()));
        let refused = core.take_answer();
        assert!(matches!(refused, Some((AskId(3), Answer::CannotVouch { why: CannotVouch::OtherInstance { asked: 8, here: 7 }, .. }))));
        assert_eq!(Place::decode(&second.encode()), Some(second));
        assert_eq!(Place::decode(&[0; Place::BYTES]), None);
    }

    /// An overflow ends the helper, refusing what waits, and the line printed names it.
    #[test]
    fn an_overflow_refuses_what_waits_and_says_why() {
        let heap = Heap::new();
        let Ok(mut core) = Watcher::new_in(sim_config(), 7, Nanos(0), &heap) else { panic!("tables in the buffer") };
        assert_eq!(core.flushed(), Ok(Step::default()));
        assert_eq!(core.asked(AskId(1), None, Nanos(1)), Ok(Step { flush: true, exit: None }));
        let step = core.heard([], true);
        assert_eq!(step, Ok(Step { flush: false, exit: Some(since::Death::Fault(Fault::Overflowed)) }));
        let Some((AskId(1), Answer::CannotVouch { why, place: None })) = core.take_answer() else { panic!("the waiting ask is refused") };
        let mut line: FixedString<256> = FixedString::new();
        let _fits = write!(line, "{why}");
        assert!(line.as_str().contains("inotify's queue overflowed"), "{}", line.as_str());
        assert!(line.as_str().ends_with("every path is statted this request"), "{}", line.as_str());
    }
}
