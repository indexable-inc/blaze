//! The journal helper's session and wire (end-state.md D168 mechanism 4; rule 70): the process
//! a command may leave behind for one checkout, which holds that checkout's file-event stream
//! open and answers "what changed since place P, and the place now" over a Unix socket, so a
//! command pays a socket round trip and one barrier instead of making, replaying, flushing and
//! stopping streams (tempo, score-c1725wave42: "journal replayed" 99 ms on an edit, 141 ms on a
//! no-op, of which the streams' setup is nearly all).
//!
//! **What it is made of.** The answer's logic is `super::since::Watcher`, unchanged: places
//! issued at a flush's completion, names kept with the newest place's tag, one flush per ask
//! asked after the ask came, memory fixed when made, a forgotten place refused by name
//! ([`CannotVouch::Forgotten`]: "lost: sweep"), expiry by the times passed in. This module adds
//! what a process serving commands needs around it, sans-IO (rule 14):
//!
//! - the hello ([`Hello`]): the helper's version (the build id of its binary), its instance
//!   and the checkout it watches, the first frame on every connection;
//! - the ask ([`Ask`]): the command's version and its saved place. An ask of another version is
//!   refused with [`Death::Replaced`] and the helper ends: what it holds is only what the
//!   journal rebuilds, so the command's own build starts its own ([`Helper::asked`]). Its file
//!   replaced is the same death ([`Helper::binary_replaced`]), from the driver's check of its
//!   executable's identity at each ask and each tick;
//! - the checkout gone: [`Helper::checkout_gone`], the watch's root-changed fault;
//! - the command's side ([`Asking`]): connect, hello checked, ask, answer, each step under one
//!   deadline ([`ASK_DEADLINE`]); a missing socket, a stale one (refused: no process behind it),
//!   another checkout, a frame that does not parse and a passed deadline are each a typed
//!   [`NotAsked`], and the command replays the journal itself (journal_sweep.rs: the seam's
//!   other instantiation, `Replay`). That is the slot's other version, not a fallback (rule 3):
//!   both are complete answers to one question, the profile names which answered and why the
//!   other did not, and the simulation holds both to one oracle (rule 78).
//!
//! **The place's guarantee, with a live stream.** A place is issued when a flush completes, and
//! a flush on the live FSEvents stream is the cookie barrier the replay already uses (bstd
//! fs/journal.rs, "Why the flush"): the helper writes a cookie file under the checkout's
//! `.blaze` and the flush completes when the stream tells it, so every change made before the
//! ask came is heard before its answer. Its expected cost is the cookie's trip through
//! fseventsd on a stream made with latency 0 and `NoDefer`: not measured yet; the command's
//! `journal:` line prints the ask's whole time and the helper's barrier time beside it, and an
//! ask over [`ASK_DEADLINE`] is refused by its deadline, never waited out.
//!
//! **The socket.** [`socket_path`] under blaze's folder in the home, named by the checkout's
//! key, in [`SOCKET_FOLDER`], which the helper
//! before it listens and each command before it connects make the user's alone (mode 0700,
//! owned by the user, nothing in it another may write: bstd's private-folder check, the
//! store's): only this user can make an entry there, so a socket found there is this user's,
//! and only this user can reach it to connect. The socket is 0600 before
//! its name appears (blaze-core net.rs). The peer's uid read on accept (`getpeereid`) would be
//! a second wall; blaze-core's `Done::Accepted` carries none yet. One listener per checkout: a
//! helper that finds a live one there exits, one that finds a stale one replaces it. The
//! frames are a `u32` LE length, then one deterministic CBOR array whose first item is `FORM`.
//!
//! **What it never does** (rule 70): build, check, read a source file, or hold anything a
//! command's records do not rebuild. It exits after `IDLE` without an ask, when its checkout
//! is gone, when its binary is replaced, or on any fault of its stream (the core's deaths).

use core::alloc::Allocator;
use core::fmt;

use blaze_own::{AllocFailure, Vec};
use bstd::cbor;

use super::Nanos;
use super::since::{self, Answer, AskId, CannotVouch, Death, Fault, Place, SinceError, Step, Watcher};

/// The wire's form: a frame of another form is refused whole, never read in part.
pub(crate) const FORM: u64 = 1;

/// The sockets' folder, relative to blaze's folder in the home (`<HOME>/.blaze`, blaze-cli
/// store.rs `HOME_FOLDER`), one for every checkout of the user: made the user's alone (mode
/// 0700, checked owned by the user with nothing in it another may write) by the helper before
/// it listens and by a command before it connects, so a socket found there was made by this
/// user. Under the home, not the checkout (since 2026-11-21): the path's length is the home's
/// plus a constant, never the checkout's depth, so no checkout is too deep for a helper.
pub const SOCKET_FOLDER: &str = blaze_paths::home::names::JOURNAL;

/// Bytes of a socket's name in [`SOCKET_FOLDER`] ([`socket_path`]): 16 hex digits, `.sock`.
pub const SOCKET_NAME_BYTES: usize = 16 + ".sock".len();

/// Bytes of [`socket_path`]: the folder, a `/`, the name.
pub const SOCKET_PATH_BYTES: usize = SOCKET_FOLDER.len() + 1 + SOCKET_NAME_BYTES;

/// The checkout's socket, relative to blaze's folder in the home: `journal/<the first 8
/// bytes of its key in hex>.sock`, mode 0600 (blaze-core net.rs makes it so before its name
/// appears). Named by the key, never by a path (no absolute path in a name): two checkouts
/// whose keys share their first 8 bytes (2^-64 a pair) meet at one socket, where the hello's
/// whole key refuses the other's helper ([`NotAsked::OtherCheckout`]), never trusts it.
pub fn socket_path(key: &CheckoutKey) -> [u8; SOCKET_PATH_BYTES] {
    let mut out = [0u8; SOCKET_PATH_BYTES];
    let folder = SOCKET_FOLDER.as_bytes();
    out[..folder.len()].copy_from_slice(folder);
    out[folder.len()] = b'/';
    let name = &mut out[folder.len() + 1..];
    let [a, b, c, d, e, f, g, h, ..] = key.0;
    name[..16].copy_from_slice(&blaze_hex::encode_array::<8, 16>(&[a, b, c, d, e, f, g, h]));
    name[16..].copy_from_slice(b".sock");
    out
}

/// How long a command waits for the whole ask (connect, hello, ask, answer): a helper that
/// has not answered by then is not waited for (rule 18). Ten times the barrier's expected
/// trip, which the profile prints until it is measured.
pub const ASK_DEADLINE: Nanos = Nanos::millis(50);

/// A helper exits this long after its last ask (rule 70).
pub(crate) const IDLE: Nanos = Nanos::secs(30 * 60);

/// The most names one answer carries (the core's own cap, [`since::Config::new`]).
pub(crate) const MOST_NAMES: usize = 1 << 16;

/// The most bytes of one frame: the names' cap, their heads and the fixed fields.
pub(crate) const MOST_FRAME: usize = (8 << 20) + (MOST_NAMES * 4) + 256;

const HELLO: u64 = 0;
const ASK: u64 = 1;
const VOUCHED: u64 = 2;
const REFUSED: u64 = 3;

/// A blaze binary's version: its build id (the Mach-O `LC_UUID`, the ELF build-id note), at
/// most 32 bytes.
pub use bstd::host::BuildId as Version;

/// A place in the system's journal of changes as the driver's cursor encodes it (bstd
/// `Cursor::to_bytes`, 25 bytes), carried opaque: the place of the flush that issued a helper's
/// place (its cookie's event), which a command saves beside the helper's so a helper's death
/// costs it one replay from there, never a sweep of every row.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct JournalAt {
    bytes: [u8; JournalAt::MOST],
    len: u8,
}

impl JournalAt {
    /// The most bytes of one.
    pub const MOST: usize = 32;

    /// No place yet: before the first flush.
    pub(crate) const NONE: JournalAt = JournalAt { bytes: [0; JournalAt::MOST], len: 0 };

    /// `bytes` as a place: `None` when longer than [`JournalAt::MOST`].
    pub fn of(bytes: &[u8]) -> Option<JournalAt> {
        let mut out = [0; JournalAt::MOST];
        out.get_mut(..bytes.len())?.copy_from_slice(bytes);
        Some(JournalAt { bytes: out, len: u8::try_from(bytes.len()).ok()? })
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..usize::from(self.len)]
    }
}

/// The checkout a helper watches: the digest of its name as the helper's and the command's
/// drivers both reach it, so a socket of another checkout is refused by name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CheckoutKey(pub [u8; 32]);

/// The helper's first frame on a connection.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Hello {
    pub(crate) version: Version,
    pub(crate) instance: u64,
    pub(crate) checkout: CheckoutKey,
}

/// A command's ask.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Ask {
    pub version: Version,
    /// The place the command's stored answer saved: `None` for none.
    pub since: Option<Place>,
}

/// A planted bug of the helper's own, for the simulation's controls (rule 53).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum HelperPlant {
    None,
    /// An ask of another version is answered as one of its own: the helper survives a binary
    /// change.
    SurvivesReplace,
}

/// The helper's session: the core, and the identity every hello says (the module's doc).
pub struct Helper<A: Allocator + Copy> {
    core: Watcher<A>,
    hello: Hello,
    /// The journal's place of the newest place issued.
    journal: JournalAt,
    /// The ask of another version that ended this helper, its refusal not yet taken.
    replaced_ask: Option<AskId>,
    plant: HelperPlant,
}

impl<A: Allocator + Copy> Helper<A> {
    /// A helper of binary `version` for `checkout`, its core's tables in `alloc` (once), made
    /// with its first flush out (`Watcher::new_in`).
    pub fn new_in(config: since::Config, version: Version, checkout: CheckoutKey, instance: u64, now: Nanos, alloc: A) -> Result<Helper<A>, SinceError> {
        let core = Watcher::new_in(config, instance, now, alloc)?;
        Ok(Helper { core, hello: Hello { version, instance, checkout }, journal: JournalAt::NONE, replaced_ask: None, plant: HelperPlant::None })
    }

    /// As [`Helper::new_in`], with the core's and the session's plants.
    #[cfg(test)]
    pub(crate) fn planted_in(
        config: since::Config, hello: Hello, now: Nanos, alloc: A, core_plant: since::SincePlant, plant: HelperPlant,
    ) -> Result<Helper<A>, SinceError> {
        let core = Watcher::planted_in(config, hello.instance, now, alloc, core_plant)?;
        Ok(Helper { core, hello, journal: JournalAt::NONE, replaced_ask: None, plant })
    }

    /// What every connection is told first.
    pub fn hello(&self) -> Hello {
        self.hello
    }

    /// A command asks: of another version, the helper ends ([`Death::Replaced`]) and the ask
    /// is refused for it; else the core's `Watcher::asked`.
    pub fn asked(&mut self, id: AskId, ask: &Ask, now: Nanos) -> Result<Step, SinceError> {
        if ask.version != self.hello.version && self.plant != HelperPlant::SurvivesReplace {
            // The core refuses the asks it holds; this one is refused here, so the core's
            // answers' room (its `most_asks`) never has to hold one more.
            let step = self.core.replaced()?;
            self.replaced_ask = Some(id);
            return Ok(step);
        }
        self.core.asked(id, ask.since, now)
    }

    /// The driver found its own executable replaced (another inode or build id at its path).
    pub fn binary_replaced(&mut self) -> Result<Step, SinceError> {
        match self.plant {
            HelperPlant::SurvivesReplace => Ok(Step::default()),
            HelperPlant::None => self.core.replaced(),
        }
    }

    /// The checkout's folder is gone or moved: the watch's root changed.
    pub fn checkout_gone(&mut self) -> Result<Step, SinceError> {
        self.core.failed(Fault::RootChanged)
    }

    /// The watch told `names` (relative to the checkout); `lost`: it dropped some.
    pub fn heard<'n>(&mut self, names: impl IntoIterator<Item = &'n str>, lost: bool) -> Result<Step, SinceError> {
        self.core.heard(names, lost)
    }

    /// The flush asked last completed (its cookie was heard); `journal` is the cursor of the
    /// last batch the watch read, cookie's included (every change at or before it was told
    /// first, every one after it will be: the place and it are one moment). The
    /// answers it makes carry it: a command saves both places, so a helper's death costs the
    /// next command one replay from `journal`, never a sweep of every row.
    pub fn flushed(&mut self, journal: JournalAt) -> Result<Step, SinceError> {
        self.journal = journal;
        self.core.flushed()
    }

    /// The journal's place of the newest place issued ([`Helper::flushed`]); none before the
    /// first.
    pub fn journal(&self) -> JournalAt {
        self.journal
    }

    pub fn failed(&mut self, fault: Fault) -> Result<Step, SinceError> {
        self.core.failed(fault)
    }

    pub fn tick(&mut self, now: Nanos) -> Result<Step, SinceError> {
        self.core.tick(now)
    }

    pub fn take_answer(&mut self) -> Option<(AskId, Answer)> {
        if let Some(answer) = self.core.take_answer() {
            return Some(answer);
        }
        let id = self.replaced_ask.take()?;
        Some((id, Answer::CannotVouch { why: CannotVouch::Dead(Death::Replaced), place: None }))
    }

    pub fn names_since(&self, since: Place) -> impl Iterator<Item = &str> + '_ {
        self.core.names_since(since)
    }
}

/// Why a command's ask got no answer from a helper: the command replays the journal itself,
/// and the profile says this.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NotAsked {
    /// No socket at [`socket_path`]: no helper was started, or it exited and removed it.
    NoSocket,
    /// A socket with no process behind it (the connect was refused): a helper that died.
    Stale,
    /// The hello names another checkout.
    OtherCheckout,
    /// The hello is of another build: that helper ends at this ask, and this command's build
    /// starts its own.
    OtherVersion,
    /// The deadline passed at this step.
    Deadline { at: AskStep },
    /// A frame that does not parse, or the connection closed mid-ask.
    Broken { at: AskStep },
}

impl fmt::Display for NotAsked {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NotAsked::NoSocket => f.write_str("no helper's socket"),
            NotAsked::Stale => f.write_str("a stale helper's socket (nothing listens)"),
            NotAsked::OtherCheckout => f.write_str("the helper's socket is of another checkout"),
            NotAsked::OtherVersion => f.write_str("the helper is of another build"),
            NotAsked::Deadline { at } => write!(f, "the helper did not answer within {} ms ({at})", ASK_DEADLINE.0 / 1_000_000),
            NotAsked::Broken { at } => write!(f, "the helper's connection broke ({at})"),
        }
    }
}

/// Where in an ask a command is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AskStep {
    Connect,
    Hello,
    Answer,
}

impl fmt::Display for AskStep {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            AskStep::Connect => "connecting",
            AskStep::Hello => "waiting for its hello",
            AskStep::Answer => "waiting for its answer",
        })
    }
}

/// What the command's driver does next.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AskNext {
    /// Connect to [`socket_path`], by `Asking::deadline`.
    Connect,
    /// Read a frame (the hello, then the answer), by the deadline.
    Read,
    /// Write this ask, then read.
    Send(Ask),
    /// Answered: the names (in the answer's frame) and the place to save.
    Answered(AskAnswer),
    /// No helper answered: replay the journal, and start a helper when `start` says.
    Replay { why: NotAsked, start: bool },
}

/// A helper's answer as the command takes it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AskAnswer {
    /// `journal`: the journal's place of `place` ([`Helper::journal`]), saved beside it.
    Vouched { since: Place, place: Place, journal: JournalAt },
    /// The helper could not vouch: the command replays from the journal place it saved (every
    /// row statted when it saved none), and saves `place` where one was issued with ITS journal
    /// place `journal` (never the replay's end: the pair is one moment, so the next command's
    /// replay from it and the helper's names since it agree), and a helper is started when the
    /// refusal was its death.
    CannotVouch { why: CannotVouch, place: Option<Place>, journal: JournalAt },
}

/// The command's side of one ask (sans-IO): one deadline over every step.
#[derive(Clone, Copy, Debug)]
pub struct Asking {
    version: Version,
    checkout: CheckoutKey,
    since: Option<Place>,
    deadline: Nanos,
    step: AskStep,
    done: bool,
    /// The hello read: an answer's places must be of its instance, and its version this one.
    theirs: Option<Hello>,
}

/// A planted bug of the command's side, for the simulation's controls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum AskPlant {
    None,
    /// The deadline is not checked: a command waits on a helper that never answers.
    NoDeadline,
}

impl Asking {
    /// An ask from `since` by a command of `version` in `checkout`, begun at `now`: connect.
    pub fn new(version: Version, checkout: CheckoutKey, since: Option<Place>, now: Nanos) -> (Asking, AskNext) {
        let asking = Asking { version, checkout, since, deadline: now.after(ASK_DEADLINE), step: AskStep::Connect, done: false, theirs: None };
        (asking, AskNext::Connect)
    }

    /// The time every step of this ask ends by.
    #[cfg(test)]
    pub(crate) fn deadline(&self) -> Nanos {
        self.deadline
    }

    #[cfg(test)]
    pub(crate) fn is_done(&self) -> bool {
        self.done
    }

    fn end(&mut self, next: AskNext) -> AskNext {
        self.done = true;
        next
    }

    /// The connect's outcome: `Ok` connected; `Err(NotAsked::NoSocket | Stale)` refused.
    pub fn connected(&mut self, result: Result<(), NotAsked>) -> AskNext {
        match result {
            Ok(()) => {
                self.step = AskStep::Hello;
                AskNext::Read
            }
            Err(why) => self.end(AskNext::Replay { why, start: true }),
        }
    }

    /// The helper's hello was read.
    pub fn hello(&mut self, hello: &Hello) -> AskNext {
        if hello.checkout != self.checkout {
            return self.end(AskNext::Replay { why: NotAsked::OtherCheckout, start: false });
        }
        self.theirs = Some(*hello);
        self.step = AskStep::Answer;
        // Of another version, the ask is still sent: the helper ends at it ([`Helper::asked`]),
        // and its answer is refused here, so the next command's helper is this build's.
        AskNext::Send(Ask { version: self.version, since: self.since })
    }

    /// The helper's answer. Of a helper of another build it is not taken: that helper ended at
    /// this ask, and this command's build starts its own.
    pub fn answered(&mut self, answer: AskAnswer) -> AskNext {
        let Some(theirs) = self.theirs else {
            return self.end(AskNext::Replay { why: NotAsked::Broken { at: AskStep::Hello }, start: false });
        };
        if theirs.version != self.version {
            return self.end(AskNext::Replay { why: NotAsked::OtherVersion, start: true });
        }
        let issued = |place: Place| place.instance == theirs.instance && place.seq != 0;
        let valid = match answer {
            AskAnswer::Vouched { since, place, .. } => {
                self.since == Some(since) && issued(since) && issued(place) && since.seq < place.seq
            }
            AskAnswer::CannotVouch { place, .. } => place.is_none_or(issued),
        };
        if !valid {
            return self.end(AskNext::Replay { why: NotAsked::Broken { at: AskStep::Answer }, start: false });
        }
        self.end(AskNext::Answered(answer))
    }

    /// The connection broke, or a frame did not parse.
    pub fn broke(&mut self) -> AskNext {
        let at = self.step;
        self.end(AskNext::Replay { why: NotAsked::Broken { at }, start: false })
    }

    /// The time is `now`: past the deadline the ask is given up (rule 18).
    pub fn tick(&mut self, now: Nanos) -> Option<AskNext> {
        self.tick_planted(now, AskPlant::None)
    }

    pub(crate) fn tick_planted(&mut self, now: Nanos, plant: AskPlant) -> Option<AskNext> {
        if self.done || now < self.deadline || plant == AskPlant::NoDeadline {
            return None;
        }
        let at = self.step;
        Some(self.end(AskNext::Replay { why: NotAsked::Deadline { at }, start: false }))
    }
}

/// Why a frame was refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WireError {
    Cbor(cbor::Error),
    OutOfMemory(AllocFailure),
    /// The frame's form is not `FORM`.
    Form(u64),
    /// Its kind is not the one expected here.
    Kind(u64),
    /// A version of no bytes or more than 32, a checkout key not 32 bytes, a refusal's code of
    /// none, a name that is not a relative path.
    Field(&'static str),
    /// The length word says more than `MOST_FRAME`, or less than the frame holds.
    Length(u64),
}

impl fmt::Display for WireError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            WireError::Cbor(error) => write!(f, "the journal helper's frame: {error}"),
            WireError::OutOfMemory(error) => write!(f, "reserving the journal helper's frame or names: {error}"),
            WireError::Form(form) => write!(f, "the journal helper's frame is of form {form}, not {FORM}"),
            WireError::Kind(kind) => write!(f, "the journal helper's frame is of kind {kind}, not the one expected here"),
            WireError::Field(what) => write!(f, "the journal helper's frame: {what}"),
            WireError::Length(len) => write!(f, "the journal helper's frame says {len} bytes (at most {MOST_FRAME})"),
        }
    }
}

impl From<cbor::Error> for WireError {
    #[inline]
    fn from(error: cbor::Error) -> Self {
        Self::Cbor(error)
    }
}

/// The frame's length word, then its body, appended: `body` writes the CBOR array.
fn framed<A: Allocator>(out: &mut Vec<u8, A>, names_len: usize, body: impl FnOnce(&mut Vec<u8, A>)) -> Result<(), WireError> {
    // At most nine CBOR heads (array and eight fields) and two 32-byte strings
    // outside the names. Each CBOR head occupies at most nine bytes.
    const FIXED: usize = 4 + 9 * 9 + 2 * 32;
    if names_len > MOST_FRAME {
        return Err(WireError::Length(bstd::int::Cast::<usize, u64>::widen(names_len)));
    }
    out.try_reserve(FIXED + names_len).map_err(WireError::OutOfMemory)?;
    let at = out.len();
    out.extend_from_slice(&[0; 4]);
    let start = out.len();
    body(out);
    let len = out.len().checked_sub(start).ok_or(WireError::Field("frame writer shortened its output"))?;
    if len > MOST_FRAME {
        out.truncate(at);
        return Err(WireError::Length(bstd::int::Cast::<usize, u64>::widen(len)));
    }
    let word = u32::try_from(len).map_err(|_| WireError::Length(bstd::int::Cast::<usize, u64>::widen(len)))?;
    out[at..start].copy_from_slice(&word.to_le_bytes());
    Ok(())
}

/// The length a frame's first four bytes say: `None` for fewer than four, refused past
/// `MOST_FRAME`.
pub fn frame_len(head: &[u8]) -> Option<Result<usize, WireError>> {
    let word = u32::from_le_bytes(head.get(..4)?.try_into().ok()?);
    let Ok(len) = usize::try_from(word) else { return Some(Err(WireError::Length(u64::from(word)))) };
    Some(if len > MOST_FRAME { Err(WireError::Length(u64::from(word))) } else { Ok(len) })
}

fn head(reader: &mut cbor::Reader<'_>, items: usize, kind: u64) -> Result<(), WireError> {
    reader.array_of(items)?;
    let form = reader.uint()?;
    if form != FORM {
        return Err(WireError::Form(form));
    }
    let got = reader.uint()?;
    if got != kind {
        return Err(WireError::Kind(got));
    }
    Ok(())
}

fn version_of(reader: &mut cbor::Reader<'_>) -> Result<Version, WireError> {
    Version::of(reader.bytes(32, "a version")?).ok_or(WireError::Field("a version of no bytes"))
}

impl Hello {
    /// `[FORM, 0, version, instance, checkout]`, framed.
    pub fn encode<A: Allocator>(&self, out: &mut Vec<u8, A>) -> Result<(), WireError> {
        framed(out, 0, |out| {
            cbor::array(out, 5);
            cbor::uint(out, FORM);
            cbor::uint(out, HELLO);
            cbor::bytes(out, self.version.as_bytes());
            cbor::uint(out, self.instance);
            cbor::bytes(out, &self.checkout.0);
        })
    }

    /// Of a frame's body (after its length word).
    pub fn decode(body: &[u8]) -> Result<Hello, WireError> {
        let mut reader = cbor::Reader::new(body);
        head(&mut reader, 5, HELLO)?;
        let version = version_of(&mut reader)?;
        let instance = reader.uint()?;
        let checkout = CheckoutKey(reader.fixed::<32>()?);
        reader.end()?;
        Ok(Hello { version, instance, checkout })
    }
}

impl Ask {
    /// `[FORM, 1, version, instance, seq]` (seq 0: no place), framed.
    pub fn encode<A: Allocator>(&self, out: &mut Vec<u8, A>) -> Result<(), WireError> {
        let place = self.since.unwrap_or(Place { instance: 0, seq: 0 });
        framed(out, 0, |out| {
            cbor::array(out, 5);
            cbor::uint(out, FORM);
            cbor::uint(out, ASK);
            cbor::bytes(out, self.version.as_bytes());
            cbor::uint(out, place.instance);
            cbor::uint(out, place.seq);
        })
    }

    pub fn decode(body: &[u8]) -> Result<Ask, WireError> {
        let mut reader = cbor::Reader::new(body);
        head(&mut reader, 5, ASK)?;
        let version = version_of(&mut reader)?;
        let instance = reader.uint()?;
        let seq = reader.uint()?;
        reader.end()?;
        Ok(Ask { version, since: (seq > 0).then_some(Place { instance, seq }) })
    }
}

/// A refusal's code and two details on the wire: one row per [`CannotVouch`] a helper sends
/// ([`CannotVouch::NoHelper`] is the command's own, never sent).
fn refusal_code(why: CannotVouch) -> (u64, u64, u64) {
    match why {
        CannotVouch::NoHelper => (0, 0, 0),
        CannotVouch::NoPlace => (1, 0, 0),
        CannotVouch::OtherInstance { asked, here } => (2, asked, here),
        CannotVouch::NotIssued { seq, newest } => (3, seq, newest),
        CannotVouch::Forgotten { seq, from } => (4, seq, from),
        CannotVouch::TooManyAsks { most } => (5, u64::try_from(most).unwrap_or(u64::MAX), 0),
        CannotVouch::Dead(Death::Expired) => (6, 0, 0),
        CannotVouch::Dead(Death::Replaced) => (7, 0, 0),
        CannotVouch::Dead(Death::Fault(Fault::Overflowed)) => (8, 0, 0),
        CannotVouch::Dead(Death::Fault(Fault::RootChanged)) => (9, 0, 0),
        CannotVouch::Dead(Death::Fault(Fault::WatchRefused { watched, limit })) => (10, watched, limit.map_or(0, |it| it.saturating_add(1))),
        CannotVouch::Dead(Death::Fault(Fault::WatchFailed)) => (11, 0, 0),
    }
}

fn refusal_of(code: u64, a: u64, b: u64) -> Result<CannotVouch, WireError> {
    Ok(match code {
        1 => CannotVouch::NoPlace,
        2 => CannotVouch::OtherInstance { asked: a, here: b },
        3 => CannotVouch::NotIssued { seq: a, newest: b },
        4 => CannotVouch::Forgotten { seq: a, from: b },
        5 => CannotVouch::TooManyAsks { most: usize::try_from(a).map_err(|_| WireError::Field("ask count"))? },
        6 => CannotVouch::Dead(Death::Expired),
        7 => CannotVouch::Dead(Death::Replaced),
        8 => CannotVouch::Dead(Death::Fault(Fault::Overflowed)),
        9 => CannotVouch::Dead(Death::Fault(Fault::RootChanged)),
        10 => CannotVouch::Dead(Death::Fault(Fault::WatchRefused { watched: a, limit: b.checked_sub(1) })),
        11 => CannotVouch::Dead(Death::Fault(Fault::WatchFailed)),
        _ => return Err(WireError::Field("a refusal's code of none")),
    })
}

fn check_name(name: &str) -> Result<(), WireError> {
    if name.len() > since::MOST_NAME {
        return Err(WireError::Field("a name told exceeds the name length limit"));
    }
    // Journal events can name Unix files such as "file:part" that portable RelPath rejects.
    let drive = matches!(name.as_bytes(), [b'a'..=b'z' | b'A'..=b'Z', b':', ..]);
    if drive || name.contains(['\0', '\\']) || name.split('/').any(|part| part.is_empty() || part == "." || part == "..") {
        return Err(WireError::Field("a name told that is not a relative path"));
    }
    Ok(())
}

/// An answer, framed: `[FORM, 2, instance, since, place, journal, [name...]]` when vouched
/// (each name once, sorted: the reader takes them as bstd `Changes::files` are; `journal` the
/// place's [`Helper::journal`], its bytes), else `[FORM, 3, code, a, b, instance, place,
/// journal]` (place 0: none issued, and `journal` empty).
pub fn encode_answer<'n, A: Allocator>(out: &mut Vec<u8, A>, answer: Answer, journal: JournalAt, names: &[&'n str]) -> Result<(), WireError> {
    if names.len() > MOST_NAMES {
        return Err(WireError::Field("too many names in an answer"));
    }
    let mut names_len = 0usize;
    for name in names {
        check_name(name)?;
        let len = bstd::int::Cast::<usize, u64>::widen(name.len());
        // MOST_NAMES * (MOST_NAME + 9) fits even on 32-bit targets.
        names_len += cbor::head_len(len) + name.len();
    }
    framed(out, names_len, |out| match answer {
        Answer::Vouched { since, place } => {
            cbor::array(out, 7);
            cbor::uint(out, FORM);
            cbor::uint(out, VOUCHED);
            cbor::uint(out, place.instance);
            cbor::uint(out, since.seq);
            cbor::uint(out, place.seq);
            cbor::bytes(out, journal.as_bytes());
            cbor::array(out, bstd::int::Cast::<usize, u64>::widen(names.len()));
            for name in names {
                cbor::text(out, name);
            }
        }
        Answer::CannotVouch { why, place } => {
            let (code, a, b) = refusal_code(why);
            let (place, journal) = match place {
                Some(place) => (place, journal),
                None => (Place { instance: 0, seq: 0 }, JournalAt::NONE),
            };
            cbor::array(out, 8);
            cbor::uint(out, FORM);
            cbor::uint(out, REFUSED);
            cbor::uint(out, code);
            cbor::uint(out, a);
            cbor::uint(out, b);
            cbor::uint(out, place.instance);
            cbor::uint(out, place.seq);
            cbor::bytes(out, journal.as_bytes());
        }
    })
}

/// Read an answer and borrow its names directly from the frame body.
pub fn decode_answer<'b>(body: &'b [u8], frame: &'b bstd::mem::Frame) -> Result<(AskAnswer, &'b [&'b str]), WireError> {
    let mut reader = cbor::Reader::new(body);
    let items = reader.array(8, "an answer's fields")?;
    let form = reader.uint()?;
    if form != FORM {
        return Err(WireError::Form(form));
    }
    let mut names: &[&str] = &[];
    let answer = match (reader.uint()?, items) {
        (VOUCHED, 7) => {
            let instance = reader.uint()?;
            let since = reader.uint()?;
            let place = reader.uint()?;
            let journal = JournalAt::of(reader.bytes(JournalAt::MOST, "a journal's place")?).ok_or(WireError::Field("a journal's place over 32 bytes"))?;
            let count = reader.array(MOST_NAMES, "an answer's names")?;
            let mut slots = Vec::try_with_capacity_in(count, frame).map_err(WireError::OutOfMemory)?;
            for _ in 0..count {
                let name = reader.text(since::MOST_NAME, "a name told")?;
                check_name(name)?;
                slots.push(name);
            }
            names = slots.into_bump_slice();
            AskAnswer::Vouched { since: Place { instance, seq: since }, place: Place { instance, seq: place }, journal }
        }
        (REFUSED, 8) => {
            let why = refusal_of(reader.uint()?, reader.uint()?, reader.uint()?)?;
            let instance = reader.uint()?;
            let seq = reader.uint()?;
            let journal = JournalAt::of(reader.bytes(JournalAt::MOST, "a journal's place")?).ok_or(WireError::Field("a journal's place over 32 bytes"))?;
            if seq == 0 && (instance != 0 || !journal.as_bytes().is_empty()) {
                return Err(WireError::Field("a refusal without a place carries an instance or journal"));
            }
            AskAnswer::CannotVouch { why, place: (seq > 0).then_some(Place { instance, seq }), journal }
        }
        (kind, _) => return Err(WireError::Kind(kind)),
    };
    reader.end()?;
    Ok((answer, names))
}

#[cfg(test)]
mod tests {
    //! The journal helper's simulation (rules 43, 64 and 78; helper.rs): commands, the helper,
    //! file changes, the helper's deaths and restarts, a stale socket, a hung helper and a binary
    //! replaced, interleaved by one tape.
    //!
    //! **The model.** A checkout of six files, changed by the tape; a journal that outlives every
    //! process (each change an id, as FSEvents' are); at most one helper, its watch's queue told in
    //! order and in batches when the tape says, its flush completing only once what was queued
    //! when it was asked is told, its first flush the moment its watch is in place (a change before
    //! it may go unheard), its queue overflowing when full; the socket: none, live, or stale (a
    //! helper killed leaves its file). Two commands, each: ask (connect, hello, ask, answer, under
    //! [`helper::ASK_DEADLINE`]), take the answer or replay the journal from the journal place it
    //! saved (the seam's two instantiations), read the checkout a step or more later, save both
    //! places. The tape kills the helper, hangs it (it stops answering, the socket still accepts),
    //! replaces the binary (the next commands are of the new build; the helper's driver sees its
    //! file changed at its next tick), and advances the clock.
    //!
    //! **The oracle.**
    //! 1. Every command's changed set, from the helper or from its own replay, names every file
    //!    whose bytes differ between the checkout as the command last read it and as it was when
    //!    it asked (a fresh replay from its place names exactly those, or more).
    //! 2. No command is still waiting on an ask past its deadline.
    //! 3. Two commands get consistent places: of one helper, a command whose ask began after
    //!    another's answer was delivered is given a newer place.
    //! 4. A helper of an old build does not outlive its replacement: no three asks in a row of the
    //!    new build meet it.
    //! 5. The differential (blaze-cli journal_ask.rs `Both`): a vouched answer names every file the
    //!    command's own replay would, from the journal place saved beside the helper's place to the
    //!    ask. Its precondition is the pair being one moment: a place's journal place is where the
    //!    watch had read to when the place was issued (the last change heard), on a refusal too.
    //!
    //! **The controls**, each a planted bug the oracle must catch: the helper answers before its
    //! flush's cookie (no barrier); its barrier is the current event id instead of a cookie
    //! ([`Barrier::EventId`]: a change still in the kernel's queue has no id yet); it survives a
    //! binary change; its cap drops names without forgetting the places they served; it vouches
    //! past events its watch dropped; and the command's ask has no deadline.
    //!
    //! **The pipeline** a change goes through ([`Barrier`]): noted by the kernel, given its id by
    //! fseventsd in order (a tape step reads on), delivered to the stream. Only a change with its
    //! id is delivered; a cookie heard means every change noted before it has its id.

    use std::vec::Vec as StdVec;

    use blaze_own::testing::TestHeap;
    use blaze_own::{Inline, format_in};
    use blaze_sim::{Broke, Config, Tape, check, control};

    use crate::journal_wire::helper::{self, AskAnswer, AskNext, AskPlant, Asking, CheckoutKey, Hello, Helper, HelperPlant, JournalAt, NotAsked, Version};
    use crate::journal_wire::since::{self, Answer, AskId, CannotVouch, Place, SincePlant, Step};
    use crate::journal_wire::{Nanos, harness, oracle};

    type Heap = Inline<65536>;

    const FILES: usize = 6;
    const NAMES: [&str; FILES] = ["a", "b", "c/d", "c/e", "f", "g"];
    /// The most names the simulated watch queues before it overflows.
    const QUEUE: usize = 12;
    /// The most helpers one case starts: each takes its tables from the case's buffer once.
    const MOST_HELPERS: u64 = 12;
    const CHECKOUT: CheckoutKey = CheckoutKey([7; 32]);

    fn version(build: u64) -> Version {
        let Some(version) = Version::of(&build.to_le_bytes()) else { panic!("eight bytes are a version") };
        version
    }

    /// The simulated journal's length as the wire carries a journal's place (the driver's cursor,
    /// opaque to the helper).
    fn at_of(log: u64) -> JournalAt {
        let Some(at) = JournalAt::of(&log.to_le_bytes()) else { panic!("eight bytes are a journal's place") };
        at
    }

    /// [`at_of`] read back, as the command's driver reads a journal's place (blaze-cli
    /// journal_ask.rs, `Cursor::decode`): `None` for bytes that are not one ([`JournalAt::NONE`], a
    /// place issued before any flush completed). The command then pairs nothing with it: a vouched
    /// answer is not taken and the journal is replayed (`Asked`), a refusal's place is not saved
    /// (`pair_refused`). The shipped helper never sends one (a place is issued only at a flush,
    /// where the journal place is set); a planted one does ([`NO_BARRIER`] answers before its first
    /// flush), and the command's handling of it is the model's, never a fault of the harness.
    fn log_of(at: JournalAt) -> Option<u64> {
        let bytes: [u8; 8] = at.as_bytes().try_into().ok()?;
        Some(u64::from_le_bytes(bytes))
    }

    /// Small tables, so compaction and forgetting happen within a case; a short idle.
    fn sim_config() -> since::Config {
        since::Config { most_paths: 6, most_bytes: 40, most_asks: 4, idle: Nanos::millis(900), held_most: Nanos::secs(60) }
    }

    /// How the helper's driver makes the barrier a flush is (the seam, rule 78): what must be told
    /// before the flush completes.
    ///
    /// **The pipeline it is judged on.** A change is first noted by the kernel (`/dev/fsevents`,
    /// no id), then given its event id by fseventsd, which reads the kernel's queue in order, then
    /// delivered to the stream. `FSEventsGetCurrentEventId()` is fseventsd's newest id ASSIGNED:
    /// a change the kernel noted and fseventsd has not read yet has no id, and is below no id it
    /// returns. [`Sim::assigned_to`] is that counter: the journal's length through which ids exist.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Barrier {
        /// A cookie written at the flush (bstd `HeldChanges::flush`, blaze-core fsevents.rs
        /// `Watch::flush`): noted by the kernel after every change made before it, so given its id
        /// after theirs, and delivered after them. Complete when every change made before the flush
        /// is told. Sound by the pipeline's order alone.
        Cookie,
        /// The stream's last delivered id against `FSEventsGetCurrentEventId()` read at the flush:
        /// complete as soon as every change with an id at or below that is told (at once when none
        /// is pending). UNSOUND on this pipeline: a change made before the ask, still in the
        /// kernel's queue, has no id yet and is not waited for; the answer is given before the
        /// batch that holds it ("answered before the pending batch"). It is this seam's control,
        /// never a shipped driver.
        EventId,
    }

    /// The bugs one case plants.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct Plants {
        core: SincePlant,
        helper: HelperPlant,
        ask: AskPlant,
        barrier: Barrier,
    }

    const NONE: Plants = Plants { core: SincePlant::None, helper: HelperPlant::None, ask: AskPlant::None, barrier: Barrier::Cookie };
    const EVENT_ID: Plants = Plants { barrier: Barrier::EventId, ..NONE };
    const NO_BARRIER: Plants = Plants { core: SincePlant::NoFlush, ..NONE };
    const SURVIVES: Plants = Plants { helper: HelperPlant::SurvivesReplace, ..NONE };
    const FORGETS: Plants = Plants { core: SincePlant::ForgetSilently, ..NONE };
    const NO_DEADLINE: Plants = Plants { ask: AskPlant::NoDeadline, ..NONE };
    const DROPS_IGNORED: Plants = Plants { core: SincePlant::OverflowIgnored, ..NONE };

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Socket {
        None,
        Live,
        /// A file with nothing listening: a helper killed.
        Stale,
    }

    /// Where a command's stored answer resumes from: the helper's place and the journal's.
    #[derive(Clone, Copy, Default, Debug)]
    struct Saved {
        helper: Option<Place>,
        /// The journal's length when the place was taken: every change with an id at or below it
        /// was told before the command read.
        journal: Option<u64>,
    }

    #[derive(Clone, Copy, Debug)]
    enum Cmd {
        Idle { saved: Saved, read: [u32; FILES] },
        Asking { asking: Asking, id: AskId, saved: Saved, read: [u32; FILES], at_ask: [u32; FILES], ask_log: u64, began: u64 },
        ToRead { saved: Saved },
    }

    /// The live helper: its session, its watch's queue, the flush out.
    struct Live<'h> {
        session: Helper<&'h Heap>,
        build: u64,
        /// Each change queued: the file, and the journal's length once it was made.
        queue: StdVec<(usize, u64)>,
        enqueued: u64,
        delivered: u64,
        overflowed: bool,
        /// The journal's length through the last change heard (or passed before the watch was in
        /// place): the journal place of a place issued now, as the driver's cursor is the last
        /// event of the last batch read (bstd fs/journal.rs `HeldChanges`).
        heard_to: u64,
        /// The flush out: the journal's length through which every queued change is told before
        /// it completes ([`Barrier`]: the length when it was asked, or the newest id assigned then).
        barrier: Option<u64>,
        started: bool,
        /// Stopped: it accepts connections but answers nothing.
        hung: bool,
        /// Asks in flight: the ask and its command.
        asked: StdVec<(AskId, usize)>,
    }

    struct Sim<'h> {
        heap: &'h Heap,
        plants: Plants,
        files: [u32; FILES],
        next_version: u32,
        /// Every change ever: the file changed; its id is its index plus one.
        log: StdVec<usize>,
        /// fseventsd's counter ([`Barrier`]): the journal's length through which changes have
        /// their ids; the rest are noted by the kernel and not yet read. Only a change with its id
        /// is delivered.
        assigned_to: u64,
        build: u64,
        socket: Socket,
        live: Option<Live<'h>>,
        started: u64,
        cmds: [Cmd; 2],
        now: Nanos,
        step: u64,
        next_ask: u64,
        /// The newest place delivered, and the step it was delivered at.
        newest: Option<(Place, u64)>,
        /// Asks in a row of the current build that met a helper of another.
        old_build_asks: u32,
    }

    /// Oracle 1: every file that moved between `read` and `at_ask` is named by `told`.
    fn names_every_move(read: &[u32; FILES], at_ask: &[u32; FILES], told: &[&str], by: &str) -> Result<(), Broke> {
        for file in 0..FILES {
            if read[file] != at_ask[file] && !told.iter().any(|name| since::covers(name, NAMES[file])) {
                return Err(Broke::oracle(format_in!(TestHeap, "{} changed after the command's place but was not named by {by} ({} names told)", NAMES[file], told.len())));
            }
        }
        Ok(())
    }

    impl<'h> Sim<'h> {
        fn change(&mut self, tape: &Tape) {
            let file = tape.index(FILES, "file changed");
            self.next_version += 1;
            self.files[file] = self.next_version;
            self.log.push(file);
            let Some(live) = self.live.as_mut() else { return };
            // The watch is in place from one moment: what came before it is never heard, what came
            // after always is (a prefix of the journal after the start is passed, never a change
            // after one heard).
            if !live.started && live.enqueued == 0 && tape.coin("unheard before the watch is in place") {
                live.heard_to = bstd::int::Cast::<usize, u64>::widen(self.log.len());
                return;
            }
            live.enqueued += 1;
            if live.queue.len() == QUEUE {
                live.delivered += 1;
                live.overflowed = true;
            } else {
                live.queue.push((file, bstd::int::Cast::<usize, u64>::widen(self.log.len())));
            }
        }

        fn start_helper(&mut self, tape: &Tape) -> Result<(), Broke> {
            // One listener per checkout: a helper that finds a live one exits at once.
            if self.socket == Socket::Live || self.started == MOST_HELPERS {
                return Ok(());
            }
            self.started += 1;
            let instance = (self.started << 48) | (tape.next_u64("instance") & 0xffff_ffff_ffff);
            let hello = Hello { version: version(self.build), instance, checkout: CHECKOUT };
            let session = Helper::planted_in(sim_config(), hello, self.now, self.heap, self.plants.core, self.plants.helper).map_err(harness)?;
            self.live = Some(Live {
                session,
                build: self.build,
                queue: StdVec::new(),
                enqueued: 0,
                delivered: 0,
                overflowed: false,
                heard_to: bstd::int::Cast::<usize, u64>::widen(self.log.len()),
                barrier: Some(0),
                started: false,
                hung: false,
                asked: StdVec::new(),
            });
            self.socket = Socket::Live;
            Ok(())
        }

        /// The helper gone, its socket left `socket`: each ask in flight sees its connection break.
        fn end_helper(&mut self, tape: &Tape, socket: Socket) -> Result<(), Broke> {
            let Some(live) = self.live.take() else { return Ok(()) };
            self.socket = socket;
            for (id, at) in live.asked {
                if let Cmd::Asking { mut asking, id: waiting, .. } = self.cmds[at]
                    && waiting == id
                    && !asking.is_done()
                {
                    let next = asking.broke();
                    self.set_asking(at, asking);
                    self.finish(tape, at, next, &[])?;
                }
            }
            Ok(())
        }

        fn set_asking(&mut self, at: usize, now: Asking) {
            if let Cmd::Asking { asking, .. } = &mut self.cmds[at] {
                *asking = now;
            }
        }

        /// The first `n` names queued that have their ids ([`Sim::assigned_to`]), told as one batch.
        fn deliver(&mut self, tape: &Tape, n: usize) -> Result<(), Broke> {
            let assigned_to = self.assigned_to;
            let Some(live) = self.live.as_mut() else { return Ok(()) };
            let ready = live.queue.iter().take_while(|(_, made)| *made <= assigned_to).count();
            let batch: StdVec<(usize, u64)> = live.queue.drain(..n.min(ready)).collect();
            live.delivered += bstd::int::Cast::<usize, u64>::widen(batch.len());
            if let Some((_, made)) = batch.last() {
                live.heard_to = *made;
            }
            let lost = core::mem::take(&mut live.overflowed);
            let step = live.session.heard(batch.iter().map(|(file, _)| NAMES[*file]), lost).map_err(harness)?;
            self.handle(tape, step)
        }

        /// The answers taken and delivered, the flush asked, the exit carried out.
        fn handle(&mut self, tape: &Tape, step: Step) -> Result<(), Broke> {
            // The flush's barrier by the seam's choice ([`Barrier`]): a cookie written now is
            // after every change made so far; the current id read now is after only those with ids.
            let barrier_at = match self.plants.barrier {
                Barrier::Cookie => bstd::int::Cast::<usize, u64>::widen(self.log.len()),
                Barrier::EventId => self.assigned_to,
            };
            let Some(live) = self.live.as_mut() else { return Ok(()) };
            let mut answers = StdVec::new();
            while let Some((id, answer)) = live.session.take_answer() {
                let names: StdVec<&'static str> = match answer {
                    Answer::Vouched { since, .. } => {
                        let told: StdVec<&str> = live.session.names_since(since).collect();
                        NAMES.iter().copied().filter(|name| told.iter().any(|it| it == name || since::covers(it, name))).collect()
                    }
                    Answer::CannotVouch { .. } => StdVec::new(),
                };
                let at = live.asked.iter().position(|(it, _)| *it == id).map(|at| live.asked.remove(at).1);
                answers.push((at, answer, live.session.journal(), names));
            }
            if step.flush {
                live.barrier = Some(barrier_at);
            }
            for (at, answer, journal, names) in answers {
                // An ask given up (its deadline) is not waited for: its answer goes nowhere.
                let Some(at) = at else { continue };
                let Cmd::Asking { mut asking, .. } = self.cmds[at] else { continue };
                if asking.is_done() {
                    continue;
                }
                let taken = match answer {
                    Answer::Vouched { since, place } => AskAnswer::Vouched { since, place, journal },
                    Answer::CannotVouch { why, place } => AskAnswer::CannotVouch { why, place, journal },
                };
                let next = asking.answered(taken);
                self.set_asking(at, asking);
                self.finish(tape, at, next, &names)?;
            }
            if step.exit.is_some() {
                // An exiting helper removes its socket.
                self.end_helper(tape, Socket::None)?;
            }
            Ok(())
        }

        /// A command's ask ended with `next` (`told`: a vouched answer's names).
        fn finish(&mut self, tape: &Tape, at: usize, next: AskNext, told: &[&str]) -> Result<(), Broke> {
            let Cmd::Asking { saved, read, at_ask, began, ask_log, .. } = self.cmds[at] else {
                return Err(harness("an ask ended for a command not asking"));
            };
            match next {
                AskNext::Answered(AskAnswer::Vouched { journal, .. }) if log_of(journal).is_none() => {
                    // A journal place that is not one: the answer cannot be paired, so the command
                    // takes nothing of it and replays (journal_ask.rs `Asked`, its `None` arm).
                    self.old_build_asks = 0;
                    self.replay(at)?;
                }
                AskNext::Answered(AskAnswer::Vouched { place, journal, .. }) => {
                    self.old_build_asks = 0;
                    names_every_move(&read, &at_ask, told, "the helper")?;
                    // Oracle 5 (the differential's): every file the command's own replay would name
                    // from the journal place saved beside the helper's, to the ask, the helper names
                    // too: its names are Replay's or more, never fewer.
                    if let (Some(_), Some(from)) = (saved.helper, saved.journal) {
                        let start = usize::try_from(from).map_err(harness)?;
                        let end = usize::try_from(ask_log).map_err(harness)?;
                        for file in &self.log[start.min(end)..end] {
                            let name = NAMES[*file];
                            oracle(told.iter().any(|it| since::covers(it, name)), || {
                                format_in!(TestHeap, "{name} was named by the replay from the journal place saved beside the helper's, but not named by the helper ({} names told)", told.len())
                            })?;
                        }
                    }
                    let journal = log_of(journal).ok_or_else(|| harness("a journal's place read once, then not"))?;
                    if let Some((newest, delivered)) = self.newest
                        && newest.instance == place.instance
                        && began > delivered
                    {
                        oracle(place.seq > newest.seq, || format_in!(TestHeap, "inconsistent places: an ask begun after place {newest} was delivered was given {place}"))?;
                    }
                    if self.newest.map_or(true, |(newest, _)| newest.instance != place.instance || place.seq > newest.seq) {
                        self.newest = Some((place, self.step));
                    }
                    self.cmds[at] = Cmd::ToRead { saved: Saved { helper: Some(place), journal: Some(journal) } };
                }
                AskNext::Answered(AskAnswer::CannotVouch { why, place, journal }) => {
                    self.old_build_asks = 0;
                    self.replay(at)?;
                    // The place issued is saved with ITS journal place, never the replay's end, so
                    // the pair is one moment (oracle 5 holds it to that).
                    // A journal place that is not one pairs nothing (journal_ask.rs `pair_refused`):
                    // the replay's end stays saved, with no helper's place.
                    if let (Some(place), Some(journal), Cmd::ToRead { saved }) = (place, log_of(journal), &mut self.cmds[at]) {
                        *saved = Saved { helper: Some(place), journal: Some(journal) };
                    }
                    if matches!(why, CannotVouch::Dead(_) | CannotVouch::NoHelper) {
                        self.start_helper(tape)?;
                    }
                }
                AskNext::Replay { why, start } => {
                    match why {
                        NotAsked::OtherVersion => {
                            self.old_build_asks += 1;
                            let met = self.old_build_asks;
                            oracle(met < 3, || format_in!(TestHeap, "a helper of an old build survived its replacement: {met} asks in a row of the new build met it"))?;
                        }
                        NotAsked::Deadline { .. } | NotAsked::Broken { .. } => {}
                        NotAsked::NoSocket | NotAsked::Stale | NotAsked::OtherCheckout => self.old_build_asks = 0,
                    }
                    self.replay(at)?;
                    if start {
                        // A stale socket is removed by the helper that starts.
                        if self.socket == Socket::Stale {
                            self.socket = Socket::None;
                        }
                        self.start_helper(tape)?;
                    }
                }
                AskNext::Connect | AskNext::Read | AskNext::Send(_) => return Err(harness("an ask ended on a step that is not an end")),
            }
            let _ = (saved, began);
            Ok(())
        }

        /// The seam's other instantiation: the command replays the journal from the journal place
        /// it saved (a full sweep when it saved none), held to the same oracle.
        fn replay(&mut self, at: usize) -> Result<(), Broke> {
            let Cmd::Asking { saved, read, at_ask, ask_log, .. } = self.cmds[at] else {
                return Err(harness("a replay for a command not asking"));
            };
            if let Some(from) = saved.journal {
                let start = usize::try_from(from).map_err(harness)?;
                let end = usize::try_from(ask_log).map_err(harness)?;
                let told: StdVec<&str> = self.log[start.min(end)..end].iter().map(|file| NAMES[*file]).collect();
                names_every_move(&read, &at_ask, &told, "the command's own replay")?;
            }
            self.cmds[at] = Cmd::ToRead { saved: Saved { helper: None, journal: Some(ask_log) } };
            Ok(())
        }

        fn ask(&mut self, tape: &Tape, at: usize) -> Result<(), Broke> {
            let Cmd::Idle { saved, read } = self.cmds[at] else { return Ok(()) };
            self.next_ask += 1;
            let id = AskId(self.next_ask);
            let (mut asking, next) = Asking::new(version(self.build), CHECKOUT, saved.helper, self.now);
            if next != AskNext::Connect {
                return Err(harness("an ask begins with anything but a connect"));
            }
            let ask_log = bstd::int::Cast::<usize, u64>::widen(self.log.len());
            let connected = match self.socket {
                Socket::None => Err(NotAsked::NoSocket),
                Socket::Stale => Err(NotAsked::Stale),
                Socket::Live => Ok(()),
            };
            let next = asking.connected(connected);
            self.cmds[at] = Cmd::Asking { asking, id, saved, read, at_ask: self.files, ask_log, began: self.step };
            if next != AskNext::Read {
                return self.finish(tape, at, next, &[]);
            }
            let Some(live) = self.live.as_mut() else { return Err(harness("a live socket with no helper")) };
            if live.hung {
                // Connected (the kernel's backlog), but nothing reads: no hello comes.
                return Ok(());
            }
            let hello = live.session.hello();
            let AskNext::Send(sent) = asking.hello(&hello) else { return Err(harness("one checkout, yet the hello was refused")) };
            if let Cmd::Asking { asking: held, .. } = &mut self.cmds[at] {
                *held = asking;
            }
            live.asked.push((id, at));
            let step = live.session.asked(id, &sent, self.now).map_err(harness)?;
            self.handle(tape, step)
        }

        fn helper_step(&mut self, tape: &Tape) -> Result<(), Broke> {
            let Some(live) = self.live.as_mut() else { return Ok(()) };
            if live.hung {
                return match tape.one_in(3, "a hung helper killed") {
                    true => self.end_helper(tape, Socket::Stale),
                    false => Ok(()),
                };
            }
            match tape.weighted(&[6, 5, 1, 1, 1, 4, 2], "helper step") {
                0 => {
                    let n = 1 + tape.index(live.queue.len().max(1), "delivered");
                    self.deliver(tape, n)
                }
                1 => {
                    let Some(barrier) = live.barrier else { return Ok(()) };
                    // A cookie is heard only once fseventsd has read the kernel's queue past it:
                    // every change noted before it has its id by then.
                    if self.plants.barrier == Barrier::Cookie {
                        self.assigned_to = self.assigned_to.max(barrier);
                    }
                    let Some(live) = self.live.as_mut() else { return Ok(()) };
                    // What the barrier covers is told before the flush completes.
                    let owed = live.queue.iter().take_while(|(_, made)| *made <= barrier).count();
                    if owed > 0 || live.overflowed {
                        self.deliver(tape, owed)?;
                    }
                    let Some(live) = self.live.as_mut() else { return Ok(()) };
                    live.barrier = None;
                    live.started = true;
                    let journal = live.heard_to;
                    let step = live.session.flushed(at_of(journal)).map_err(harness)?;
                    self.handle(tape, step)
                }
                2 => {
                    live.delivered = live.enqueued;
                    live.queue.clear();
                    live.overflowed = true;
                    self.assigned_to = bstd::int::Cast::<usize, u64>::widen(self.log.len());
                    self.deliver(tape, 0)
                }
                3 => self.end_helper(tape, Socket::Stale),
                4 => {
                    live.hung = true;
                    Ok(())
                }
                5 => {
                    // fseventsd reads the kernel's queue on: the next changes get their ids, in order.
                    let read = 1 + tape.below(3, "ids assigned");
                    self.assigned_to = (self.assigned_to + read).min(bstd::int::Cast::<usize, u64>::widen(self.log.len()));
                    Ok(())
                }
                _ => {
                    // The driver's tick: its expiry, and its own file checked.
                    let step = live.session.tick(self.now).map_err(harness)?;
                    let replaced = match live.build != self.build {
                        true => live.session.binary_replaced().map_err(harness)?,
                        false => Step::default(),
                    };
                    self.handle(tape, Step { flush: step.flush || replaced.flush, exit: step.exit.or(replaced.exit) })
                }
            }
        }

        /// Oracle 2: each ask given up at its deadline, and none still waiting past it.
        fn deadlines(&mut self, tape: &Tape) -> Result<(), Broke> {
            for at in 0..self.cmds.len() {
                let Cmd::Asking { mut asking, id, .. } = self.cmds[at] else { continue };
                if asking.is_done() {
                    continue;
                }
                if let Some(next) = asking.tick_planted(self.now, self.plants.ask) {
                    self.set_asking(at, asking);
                    if let Some(live) = self.live.as_mut() {
                        live.asked.retain(|(it, _)| *it != id);
                    }
                    self.finish(tape, at, next, &[])?;
                    continue;
                }
                let (now, deadline) = (self.now, asking.deadline());
                oracle(now <= deadline, || format_in!(TestHeap, "a command still waits on its ask at {} ms, past its deadline at {} ms", now.0 / 1_000_000, deadline.0 / 1_000_000))?;
            }
            Ok(())
        }
    }

    impl<'h> Sim<'h> {
        /// A checkout of no changes, no helper, two idle commands.
        fn new(heap: &'h Heap, plants: Plants) -> Sim<'h> {
            let idle = Cmd::Idle { saved: Saved::default(), read: [0; FILES] };
            Sim {
                heap,
                plants,
                files: [0; FILES],
                next_version: 0,
                log: StdVec::new(),
                assigned_to: 0,
                build: 1,
                socket: Socket::None,
                live: None,
                started: 0,
                cmds: [idle, idle],
                now: Nanos(0),
                step: 0,
                next_ask: 0,
                newest: None,
                old_build_asks: 0,
            }
        }
    }

    /// One case.
    fn run(tape: &Tape, plants: Plants) -> Result<(), Broke> {
        let heap = Heap::new();
        let mut sim = Sim::new(&heap, plants);
        drive(tape, &mut sim)
    }

    /// The tape's steps, each followed by the deadlines' oracle.
    fn drive(tape: &Tape, sim: &mut Sim<'_>) -> Result<(), Broke> {
        let steps = tape.range(1..300, "steps");
        for _ in 0..steps {
            sim.step += 1;
            sim.now = sim.now.after(Nanos::millis(tape.below(30, "milliseconds")));
            match tape.weighted(&[5, 6, 3, 2, 1], "step") {
                0 => sim.change(tape),
                1 => sim.helper_step(tape)?,
                2 => {
                    let at = tape.index(sim.cmds.len(), "asker");
                    sim.ask(tape, at)?;
                }
                3 => {
                    let at = tape.index(sim.cmds.len(), "reader");
                    if let Cmd::ToRead { saved } = sim.cmds[at] {
                        sim.cmds[at] = Cmd::Idle { saved, read: sim.files };
                    }
                }
                _ => {
                    if tape.one_in(4, "the binary replaced") {
                        sim.build += 1;
                    }
                }
            }
            sim.deadlines(tape)?;
        }
        Ok(())
    }

    /// The invariant: every command learns every change since its saved place (via the helper or journal replay) respecting flush cookies, event-id barriers, binary changes, queue caps, and deadlines.
    #[test]
    fn every_command_is_told_every_change_since_its_place_by_the_helper_or_its_own_replay() {
        check(Config::cases(3000), |tape| run(tape, NONE));
    }

    /// The plant ([`SincePlant::NoFlush`], since.rs `Watcher::asked`): every ask is answered at
    /// once with a place issued then, no flush asked. Before the helper's first flush that answer's
    /// journal place is empty and the command takes nothing of it (the next test); after it, the
    /// answer carries the first flush's journal place, so it IS paired and taken: a helper's
    /// answer sent before any cookie of its own, missing every change still queued. Caught only by
    /// the oracles that judge a TAKEN answer ("not named by the helper": oracle 1 against what the
    /// command read, oracle 5 against its replay from the paired journal place); a catch by the
    /// command's own replay, or by the harness, does not count.
    #[test]
    fn the_oracle_catches_a_helper_that_answers_before_its_flush_cookie() {
        control(Config::cases(6000), NONE, NO_BARRIER, "not named by the helper", |tape, plants| run(tape, plants));
    }

    /// The command's rule for a helper's answer whose journal place is not one (journal_ask.rs
    /// `Asked`, its `None` arm; what [`NO_BARRIER`] sends before its first flush): nothing of it is
    /// taken, the command replays from the journal place it saved, and saves no helper's place.
    /// CONTROL: the same wrong answer (no names, a file moved since the command's place) with a
    /// journal place is taken, and the oracle fails it: the rule, not the answer, is what made the
    /// first pass.
    #[test]
    fn an_answer_with_no_journal_place_is_replayed_and_the_same_with_one_is_judged() {
        let heap = Heap::new();
        let tape = Tape::calm();
        let ours = |seq| Place { instance: 1, seq };
        let given = |journal: JournalAt| {
            let mut sim = Sim::new(&heap, NONE);
            // File 0 changed after the command read it at journal length 0, before its ask.
            sim.next_version = 1;
            sim.files[0] = 1;
            sim.log.push(0);
            let (asking, _) = Asking::new(version(1), CHECKOUT, Some(ours(1)), Nanos(0));
            let saved = Saved { helper: Some(ours(1)), journal: Some(0) };
            sim.cmds[0] = Cmd::Asking { asking, id: AskId(1), saved, read: [0; FILES], at_ask: sim.files, ask_log: 1, began: 0 };
            let wrong = AskNext::Answered(AskAnswer::Vouched { since: ours(1), place: ours(2), journal });
            let result = sim.finish(&tape, 0, wrong, &[]);
            (result, sim.cmds[0])
        };
        let (replayed, cmd) = given(JournalAt::NONE);
        assert!(replayed.is_ok(), "an unpairable answer was judged as taken");
        assert!(
            matches!(cmd, Cmd::ToRead { saved: Saved { helper: None, journal: Some(1) } }),
            "an unpairable answer must leave the replay's end saved and no helper's place: {cmd:?}"
        );
        let (taken, _) = given(at_of(0));
        assert!(
            matches!(&taken, Err(Broke::Oracle(why)) if why.contains("not named by the helper")),
            "CONTROL: the same answer with a journal place is taken, and its missing name must be caught"
        );
    }

    /// The seam's other barrier ([`Barrier::EventId`]): the stream's last delivered id against
    /// the current id read at the ask, answered at once when nothing with an id is pending. A
    /// change made before the ask and still in the kernel's queue has no id, so it is not waited
    /// for: oracles 1 and 5 catch the answer given before the batch that holds it. This is why the
    /// real driver keeps the cookie.
    #[test]
    fn the_oracle_catches_an_event_id_barrier_answered_before_the_pending_batch() {
        control(Config::cases(6000), NONE, EVENT_ID, "not named", |tape, plants| run(tape, plants));
    }

    #[test]
    fn the_oracle_catches_a_helper_that_survives_a_binary_change() {
        control(Config::cases(6000), NONE, SURVIVES, "an old build", |tape, plants| run(tape, plants));
    }

    #[test]
    fn the_oracle_catches_a_cap_that_drops_names_silently() {
        control(Config::cases(6000), NONE, FORGETS, "not named", |tape, plants| run(tape, plants));
    }

    #[test]
    fn the_oracle_catches_a_helper_that_vouches_past_dropped_events() {
        control(Config::cases(6000), NONE, DROPS_IGNORED, "not named", |tape, plants| run(tape, plants));
    }

    #[test]
    fn the_oracle_catches_an_ask_with_no_deadline() {
        control(Config::cases(6000), NONE, NO_DEADLINE, "past its deadline", |tape, plants| run(tape, plants));
    }

    #[test]
    fn answers_must_cover_the_requested_place_and_belong_to_the_helper() {
        let ours = |seq| Place { instance: 1, seq };
        let foreign = Place { instance: 2, seq: 3 };
        let journal = at_of(7);
        let vouched = |since, place| AskAnswer::Vouched { since, place, journal };
        let refused = |place| AskAnswer::CannotVouch { why: CannotVouch::NoPlace, place: Some(place), journal };
        for (saved, answer) in [
            (None, vouched(ours(1), ours(3))),
            (Some(ours(2)), vouched(ours(1), ours(3))),
            (Some(ours(0)), vouched(ours(0), ours(3))),
            (Some(ours(2)), vouched(ours(2), ours(2))),
            (Some(ours(2)), vouched(ours(2), ours(1))),
            (Some(ours(2)), vouched(ours(2), foreign)),
            (None, refused(foreign)),
            (None, refused(ours(0))),
        ] {
            let (mut asking, _) = Asking::new(version(1), CHECKOUT, saved, Nanos(0));
            assert_eq!(asking.connected(Ok(())), AskNext::Read);
            let hello = Hello { version: version(1), instance: 1, checkout: CHECKOUT };
            assert!(matches!(asking.hello(&hello), AskNext::Send(_)));
            let why = NotAsked::Broken { at: helper::AskStep::Answer };
            assert_eq!(asking.answered(answer), AskNext::Replay { why, start: false });
        }
    }

    #[test]
    fn invalid_names_leave_the_output_untouched() {
        let heap = Heap::new();
        let mut out = blaze_own::Vec::new_in(&heap);
        let answer = Answer::Vouched { since: Place { instance: 1, seq: 1 }, place: Place { instance: 1, seq: 2 } };
        for name in ["", "/a", "a/", "a//b", "./a", "a/..", "a\0b", "a\\b", "C:/a", "z:a"] {
            assert!(matches!(helper::encode_answer(&mut out, answer, at_of(7), &["ok", name]), Err(helper::WireError::Field(_))));
            assert!(out.is_empty());
        }
    }

    /// The frames round-trip, and a frame of another form is refused whole.
    #[test]
    fn the_frames_round_trip_and_another_form_is_refused() -> Result<(), helper::WireError> {
        let heap = Heap::new();
        let Ok(frame) = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other) else { panic!("reserve frame") };
        // A refusal with no place must omit both the instance and journal.
        let malformed: [&[u8]; 2] = [&[0x88, 1, 3, 1, 0, 0, 9, 0, 0x40], &[0x88, 1, 3, 1, 0, 0, 0, 0, 0x41, 7]];
        for body in malformed {
            assert!(matches!(helper::decode_answer(body, &frame), Err(helper::WireError::Field(_))));
        }
        let length = |bytes: &[u8]| {
            let Some(len) = helper::frame_len(bytes) else { panic!("missing frame length") };
            len
        };
        let hello = Hello { version: version(3), instance: 9, checkout: CHECKOUT };
        let mut out = blaze_own::Vec::new_in(&heap);
        hello.encode(&mut out)?;
        let len = length(&out)?;
        assert_eq!(Hello::decode(&out[4..4 + len]), Ok(hello));
        let place = Place { instance: 9, seq: 4 };
        let since = Place { instance: 9, seq: 2 };
        out.clear();
        helper::encode_answer(&mut out, Answer::CannotVouch { why: CannotVouch::NoPlace, place: Some(place) }, at_of(76), &[])?;
        let len = length(&out)?;
        {
            let refused = AskAnswer::CannotVouch { why: CannotVouch::NoPlace, place: Some(place), journal: at_of(76) };
            let (answer, names) = helper::decode_answer(&out[4..4 + len], &frame)?;
            assert_eq!(answer, refused);
            assert!(names.is_empty());
        }
        out.clear();
        helper::encode_answer(&mut out, Answer::Vouched { since, place }, at_of(77), &["a", "c/d"])?;
        let len = length(&out)?;
        {
            // In a block of its own: the names borrow the frame's bytes, which the control changes.
            let (answer, names) = helper::decode_answer(&out[4..4 + len], &frame)?;
            assert_eq!(answer, AskAnswer::Vouched { since, place, journal: at_of(77) });
            assert_eq!(&names[..], &["a", "c/d"]);
        }
        // CONTROL: the form's byte changed (`[.., 1, ..]` to `[.., 2, ..]`) is refused by name.
        let form_at = 4 + 1;
        out[form_at] = 2;
        assert_eq!(helper::decode_answer(&out[4..4 + len], &frame), Err(helper::WireError::Form(2)));
        Ok(())
    }
}
