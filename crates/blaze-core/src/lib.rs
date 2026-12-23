//! blaze's sans-IO core (docs/plan.md section 3, docs/plan.md).
//!
//! A state machine of blaze's (the build's plane, a journal, the store's index) does no IO,
//! reads no clock and starts no thread. It asks for IO by pushing [`Effect`]s, each with a
//! [`Tag`], and is told how each went by a [`Completion`] with the same tag. A [`Driver`] runs
//! the effects: [`sim::Sim`] in one thread under a seeded scheduler that reorders, fails and
//! crashes (deterministic simulation tests), [`threads::Threads`] on the real file system, and
//! on Linux [`uring::Uring`], on one io_uring.
//!
//! Files are named relative to the driver's root, so the same state machine runs in a
//! simulation, a temporary directory or the daemon's state directory unchanged.
//!
//! On macOS [`kqueue::Kqueue`] keeps sockets, processes and FSEvents' watches on one kqueue,
//! the file calls on threads, and timers in a [`wheel::Wheel`] its wait ends at, as every
//! driver does. A process of [`Effect::Spawn`] in a sandbox is made
//! by the [`Confine`] a driver is given; a driver given none refuses it.
//!
//! On Windows [`iocp::Iocp`]. Each target's is its [`Native`] driver.
//!
//! Unsafe code (docs/plan/design/unsafe.md): each
//! driver of a kernel interface is one module allowed it below, as are `fs::mapped`,
//! `process::spawn`, `raw`'s single calls and `name_text`'s packed Arc. The rest of the crate,
//! the threads driver and the simulation with it, is safe Rust.
//!
//! **Decision (2026-11-27): how the effect types leave the global heap.** One allocator
//! parameter threads through the boundary: `Effect<A>`, `Done<A>`, `Completion<A>`,
//! `FileName<A>` (over `blaze_own::Arc<str, A>`) and every payload buffer a
//! `blaze_own::Vec<u8, A>`, with `A: Allocator + Clone + Send` (in practice the asker's
//! `SharedAlloc` handle) and no default, so a driver and the simulation are generic over the
//! asker's `A` and a buffer moves to its owner as it does today. Lost: payload handles into a
//! caller-owned arena, which would make every completion borrow an arena across driver
//! threads and lose the move of a filled buffer to its owner (`Done::Read` hands the bytes
//! over). Not yet done: today's types are std's (`Vec`, `Box`, `std::sync::Arc<str>`), and
//! the switch is one cross-crate batch (every driver, the simulation and the 27 dependents).
//! [`IoFault`] is the typed failure `Done::Failed` is to carry in place of [`IoError`]'s text.

#![deny(unsafe_code)]
#![feature(allocator_api, allocator_ext)]
// `#![blaze::sans_io]` marks a sans-IO core for `blaze::sans_io_core`; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
// The system's random source (`std::random`): [`Effect::Random`] on every target.
#![feature(random)]

pub mod atomic;
pub mod boot;
pub mod busy;
pub mod chan;

/// Implementation source bytes of linked process spawning, confinement entry, and the async
/// read/wait driver stack reached by hermetic verification, hashed into content-addressed runner
/// keys (AGENTS.md rule 69).
pub const SPAWN_SOURCE: &[&[u8]] = &[
    include_bytes!("linked_types.rs"),
    include_bytes!("process.rs"),
    include_bytes!("process/linked.rs"),
    include_bytes!("process/linked/channel.rs"),
    include_bytes!("process/linked/run.rs"),
    include_bytes!("process/spawn.rs"),
    include_bytes!("process/spawn/streams.rs"),
    include_bytes!("region_alloc.rs"),
    include_bytes!("uring.rs"),
    include_bytes!("uring/files.rs"),
    include_bytes!("uring/flight.rs"),
    include_bytes!("uring/ops.rs"),
    include_bytes!("threads.rs"),
    include_bytes!("threads/inline.rs"),
    include_bytes!("threads/opening.rs"),
    include_bytes!("wait.rs"),
    include_bytes!("wait/ring.rs"),
    include_bytes!("wait/direct.rs"),
    include_bytes!("wait/retry.rs"),
];
/// Safe plain-old-data (`Pod`), `Zeroable`, `CheckedBitPattern`, and `TransparentWrapper`
/// conversions (`blaze_own::pod`): Blaze's safe replacement for `core::mem::transmute`.
pub use blaze_own::pod;
// The records in flight: a per-key claim, its waiters, the cycle walk (parallel.md, end state).
pub mod claim_table;
pub mod claim_watch;
/// The conformance suites (D167 part c): each model held against what it models.
#[cfg(test)]
mod conform;
#[cfg(target_os = "linux")]
pub mod cgroup;
pub mod cores;
pub mod cpu_slots;
pub mod create_process;
pub mod decimal;
mod descriptors;
pub mod dgram;
pub mod exit;
pub mod sockopt;
#[cfg(target_os = "linux")]
mod fanotify;
#[cfg(target_os = "macos")]
mod footprint;
pub mod fs;
pub mod handle;
#[cfg(target_os = "macos")]
#[expect(unsafe_code, reason = "the FSEvents driver: CoreFoundation, FSEvents and dispatch calls")]
mod fsevents;
mod handoff;
pub mod home;
mod host;
pub mod request;
#[cfg(windows)]
#[expect(unsafe_code, reason = "the IOCP driver: Win32 calls and the OVERLAPPEDs the kernel writes")]
pub mod iocp;
mod journal;
#[cfg(target_os = "macos")]
pub mod kqueue;
pub use blaze_lock as lock;
#[cfg(test)]
mod lock_tests;
mod locks;
#[cfg(unix)]
#[expect(unsafe_code, reason = "sockets: descriptors owned from raw and the calls std lacks")]
mod net;
mod linked_types;
#[cfg(unix)]
mod process;
#[cfg(windows)]
#[path = "process/win_linked.rs"]
mod win_linked;
/// A process started linked to its parent: descriptors given, a group of its own, a wait by a
/// deadline and a kill of the whole group ([`linked::start_linked`]).
#[cfg(unix)]
pub use crate::process::linked;
/// Native Windows linked and detached child processes (`CreateProcessW` + `CreatePipe` +
/// `JobObject(KILL_ON_JOB_CLOSE)`), sharing the cross-platform value/error types from
/// `linked_types.rs`.
#[cfg(windows)]
pub mod linked {
    pub use crate::linked_types::{Exit, LinkError, LinkOp, OsError, Waited};
    pub use crate::win_linked::{LinkedChild, Started};
    pub mod channel {
        pub use crate::linked_types::{
            CHILD_FD, ChannelError, ChannelOp, ChannelReady, Message, PREFIX, PollReady, Read,
            WakePipe, Write, whole_messages,
        };
        pub use crate::win_linked::DeadlinePipe;
    }
    pub mod run {
        pub use crate::linked_types::{Input, Output, ParentDeath, Streams};
        pub use crate::win_linked::{RunLink, start_detached, start_run};
    }
}
/// Platform-independent linked-child and channel types on non-Unix, non-Windows targets (one home:
/// `linked_types.rs`).
#[cfg(not(any(unix, windows)))]
pub mod linked {
    pub use crate::linked_types::{Exit, LinkError, LinkOp, OsError, Waited};
    pub mod channel {
        pub use crate::linked_types::{
            CHILD_FD, ChannelError, ChannelOp, ChannelReady, Message, PREFIX, PollReady, Read, WakePipe, Write,
            whole_messages,
        };
    }
    pub mod run {
        pub use crate::linked_types::{Input, Output, ParentDeath, Streams};
    }
}
/// The children the drivers started and have not reaped, for a stall report to name
/// ([`children::unreaped`]).
#[cfg(unix)]
pub mod children {
    pub use crate::process::{State, Unreaped, Waiter, each_child, kill_listed, unreaped};
}
#[cfg_attr(unix, expect(unsafe_code, reason = "Unix system calls, raw descriptors and aligned buffers"))]
mod raw;
pub mod reaped;
#[cfg(target_os = "linux")]
#[expect(unsafe_code, reason = "the I/O drivers grow a single allocator block in place over reserved pages")]
mod region_alloc;
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[expect(
    unsafe_code,
    reason = "a file mapped shared as atomic words; its waits are blaze_core::wait::wait_shared's"
)]
pub mod shared;
pub mod reserve;
pub mod run_signals;
#[cfg_attr(unix, expect(unsafe_code, reason = "borrowed wake descriptor and signal handler state"))]
pub mod interrupt;
pub mod signal;
pub mod sim;
pub mod site;
#[expect(
    unsafe_code,
    reason = "registered memory the drivers read into and write from by address, behind safe accessors"
)]
pub mod spans;
mod sync;
mod tags;
pub mod temp;
pub mod threads;
pub mod trust;
#[cfg(target_os = "linux")]
#[expect(unsafe_code, reason = "the io_uring driver: its mapped rings, buffers and system calls")]
pub mod uring;
pub mod utf8;
#[cfg(target_os = "linux")]
#[expect(unsafe_code, reason = "the inotify driver: its system calls and the events it reads")]
mod watch;
pub mod wait;
pub mod wheel;
pub mod world;
pub mod listing;
pub mod os;

use blaze_meter::Call;
use blaze_own::{Alloc, AllocFailure, DropWith, cap, replace_linear};
use core::{fmt, time::Duration};

pub use crate::listing::{Kind, Leaf, Listing, ListingBuilder, ListingError};

pub use crate::journal::{
    Cursor, Journaled, Lost, Names, S_IFDIR, S_IFLNK, S_IFMT, S_IFREG, STAMP_MOST, Stamp,
};
pub use crate::descriptors::Opens;
pub use crate::fs::Advice as MapAdvice;
pub use crate::spans::{DIRECT_ALIGN, Memory, Registered, Span, SpanRegion, Spans};
pub use crate::tags::Tags;
pub use crate::lock::{SharedByHash, SharedMap, SharedMapBy, SharedSet, SharedSetBy};
pub use crate::boot::{Boot, NoBoot};
// The plant seam (D165), for crates that name blaze-core and not blaze-own: one home, in blaze-own.
pub use blaze_own::planted;
pub use crate::os::{Os, native_in, system_wall_ns_in};
/// `blaze_core::testing::os()`: a test's root of real-OS authority (the `testing` feature).
#[cfg(any(test, feature = "testing"))]
pub use crate::os::testing;

/// Makes the sandbox of a process: given to a driver by whoever owns the platform's sandbox
/// (`blaze-usercode`), so the driver starts what it says in place of the program. A driver
/// given none fails every spawn whose [`Sandbox`] is on.
pub trait Confine: Send + Sync {
    /// What to start so that `command` runs in its sandbox, usually a launcher with the
    /// program after it. `scratch` is a directory of this run's own, empty, made by the
    /// driver and removed once [`Confine::traced`] has been asked: where the launcher keeps
    /// its record. An error says why no sandbox can be made here; nothing runs then.
    fn confine(&self, command: &Command, scratch: &std::path::Path) -> Result<Confined, ConfineError>;
    /// What the sandbox recorded the process read, once it has exited: asked only of a
    /// sandbox that traces.
    fn traced(&self, command: &Command, scratch: &std::path::Path) -> Result<Traced, ConfineError>;
    /// The warm launcher this sandbox hands its runs to, where it has one: the process a driver
    /// starts once, and again only after it ended, outside any sandbox and in no job of the
    /// driver's. Its standard input is a pipe the driver writes [`Confine::hand`]'s frames to,
    /// its standard output a pipe the driver reads [`Answer`]s from, and its standard error the
    /// driver's own. A driver given a confine that has one hands it every sandboxed spawn and
    /// never asks [`Confine::confine`] for one; a driver that can't hand a run fails the spawn,
    /// naming the launcher. Asked once, as the driver is given the confine.
    fn warm(&self) -> Option<Confined> {
        None
    }
    /// The frame of `command`'s run for the warm launcher, with `handed` naming what the driver
    /// passed it for the run: written whole, frames in the order of their spawns. `scratch` is
    /// as for [`Confine::confine`], and [`Confine::traced`] is asked as for a run it started.
    /// Append to the driver's empty `frame` using only `alloc`. The driver owns the bytes
    /// through the last write, or discards them on error without starting the run.
    fn hand(
        &self,
        command: &Command,
        scratch: &std::path::Path,
        handed: &Handed,
        frame: &mut blaze_own::cap::Vec<u8>,
        alloc: blaze_own::Alloc<'_>,
    ) -> Result<(), ConfineError> {
        _ = (command, scratch, handed, frame, alloc);
        Err(ConfineError::NoWarmLauncher)
    }
}

/// Why a [`Confine`] made no sandbox, handed no run, or read no record. A driver writes it
/// after the program's name.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub enum ConfineError {
    /// The launch arguments, frame or trace could not be allocated.
    Allocation(AllocFailure),
    /// This machine can make no sandbox of the kind asked: `what` names what it lacks.
    NoSandbox { what: &'static str },
    /// The sandbox has no warm launcher to hand a run to ([`Confine::hand`]).
    NoWarmLauncher,
    /// A system call making the sandbox, or reading its record, failed: `op` names it.
    System { op: &'static str, code: OsCode },
    /// The sandbox left no record of what the process read, or one that does not parse;
    /// `code` is the system's error where reading it failed.
    NoRecord { code: Option<OsCode> },
}

impl fmt::Display for ConfineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ConfineError::Allocation(error) => error.fmt(f),
            ConfineError::NoSandbox { what } => write!(f, "no sandbox: {what}"),
            ConfineError::NoWarmLauncher => f.write_str("this sandbox has no warm launcher to hand a run to"),
            ConfineError::System { op, code: OsCode(code) } => write!(f, "{op} failed with the system's error {code}"),
            ConfineError::NoRecord { code: Some(OsCode(code)) } => {
                write!(f, "the sandbox's record would not read: the system's error {code}")
            }
            ConfineError::NoRecord { code: None } => f.write_str("the sandbox left no record it can read"),
        }
    }
}

impl core::error::Error for ConfineError {}

/// What a driver passed a warm launcher for one run ([`Confine::hand`]). On Windows each is a
/// handle the driver duplicated into the launcher's process, the launcher's from then on: the
/// standard ones inheritable, the job not. On Unix (the warm launcher of cargo's request 14)
/// each is the place, from 1, of its descriptor in the `SCM_RIGHTS` message the frame is sent
/// with. 0 is none.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Handed {
    /// The driver's name for the run, unique among its launcher's runs in flight, which the
    /// run's [`Answer`] carries back.
    pub run: u64,
    pub stdin: u64,
    pub stdout: u64,
    pub stderr: u64,
    /// The job its processes go in (Windows): made by the driver as for a spawn it starts
    /// itself (killed on close, a crash ending a process, the command's memory limit), and
    /// followed, killed and measured by the driver as that spawn's job is.
    pub job: u64,
}

/// What a warm launcher writes on its standard output as each run ends: [`Answer::LEN`]
/// bytes, the run and the code it ended with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Answer {
    pub run: u64,
    pub code: i32,
}

impl Answer {
    pub const LEN: usize = 12;

    /// The run, then the code, little-endian.
    pub fn to_bytes(self) -> [u8; Answer::LEN] {
        let [a, b, c, d, e, f, g, h] = self.run.to_le_bytes();
        let [i, j, k, l] = self.code.to_le_bytes();
        [a, b, c, d, e, f, g, h, i, j, k, l]
    }

    pub fn from_bytes(bytes: [u8; Answer::LEN]) -> Answer {
        let [a, b, c, d, e, f, g, h, i, j, k, l] = bytes;
        Answer {
            run: u64::from_le_bytes([a, b, c, d, e, f, g, h]),
            code: i32::from_le_bytes([i, j, k, l]),
        }
    }
}

/// The process a [`Confine`] starts for a command: its whole environment is this one.
#[derive(PartialEq, Eq, Debug)]
pub struct Confined {
    pub program: std::path::PathBuf,
    args: cap::Vec<std::ffi::OsString>,
    env: cap::Vec<(std::ffi::OsString, std::ffi::OsString)>,
    pub dir: std::path::PathBuf,
}

impl Confined {
    /// Own the launch data across driver threads. Only this constructor grows the buffers.
    pub fn try_new(
        program: std::path::PathBuf,
        args: impl IntoIterator<Item = std::ffi::OsString>,
        env: impl IntoIterator<Item = (std::ffi::OsString, std::ffi::OsString)>,
        dir: std::path::PathBuf,
    ) -> Result<Self, ConfineError> {
        let mut launch = Self { program, args: cap::Vec::new(), env: cap::Vec::new(), dir };
        with alloc = Alloc::global() {
            launch.args.try_extend_from_iter(args).map_err(ConfineError::Allocation)?;
            launch.env.try_extend_from_iter(env).map_err(ConfineError::Allocation)?;
        }
        Ok(launch)
    }
}

impl Drop for Confined {
    #[blaze::consumes]
    fn drop(&mut self) {
        let alloc = Alloc::global();
        replace_linear(&mut self.args, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.env, cap::Vec::new()).drop_with(alloc);
    }
}

/// Names a request so its completion can be matched to it. The state machine chooses tags; a
/// driver hands them back unchanged.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Tag(pub u64);

/// A file under the driver's root, slash-separated and relative, with no NUL or dot components.
/// Windows also excludes backslashes and colons to prevent alternate separators and drive prefixes.
/// Each [`Effect`] shares the name through a two-word reference.
#[derive(Clone)] // clone: at most a refcount, no allocation
pub struct FileName(name_text::Text);

const _: () = assert!(size_of::<FileName>() == 2 * size_of::<usize>());

// An enum of two fat pointers needs a third word for the discriminant.
#[expect(unsafe_code, reason = "store Arc ownership in the spare bit of a string length")]
mod name_text {
    use core::ptr::NonNull;
    use std::sync::Arc;

    // Every str fits in isize::MAX bytes. The high bit records one owned strong
    // reference from Arc::into_raw. Without it, the bytes live forever.
    const SHARED: usize = 1 << (usize::BITS - 1);

    pub(super) struct Text {
        data: NonNull<u8>,
        len: usize,
    }

    // SAFETY: Both &'static str and Arc<str> are Send + Sync. Only immutable
    // borrows escape, and Arc synchronizes the strong count across threads.
    unsafe impl Send for Text {}
    // SAFETY: A shared borrow only exposes immutable str bytes or clones the Arc.
    unsafe impl Sync for Text {}

    impl Text {
        pub(super) const fn literal(text: &'static str) -> Self {
            Self { data: NonNull::from_ref(text).cast(), len: text.len() }
        }

        fn raw(&self) -> *const str {
            // Preserve the original provenance and restore exactly the str metadata.
            core::ptr::slice_from_raw_parts(self.data.as_ptr(), self.len & !SHARED) as *const str
        }

        pub(super) fn as_str(&self) -> &str {
            // SAFETY: raw restores the original valid str. This borrow keeps
            // its strong reference alive, or the str is static.
            unsafe { &*self.raw() }
        }
    }

    impl From<&str> for Text {
        fn from(text: &str) -> Self {
            // alloc: one shared buffer per dynamic name.
            let raw = Arc::into_raw(Arc::<str>::from(text));
            // SAFETY: Arc::into_raw is non-null. Keep the data pointer from
            // the Arc itself so it retains provenance for the count too.
            let data = unsafe { NonNull::new_unchecked(raw as *mut u8) };
            Self { data, len: text.len() | SHARED }
        }
    }

    impl From<String> for Text {
        fn from(text: String) -> Self {
            Self::from(text.as_str())
        }
    }

    impl Clone for Text {
        fn clone(&self) -> Self {
            if self.len & SHARED != 0 {
                // SAFETY: self owns a live strong reference to this exact Arc.
                unsafe { Arc::increment_strong_count(self.raw()) };
            }
            Self { data: self.data, len: self.len }
        }
    }

    impl Drop for Text {
        fn drop(&mut self) {
            if self.len & SHARED != 0 {
                // SAFETY: release exactly the count taken by into_raw or clone.
                unsafe { Arc::decrement_strong_count(self.raw()) };
            }
        }
    }
}

impl PartialEq for FileName {
    fn eq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}

impl Eq for FileName {}

impl Ord for FileName {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.as_str().cmp(other.as_str())
    }
}

impl PartialOrd for FileName {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl core::hash::Hash for FileName {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        core::hash::Hash::hash(self.as_str(), state);
    }
}

impl fmt::Debug for FileName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("FileName").field(&self.as_str()).finish()
    }
}

impl FileName {
    /// A checked name backed by static bytes. Invalid names fail at the call.
    pub const fn from_static(name: &'static str) -> Self {
        assert!(Self::is_valid(name), "invalid static file name");
        Self(name_text::Text::literal(name))
    }

    /// `None` for a name that would leave the driver's root or names nothing.
    pub fn new(name: &str) -> Option<FileName> {
        // alloc: once per name made; its clones share it
        FileName::is_valid(name).then(|| FileName(name.into()))
    }

    /// Whether [`FileName::new`] takes `name`, without making one.
    pub(crate) const fn is_valid(name: &str) -> bool {
        Self::validate(name).is_ok()
    }

    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }

    /// Whether `self` is `dir` or under it.
    pub fn is_under(&self, dir: &FileName) -> bool {
        self == dir || self.as_str().strip_prefix(dir.as_str()).is_some_and(|rest| rest.starts_with('/'))
    }

    /// The most bytes a joined name holds: Linux's `PATH_MAX`. A name relative to a driver's
    /// root past it can't be opened on any system blaze runs on, so [`FileName::join`] refuses
    /// it by name rather than leaving the open to fail.
    pub const JOINED_MOST: usize = 4096;

    /// `rest` beneath `self`: `self/rest`. Both are names already (relative, no `.` or `..`),
    /// so only a result past [`FileName::JOINED_MOST`] is refused.
    pub fn join(&self, rest: &FileName) -> Result<FileName, JoinError> {
        self.join_text(rest.as_str())
    }

    /// `rest`, text a caller was given (bstd's `Path::join`, a `beneath()` of fs), beneath
    /// `self`. Refused by name: an absolute `rest`, a `..` in it (it would climb out of
    /// `self`), an empty part or `.`, a NUL, Windows path syntax on Windows, and a result
    /// past [`FileName::JOINED_MOST`].
    pub fn join_text(&self, rest: &str) -> Result<FileName, JoinError> {
        Self::validate(rest)?;
        let len = self.as_str().len() + 1 + rest.len();
        if len > FileName::JOINED_MOST {
            return Err(JoinError::TooLong { len, most: FileName::JOINED_MOST });
        }
        // alloc: once per name made, as `FileName::new`.
        let joined = format!("{self}/{rest}");
        Ok(FileName(joined.into()))
    }

    const fn validate(rest: &str) -> Result<(), JoinError> {
        let mut bytes = rest.as_bytes();
        if matches!(bytes, [b'/', ..]) {
            return Err(JoinError::Absolute);
        }
        // A NUL anywhere takes precedence over Windows syntax, then the first bad part.
        let mut result = Ok(());
        loop {
            let part = bytes;
            while let Some((&byte, tail)) = bytes.split_first() {
                if byte == b'/' {
                    break;
                }
                if byte == 0 {
                    return Err(JoinError::Nul);
                }
                #[cfg(windows)]
                if matches!(byte, b'\\' | b':') {
                    result = Err(JoinError::WindowsSyntax);
                }
                bytes = tail;
            }
            if result.is_ok() {
                result = match part.split_at(part.len() - bytes.len()).0 {
                    b".." => Err(JoinError::Parent),
                    b"" | b"." => Err(JoinError::EmptyPart),
                    _ => Ok(()),
                };
            }
            let Some((_, tail)) = bytes.split_first() else { return result };
            bytes = tail;
        }
    }
}

/// Why [`FileName::join`] or [`FileName::join_text`] made no name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum JoinError {
    /// The rest starts with `/`: a name is relative to the driver's root.
    Absolute,
    /// A part of the rest is `..`, which would leave the name it is joined to.
    Parent,
    /// A part of the rest is empty (`a//b`, a trailing `/`) or `.`.
    EmptyPart,
    /// The rest holds a NUL, which no system call takes in a name.
    Nul,
    /// A backslash or colon can change how Windows interprets the path.
    #[cfg(windows)]
    WindowsSyntax,
    /// The joined name is `len` bytes, past `most` ([`FileName::JOINED_MOST`]).
    TooLong { len: usize, most: usize },
}

impl fmt::Display for JoinError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            JoinError::Absolute => f.write_str("FileName::join: the rest is absolute (starts with `/`); a name is relative to the driver's root"),
            JoinError::Parent => f.write_str("FileName::join: a part of the rest is `..`, which would climb out of the name it is joined to"),
            JoinError::EmptyPart => f.write_str("FileName::join: a part of the rest is empty or `.`"),
            JoinError::Nul => f.write_str("FileName::join: the rest holds a NUL"),
            #[cfg(windows)]
            JoinError::WindowsSyntax => f.write_str("FileName::join: a Windows name contains a backslash or colon"),
            JoinError::TooLong { len, most } => {
                write!(f, "FileName::join: the joined name is {len} bytes, past the {most} a name may hold")
            }
        }
    }
}

impl core::error::Error for JoinError {}

impl fmt::Display for FileName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl blaze_own::Share for FileName {}

#[test]
fn file_name_storage_is_invisible() {
    use core::hash::{Hash, Hasher};

    fn hash(value: &impl Hash) -> u64 {
        let mut state = std::hash::DefaultHasher::new();
        value.hash(&mut state);
        state.finish()
    }

    static NAME: FileName = FileName::from_static("src/λ");
    assert!(blaze_alloc_count::installed());
    let literal = blaze_alloc_count::assert_at_most(0, "static file name", || {
        let name = FileName::from_static("src/λ");
        let copy = name.clone();
        assert_eq!(copy.as_str().as_ptr(), name.as_str().as_ptr());
        copy
    });
    let owned = some(FileName::new(NAME.as_str()));
    let copy = owned.clone();
    drop(owned);
    assert_eq!(literal, NAME);
    assert_eq!(literal, copy);
    assert_eq!(literal.cmp(&copy), core::cmp::Ordering::Equal);
    assert_eq!(hash(&literal), hash(&copy));
    assert_eq!(hash(&literal), hash(&literal.as_str()));
    let dir = FileName::from_static("src");
    assert!(dir < copy && copy.is_under(&dir));
    assert_eq!(ok(dir.join_text("λ")), literal);
}

#[test]
#[should_panic(expected = "invalid static file name")]
fn file_name_static_rejects_parent() {
    let _ = FileName::from_static("src/../out");
}

impl FileName {
    /// The name as a path under `root`, the root of the driver that carries out its effects:
    /// how a driver writes a name for a person. A core prints its names as they are, relative
    /// to that root, which it does not know; where a core's message becomes one a person
    /// reads, the driver writes each name through this.
    pub fn under<'a>(&'a self, root: &'a std::path::Path) -> Under<'a> {
        Under { name: self, root }
    }
}

/// A directory an effect names as a whole ([`Effect::List`], [`Effect::SyncDir`]): the driver's
/// root itself, or a directory beneath it. A [`FileName`] is never empty, so the root has a
/// value of its own here: the folder a program was started in (bstd's driver root) is listed
/// and synced as any other, and nothing of its path is in the value, so none enters a key.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)] // clone: a refcount at most
pub enum DirName {
    /// The driver's root.
    Root,
    /// The directory of that name beneath it.
    Named(FileName),
}

impl DirName {
    /// The directory's name beneath the root; `None` for the root.
    pub fn name(&self) -> Option<&FileName> {
        match self {
            DirName::Root => None,
            DirName::Named(name) => Some(name),
        }
    }

    /// Whether `file` is beneath this directory, or is it.
    pub fn holds(&self, file: &FileName) -> bool {
        match self {
            DirName::Root => true,
            DirName::Named(dir) => file.is_under(dir),
        }
    }

    /// Where, in the name of a file beneath it, the part relative to it starts: past the
    /// directory's name and its `/`, or 0 for the root.
    pub fn start(&self) -> usize {
        match self {
            DirName::Root => 0,
            DirName::Named(dir) => dir.as_str().len() + 1,
        }
    }

    /// The name of `child`, one part, directly in this directory; `None` where it is no part
    /// of a name (an invalid [`FileName`] or a name containing a slash).
    pub fn child(&self, child: &str) -> Option<FileName> {
        if child.contains('/') {
            return None;
        }
        match self {
            DirName::Root => FileName::new(child),
            DirName::Named(dir) => {
                // alloc: once per name made, as `FileName::new`.
                let joined = format!("{dir}/{child}");
                FileName::new(&joined)
            }
        }
    }

    /// The directory as a path under `root`: `root` itself for [`DirName::Root`].
    pub fn path_under(&self, root: &std::path::Path) -> std::path::PathBuf {
        match self {
            DirName::Root => root.to_path_buf(),
            DirName::Named(dir) => root.join(dir.as_str()),
        }
    }
}

impl From<FileName> for DirName {
    fn from(name: FileName) -> DirName {
        DirName::Named(name)
    }
}

/// The root is written `.`, as a person names the folder they are in.
impl fmt::Display for DirName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DirName::Root => f.write_str("."),
            DirName::Named(dir) => f.write_str(dir.as_str()),
        }
    }
}

impl blaze_own::Share for DirName {}

/// A [`FileName`] written as a path under a root ([`FileName::under`]).
#[derive(Clone, Copy, Debug)]
pub struct Under<'a> {
    name: &'a FileName,
    root: &'a std::path::Path,
}

impl fmt::Display for Under<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.root.join(self.name.as_str()).display())
    }
}

/// The most bytes one [`Effect::Prewarm`] asks the system to read ahead: what a program's last
/// run held of its image is a few MiB to tens; a file held whole (one just written) is asked
/// for up to this from its start, so no prewarm reads a large image from the disk whole.
pub const PREWARM_MOST: u64 = 256 << 20;

/// What an [`Effect::Clone`] whose source is a symbolic link fails with, after the source's
/// name: a clone is made of a file, never through a link. Every driver says it the same, so an
/// asker can tell this refusal (the name is something other than the file it made) from a file
/// system that cannot share blocks.
pub const CLONE_THROUGH_A_LINK: &str =
    "is a symbolic link: blaze clones a file, never through a link";

/// What a failed [`Effect::Clone`] says after its source's name (and what it is, where known)
/// when the source is no regular file: a FIFO, a socket or a device, or on Windows a reparse
/// point that is no link (data deduplication, a cloud placeholder). Refused as it is opened,
/// never reported as a file system that cannot share blocks.
pub const CLONE_OF_NO_FILE: &str = "is no regular file: blaze clones a regular file";

/// What an [`Effect::Seal`] whose file is a symbolic link (on Windows, a junction too) fails
/// with, after the name: a seal is never set through a link. Every driver says it the same, so
/// an asker can tell this refusal (the name is something other than the file it wrote) from a
/// seal that could not be set.
pub const SEAL_THROUGH_A_LINK: &str = "is a symbolic link: a seal is never set through one";

/// What an [`Effect::Seal`] says after the name (and what it is) when the file is no regular
/// file: a FIFO, a socket, a device or a directory.
pub const SEAL_OF_NO_FILE: &str = "is no regular file: only a regular file is sealed";

/// What a failed [`Effect::ReadInto`] or [`Effect::WriteFrom`] says when the driver itself failed
/// with it in flight (io_uring's ring): the kernel may still write or read its span, which its
/// asker must never use again (the store's pool keeps that page from every later load).
pub const ABANDONED_SPAN: &str =
    "the span is abandoned to the kernel, which may still read or write it: never use it again";

/// The most bytes one [`Effect::Recv`] appends, whatever its `most`: a receive reserves its
/// room before the bytes come, so an asker of a long frame grows its buffer by this much a
/// receive, not by the frame's length at once.
pub const RECV_MOST: usize = 64 << 10;

struct EffectMeta {
    kind: EffectKind,
    tag: Tag,
    metered: Call,
}

/// IO a state machine asks for.
///
/// **Folders, the one rule.** A name (a file's, a folder's) is durable once its folder's names
/// are synced ([`Effect::SyncDir`], or the sync a durable [`Effect::Write`] or
/// [`Effect::Rename`] ends with); a file's sync covers its bytes, never its name. A folder an
/// effect makes because a file it makes is under it (any effect that makes a file: a write,
/// an append, a truncate, a map, a rename's target, a link, a clone, a lock) is made durable
/// by that effect before it completes: each folder made from the top, and its parent synced
/// after it (`fs.rs`'s `make_parent`, the ring's chain, the simulation's `make_parents`). A
/// sans-IO core cannot know which folders its effects made, and nothing holds state between
/// them, so the making is the one place that can; it costs one directory sync per folder
/// made, none where the folders are there. So a durable call is durable from the root down
/// by its own last steps (the file synced, its name synced into its folder), whichever effect
/// made the folder and however long before. Only [`Effect::MakeDir`], a folder asked for by
/// name, is not: it is durable once its parent is synced, as the caller chooses (bstd's
/// `make_dir_synced`).
#[derive(Clone, PartialEq, Eq, Debug)] // clone: tests' logs of what was asked (blaze-vfs's); a driver takes each by value
pub enum Effect {
    /// The whole file. A file that is not there reads as empty: a journal not yet written is
    /// one with no records.
    ReadAll { file: FileName, tag: Tag },
    /// `len` bytes at `at`, or fewer at the end of the file.
    Read { file: FileName, at: u64, len: usize, tag: Tag },
    /// `into.len` bytes at `at` of `file` read into the registered span `into`
    /// ([`Spans::register`]), with no copy and nothing allocated: the store's pool loading its
    /// pages. Completes with [`Done::ReadInto`] of how many
    /// were read, fewer than the span only at the end of the file. The span's bytes past them hold
    /// anything: a read around the page cache writes whole blocks, and the simulation scribbles
    /// them; an asker that keeps the span zeroes what it needs zeroed. A `file` that is not there
    /// fails, naming it. So does a span whose region is
    /// not registered or that runs past its region's end, and, with [`Cache::Bypassed`], an
    /// offset, address or length that is not a whole number of [`DIRECT_ALIGN`].
    ///
    /// The asker's contract: while it is in flight, nothing reads, writes or gives back the
    /// span's bytes; once it fails, they hold anything (a part may have been read), and where
    /// its failure says [`ABANDONED_SPAN`] they are never to be used again.
    ReadInto { file: FileName, at: u64, into: Span, cache: Cache, priority: Priority, tag: Tag },
    /// Every part of `parts` read as [`Effect::ReadInto`] reads one, all through `cache` at
    /// `priority`, asked as one submission and told as one completion: [`Done::ReadMany`], the
    /// asker's `parts` handed back with each part's [`ReadPart::got`] set. A part that fails
    /// fails alone, its error naming its file and offset; the others are read. The store's
    /// direct reader asks a page's records this way (blaze_cas::direct).
    ///
    /// How each driver serves it, against the floor of one system call a batch: io_uring puts
    /// every part on the ring in one submission (one `io_uring_enter`); the threads, kqueue and
    /// IOCP drivers read it on one file thread, a run of parts of one file each adjacent to the
    /// last (`at` where the last ended) as one `preadv` on Unix, on the file's kept descriptor
    /// (no open after its first). The simulation reads each part as it reads a `ReadInto`.
    ///
    /// The asker's contract is [`Effect::ReadInto`]'s for every part's span, and no two parts'
    /// spans overlap (the threads' `preadv` checks it, failing the run's parts, naming both
    /// spans). `parts` is not empty, and its parts' `got` are [`Got::Asked`].
    ReadMany { parts: Vec<ReadPart>, cache: Cache, priority: Priority, tag: Tag },
    /// The registered span `from` written at `at` of `file`, which exists, past its end making
    /// it longer; durable once a later [`Effect::Sync`] of the file completes. Completes with
    /// [`Done::Written`]. What [`Effect::ReadInto`] refuses of a span, this refuses too.
    ///
    /// The asker's contract: while it is in flight, nothing writes or gives back the span's
    /// bytes, which the system may read at any time until it completes. One that fails, or is in
    /// flight at a crash, may have written any of its blocks.
    WriteFrom { file: FileName, at: u64, from: Span, cache: Cache, tag: Tag },
    /// The target of the symbolic link `file`, never followed: completes with [`Done::Read`]
    /// of the target's bytes as the link holds them (on Windows UTF-8, `\` written `/`). A
    /// `file` that is not a symbolic link, or is not there, fails naming it.
    ReadLink { file: FileName, tag: Tag },
    /// Bytes added at the end of the file, creating it. Not durable until a [`Effect::Sync`] of
    /// the file asked for after this one has completed.
    Append { file: FileName, bytes: Vec<u8>, tag: Tag },
    /// Everything appended to the file before this was asked for is durable once it completes.
    Sync { file: FileName, tag: Tag },
    /// Everything written to the file before this was asked for is ordered before every write
    /// (to any file of its file system) asked for after this completes: a crash never keeps
    /// one of those and loses any of these. It does not wait for the drive to keep them, so a
    /// power failure right after may lose both; they are durable once any sync of the file
    /// system that waits for the drive ([`Effect::Sync`], [`Effect::SyncDir`],
    /// [`Effect::Write`], [`Effect::Rename`]) asked for after this completes has completed.
    /// What a commit point needs of the bytes it names when losing the commit whole costs
    /// only work: the bytes ordered before the name, at a fraction of a sync's wait.
    ///
    /// Apple's systems: `fcntl(F_BARRIERFSYNC)`, the file written out and a barrier sent to
    /// the drive, with no flush of its cache (`F_FULLFSYNC`, which [`Effect::Sync`] is, waits
    /// for that flush). Linux has no barrier without the flush: `fdatasync` (the ring's
    /// `IORING_OP_FSYNC` with `IORING_FSYNC_DATASYNC`), the cheapest call that orders, which
    /// is also durable. Elsewhere the data sync the system has. The file is made where it is
    /// missing, as a sync makes it. Completes with [`Done::Ordered`].
    Barrier { file: FileName, tag: Tag },
    /// The file's data that is still only in memory begun to be written to its device, and
    /// the completion told once it is there ([`Durable::Started`]): no metadata is committed
    /// and no device cache flushed, so nothing of it is durable, and the asker waits for
    /// nothing (what it goes on with needs no completion of this). What it buys: a file whose
    /// write-back has completed and that nothing wrote since is clean, so a clone of it
    /// ([`Effect::Clone`]) shares its blocks at once, where a clone of a file with data not
    /// written back makes the kernel write all of it first and waits for it (measured on xfs,
    /// 162 MB: 1.3 s against 1 ms). Linux: `sync_file_range` with
    /// `WAIT_BEFORE | WRITE | WAIT_AFTER` on a thread or the ring's own; Apple's systems:
    /// `fsync`, which writes the data out and leaves it in the drive's cache (never
    /// `F_FULLFSYNC`); elsewhere the data sync the system has. A file that is not there
    /// fails. Completes with [`Done::WrittenBack`].
    WriteBack { file: FileName, tag: Tag },
    /// The names in the directory `dir` made durable: every create, rename and remove in it
    /// that completed before this was asked for survives a crash once it completes. What a
    /// `_synced` remove, create or `sync_names` of bstd waits for; a file's bytes are
    /// [`Effect::Sync`]'s. Unix: `fsync` of the directory (Apple's: `F_FULLFSYNC`, through
    /// `sync_all`). Windows has no such call yet and fails, naming that. A `dir` that is not
    /// there fails. The root ([`DirName::Root`]) is synced as any directory. Completes with
    /// [`Done::Synced`].
    SyncDir { dir: DirName, tag: Tag },
    /// The file cut to its first `len` bytes (made if missing); durable once a later sync
    /// completes.
    Truncate { file: FileName, len: u64, tag: Tag },
    /// The file's whole contents replaced by `bytes`, durably and all at once: a reader or a
    /// crash sees the old contents or the new, never a part. Its directories are made, each
    /// one's name synced into its parent (the folders rule, on [`Effect`]), so the new file
    /// survives a crash under its name however many it made (the conformance suite,
    /// `conform/fs.rs`). A name above it that is a file, or `file` a directory, fails.
    Write { file: FileName, bytes: Vec<u8>, tag: Tag },
    /// As [`Effect::Write`], waiting for no sync: the file's whole contents replaced by `bytes`
    /// through a temporary file renamed over it, so a reader sees the old contents or the new,
    /// never a part. Nothing of it is durable: a crash leaves the old contents (or no file), the
    /// new, or a file holding any part of the new. For derived data whose reader checks it
    /// before it uses it after a crash (the store's whole files of outputs, checked against
    /// their names). Its directories are made, durably as every effect makes them (the folders
    /// rule, on [`Effect`]). Completes with [`Done::Written`].
    WriteUnsynced { file: FileName, bytes: Vec<u8>, tag: Tag },
    /// Every file and directory under `dir`, at any depth, sorted by name, each with its
    /// [`Meta`]. A symbolic link is listed as a file of its own length and not followed.
    /// Completes with [`Done::Listed`]; a `dir` that is not there fails. Of the root
    /// ([`DirName::Root`]), everything under the driver's root, named as every name is.
    List { dir: DirName, tag: Tag },
    /// `bytes` written at `at` of `file`, which exists, past its end making it longer; durable
    /// once a later [`Effect::Sync`] of the file completes. Completes with [`Done::Written`]
    /// once the system holds the bytes: through its page cache on every driver, whatever the
    /// write's size and alignment, so it waits for no device (bytes that are to go around the
    /// cache are an [`Effect::WriteFrom`] that says so, [`Cache::Bypassed`]).
    /// For a link writing the pages that changed into a clone of the last executable, and
    /// for an output written at its path from its maker's runs.
    WriteAt { file: FileName, at: u64, bytes: Vec<u8>, tag: Tag },
    /// `from` renamed over `to`, atomically: a reader sees the old `to` or the new, and the
    /// new name survives a crash once it completes. `to`'s directories are made where `from`
    /// is there, each synced into its parent (the folders rule, on [`Effect`]); a `from` not there
    /// fails and makes nothing. Completes with [`Done::Renamed`].
    Rename { from: FileName, to: FileName, tag: Tag },
    /// As [`Effect::Rename`], waiting for no sync of either directory: a reader sees the old
    /// `to` or the new, and a crash may leave the names as they were before it. For a file
    /// whose bytes are not durable either (an output placed from the store, which a build
    /// places again). `to`'s directories are made where `from` is there, durably as every
    /// effect makes them (the folders rule, on [`Effect`]); the new name itself is not synced.
    /// Completes with [`Done::Renamed`].
    RenameUnsynced { from: FileName, to: FileName, tag: Tag },
    /// The file's permission bits set to `mode` (0o755 for an executable), through a symbolic
    /// link at `file` to the file it points to on Unix (`chmod`); Windows sets the link's own.
    /// Completes with [`Done::Moded`].
    Mode { file: FileName, mode: u32, tag: Tag },
    /// As [`Effect::Mode`], of the file itself, for a store sealing what it placed: a symbolic
    /// link (on Windows any reparse point) or anything else that is no regular file at `file`
    /// is refused, naming it, never followed or changed. Set on the file opened `O_NOFOLLOW`
    /// (`fchmod`), never by `fchmodat(AT_SYMLINK_NOFOLLOW)`, which glibc makes `fchmodat2`, a
    /// call some seccomp filters refuse. Completes with [`Done::Moded`].
    Seal { file: FileName, mode: u32, tag: Tag },
    /// `dir` made the user's alone, and checked to be with everything under it, for what keeps
    /// code it runs (the store: a value is checked against its own hash, never against what its
    /// key says made it, so whoever may write there can plant code under any key). A missing
    /// `dir` is made with its parents, on Unix with mode 0o700. Then `dir` and every file and
    /// directory under it, links followed, is checked to be the user's with no one else able
    /// to write it ([`Access`]); once `dir` is, on Unix the group's and others' bits are taken
    /// off it, so that no one else reads what was built either. What is refused is never
    /// mended. Completes with [`Done::Private`].
    Private { dir: FileName, tag: Tag },
    /// The file's access and modification times both set to `modified_ns`, nanoseconds since
    /// the Unix epoch, as cargo gives a build script's `output` the time its run began. Of the
    /// file as it is when this runs, so asked once the write that made it has completed; a
    /// symbolic link's target. Durable once a later [`Effect::Sync`] of the file completes.
    /// Completes with [`Done::Timed`]. A file that is not there fails, and so does a time the
    /// system's call cannot say (past a 32-bit `time_t`), naming the file; what is kept is the
    /// file system's resolution of it (100 ns on NTFS, 1 s on HFS+).
    Times { file: FileName, modified_ns: u64, tag: Tag },
    /// `to` made a file with `from`'s contents that shares its blocks (`FICLONE`,
    /// `fclonefileat`): a new file's mode (0o666 less the umask) and modified now, whatever
    /// `from`'s are (a store's copies are read-only). A symbolic link `from` is refused, never
    /// followed or cloned, with [`CLONE_THROUGH_A_LINK`]. Fails where the file system cannot
    /// share blocks, naming both files' volumes: nothing copies instead.
    Clone { from: FileName, to: FileName, tag: Tag },
    /// `to` made a file with `from`'s contents by a copy the kernel makes of `from`'s data
    /// only: `to` is made new (it must not exist), given `from`'s length, and each extent of
    /// `from` that holds data (`lseek` with `SEEK_DATA` and `SEEK_HOLE`) is copied at its own
    /// offset (`copy_file_range` on Linux), so a hole of `from` stays a hole of `to` and no
    /// byte passes through this process. For a file system that cannot share blocks (tmpfs,
    /// ext4), where it stands in for [`Effect::Clone`] under a patched place: the new file
    /// costs the data `from` holds, never its length. A new file's mode (0o666 less the
    /// umask) and modified now, as a clone's. A symbolic link `from` is refused with
    /// [`CLONE_THROUGH_A_LINK`], and what is no regular file with [`CLONE_OF_NO_FILE`]. `from`
    /// is not to be written while this runs (the store's paths are replaced by rename, never
    /// written in place). Completes with [`Done::Copied`], the data bytes the kernel copied;
    /// a driver whose system has no such copy fails, naming that, and copies nothing through
    /// memory instead.
    CopyData { from: FileName, to: FileName, tag: Tag },
    /// The parts of `like` that the system's page cache holds are asked to be read into the
    /// cache of `file`, which holds the same bytes there (a clone of it, [`Effect::Clone`]):
    /// a clone shares its source's blocks and none of its cached pages, so the first run of a
    /// program from a clone of its last image read from the disk every page the last run had
    /// in memory (measured 2026-11-11 on APFS, hello world's 158 MB dev image: 755 pages in 93
    /// runs, 30 to 45 ms of the first `exec`, against 4 ms for the file it was cloned from;
    /// asked for those ranges first, 7 ms). The read is the system's own read-ahead and is not
    /// waited for: the completion, [`Done::Prewarmed`], says how many bytes were asked for, and
    /// comes once they are asked. Which pages `like` holds is read as the effect is carried
    /// out, so it is asked before `like`'s name is given to another file. Only what lies in
    /// `like`'s data extents is asked for (`lseek` `SEEK_DATA`/`SEEK_HOLE`): its holes are
    /// the clone's, which read as zeros from no device (measured 2026-11-12 on xfs: a first
    /// edit read ahead the whole 158 MB file, 134 MB of it two reserves of zeros). At most
    /// [`PREWARM_MOST`] bytes are asked for, from the file's start. macOS: `mincore` of a
    /// mapping of `like`, then `F_RDADVISE` a run; Linux: `mincore`, then
    /// `posix_fadvise(WILLNEED)` a run; Windows asks for nothing and says 0 bytes (no call that
    /// says which ranges of another file the cache holds is used there). A `like` that is not
    /// there holds nothing, and 0 bytes are asked for (the first file placed at a path); a
    /// `file` that is not there fails.
    Prewarm { like: FileName, file: FileName, tag: Tag },
    /// `to` made another name of `from`, for outputs nothing writes in place.
    Link { from: FileName, to: FileName, tag: Tag },
    /// What the file is, or that it is not there; a symbolic link is followed to what it
    /// points to.
    Stat { file: FileName, tag: Tag },
    /// As [`Effect::Stat`], a symbolic link at `file` not followed: it is a file of its own
    /// length (as [`Effect::List`] lists it; on Windows a reparse point's own), so a store's
    /// first look at a file it placed sees a link put there as the wrong length.
    Lstat { file: FileName, tag: Tag },
    /// The file, or an empty directory, gone. Gone already is done.
    Remove { file: FileName, tag: Tag },
    /// The advisory lock of `file`, taken without waiting: completes with [`Done::Locked`] once
    /// taken, or with [`Done::Contended`] when another holder has it in a way that excludes
    /// `mode` (another process, or another lock this driver took of the same file), and then
    /// nothing is held. The file is made if missing, with its directories, and opened to read
    /// and write, never truncated. A lock taken is held until an [`Effect::Unlock`] of its tag,
    /// or until the process ends: a crash lets every lock go. On Unix it is `flock`'s, on
    /// Windows `LockFileEx`'s. A lock asked under a tag that holds one already fails, naming the
    /// tag and the file. There is no lock that waits: a waiter retries on its own timer.
    Lock { file: FileName, mode: LockMode, tag: Tag },
    /// The lock that [`Effect::Lock`] of tag `lock` took let go of, its file closed. Completes
    /// with [`Done::Unlocked`]; a `lock` that holds nothing fails, naming it.
    Unlock { lock: Tag, tag: Tag },
    /// Completes with [`Done::Changed`] each time files under `dir` change, until an
    /// [`Effect::Unwatch`] of the same tag, which ends it with [`Done::Unwatched`], or a
    /// [`Done::Failed`], which ends it too. It is in flight until it ends; an unwatch has no
    /// completion of its own but the watch's end. A change that names `dir` itself says the
    /// directory may have been replaced or moved (inotify, which watches an inode, says so of
    /// an overflow too): a watcher that must hear of every later change watches again.
    ///
    /// The submit returns at once, whatever the tree's size: under inotify the start is a walk
    /// of every directory under `dir`, which the drivers run off the thread that submits. A
    /// watch is in place once a look under `dir` (a stat, a read, a listing, stamps), or an
    /// [`Effect::Flush`] of it, asked after it is answered: such a look is held until the start
    /// is done, so a change made after it is answered is heard. A change made before that may
    /// go unheard; a watcher confirms its watch with a look or a flush before it relies on it.
    Watch { dir: FileName, tag: Tag },
    /// A watch of `dir` that starts where `since` left the system's journal of changes:
    /// it completes with [`Done::Journaled`] for the changes
    /// made since then, one with `caught_up` once they are all told, then for each change
    /// made after, until an [`Effect::Unwatch`] of the same tag ends it with
    /// [`Done::Unwatched`] or a [`Done::Failed`] does. [`Cursor::None`] starts now, its first
    /// batch naming where the journal is. Changes it cannot name are a
    /// [`Lost`] subtree, never left out: the cursor saved from a batch is never past a change
    /// not in it or an earlier one. `dir` may be the driver's root itself (a checkout run from
    /// its own folder): the directory's own changes and losses are [`Journaled::itself`] and
    /// [`Journaled::whole`], for a named one and the root alike. A driver that cannot journal
    /// the root fails it by name ([`Done::Failed`]), never with a narrower watch.
    Journal { dir: DirName, since: Cursor, tag: Tag },
    Unwatch { tag: Tag },
    /// Each file's [`Stamp`], in order, as one batch the driver runs as many at once as it
    /// can (io_uring: `IORING_OP_STATX`, thousands in flight). A symlink is stamped itself, not
    /// followed; a name that is not there is [`Stamp::GONE`]. Completes with
    /// [`Done::Stamped`]; it fails only as a whole, never for one name. `files` is shared, so
    /// an asker that compares the stamps against the names keeps them without a copy.
    ///
    /// One submission and one completion for the whole column: the batched stat. Every name
    /// is a [`FileName`]'s text by [`Names`]' construction, so none is checked again here; more
    /// than [`STAMP_MOST`] names are refused as a whole before any is stamped. The native
    /// drivers stamp by `fstatat` (io_uring: `statx`) relative to the root's descriptor.
    Stamp { files: std::sync::Arc<Names>, tag: Tag },
    /// What is directly in `dir`, the driver's root ([`DirName::Root`]) or a directory named
    /// under it, each name with its [`Stamp`], sorted by name; completes with
    /// [`Done::Entries`]. A `dir` that is not there, or not a directory, fails.
    Entries { dir: DirName, tag: Tag },
    /// Completes with [`Done::Flushed`] once every change the system had queued for the watch
    /// `watch` when this was asked has been told as that watch's [`Done::Changed`], before
    /// this completion: what a watcher reads after it has seen every change made before the
    /// flush. A change the system made after may be told before it or after. Fails for a
    /// watch not in flight, and where watches have no barrier (naming why); a watch that ends
    /// first fails it.
    Flush { watch: Tag, tag: Tag },
    /// Completes once `after` has passed.
    Timer { after: Duration, tag: Tag },
    /// `extent` of the file mapped read-only into memory, shared with every other mapping of it
    /// (a pack of the store, the daemon's image). Completes with [`Done::Mapped`], whose
    /// [`Mapping::bytes`] are exactly the extent's. A range is mapped from its offset rounded
    /// down to the system's mapping granularity (a page; 64 KiB on Windows), and
    /// [`Mapping::slack`] says how many bytes before it that took; nothing past its end is
    /// shown. A range that runs past the file's length fails, naming the file, the range and the
    /// length.
    ///
    /// The asker's contract: while any [`Mapping`] of the file lives, the file may be appended
    /// to, but the bytes below the length it had when mapped are never written again, and it is
    /// never truncated; it is replaced only by renaming another file over it, as the store and
    /// the image do. A write below that length would change bytes under a live `&[u8]`, and a
    /// truncate would fault on the next read of the pages cut. An append changes nothing a
    /// mapping shows: its bytes are past every mapping made before it.
    Map { file: FileName, extent: Extent, tag: Tag },
    /// `file` made (or cut, or grown) to exactly `len` zero bytes and mapped read-write and
    /// shared: completes with [`Done::MappedWrite`], whose [`MappingWrite::bytes_mut`] are the
    /// file's bytes. How a task writes a large record once, straight into the file that will
    /// hold it (docs/plan/design/fetch.md, "Writing a record in place"; [`reserve`] is the
    /// protocol over it).
    ///
    /// What is written through it is the file's, but durable only once a [`Effect::Sync`] of
    /// the file asked after the mapping is dropped completes; at a crash before that, any of
    /// its blocks may or may not be in the file. The asker's contract: nothing else writes,
    /// cuts or maps the file while the mapping lives, and no other effect on the file is asked
    /// until it is dropped.
    MapWrite { file: FileName, len: u64, tag: Tag },
    /// A process started as `command` says, in its sandbox; completes with [`Done::Exited`]
    /// once it has exited and its output is read, or with [`Done::Failed`] when it could not
    /// start (no sandbox can be made here is a failure, never a run outside one).
    Spawn { command: Box<Command>, tag: Tag },
    /// The process of the spawn `tag` killed: its spawn completes, with the signal. No
    /// completion of its own; a spawn that ended already is left as it is.
    Kill { tag: Tag },
    /// Completes with [`Done::Accepted`] for each connection made to `at`, until an
    /// [`Effect::Unlisten`] of the same tag, which ends it with [`Done::Unlistened`]. In
    /// flight until it ends, as a watch is.
    /// A TCP listen takes `options` ([`sockopt::TcpOptions`], set before its bind, and on each
    /// connection it accepts the ones that act per connection); a Unix one takes only
    /// [`sockopt::Tcp::DEFAULT`]. An option the system lacks, asked `Must`, fails it naming the
    /// option and the system.
    Listen { at: Address, options: sockopt::Tcp, tag: Tag },
    Unlisten { tag: Tag },
    /// A connection made to `at`; completes with [`Done::Connected`]. `options` are set on its
    /// socket before it connects, as [`Effect::Listen`] says.
    Connect { at: Address, options: sockopt::Tcp, tag: Tag },
    /// The bytes the peer of `conn` sent since the last receive, at most `most` and at most
    /// [`RECV_MOST`], appended to `into` after what it holds: `into` may be empty or hold bytes
    /// its asker keeps (the start of a frame), which stay as they are. Its capacity never
    /// shrinks, and grows only to `into.len() + most.min(RECV_MOST)`, so an asker that hands
    /// each [`Done::Read`]'s buffer to its next receive allocates nothing once it has grown.
    /// Completes with [`Done::Read`] of `into`, nothing appended once the peer has hung up, or
    /// with [`Done::Broken`] of it as given.
    Recv { conn: Conn, most: usize, into: Vec<u8>, tag: Tag },
    /// All of `bytes` sent on `conn`. Completes with [`Done::Sent`] of `bytes` cleared, its
    /// capacity kept for the next send, or with [`Done::Broken`] of it cleared.
    Send { conn: Conn, bytes: Vec<u8>, tag: Tag },
    /// `conn` closed; a receive in flight on it completes with nothing appended.
    Hangup { conn: Conn, tag: Tag },
    /// The system's memory pressure, watched: completes with [`Done::Pressed`] each time the
    /// system says memory is short, until an
    /// [`Effect::Unwatch`] of the same tag ends it with [`Done::Unwatched`]. In flight until it
    /// ends, as a watch is. Where the system has no such source (Linux without PSI, or one
    /// this process may not arm; Windows and the other targets, not yet), it ends at once with
    /// a [`Done::Failed`] naming why: the asker runs without it.
    ///
    /// - macOS (kqueue): `EVFILT_MEMORYSTATUS` with `NOTE_MEMORYSTATUS_PRESSURE_WARN` and
    ///   `_CRITICAL`, the filter libdispatch's `DISPATCH_SOURCE_TYPE_MEMORYPRESSURE` is made of.
    /// - Linux (io_uring): a PSI trigger ([`PSI_TRIGGER`]) on the memory pressure of the
    ///   process's own cgroup where one is delegated to it, else of the whole system
    ///   (`/proc/pressure/memory`), polled through the ring for `POLLPRI`.
    Pressure { tag: Tag },
    /// A UDP socket bound at `at` (port 0: one the system picks), v4 or v6 by `at`'s family,
    /// set up as `options` asks. Completes with [`Done::Bound`] of the socket and the address it
    /// is bound at; an address another socket has, or an option the system refuses, fails
    /// naming it.
    Bind { at: core::net::SocketAddr, options: dgram::Options, tag: Tag },
    /// Every datagram of `batch` sent from `sock`, each to its head's peer, in order: on Linux
    /// one `sendmmsg` per [`dgram::BATCH_MOST`] runs, a run of several datagrams one
    /// `UDP_SEGMENT` message; on macOS one `sendmsg_x`. Completes with
    /// [`Done::SentDatagrams`] of `batch` cleared, its capacity kept, once the system took
    /// every datagram: not once they arrived, as a datagram may be lost, duplicated or
    /// reordered on its way. A batch [`dgram::Batch::refused`] refuses, a socket not bound, or
    /// a send the system fails completes with [`Done::DatagramsFailed`] of `batch` as given,
    /// naming the socket, the peer and the error number; what of it the system took before
    /// the failure is sent.
    SendTo { sock: Dgram, batch: dgram::Batch, tag: Tag },
    /// The next datagrams `sock` receives, at least one and as many as are there at once up to
    /// `slots`: completes with [`Done::Datagrams`] of `into`, cleared first, its capacity kept
    /// (its bytes grown once to `slots.most * slots.size`), so an asker that hands each batch
    /// to its next receive allocates nothing once it has grown. On Linux one `recvmmsg`; on
    /// macOS one `recvmsg_x`. Waits for as long as nothing comes; an [`Effect::Unbind`] of the
    /// socket with it in flight ends it with [`Done::DatagramsFailed`] of `into`, naming the
    /// socket, as do slots [`dgram::Slots::refused`] refuses and a receive the system fails.
    RecvFrom { sock: Dgram, into: dgram::Batch, slots: dgram::Slots, tag: Tag },
    /// `sock` closed: completes with [`Done::Unbound`], and each receive in flight on it ends
    /// as [`Effect::RecvFrom`] says. A socket not bound fails, naming it.
    Unbind { sock: Dgram, tag: Tag },
    /// The addresses `name` resolves to, each with `port`: completes with [`Done::Resolved`],
    /// in the order the system gave them, or [`Done::Unresolved`] naming the name and why. A
    /// name that is an address resolves to itself. Native drivers call `getaddrinfo` on a
    /// thread of the host's, which fails the resolve once [`dgram::RESOLVE_WAIT`] passes; the
    /// simulation answers from the names its test gave ([`sim::Sim::name`]). A name longer
    /// than [`dgram::NAME_MOST`] or holding a NUL is refused naming it.
    Resolve { name: String, port: u16, tag: Tag },
    /// What the process's standard input holds next, at most `most` bytes and at most
    /// [`RECV_MOST`], appended to `into` after what it holds, as [`Effect::Recv`] appends:
    /// completes with [`Done::Read`] of `into`, nothing appended once the input has ended, or
    /// with [`Done::Broken`] of it as given. Reads are answered in the order asked. Waits for as
    /// long as nothing comes.
    ReadStdin { most: usize, into: Vec<u8>, tag: Tag },
    /// All of `bytes` written to the process's standard output or error, after every write
    /// asked of the same stream before: completes with [`Done::Sent`] of `bytes` cleared, its
    /// capacity kept, or with [`Done::Broken`] of it cleared, naming the stream. Written around
    /// std's buffer of the stream, so what `print!` holds unflushed may land after.
    WriteOut { stream: Stream, bytes: Vec<u8>, tag: Tag },
    /// The wall clock: completes with [`Done::Wall`] of the time since the Unix epoch. A
    /// simulation's is virtual: its seed's start plus its clock.
    Now { tag: Tag },
    /// `len` random bytes from the system's secure source (the simulation's: its seeded
    /// numbers): completes with [`Done::Random`]. More than [`RANDOM_MOST`] fails, naming
    /// both.
    Random { len: usize, tag: Tag },
    /// The machine's TLS trust anchors, read now ([`trust`]): completes with [`Done::Roots`],
    /// or [`Done::Untrusted`] naming every place looked and what each gave. `cert_file` and
    /// `cert_dir` are the asker's `SSL_CERT_FILE` and `SSL_CERT_DIR` (rule 75: passed in, never
    /// read here; Linux reads them, macOS reads its keychains). Text, not `OsString`, so
    /// `#![no_std]` askers (bstd) can name it; an environment's values are text there already.
    /// Asked on a client's first connection, never at start. Windows and WASI refuse it by
    /// name. The simulation answers with the roots its world was given.
    Roots { cert_file: Option<String>, cert_dir: Option<String>, tag: Tag },
    /// `dir` made, empty: completes with [`Done::MadeDir`]. Its parent must be there (the
    /// root always is); a `dir` that is there already, as a file or a directory, fails, naming
    /// it.
    MakeDir { dir: FileName, tag: Tag },
    /// The empty directory `dir` removed: completes with [`Done::RemovedDir`]. A `dir` that is
    /// not there, is no directory or is not empty fails, naming it: nothing under it is
    /// removed.
    RemoveDir { dir: FileName, tag: Tag },
    /// The folders above the driver's root, at most `most` of them, nearest first: completes
    /// with [`Done::Ancestors`], the one way an [`Above`] can be made. Read from the system
    /// (the root's own path) when asked, never at start.
    Ancestors { most: u8, tag: Tag },
    /// A read of a folder above the driver's root, or of a file beneath one: `op` on `name`.
    /// Only reads: no other effect takes an [`Above`], so nothing writes, renames or removes
    /// above the root. Completes as its [`AboveOp`] says.
    Above { op: AboveOp, name: Above, tag: Tag },
    /// Preallocate disk space for `file` to at least `len` bytes without zero-filling through
    /// user memory (`F_PREALLOCATE` + `ftruncate` on macOS, `fallocate(0)` on Linux). Creates
    /// `file` and missing parent directories (unsynced) if missing; never shrinks an existing
    /// file. Completes with [`Done::Allocated`].
    Allocate { file: FileName, len: u64, tag: Tag },
    /// Punch a hole of `len` bytes starting at `offset` in `file` (`F_PUNCHHOLE` on macOS,
    /// `fallocate(FALLOC_FL_PUNCH_HOLE | FALLOC_FL_KEEP_SIZE)` on Linux): frees the backing
    /// blocks so the range reads back as zeros without changing the file's length. Fails if
    /// `file` does not exist or the range is unaligned / unsupported by the file system.
    /// Completes with [`Done::Discarded`].
    Discard { file: FileName, offset: u64, len: u64, tag: Tag },
    /// Advise the kernel to read ahead `len` bytes of `file` starting at `offset`
    /// (`F_RDADVISE` on macOS, `fadvise64(POSIX_FADV_WILLNEED)` on Linux): non-blocking async
    /// kernel read-ahead. Fails if `file` does not exist. Completes with [`Done::Advised`].
    ReadAdvise { file: FileName, offset: u64, len: u64, tag: Tag },
    /// Atomically exchange the two names `a` and `b` (`renameatx_np(RENAME_SWAP)` on macOS,
    /// `renameat2(RENAME_EXCHANGE)` on Linux). Both must exist; fails if either is missing.
    /// Unsynced until a later [`Effect::SyncDir`]. Completes with [`Done::Swapped`].
    Swap { a: FileName, b: FileName, tag: Tag },
    /// Gather-write `chunks` sequentially to `file` starting at `at` through the page cache
    /// (`pwritev` on Unix, using kept writable descriptors on macOS). `file` must exist;
    /// writing past its end extends it, as [`Effect::WriteAt`] does. Unsynced until a later
    /// [`Effect::Sync`]. Completes with [`Done::WrittenMany`].
    WriteMany { file: FileName, at: u64, chunks: Vec<Vec<u8>>, tag: Tag },
    /// Set the length of the file currently at this name. A missing file fails.
    /// Completes with [`Done::Truncated`].
    TruncateExisting { file: FileName, len: u64, tag: Tag },
    /// Sync the file currently at this name. A missing file fails.
    /// Completes with [`Done::Synced`].
    SyncExisting { file: FileName, tag: Tag },
}

/// Which [`Effect`] was asked, without its payload.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum EffectKind {
    ReadAll,
    Read,
    ReadInto,
    ReadMany,
    WriteFrom,
    ReadLink,
    Append,
    Sync,
    Barrier,
    WriteBack,
    SyncDir,
    Truncate,
    Write,
    WriteUnsynced,
    List,
    WriteAt,
    Rename,
    RenameUnsynced,
    Mode,
    Seal,
    Private,
    Times,
    Clone,
    CopyData,
    Prewarm,
    Link,
    Stat,
    Lstat,
    Remove,
    Lock,
    Unlock,
    Watch,
    Journal,
    Unwatch,
    Stamp,
    Entries,
    Flush,
    Timer,
    Map,
    MapWrite,
    Spawn,
    Kill,
    Listen,
    Unlisten,
    Connect,
    Recv,
    Send,
    Hangup,
    Pressure,
    Bind,
    SendTo,
    RecvFrom,
    Unbind,
    Resolve,
    ReadStdin,
    WriteOut,
    Now,
    Random,
    Roots,
    MakeDir,
    RemoveDir,
    Ancestors,
    Above,
    Allocate,
    Discard,
    ReadAdvise,
    Swap,
    WriteMany,
    TruncateExisting,
    SyncExisting,
}

impl Effect {
    #[inline]
    fn meta(&self) -> EffectMeta {
        let (kind, tag, metered) = match self {
            Self::ReadAll { tag, .. } => (EffectKind::ReadAll, tag, Call::Read),
            Self::Read { tag, .. } => (EffectKind::Read, tag, Call::Pread),
            Self::ReadInto { tag, .. } => (EffectKind::ReadInto, tag, Call::Pread),
            Self::ReadMany { tag, .. } => (EffectKind::ReadMany, tag, Call::Pread),
            Self::WriteFrom { tag, .. } => (EffectKind::WriteFrom, tag, Call::Write),
            Self::ReadLink { tag, .. } => (EffectKind::ReadLink, tag, Call::Pread),
            Self::Append { tag, .. } => (EffectKind::Append, tag, Call::Write),
            Self::Sync { tag, .. } => (EffectKind::Sync, tag, Call::Fsync),
            Self::Barrier { tag, .. } => (EffectKind::Barrier, tag, Call::Fsync),
            Self::WriteBack { tag, .. } => (EffectKind::WriteBack, tag, Call::Fsync),
            Self::SyncDir { tag, .. } => (EffectKind::SyncDir, tag, Call::Fsync),
            Self::Truncate { tag, .. } => (EffectKind::Truncate, tag, Call::Write),
            Self::Write { tag, .. } => (EffectKind::Write, tag, Call::Write),
            Self::WriteUnsynced { tag, .. } => (EffectKind::WriteUnsynced, tag, Call::Write),
            Self::List { tag, .. } => (EffectKind::List, tag, Call::Attributes),
            Self::WriteAt { tag, .. } => (EffectKind::WriteAt, tag, Call::Write),
            Self::Rename { tag, .. } => (EffectKind::Rename, tag, Call::Rename),
            Self::RenameUnsynced { tag, .. } => (EffectKind::RenameUnsynced, tag, Call::Rename),
            Self::Mode { tag, .. } => (EffectKind::Mode, tag, Call::Other),
            Self::Seal { tag, .. } => (EffectKind::Seal, tag, Call::Other),
            Self::Private { tag, .. } => (EffectKind::Private, tag, Call::Other),
            Self::Times { tag, .. } => (EffectKind::Times, tag, Call::Other),
            Self::Clone { tag, .. } => (EffectKind::Clone, tag, Call::Other),
            Self::CopyData { tag, .. } => (EffectKind::CopyData, tag, Call::Other),
            Self::Prewarm { tag, .. } => (EffectKind::Prewarm, tag, Call::Other),
            Self::Link { tag, .. } => (EffectKind::Link, tag, Call::Other),
            Self::Stat { tag, .. } => (EffectKind::Stat, tag, Call::Stat),
            Self::Lstat { tag, .. } => (EffectKind::Lstat, tag, Call::Stat),
            Self::Remove { tag, .. } => (EffectKind::Remove, tag, Call::Other),
            Self::Lock { tag, .. } => (EffectKind::Lock, tag, Call::Other),
            Self::Unlock { tag, .. } => (EffectKind::Unlock, tag, Call::Other),
            Self::Watch { tag, .. } => (EffectKind::Watch, tag, Call::FileEvents),
            Self::Journal { tag, .. } => (EffectKind::Journal, tag, Call::FileEvents),
            Self::Unwatch { tag, .. } => (EffectKind::Unwatch, tag, Call::FileEvents),
            Self::Stamp { tag, .. } => (EffectKind::Stamp, tag, Call::Stat),
            Self::Entries { tag, .. } => (EffectKind::Entries, tag, Call::Attributes),
            Self::Flush { tag, .. } => (EffectKind::Flush, tag, Call::FileEvents),
            Self::Timer { tag, .. } => (EffectKind::Timer, tag, Call::Other),
            Self::Map { tag, .. } => (EffectKind::Map, tag, Call::Mmap),
            Self::MapWrite { tag, .. } => (EffectKind::MapWrite, tag, Call::Mmap),
            Self::Spawn { tag, .. } => (EffectKind::Spawn, tag, Call::Other),
            Self::Kill { tag, .. } => (EffectKind::Kill, tag, Call::Other),
            Self::Listen { tag, .. } => (EffectKind::Listen, tag, Call::Other),
            Self::Unlisten { tag, .. } => (EffectKind::Unlisten, tag, Call::Other),
            Self::Connect { tag, .. } => (EffectKind::Connect, tag, Call::Other),
            Self::Recv { tag, .. } => (EffectKind::Recv, tag, Call::Other),
            Self::Send { tag, .. } => (EffectKind::Send, tag, Call::Other),
            Self::Hangup { tag, .. } => (EffectKind::Hangup, tag, Call::Other),
            Self::Pressure { tag, .. } => (EffectKind::Pressure, tag, Call::Other),
            Self::Bind { tag, .. } => (EffectKind::Bind, tag, Call::Other),
            Self::SendTo { tag, .. } => (EffectKind::SendTo, tag, Call::Other),
            Self::RecvFrom { tag, .. } => (EffectKind::RecvFrom, tag, Call::Other),
            Self::Unbind { tag, .. } => (EffectKind::Unbind, tag, Call::Other),
            Self::Resolve { tag, .. } => (EffectKind::Resolve, tag, Call::Other),
            Self::ReadStdin { tag, .. } => (EffectKind::ReadStdin, tag, Call::Other),
            Self::WriteOut { tag, .. } => (EffectKind::WriteOut, tag, Call::Other),
            Self::Now { tag, .. } => (EffectKind::Now, tag, Call::Other),
            Self::Random { tag, .. } => (EffectKind::Random, tag, Call::Other),
            Self::Roots { tag, .. } => (EffectKind::Roots, tag, Call::Other),
            Self::MakeDir { tag, .. } => (EffectKind::MakeDir, tag, Call::Other),
            Self::RemoveDir { tag, .. } => (EffectKind::RemoveDir, tag, Call::Other),
            Self::Ancestors { tag, .. } => (EffectKind::Ancestors, tag, Call::Other),
            Self::Above { tag, op, .. } => (EffectKind::Above, tag, match op {
                    AboveOp::Stat => Call::Stat,
                    AboveOp::Read => Call::Read,
                    AboveOp::List => Call::Attributes,
                }),
            Self::Allocate { tag, .. } => (EffectKind::Allocate, tag, Call::Write),
            Self::Discard { tag, .. } => (EffectKind::Discard, tag, Call::Write),
            Self::ReadAdvise { tag, .. } => (EffectKind::ReadAdvise, tag, Call::Other),
            Self::Swap { tag, .. } => (EffectKind::Swap, tag, Call::Rename),
            Self::WriteMany { tag, .. } => (EffectKind::WriteMany, tag, Call::Write),
            Self::TruncateExisting { tag, .. } => (EffectKind::TruncateExisting, tag, Call::Write),
            Self::SyncExisting { tag, .. } => (EffectKind::SyncExisting, tag, Call::Fsync),
        };
        EffectMeta { kind, tag: *tag, metered }
    }

    /// Which variant this is ([`EffectKind`]).
    pub fn kind(&self) -> EffectKind {
        self.meta().kind
    }

    pub fn tag(&self) -> Tag {
        self.meta().tag
    }

    /// The meter's kind of this effect: the file calls by name, the rest as [`Call::Other`].
    pub fn metered(&self) -> Call {
        self.meta().metered
    }

    /// A lent driver (bstd `io::LentDriver`) uses this to assign the backend's tag
    /// to each effect and map its completion back to the original tag.
    pub fn tag_mut(&mut self) -> &mut Tag {
        match self {
            Self::ReadAll { tag, .. } => tag,
            Self::Read { tag, .. } => tag,
            Self::ReadInto { tag, .. } => tag,
            Self::ReadMany { tag, .. } => tag,
            Self::WriteFrom { tag, .. } => tag,
            Self::ReadLink { tag, .. } => tag,
            Self::Append { tag, .. } => tag,
            Self::Sync { tag, .. } => tag,
            Self::Barrier { tag, .. } => tag,
            Self::WriteBack { tag, .. } => tag,
            Self::SyncDir { tag, .. } => tag,
            Self::Truncate { tag, .. } => tag,
            Self::Write { tag, .. } => tag,
            Self::WriteUnsynced { tag, .. } => tag,
            Self::List { tag, .. } => tag,
            Self::WriteAt { tag, .. } => tag,
            Self::Rename { tag, .. } => tag,
            Self::RenameUnsynced { tag, .. } => tag,
            Self::Mode { tag, .. } => tag,
            Self::Seal { tag, .. } => tag,
            Self::Private { tag, .. } => tag,
            Self::Times { tag, .. } => tag,
            Self::Clone { tag, .. } => tag,
            Self::CopyData { tag, .. } => tag,
            Self::Prewarm { tag, .. } => tag,
            Self::Link { tag, .. } => tag,
            Self::Stat { tag, .. } => tag,
            Self::Lstat { tag, .. } => tag,
            Self::Remove { tag, .. } => tag,
            Self::Lock { tag, .. } => tag,
            Self::Unlock { tag, .. } => tag,
            Self::Watch { tag, .. } => tag,
            Self::Journal { tag, .. } => tag,
            Self::Unwatch { tag, .. } => tag,
            Self::Stamp { tag, .. } => tag,
            Self::Entries { tag, .. } => tag,
            Self::Flush { tag, .. } => tag,
            Self::Timer { tag, .. } => tag,
            Self::Map { tag, .. } => tag,
            Self::MapWrite { tag, .. } => tag,
            Self::Spawn { tag, .. } => tag,
            Self::Kill { tag, .. } => tag,
            Self::Listen { tag, .. } => tag,
            Self::Unlisten { tag, .. } => tag,
            Self::Connect { tag, .. } => tag,
            Self::Recv { tag, .. } => tag,
            Self::Send { tag, .. } => tag,
            Self::Hangup { tag, .. } => tag,
            Self::Pressure { tag, .. } => tag,
            Self::Bind { tag, .. } => tag,
            Self::SendTo { tag, .. } => tag,
            Self::RecvFrom { tag, .. } => tag,
            Self::Unbind { tag, .. } => tag,
            Self::Resolve { tag, .. } => tag,
            Self::ReadStdin { tag, .. } => tag,
            Self::WriteOut { tag, .. } => tag,
            Self::Now { tag, .. } => tag,
            Self::Random { tag, .. } => tag,
            Self::Roots { tag, .. } => tag,
            Self::MakeDir { tag, .. } => tag,
            Self::RemoveDir { tag, .. } => tag,
            Self::Ancestors { tag, .. } => tag,
            Self::Above { tag, .. } => tag,
            Self::Allocate { tag, .. } => tag,
            Self::Discard { tag, .. } => tag,
            Self::ReadAdvise { tag, .. } => tag,
            Self::Swap { tag, .. } => tag,
            Self::WriteMany { tag, .. } => tag,
            Self::TruncateExisting { tag, .. } => tag,
            Self::SyncExisting { tag, .. } => tag,
        }
    }
}

impl EffectKind {
    /// The variant's name, as `Effect`'s source spells it.
    pub const fn name(self) -> &'static str {
        match self {
            Self::ReadAll => "ReadAll",
            Self::Read => "Read",
            Self::ReadInto => "ReadInto",
            Self::ReadMany => "ReadMany",
            Self::WriteFrom => "WriteFrom",
            Self::ReadLink => "ReadLink",
            Self::Append => "Append",
            Self::Sync => "Sync",
            Self::Barrier => "Barrier",
            Self::WriteBack => "WriteBack",
            Self::SyncDir => "SyncDir",
            Self::Truncate => "Truncate",
            Self::Write => "Write",
            Self::WriteUnsynced => "WriteUnsynced",
            Self::List => "List",
            Self::WriteAt => "WriteAt",
            Self::Rename => "Rename",
            Self::RenameUnsynced => "RenameUnsynced",
            Self::Mode => "Mode",
            Self::Seal => "Seal",
            Self::Private => "Private",
            Self::Times => "Times",
            Self::Clone => "Clone",
            Self::CopyData => "CopyData",
            Self::Prewarm => "Prewarm",
            Self::Link => "Link",
            Self::Stat => "Stat",
            Self::Lstat => "Lstat",
            Self::Remove => "Remove",
            Self::Lock => "Lock",
            Self::Unlock => "Unlock",
            Self::Watch => "Watch",
            Self::Journal => "Journal",
            Self::Unwatch => "Unwatch",
            Self::Stamp => "Stamp",
            Self::Entries => "Entries",
            Self::Flush => "Flush",
            Self::Timer => "Timer",
            Self::Map => "Map",
            Self::MapWrite => "MapWrite",
            Self::Spawn => "Spawn",
            Self::Kill => "Kill",
            Self::Listen => "Listen",
            Self::Unlisten => "Unlisten",
            Self::Connect => "Connect",
            Self::Recv => "Recv",
            Self::Send => "Send",
            Self::Hangup => "Hangup",
            Self::Pressure => "Pressure",
            Self::Bind => "Bind",
            Self::SendTo => "SendTo",
            Self::RecvFrom => "RecvFrom",
            Self::Unbind => "Unbind",
            Self::Resolve => "Resolve",
            Self::ReadStdin => "ReadStdin",
            Self::WriteOut => "WriteOut",
            Self::Now => "Now",
            Self::Random => "Random",
            Self::Roots => "Roots",
            Self::MakeDir => "MakeDir",
            Self::RemoveDir => "RemoveDir",
            Self::Ancestors => "Ancestors",
            Self::Above => "Above",
            Self::Allocate => "Allocate",
            Self::Discard => "Discard",
            Self::ReadAdvise => "ReadAdvise",
            Self::Swap => "Swap",
            Self::WriteMany => "WriteMany",
            Self::TruncateExisting => "TruncateExisting",
            Self::SyncExisting => "SyncExisting",
        }
    }
}

/// Chunks needed to hold `len`, including a final partial chunk. Zero width yields zero for empty
/// input and saturates for nonempty input, which no finite number of chunks can hold.
#[blaze::pure]
#[inline]
pub const fn chunks_for(len: usize, chunk: usize) -> usize {
    if len == 0 {
        0
    } else if chunk == 0 {
        usize::MAX
    } else {
        1 + (len - 1) / chunk
    }
}

/// Widen a native byte count or address into a driver word.
#[blaze::pure]
#[inline]
const fn wide_len(n: usize) -> u64 {
    blaze_own::blaze_int::Cast::<usize, u64>::widen(n)
}

/// Both ends of a positional transfer must fit a signed file offset. In particular,
/// an empty transfer must never pass the kernel's append or current-position sentinel.
#[inline]
pub fn valid_positional_span(at: u64, len: usize) -> bool {
    at.checked_add(wide_len(len)).is_some_and(|end| i64::try_from(end).is_ok())
}

/// Validate the entire gather write before any prefix reaches the file.
pub(crate) fn valid_write_many(at: u64, chunks: &[Vec<u8>]) -> bool {
    chunks
        .iter()
        .try_fold(0usize, |total, chunk| total.checked_add(chunk.len()))
        .is_some_and(|len| valid_positional_span(at, len))
}

/// What an [`Effect::Above`] reads.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum AboveOp {
    /// Its [`Meta`], not following a link at the last name: [`Done::Stat`], `None` when not
    /// there.
    Stat,
    /// The file's bytes: [`Done::Read`]; a file not there fails, naming it.
    Read,
    /// The names directly in the folder, sorted, each with its [`Meta`], relative to it:
    /// [`Done::Listed`]; a folder not there fails, naming it.
    List,
}

/// A folder `up` steps above the driver's root, or the file `rest` beneath it. Made only by
/// [`Ancestors::above`], from a driver's answer, so `up` is never past the folders it was
/// granted and `rest` never walks back down into the root (one file has one name); taken only
/// by [`Effect::Above`], which reads. Nothing of an absolute path is in it.
#[derive(Clone, PartialEq, Eq, Hash, Debug)] // clone: a refcount at most
pub struct Above {
    up: core::num::NonZeroU8,
    rest: Option<FileName>,
}

impl Above {
    /// How many folders above the root.
    pub fn up(&self) -> core::num::NonZeroU8 {
        self.up
    }

    /// The file beneath that folder, or `None` for the folder itself.
    pub fn rest(&self) -> Option<&FileName> {
        self.rest.as_ref()
    }

    /// As a path relative to the root: `..` steps, then `rest`.
    pub fn relative(&self) -> std::path::PathBuf {
        let mut path = std::path::PathBuf::new();
        for _ in 0..self.up.get() {
            path.push("..");
        }
        if let Some(rest) = &self.rest {
            path.push(rest.as_str());
        }
        path
    }
}

impl fmt::Display for Above {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for at in 0..self.up.get() {
            f.write_str(if at == 0 { ".." } else { "/.." })?;
        }
        match &self.rest {
            Some(rest) => write!(f, "/{rest}"),
            None => Ok(()),
        }
    }
}

/// The folders above a driver's root that it answered for ([`Effect::Ancestors`]), nearest
/// first: for each, the name in it of the folder on the way down to the root. Its length is
/// the granted depth. Made only by a driver.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: a refcount
pub struct Ancestors {
    toward: std::sync::Arc<[std::sync::Arc<str>]>,
}

/// Why [`Ancestors::above`] made no name.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub enum AboveRefused {
    /// `up` is 0: the root itself is no folder above it.
    Root,
    /// `up` is past the granted top, which is `depth` folders above the root.
    PastTop { up: u8, depth: u8 },
    /// `rest` walks back down toward the root through `toward`, a folder that has a shorter
    /// name already.
    IntoStart { up: u8, toward: std::sync::Arc<str> },
}

impl fmt::Display for AboveRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AboveRefused::Root => f.write_str("0 folders up is the root itself, not a folder above it"),
            AboveRefused::PastTop { up, depth } => {
                write!(f, "{up} folders up is past the granted top, {depth} above the start folder")
            }
            AboveRefused::IntoStart { up, toward } => write!(
                f,
                "a name {up} folders up that goes down into {toward:?} walks back toward the start folder, \
                 which names it with fewer steps"
            ),
        }
    }
}

impl core::error::Error for AboveRefused {}

impl Ancestors {
    /// What a driver answers: `toward` nearest first, cut to `most`.
    pub(crate) fn answered(mut toward: Vec<std::sync::Arc<str>>, most: u8) -> Ancestors {
        toward.truncate(usize::from(most));
        Ancestors { toward: toward.into() }
    }

    /// How many folders above the root were granted.
    pub fn depth(&self) -> u8 {
        u8::try_from(self.toward.len()).unwrap_or(u8::MAX)
    }

    /// The name, in the folder `up` above the root, of the folder on the way down to it.
    pub fn toward(&self, up: core::num::NonZeroU8) -> Option<&str> {
        self.toward.get(usize::from(up.get()) - 1).map(|it| &**it)
    }

    /// The folder `up` above the root, or the file `rest` beneath it: refused past the granted
    /// top, and where `rest` starts with the folder on the way down (that file's name is
    /// shorter: fewer steps up).
    pub fn above(&self, up: u8, rest: Option<FileName>) -> Result<Above, AboveRefused> {
        let Some(up) = core::num::NonZeroU8::new(up) else { return Err(AboveRefused::Root) };
        let Some(toward) = self.toward.get(usize::from(up.get()) - 1) else {
            return Err(AboveRefused::PastTop { up: up.get(), depth: self.depth() });
        };
        if let Some(rest) = &rest {
            if rest.as_str().split('/').next() == Some(&**toward) {
                // clone: an error's name, a refcount.
                return Err(AboveRefused::IntoStart { up: up.get(), toward: toward.clone() });
            }
        }
        Ok(Above { up, rest })
    }
}

/// The most bytes one datagram of [`Effect::SendTo`] carries: UDP's most over IPv4 (65,535
/// less its 8-byte header and IPv4's 20-byte one), which [`dgram::Slots::ONE`]'s slot is.
pub const DATAGRAM_MOST: usize = 65_507;

/// The most bytes one [`Effect::Random`] draws.
pub const RANDOM_MOST: usize = 1 << 16;

/// A UDP socket an [`Effect::Bind`] bound, named by the driver: never named again once
/// unbound.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Dgram(pub u64);

/// Which of the process's standard streams an [`Effect::WriteOut`] writes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Stream {
    Stdout,
    Stderr,
}

impl fmt::Display for Stream {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Stream::Stdout => "the standard output",
            Stream::Stderr => "the standard error",
        })
    }
}

/// The PSI trigger an [`Effect::Pressure`] arms on Linux: some task stalled on memory for 300
/// ms of a 2 s window, 15%. The window is 2 s, not 1, because the kernel lets a process without
/// `CAP_SYS_RESOURCE` arm only windows that are whole multiples of 2 s (Linux 6.5, "sched/psi:
/// allow unprivileged polling of N*2s period"), and the daemon runs as its user. The trailing
/// NUL is written too: the kernel ends the trigger's text at the last byte written.
pub const PSI_TRIGGER: &[u8] = b"some 300000 2000000\0";

/// Whether an [`Effect::ReadInto`] or [`Effect::WriteFrom`] goes through the system's page cache.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Cache {
    /// Through it, as every other effect's bytes go.
    Kept,
    /// Around it: `O_DIRECT` on Linux, `F_NOCACHE` on macOS, `FILE_FLAG_NO_BUFFERING` on
    /// Windows. For bytes the asker keeps in memory of its own (the store's pool), which the
    /// system then holds no second copy of, and on Linux does not charge to the daemon's cgroup a
    /// second time. The offset, the span's address and its length are each a whole number of
    /// [`DIRECT_ALIGN`], on every driver; a file system that cannot bypass its cache fails the
    /// effect, naming the file. Nothing goes through the cache instead.
    Bypassed,
}

/// How soon an [`Effect::ReadInto`] is wanted, against other reads of the disk.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Priority {
    /// A task waits for it.
    Demand,
    /// Nobody waits for it yet (a prefetch): read when the disk is otherwise idle. Linux's
    /// `IOPRIO_CLASS_IDLE` (honoured under `mq-deadline` and BFQ), macOS's `IOPOL_THROTTLE` on
    /// the thread that reads it. Windows has no per-read class: there it fails, naming why.
    Idle,
}

/// One part of an [`Effect::ReadMany`]: `into.len` bytes at `at` of `file` read into the
/// registered span `into`, and how that went.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: as `Effect`'s, tests' logs
pub struct ReadPart {
    pub file: FileName,
    pub at: u64,
    pub into: Span,
    /// [`Got::Asked`] as asked; set by the driver.
    pub got: Got,
}

impl ReadPart {
    /// A part asked: `into.len` bytes at `at` of `file`.
    pub fn asked(file: FileName, at: u64, into: Span) -> ReadPart {
        ReadPart { file, at, into, got: Got::Asked }
    }
}

/// How one [`ReadPart`] went.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error's message, in tests' logs
pub enum Got {
    /// Not read yet: as the asker hands it in.
    Asked,
    /// How many bytes of its span were read, from its first: fewer than the span only at the
    /// end of the file.
    Read(u32),
    /// Why it was not read, naming its file and offset (and [`ABANDONED_SPAN`] where its span
    /// is the kernel's still). The batch's other parts are not failed by it.
    Failed(IoError),
}

/// What of a file an [`Effect::Map`] maps.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Extent {
    /// All of it, at the length it has as it is mapped.
    Whole,
    /// `len` bytes at `at`, which lie inside the file.
    Range { at: u64, len: u64 },
}

/// How [`Effect::Lock`] takes a file's lock.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LockMode {
    /// Held with any number of other shared locks, and with no exclusive one.
    Shared,
    /// Held alone.
    Exclusive,
}

/// Where [`Effect::Listen`] listens or [`Effect::Connect`] connects. A socket listened on is
/// reachable by its owner only; a TCP address listened on is for a webhook behind the VM's
/// own proxy. TLS is above this, in whoever speaks it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Address {
    /// A Unix socket under the driver's root, made with mode 0600.
    Unix(FileName),
    /// The listening Unix socket a service manager (systemd, launchd) passed the process as
    /// `fd`, bound at `at` under the driver's root. Listened on through a close-on-exec copy
    /// of the descriptor once it is a listening stream socket bound there; else the listen
    /// fails naming what it is. `fd` stays its passer's, and the socket's file the manager's:
    /// it is never removed. Listened on only: a connect to it fails (connect to
    /// [`Address::Unix`] of `at`).
    Inherited {
        fd: i32,
        at: FileName,
    },
    Tcp(core::net::SocketAddr),
}

/// `unix:<name>`, `unix:<name> (fd <fd>)` or `tcp:<addr>`, for errors and logs.
impl fmt::Display for Address {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Address::Unix(name) => write!(f, "unix:{name}"),
            Address::Inherited { fd, at } => write!(f, "unix:{at} (fd {fd})"),
            Address::Tcp(addr) => write!(f, "tcp:{addr}"),
        }
    }
}

/// A connection a listen accepted or a connect made, named by the driver.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Conn(pub u64);

/// A process to run. Paths outside the driver's root (a toolchain's, the C compiler's) are
/// absolute; everything the process may touch is in its [`Sandbox`].
#[derive(Clone, PartialEq, Eq, Debug)] // clone: in blaze-usercode's run `Spec`, once per spawn
pub struct Command {
    pub program: std::path::PathBuf,
    pub args: Vec<std::ffi::OsString>,
    /// The whole environment: nothing of the daemon's is inherited.
    pub env: Vec<(std::ffi::OsString, std::ffi::OsString)>,
    pub dir: std::path::PathBuf,
    pub stdin: Vec<u8>,
    pub sandbox: Sandbox,
    /// The most memory it may use, held by the system (a cgroup on Linux, a resource limit
    /// on macOS): the backstop behind admission's estimates.
    pub memory: Option<u64>,
}

/// What a spawned process may see and do. User code (build scripts, proc macros, tests) runs
/// in one always; [`Sandbox::Off`] is only for what `BLAZE_SANDBOX=off` or a documented
/// manifest opt-out says.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: in a `Command` and blaze-usercode's confine `Spec`, once per spawn
pub enum Sandbox {
    Off,
    On {
        /// Read-only, with what is under them.
        read: Vec<std::path::PathBuf>,
        /// Writable, with what is under them: an `OUT_DIR`, a temporary directory.
        write: Vec<std::path::PathBuf>,
        network: bool,
        /// Whether to record what it read ([`Traced`]).
        trace: bool,
        /// Mach global names it may look up beyond the few every sandboxed process may (a
        /// rendezvous the daemon serves, `dev.blaze.inproc.<pid>`): on macOS each is an
        /// `(allow mach-lookup (global-name ..))` of its profile, and a name the profile can't
        /// say fails the spawn. Ignored on Linux and Windows, which have no Mach names.
        services: Vec<String>,
    },
}

/// What a sandboxed process read, recorded by its sandbox: its result is keyed by exactly
/// these (docs/plan.md section 6.5), so the paths are as the process named them.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Traced(std::sync::Arc<TraceData>);

#[derive(PartialEq, Eq, Debug)]
struct TraceData {
    files: cap::Vec<(std::path::PathBuf, Option<[u8; 32]>)>,
    dirs: cap::Vec<(std::path::PathBuf, [u8; 32])>,
    env: cap::Vec<(std::ffi::OsString, Option<std::ffi::OsString>)>,
    untraceable: cap::Vec<Untraceable>,
}

impl Default for TraceData {
    fn default() -> Self {
        Self {
            files: cap::Vec::new(),
            dirs: cap::Vec::new(),
            env: cap::Vec::new(),
            untraceable: cap::Vec::new(),
        }
    }
}

impl Drop for TraceData {
    #[blaze::consumes]
    fn drop(&mut self) {
        let alloc = Alloc::global();
        replace_linear(&mut self.files, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.dirs, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.env, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.untraceable, cap::Vec::new()).drop_with(alloc);
    }
}

impl Traced {
    /// Freeze a record for sharing across copies of a completed run.
    pub fn try_new(
        files: impl IntoIterator<Item = (std::path::PathBuf, Option<[u8; 32]>)>,
        dirs: impl IntoIterator<Item = (std::path::PathBuf, [u8; 32])>,
        env: impl IntoIterator<Item = (std::ffi::OsString, Option<std::ffi::OsString>)>,
        untraceable: impl IntoIterator<Item = Untraceable>,
    ) -> Result<Self, ConfineError> {
        let mut data = TraceData::default();
        with alloc = Alloc::global() {
            data.files.try_extend_from_iter(files).map_err(ConfineError::Allocation)?;
            data.dirs.try_extend_from_iter(dirs).map_err(ConfineError::Allocation)?;
            data.env.try_extend_from_iter(env).map_err(ConfineError::Allocation)?;
            data.untraceable.try_extend_from_iter(untraceable).map_err(ConfineError::Allocation)?;
        }
        Ok(Self(std::sync::Arc::new(data)))
    }

    /// Files read and their BLAKE3 hashes, or no hash for a missing file.
    pub fn files(&self) -> &[(std::path::PathBuf, Option<[u8; 32]>)] {
        &self.0.files
    }

    /// Directories listed and the hashes of their sorted names.
    pub fn dirs(&self) -> &[(std::path::PathBuf, [u8; 32])] {
        &self.0.dirs
    }

    /// Environment variables read and their values.
    pub fn env(&self) -> &[(std::ffi::OsString, Option<std::ffi::OsString>)] {
        &self.0.env
    }

    /// Observations such as the clock or network that prevent complete tracing.
    pub fn untraceable(&self) -> &[Untraceable] {
        &self.0.untraceable
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Untraceable {
    Clock,
    Random,
    Network,
    /// A file read through a descriptor the sandbox did not see opened.
    Descriptor,
}

/// How a spawned process ended.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: the simulator's programs and blaze-usercode's pool events, once per spawn
pub struct Exit {
    /// Its exit code, or `None` when a signal ended it ([`Exit::signal`]).
    pub code: Option<i32>,
    pub signal: Option<i32>,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    /// Of a sandbox that traces.
    pub traced: Option<Traced>,
    /// The most memory it held, as the system measured it.
    pub peak_memory: u64,
}

/// A file, or a range of one, mapped read-only by [`Effect::Map`]: its bytes, which stay as
/// they are for as long as any clone of it lives (the store and the image only append to a file
/// or replace it by renaming another over it, never write its bytes in place or cut it).
#[derive(Clone)]
pub struct Mapping(std::sync::Arc<Held>);

impl blaze_own::Share for Mapping {}

/// Who keeps a [`Mapping`]'s bytes, dropped with its last clone.
enum Held {
    /// A file mapped by [`Effect::Map`].
    File(fs::Mapped),
    /// Bytes copied into blocks of sixteen-byte alignment: an image's records need their buffer
    /// that aligned (`blaze_format::ALIGN`), as a mapped file's page is.
    Copied(raw::Aligned),
}

impl Mapping {
    pub(crate) fn file(mapped: fs::Mapped) -> Mapping {
        Mapping(std::sync::Arc::new(Held::File(mapped))) // alloc: one per file mapped, at open
    }

    /// `bytes` copied, starting on a sixteen-byte boundary: a file's contents read into memory,
    /// for the simulator, a file too small to map, or a test.
    pub fn copy(bytes: &[u8]) -> Mapping {
        // alloc: the shared owner, once per mapping made from bytes
        Mapping(std::sync::Arc::new(Held::Copied(raw::Aligned::copy(bytes))))
    }

    /// The file at `path` mapped read-only and shared, as [`Effect::Map`] maps one, for a
    /// driver that maps outside a state machine (a shipped tree's texts, mapped once at a
    /// daemon's first use of the tree). The contract is [`Effect::Map`]'s: while the mapping
    /// lives the file may be appended to, but the bytes below the length it had when mapped are
    /// never written again and it is never truncated; it is otherwise only ever replaced by
    /// renaming another over it.
    pub fn map_file(path: &std::path::Path) -> std::io::Result<Mapping> {
        fs::map(path)
    }

    /// The bytes of the extent mapped, exactly: nothing before its offset, nothing past its
    /// length.
    pub fn bytes(&self) -> &[u8] {
        match &*self.0 {
            Held::File(mapped) => mapped.bytes(),
            Held::Copied(copied) => copied.bytes(),
        }
    }

    /// The bytes mapped before the first of [`Mapping::bytes`]: a range's offset past the
    /// system's mapping granularity (`blaze_core::fs::granularity`), which the mapping holds in
    /// memory too. 0 for a whole file and for bytes copied.
    pub fn slack(&self) -> usize {
        match &*self.0 {
            Held::File(mapped) => mapped.slack(),
            Held::Copied(_) => 0,
        }
    }

    /// Whether `other` is a clone of this mapping, not just the same bytes.
    pub fn same(&self, other: &Mapping) -> bool {
        std::sync::Arc::ptr_eq(&self.0, &other.0)
    }

    /// Advise the kernel about how this mapping will be accessed (`madvise` on Unix).
    /// On in-memory / simulated mappings, returns `Ok(())`.
    pub fn advise(&self, advice: MapAdvice) -> std::io::Result<()> {
        match &*self.0 {
            Held::File(mapped) => mapped.advise(advice),
            Held::Copied(_) => Ok(()),
        }
    }
}

/// A file mapped read-write by [`Effect::MapWrite`]: its bytes, written in place, the file's
/// once the mapping is dropped. Not `Clone`: one writer. Dropping it unmaps (a driver) or hands
/// the bytes back (the simulation, which folds them into the file as unsynced writes at its
/// next effect, so a crash before a sync tears them as any other write).
pub struct MappingWrite(Writable);

enum Writable {
    File(fs::MappedWrite),
    /// The simulation's: the bytes, put into the slot the simulator holds when dropped.
    Sim { bytes: Vec<u8>, back: sim::Drawn },
}

impl Drop for Writable {
    fn drop(&mut self) {
        if let Writable::Sim { bytes, back } = self {
            *back.lock() = Some(core::mem::take(bytes));
        }
    }
}

impl MappingWrite {
    pub(crate) fn file(mapped: fs::MappedWrite) -> MappingWrite {
        MappingWrite(Writable::File(mapped))
    }

    pub(crate) fn sim(bytes: Vec<u8>, back: sim::Drawn) -> MappingWrite {
        MappingWrite(Writable::Sim { bytes, back })
    }

    /// The file's bytes, exactly the length asked.
    pub fn bytes_mut(&mut self) -> &mut [u8] {
        match &mut self.0 {
            Writable::File(mapped) => mapped.bytes_mut(),
            Writable::Sim { bytes, .. } => bytes,
        }
    }

    pub fn len(&self) -> usize {
        match &self.0 {
            Writable::File(mapped) => mapped.len(),
            Writable::Sim { bytes, .. } => bytes.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl fmt::Debug for MappingWrite {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "MappingWrite({} bytes)", self.len())
    }
}

impl PartialEq for MappingWrite {
    /// Two writable mappings are never one: each is its file's only writer.
    fn eq(&self, _other: &MappingWrite) -> bool {
        false
    }
}

impl Eq for MappingWrite {}

/// Tests keep the completions they saw ([`Done`] is `Clone` under test): a copy of the bytes
/// as they are, in a buffer no file holds.
#[cfg(test)]
impl Clone for MappingWrite {
    fn clone(&self) -> MappingWrite {
        let bytes = match &self.0 {
            Writable::File(mapped) => mapped.bytes().to_vec(),
            Writable::Sim { bytes, .. } => bytes.clone(),
        };
        // A slot no simulator drains.
        MappingWrite::sim(bytes, std::sync::Arc::new(lock::Lock::new("test.drawn", None)))
    }
}

impl PartialEq for Mapping {
    fn eq(&self, other: &Mapping) -> bool {
        self.bytes() == other.bytes()
    }
}

impl Eq for Mapping {}

impl fmt::Debug for Mapping {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Mapping({} bytes)", self.bytes().len())
    }
}

/// What [`Effect::Stat`], [`Effect::Lstat`] or [`Effect::List`] found of one name: its length
/// and kind, and what identifies this version of it (the inode, the device, both times), from
/// the same call that found it (macOS's `getattrlistbulk` for a listing, a `stat` for a stat).
/// [`Stamp`] says the same device (`Stamp::dev`, since 2026-11-21), as this driver's `Meta`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Meta {
    pub len: u64,
    pub dir: bool,
    /// Nanoseconds since the epoch of its last change, where the file system keeps it. A
    /// simulation has no clock of the world: there it is the simulated disk's count of changes,
    /// or the time an [`Effect::Times`] gave the file.
    pub modified_ns: u64,
    /// The inode's change time as `modified_ns` counts (a chmod, a rename, a link move it too);
    /// 0 where the system keeps none.
    pub changed_ns: u64,
    /// The inode (NTFS: the file reference number; 0 where the system gives none): a file
    /// replaced by a rename has another.
    pub ino: u64,
    /// The device the inode is on (`st_dev`; 0 where the system gives none).
    pub dev: u64,
}

impl Meta {
    /// Of a [`Stamp`] of a file that is there, on the device `dev`.
    pub fn of(stamp: &Stamp, dev: u64) -> Meta {
        Meta {
            len: stamp.size,
            dir: stamp.is_dir(),
            modified_ns: stamp.mtime_ns,
            changed_ns: stamp.ctime_ns,
            ino: stamp.ino,
            dev,
        }
    }
}

/// Who may change a file besides the user the process runs as, as [`Effect::Private`] finds.
/// On Windows the system and the administrators count as the user: they may change every file
/// of the user's whatever its access list says, and a file an elevated process made is theirs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Access {
    /// The user's, and no one else may write it.
    Alone,
    /// Another user's.
    OtherUser,
    /// The user's, and someone else may write it: a group or others write bit, or on Windows
    /// an entry of its access list that lets someone else write.
    OthersWrite,
    /// Has a macOS extended ACL (`ACL_TYPE_EXTENDED`) that can grant access beyond owner-only
    /// POSIX mode bits (`0700`).
    ExtendedAcl,
    /// Who owns it, or who may write it, could not be read: it is not known to be the user's
    /// alone.
    Unknown,
}

impl fmt::Display for Access {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Access::Alone => "is the user's alone",
            Access::OtherUser => "belongs to another user",
            Access::OthersWrite => "can be written to by other users",
            Access::ExtendedAcl => "has an extended ACL that may grant access beyond owner-only permissions",
            Access::Unknown => "has an owner or access that could not be read",
        })
    }
}

/// How far a file's bytes are to be taken toward the disk by what writes, renames or publishes
/// them: an argument with no default wherever blaze's own file API takes one (the store's
/// `publish`, and its handles of the files it wrote), so that what a caller waits for is
/// written at the call. Only [`Durable::Yes`] waits for the device.
///
/// The effects themselves still say it in their names ([`Effect::Write`] and
/// [`Effect::Rename`] are `Yes`, [`Effect::WriteUnsynced`] and [`Effect::RenameUnsynced`]
/// `No`, [`Effect::WriteBack`] after either `Started`); one argument on each is bstd's shape
/// (docs/plan/design/std.md, "Files: whether bytes reached the disk is in the type"), and
/// folding the variants is a port of every constructor in the workspace of its own.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Durable {
    /// Derived data: lost at a power failure and made again. Nothing is synced or waited for.
    No,
    /// Write-back begun, nothing waits ([`Effect::WriteBack`]): the bytes are on their way to
    /// the device and the file is clean once they are there, which is what a clone of it
    /// needs to be cheap. Not durable.
    Started,
    /// Synced: the one that waits for the device.
    Yes,
}

/// How an [`Effect`] went.
#[derive(PartialEq, Eq, Debug)]
#[cfg_attr(test, derive(Clone))] // clone: tests keep what they saw; a completion moves to its owner
pub enum Done {
    /// Of an [`Effect::ReadAll`] or [`Effect::Read`], the bytes read; of an [`Effect::Recv`],
    /// its buffer with the bytes received appended.
    Read(Vec<u8>),
    /// Of an [`Effect::ReadInto`]: how many bytes of its span were read, from its first.
    ReadInto {
        len: u32,
    },
    /// Of an [`Effect::ReadMany`]: its parts, each with how it went.
    ReadMany(Vec<ReadPart>),
    Appended,
    Synced,
    /// Of an [`Effect::Barrier`]: what was written to the file is ordered before what is
    /// written after (not durably).
    Ordered,
    /// Of an [`Effect::WriteBack`]: the file's data was written to its device (not durably).
    WrittenBack,
    Truncated,
    Written,
    Listed(Vec<(FileName, Meta)>),
    Renamed,
    Moded,
    /// Of an [`Effect::Private`]: `None` when the directory and everything under it is the
    /// user's alone, else the first that is not and why.
    Private(Option<(FileName, Access)>),
    /// Of an [`Effect::Times`].
    Timed,
    Cloned,
    /// Of an [`Effect::CopyData`]: the bytes of data the kernel copied, which is the source's
    /// length less its holes.
    Copied {
        bytes: u64,
    },
    /// Of an [`Effect::Prewarm`]: the bytes of the file asked to be read ahead.
    Prewarmed {
        bytes: u64,
    },
    Linked,
    Stat(Option<Meta>),
    Removed,
    /// Of an [`Effect::Lock`]: the lock is held.
    Locked,
    /// Of an [`Effect::Lock`]: another holder has the lock in a way that excludes the mode
    /// asked, and nothing is held.
    Contended,
    /// Of an [`Effect::Unlock`]: the lock is let go of.
    Unlocked,
    /// Files under a watched directory changed: each is named once, in no order. `lost` says
    /// the system dropped changes (its queue overflowed), so whoever watches must look at the
    /// whole directory again: the names are not all of them.
    Changed {
        files: Vec<FileName>,
        lost: bool,
    },
    /// What an [`Effect::Journal`] heard.
    Journaled(Box<Journaled>),
    /// Of an [`Effect::Stamp`]: one per name, in its order.
    Stamped(Vec<Stamp>),
    /// Of an [`Effect::Entries`]: what is directly in the directory, as columns sorted by the
    /// names' bytes ([`Listing`]). Boxed: a completion stays the size of a [`Done::Broken`].
    Entries(Box<Listing>),
    Unwatched,
    /// Of an [`Effect::Pressure`]: the system said memory is short, `critical` when it said so
    /// at its highest level (macOS's critical; PSI has one level, said as not critical). One
    /// of many the effect gives: it stays in flight.
    Pressed {
        critical: bool,
    },
    /// Of an [`Effect::Flush`]: the watch's changes queued when it was asked are all told.
    Flushed,
    Fired,
    Mapped(Mapping),
    /// Of an [`Effect::MapWrite`]: the file's bytes, to write.
    MappedWrite(MappingWrite),
    Exited(Box<Exit>),
    Accepted {
        conn: Conn,
    },
    Connected {
        conn: Conn,
    },
    Unlistened,
    /// Of an [`Effect::Send`]: its bytes, cleared, their capacity kept.
    Sent(Vec<u8>),
    HungUp,
    /// An [`Effect::Send`] or [`Effect::Recv`] that failed, and its buffer back: a send's
    /// cleared, a receive's as it was given. The one buffer not handed back is a send's that
    /// io_uring's ring still held when the ring itself failed: the kernel may yet read it, so
    /// it stays where it is, abandoned, and `buffer` is empty and new.
    Broken {
        buffer: Vec<u8>,
        error: IoError,
    },
    /// Of an [`Effect::Bind`]: the socket, and the address it is bound at (the port the system
    /// picked, where it was asked for port 0).
    Bound {
        sock: Dgram,
        local: core::net::SocketAddr,
        /// Its buffers as the kernel said them once every option was set: what a buffer asked
        /// became (the simulation's: [`sockopt::Buffers::simulated`]).
        buffers: sockopt::Buffers,
    },
    /// Of an [`Effect::RecvFrom`]: at least one datagram, each head saying who sent it.
    Datagrams(dgram::Batch),
    /// Of an [`Effect::SendTo`]: its batch, cleared, its capacity kept.
    SentDatagrams(dgram::Batch),
    /// An [`Effect::SendTo`] or [`Effect::RecvFrom`] that failed, and its batch back: a send's
    /// as given, a receive's cleared. The error is boxed so that a completion stays the size
    /// of a [`Done::Broken`].
    DatagramsFailed {
        batch: dgram::Batch,
        error: Box<dgram::DgramError>,
    },
    /// Of an [`Effect::Unbind`].
    Unbound,
    /// Of an [`Effect::Resolve`]: at least one address.
    Resolved(Vec<core::net::SocketAddr>),
    /// Of an [`Effect::Resolve`]: the name has no address, or the system could not say.
    Unresolved(dgram::Unresolved),
    /// Of an [`Effect::Now`]: the time since the Unix epoch.
    Wall(Duration),
    /// Of an [`Effect::Random`]: its bytes.
    Random(Vec<u8>),
    /// Of an [`Effect::Roots`]: at least one root. Boxed, as the next, so a completion stays
    /// the size it was.
    Roots(Box<trust::Roots<std::alloc::Global>>),
    /// Of an [`Effect::Roots`]: no root, or a store that would not read: every place looked.
    Untrusted(Box<trust::TrustError>),
    MadeDir,
    RemovedDir,
    /// Of an [`Effect::Ancestors`]: the folders above the root it may read.
    Ancestors(Ancestors),
    /// Of an [`Effect::Allocate`]: space preallocated to at least the requested length.
    Allocated,
    /// Of an [`Effect::Discard`]: the requested hole was punched.
    Discarded,
    /// Of an [`Effect::ReadAdvise`]: the kernel read-ahead was initiated.
    Advised,
    /// Of an [`Effect::Swap`]: the two names were atomically exchanged.
    Swapped,
    /// Of an [`Effect::WriteMany`]: total bytes written across all chunks.
    WrittenMany {
        bytes: u64,
    },
    /// It did not happen. For an append, none of its bytes are durable unless a later sync
    /// says so; for a sync, nothing appended since the last successful one is known durable;
    /// for a write, the file is as it was.
    Failed(IoError),
}

/// Which [`Done`] a completion is, without retaining its buffers.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DoneKind {
    Read,
    ReadInto,
    ReadMany,
    Appended,
    Synced,
    Ordered,
    WrittenBack,
    Truncated,
    Written,
    Listed,
    Renamed,
    Moded,
    Private,
    Timed,
    Cloned,
    Copied,
    Prewarmed,
    Linked,
    Stat,
    Removed,
    Locked,
    Contended,
    Unlocked,
    Changed,
    Journaled,
    Stamped,
    Entries,
    Unwatched,
    Pressed,
    Flushed,
    Fired,
    Mapped,
    MappedWrite,
    Exited,
    Accepted,
    Connected,
    Unlistened,
    Sent,
    HungUp,
    Broken,
    Bound,
    Datagrams,
    SentDatagrams,
    DatagramsFailed,
    Unbound,
    Resolved,
    Unresolved,
    Wall,
    Random,
    Roots,
    Untrusted,
    MadeDir,
    RemovedDir,
    Ancestors,
    Allocated,
    Discarded,
    Advised,
    Swapped,
    WrittenMany,
    Failed,
}

impl Done {
    /// Which variant this is ([`DoneKind`]).
    pub fn kind(&self) -> DoneKind {
        match self {
            Self::Read { .. } => DoneKind::Read,
            Self::ReadInto { .. } => DoneKind::ReadInto,
            Self::ReadMany { .. } => DoneKind::ReadMany,
            Self::Appended { .. } => DoneKind::Appended,
            Self::Synced { .. } => DoneKind::Synced,
            Self::Ordered { .. } => DoneKind::Ordered,
            Self::WrittenBack { .. } => DoneKind::WrittenBack,
            Self::Truncated { .. } => DoneKind::Truncated,
            Self::Written { .. } => DoneKind::Written,
            Self::Listed { .. } => DoneKind::Listed,
            Self::Renamed { .. } => DoneKind::Renamed,
            Self::Moded { .. } => DoneKind::Moded,
            Self::Private { .. } => DoneKind::Private,
            Self::Timed { .. } => DoneKind::Timed,
            Self::Cloned { .. } => DoneKind::Cloned,
            Self::Copied { .. } => DoneKind::Copied,
            Self::Prewarmed { .. } => DoneKind::Prewarmed,
            Self::Linked { .. } => DoneKind::Linked,
            Self::Stat { .. } => DoneKind::Stat,
            Self::Removed { .. } => DoneKind::Removed,
            Self::Locked { .. } => DoneKind::Locked,
            Self::Contended { .. } => DoneKind::Contended,
            Self::Unlocked { .. } => DoneKind::Unlocked,
            Self::Changed { .. } => DoneKind::Changed,
            Self::Journaled { .. } => DoneKind::Journaled,
            Self::Stamped { .. } => DoneKind::Stamped,
            Self::Entries { .. } => DoneKind::Entries,
            Self::Unwatched { .. } => DoneKind::Unwatched,
            Self::Pressed { .. } => DoneKind::Pressed,
            Self::Flushed { .. } => DoneKind::Flushed,
            Self::Fired { .. } => DoneKind::Fired,
            Self::Mapped { .. } => DoneKind::Mapped,
            Self::MappedWrite { .. } => DoneKind::MappedWrite,
            Self::Exited { .. } => DoneKind::Exited,
            Self::Accepted { .. } => DoneKind::Accepted,
            Self::Connected { .. } => DoneKind::Connected,
            Self::Unlistened { .. } => DoneKind::Unlistened,
            Self::Sent { .. } => DoneKind::Sent,
            Self::HungUp { .. } => DoneKind::HungUp,
            Self::Broken { .. } => DoneKind::Broken,
            Self::Bound { .. } => DoneKind::Bound,
            Self::Datagrams { .. } => DoneKind::Datagrams,
            Self::SentDatagrams { .. } => DoneKind::SentDatagrams,
            Self::DatagramsFailed { .. } => DoneKind::DatagramsFailed,
            Self::Unbound { .. } => DoneKind::Unbound,
            Self::Resolved { .. } => DoneKind::Resolved,
            Self::Unresolved { .. } => DoneKind::Unresolved,
            Self::Wall { .. } => DoneKind::Wall,
            Self::Random { .. } => DoneKind::Random,
            Self::Roots { .. } => DoneKind::Roots,
            Self::Untrusted { .. } => DoneKind::Untrusted,
            Self::MadeDir { .. } => DoneKind::MadeDir,
            Self::RemovedDir { .. } => DoneKind::RemovedDir,
            Self::Ancestors { .. } => DoneKind::Ancestors,
            Self::Allocated { .. } => DoneKind::Allocated,
            Self::Discarded { .. } => DoneKind::Discarded,
            Self::Advised { .. } => DoneKind::Advised,
            Self::Swapped { .. } => DoneKind::Swapped,
            Self::WrittenMany { .. } => DoneKind::WrittenMany,
            Self::Failed { .. } => DoneKind::Failed,
        }
    }
}

impl DoneKind {
    /// The variant's name, as `Done`'s source spells it.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Read => "Read",
            Self::ReadInto => "ReadInto",
            Self::ReadMany => "ReadMany",
            Self::Appended => "Appended",
            Self::Synced => "Synced",
            Self::Ordered => "Ordered",
            Self::WrittenBack => "WrittenBack",
            Self::Truncated => "Truncated",
            Self::Written => "Written",
            Self::Listed => "Listed",
            Self::Renamed => "Renamed",
            Self::Moded => "Moded",
            Self::Private => "Private",
            Self::Timed => "Timed",
            Self::Cloned => "Cloned",
            Self::Copied => "Copied",
            Self::Prewarmed => "Prewarmed",
            Self::Linked => "Linked",
            Self::Stat => "Stat",
            Self::Removed => "Removed",
            Self::Locked => "Locked",
            Self::Contended => "Contended",
            Self::Unlocked => "Unlocked",
            Self::Changed => "Changed",
            Self::Journaled => "Journaled",
            Self::Stamped => "Stamped",
            Self::Entries => "Entries",
            Self::Unwatched => "Unwatched",
            Self::Pressed => "Pressed",
            Self::Flushed => "Flushed",
            Self::Fired => "Fired",
            Self::Mapped => "Mapped",
            Self::MappedWrite => "MappedWrite",
            Self::Exited => "Exited",
            Self::Accepted => "Accepted",
            Self::Connected => "Connected",
            Self::Unlistened => "Unlistened",
            Self::Sent => "Sent",
            Self::HungUp => "HungUp",
            Self::Broken => "Broken",
            Self::Bound => "Bound",
            Self::Datagrams => "Datagrams",
            Self::SentDatagrams => "SentDatagrams",
            Self::DatagramsFailed => "DatagramsFailed",
            Self::Unbound => "Unbound",
            Self::Resolved => "Resolved",
            Self::Unresolved => "Unresolved",
            Self::Wall => "Wall",
            Self::Random => "Random",
            Self::Roots => "Roots",
            Self::Untrusted => "Untrusted",
            Self::MadeDir => "MadeDir",
            Self::RemovedDir => "RemovedDir",
            Self::Ancestors => "Ancestors",
            Self::Allocated => "Allocated",
            Self::Discarded => "Discarded",
            Self::Advised => "Advised",
            Self::Swapped => "Swapped",
            Self::WrittenMany => "WrittenMany",
            Self::Failed => "Failed",
        }
    }
}

impl fmt::Display for DoneKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

impl Done {
    /// [`Done::Broken`] of a send's `bytes`, cleared.
    pub(crate) fn unsent(mut bytes: Vec<u8>, error: impl fmt::Display) -> Done {
        bytes.clear();
        // alloc: an error path.
        Done::Broken { buffer: bytes, error: IoError(error.to_string()) }
    }

    /// [`Done::DatagramsFailed`] of `batch` on `sock`, cleared where `clear` (a receive's).
    pub(crate) fn dgram_failed(
        mut batch: dgram::Batch,
        clear: bool,
        sock: Dgram,
        local: Option<core::net::SocketAddr>,
        peer: Option<core::net::SocketAddr>,
        errno: Option<i32>,
        why: impl fmt::Display,
    ) -> Done {
        if clear {
            batch.clear();
        }
        let error = dgram::DgramError { sock, local, peer, errno, why: why.to_string() };
        Done::DatagramsFailed { batch, error: Box::new_in(error, std::alloc::Global) }
    }

    /// [`Done::Broken`] of a receive's buffer `into`, as it was given.
    pub(crate) fn unread(into: Vec<u8>, error: impl fmt::Display) -> Done {
        // alloc: an error path.
        Done::Broken { buffer: into, error: IoError(error.to_string()) }
    }
}

impl fmt::Display for EffectKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// A system's error number, as the kernel returned it (`errno` on Unix, a Win32 error code on
/// Windows): the crate's own, as `blaze_sys::Errno` is not on every target blaze-core builds
/// for (WASI).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct OsCode(pub i32);

/// How an effect failed, typed: the operation, the system's code where the system gave one,
/// and the file where the effect named one. What [`Done::Failed`] is to carry in place of
/// [`IoError`]'s text (the decision at the top of this file); until then a driver that has one
/// makes the text with `IoError::from`.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub struct IoFault {
    pub op: EffectKind,
    pub code: Option<OsCode>,
    pub path: Option<FileName>,
}

impl fmt::Display for IoFault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.op)?;
        if let Some(path) = &self.path {
            write!(f, " {path}")?;
        }
        match self.code {
            Some(OsCode(code)) => write!(f, ": the system's error {code}"),
            None => f.write_str(": failed"),
        }
    }
}

impl core::error::Error for IoFault {}

impl From<IoFault> for IoError {
    fn from(fault: IoFault) -> IoError {
        // alloc: an error path; the old form's text.
        IoError(fault.to_string())
    }
}

#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub struct IoError(pub String);

impl fmt::Display for IoError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

#[derive(PartialEq, Eq, Debug)]
#[cfg_attr(test, derive(Clone))] // clone: as `Done`'s
pub struct Completion {
    pub tag: Tag,
    pub done: Done,
}

/// Runs effects and reports their completions, in any order. Every method is called from the
/// one thread that runs the state machines. Code takes a driver as a type parameter (`impl
/// Driver`), never `dyn Driver`: production has one per target, [`Native`].
pub trait Driver {
    /// Starts every effect in `effects`, leaving it empty.
    fn submit(&mut self, effects: &mut Vec<Effect>);
    /// Moves completions into `out`, waiting until `until` (on [`Driver::now`]'s clock) for
    /// the first if none is ready: [`wait::Deadline::PASSED`] only looks, and
    /// [`wait::Deadline::NEVER`] waits until one comes. An absolute deadline, never a length,
    /// so no layer between the caller and the kernel restarts it (rule deadline-waits). With
    /// nothing in flight it returns at once, unless a waker was handed out: the rule on
    /// [`Driver::waker`]. Returns how many it moved.
    fn poll(&mut self, out: &mut Vec<Completion>, until: wait::Deadline) -> usize;
    /// How many effects were submitted and have not completed.
    fn in_flight(&self) -> usize;
    /// Monotonic time since the driver began.
    fn now(&self) -> Duration;
    /// The wall clock now, in nanoseconds since the Unix epoch: the clock the driver's file
    /// system stamps change times by, so what every racy question asks (a stamp within
    /// `blaze_vfs::racy`'s window of this is not trusted). A native driver reads the system's
    /// ([`system_wall_ns`]); the simulation reads its virtual clock from the seed's start
    /// ([`sim::Sim::wall_start`]), the clock its disk stamps mtimes from, so a stamp taken
    /// just after a write is racy there as on a real disk.
    fn wall_ns(&self) -> u64;
    /// Which boot of the machine this is ([`Boot`]): a native driver read it once as it was
    /// made (macOS `kern.bootsessionuuid`, Linux `/proc/sys/kernel/random/boot_id`); the
    /// simulation draws a new one at every power cut. A fact passed in, never read ambiently
    /// and never put in a key; a host with none says so ([`NoBoot`]).
    fn boot(&self) -> Result<Boot, NoBoot>;
    /// A handle another thread ends this driver's wait with ([`Waker`]), where the driver has
    /// one: what a thread that finished work the loop reads from a queue of its own (a plane
    /// task's end) calls after it queued it, so the loop turns then and not at its next
    /// deadline. `None` says the driver has none (the simulation unless a test asked it for one
    /// with [`sim::Sim::give_wakers`]; a driver not yet given one): its caller then bounds its
    /// wait by a deadline of its own and says so in the wait's name.
    ///
    /// The rule every driver with a waker keeps, the one place it is stated (the io_uring and
    /// kqueue drivers point here, and each has a test `a_wake_ends_a_wait_parked_in_the_kernel`;
    /// the simulation keeps it too, with another thread's wake an entry of its timeline,
    /// [`sim::Sim::wake_at`], landing before the poll looks, between the look and the park, or
    /// while it is parked, and `a_wake_ends_the_poll_wherever_it_lands` in `sim/wake.rs` its
    /// test):
    /// once a waker is handed out, a poll with nothing in flight parks until a wake or its
    /// deadline; and a wake made at any point (before the poll, before it parks, while it is
    /// parked in the kernel) ends that poll, or the next if none is under way. A driver keeps
    /// whatever its wake writes to (an eventfd's read, a `kqueue` trigger) armed before every
    /// wait in the kernel, never only while some other work is out.
    fn waker(&self) -> Option<Waker> {
        None
    }
    /// The file calls this driver lets its asker make on the asker's own thread, with no
    /// queue ([`threads::inline`], whose table says which effects and why): `Some` from a
    /// native driver whose file calls are blocking calls on its threads (kqueue), `None` from
    /// every other (the simulation, which keeps its queue so it can reorder, fail and crash;
    /// io_uring until its ring per worker). Asked once, as the asker's world is made; an
    /// inline call's `Done` is the queued call's (`inline_and_queued_calls_end_equal`).
    fn inline_files(&self) -> Option<threads::inline::Inline> {
        None
    }

    /// Host filesystem root directory (UTF-8 path) for direct read-only [`Mapping::map_file`] of
    /// CAS segments when a lazy [`Snapshot`] maps a single segment on Ribbon sidecar hit (`None`
    /// for virtual / simulated drivers so fault-injection tests keep routing through `Effect::Map`).
    fn direct_mmap_root(&self) -> Option<String> {
        None
    }
}

/// The system's wall clock now, in nanoseconds since the Unix epoch: what every native
/// [`Driver::wall_ns`] reads, and what code that stamps the real disk outside a driver (a
/// start's look at its own executable, before any loop) compares those stamps with. A
/// question on a loop asks its driver instead, so a simulation answers it. A reading before
/// the epoch returns zero so no nonnegative file timestamp can precede it.
///
/// The clock from nowhere: it reaches the root itself. Its one home is
/// [`system_wall_ns_in`], which takes the root of real-OS authority ([`Os`]); this form goes
/// in batch B1 (port27/bstd-capabilities.md), its callers then taking `&Os` from their entry.
pub fn system_wall_ns() -> u64 {
    os::system_wall_ns_in(Os::process())
}

/// Ends a [`Driver`]'s wait from any thread ([`Driver::waker`]): the poll under way, or the
/// next one if none is, returns though no effect completed. Calls between two polls make one
/// return. The order that loses no wake is the caller's half: queue what the loop is to read,
/// then call [`Waker::wake`].
#[derive(Clone)] // clone: a handle, once per thread pool that wakes the loop
pub struct Waker(std::sync::Arc<dyn Wake>); // dyn: one call a task's end, to whichever driver the daemon runs on

/// What a driver gives a [`Waker`]: its own way to end its wait.
pub trait Wake: Send + Sync {
    fn wake(&self);
}

impl Waker {
    pub fn new(wake: std::sync::Arc<dyn Wake>) -> Waker {
        Waker(wake)
    }

    /// Ends the driver's wait under way, or its next.
    pub fn wake(&self) {
        self.0.wake();
    }
}

impl fmt::Debug for Waker {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Waker")
    }
}

/// How long [`run_until_idle`] waits, on the driver's clock, for its next completion before it
/// gives up: the bound of its loop (rule bounded-progress). A minute, as the 60-second poll it
/// replaced; on [`sim::Sim`] it is virtual time.
pub const IDLE_STALL: Duration = Duration::from_secs(60);

/// [`run_until_idle`] stopped with effects still in flight: none completed for
/// [`IDLE_STALL`] on the driver's clock.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stalled {
    /// Effects submitted and not completed when it stopped.
    pub in_flight: usize,
    /// How long it waited with nothing completing, on the driver's clock.
    pub waited: Duration,
}

impl fmt::Display for Stalled {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "run_until_idle: no effect completed for {:?} on the driver's clock with {} still \
             in flight (rule bounded-progress); an effect that does not end by itself (a listen, \
             a watch, a receive nothing sends to, a timer past the bound) holds it: end that \
             effect, or poll the driver yourself",
            self.waited, self.in_flight
        )
    }
}

impl core::error::Error for Stalled {}

impl From<Stalled> for std::io::Error {
    fn from(stalled: Stalled) -> std::io::Error {
        std::io::Error::new(std::io::ErrorKind::TimedOut, stalled)
    }
}

/// Runs `effects` and polls until every one of them has completed, handing each completion to
/// `on`, which may push more effects (submitted before the next poll). For drivers whose
/// effects all complete: one that does not (a listen, a watch, a timer due past
/// [`IDLE_STALL`]) ends it in [`Stalled`] once nothing has completed for [`IDLE_STALL`] on the
/// driver's clock, never in a wait without end.
pub fn run_until_idle(
    driver: &mut impl Driver,
    effects: &mut Vec<Effect>,
    mut on: impl FnMut(Completion, &mut Vec<Effect>),
) -> Result<(), Stalled> {
    // Its callers are tests, examples and one-shot setup, never a hot loop.
    // alloc: once per call, until idle.
    let mut done = Vec::new();
    let mut since = driver.now();
    loop {
        driver.submit(effects);
        if driver.in_flight() == 0 {
            return Ok(());
        }
        let stall = wait::Deadline::after(since, IDLE_STALL);
        if driver.poll(&mut done, stall) > 0 {
            since = driver.now();
        } else if stall.passed(driver.now()) {
            let waited = driver.now().saturating_sub(since);
            return Err(Stalled { in_flight: driver.in_flight(), waited });
        }
        for completion in done.drain(..) {
            on(completion, effects);
        }
    }
}

/// The one driver of this target. The build path is monomorphized over it and never picks
/// another at run time: a kernel that refuses it (io_uring blocked by a seccomp policy) is an
/// error naming it, not a slower driver. [`sim::Sim`] and [`threads::Threads`] stay for tests
/// and for the effects a native driver hands off (`threads::run`).
#[cfg(target_os = "linux")]
pub type Native = uring::Uring;
#[cfg(target_os = "macos")]
pub type Native = kqueue::Kqueue;
#[cfg(windows)]
pub type Native = iocp::Iocp;

/// This target's [`Native`] driver over `root`. `threads` sizes the pool kqueue and IOCP run
/// file calls on; io_uring's off-ring errands start their own.
///
/// The authority to touch the real system from nowhere: it reaches the root itself. Its one
/// home is [`native_in`], which takes the root of real-OS authority ([`Os`]); this form goes
/// in batch B1 (port27/bstd-capabilities.md), its callers then taking `&Os` from their entry.
pub fn native(root: &std::path::Path, threads: usize) -> std::io::Result<Native> {
    os::native_in(Os::process(), root, threads)
}

/// This process's footprint now and the most it has been, in bytes, as the system counts it
/// (macOS: its physical footprint, what Activity Monitor and memory pressure go by; Linux: its
/// resident set now and at most): what a command's status names. `None` where the system did
/// not answer, and off macOS and Linux.
pub fn own_footprint() -> Option<(u64, u64)> {
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    {
        raw::own_footprint().ok()
    }
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    {
        None
    }
}

#[cfg(test)]
#[track_caller]
fn ok<T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("expected Ok, got Err({error:?})"),
    }
}

#[cfg(test)]
#[track_caller]
fn some<T>(option: Option<T>) -> T {
    match option {
        Some(value) => value,
        None => panic!("expected Some, got None"),
    }
}

#[cfg(test)]
mod tests;

/// Counts each test thread's allocations, for the allocation-budget tests
/// (docs/plan.md).
#[cfg(test)]
#[global_allocator]
static ALLOC: blaze_alloc_count::Counting = blaze_alloc_count::Counting;
