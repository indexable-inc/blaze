//! The driver on Windows: one I/O completion port that everything ends on.
//!
//! Reads at offsets, appends and writes at offsets go to the port as overlapped requests on
//! handles of the driver's (`FILE_FLAG_OVERLAPPED`), which skip the port when their call ends
//! at once (`FILE_SKIP_COMPLETION_PORT_ON_SUCCESS`: a read the cache holds posts no packet), as
//! do a watch's `ReadDirectoryChangesW`, a process's pipes and every socket call (`AcceptEx`,
//! `ConnectEx`, `WSARecv`, `WSASend`), which always post. The calls Windows has no overlapped
//! form of (an open, so a whole-file read, whose open is most of its cost; a whole-file write, a
//! rename, a clone, a stat, a listing, a sync's `FlushFileBuffers`, a mapping, DNS and trust
//! roots) run on the driver's threads, which post one wake for all they hand back between
//! two drains. A separate packet wakes the caller's own loop ([`Driver::waker`]).
//! A process's end is posted by a wait of the thread pool's, its job's
//! messages by the job; timers are the port's wait, ended at the next one due.
//!
//! A journal's reads of the volume's USN journal are on the port too ([`usn`]); what each read
//! names is made on the driver's threads, which ask the volume where files are, and the next
//! read is asked for once they hand the journal back. Stamps and listings run on the threads.
//! A flush of a journal is marked on the threads with where the volume's journal ends now and
//! told once its reads have told every record before that (`journal::barrier`): no
//! cookie is written, in the watched directory or anywhere. A `ReadDirectoryChangesW` watch has
//! no such position, and its flush fails, naming why.
//!
//! The rule every request keeps (see [`Request`]): what the kernel reads or writes for it (its
//! `OVERLAPPED`, its bytes, the handle it is on) is the request's, in its entry of the driver's
//! slab, which is let go only once its completion is taken from the port (or, for a file's
//! request its call ended at once, once the call has returned), never before. A
//! packet names its request by the bits of the request's handle, so one naming a request that
//! has ended (its slot holding another since) is stale: dropped and counted, never read
//! through.
//!
//! Everything that comes and goes is in a slab named by generational handles: requests, the
//! handles files are read and written through, processes and connections. A [`Conn`] is its
//! connection's handle's bits, and a process's exit packet and its job's key carry its handle's.
//! The buffers the kernel writes into are [`Buffers`], so a warm cycle allocates only what its
//! completion carries.
//!
//! Given a confine with a warm launcher ([`Confine::warm`]), the driver hands it every
//! sandboxed spawn ([`warm`]) and never asks [`Confine::confine`]: the run's job, pipes, input,
//! output, memory, kill and trace are as for a process the driver starts, and its end is its
//! answer. The launcher is started at the first such spawn and again only after it ended; a run
//! it can't take fails, naming it, and is never started some other way.
//!
//! Why unsafe: overlapped Win32 I/O lends the kernel an `OVERLAPPED` and a buffer by address
//! until the completion packet comes back, and std wraps none of it (nor job objects, USN
//! journals or `AcceptEx`). Std's blocking calls are the safe version, at a thread blocked per
//! operation. A packet's `OVERLAPPED` is read through only for `KEY_IO`, which only the
//! kernel's completions carry (safe `post` refuses it); the id read there is then checked, by
//! generation in the slab and by the head's address (`owner`), before it names a request.

pub(crate) mod files;
mod net;
mod process;
mod rundirs;
mod stamp;
mod sys;
mod usn;
mod warm;
mod watch;

pub(crate) use self::stamp::{entries, stamps};

use std::{
    cell::UnsafeCell,
    collections::VecDeque,
    fmt, io,
    mem::ManuallyDrop,
    os::windows::io::{OwnedHandle, OwnedSocket},
    path::{Path, PathBuf},
    sync::{Arc, OnceLock, Weak, atomic::{AtomicBool, Ordering}},
    thread::JoinHandle,
    time::{Duration, Instant},
};

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_mem::{Slab, Tag as MemTag};
use crate::chan::{Receiver, Sender, TrySendError};
use std::alloc::Global;
use blaze_own::LenIdx as _;
use blaze_sys::windows::{
    Handle, Socket,
    foundation::{
        ERROR_BROKEN_PIPE, ERROR_CONNECTION_ABORTED, ERROR_HANDLE_EOF, ERROR_NETNAME_DELETED,
        ERROR_NO_DATA, ERROR_NOTIFY_ENUM_DIR, ERROR_OPERATION_ABORTED,
        JOB_OBJECT_MSG_JOB_MEMORY_LIMIT,
    },
    fs::{ReadFile, WriteFile},
    io::{CancelIoEx, OVERLAPPED_ENTRY},
    net::WSAECONNRESET,
};

use self::{
    rundirs::RunDirs,
    sys::{
        BUFFER, Buffer, Buffers, Head, KEY_EXIT, KEY_EXTERNAL, KEY_IO, KEY_JOB, KEY_WAKE, KEY_WARM, Port,
        handle_of,
    },
};
use crate::{
    Address, Command, Completion, Confine, Confined, Conn, Cursor, Done, Driver, Effect, FileName,
    IoError, RECV_MOST, Sandbox, Tag,
    descriptors::Descriptors,
    handoff::Wake,
    journal::barrier::{At, Barrier, Decision},
    journal::word,
    wait::{self, Clock as _, Deadline, Monotonic},
    wheel::{self, Wheel},
};

/// Packets taken from the port at once.
const ENTRIES: usize = 64;
/// Handles kept open for reading and appending, by name; past this many they are all let go.
const CACHED: usize = 256;
/// How long dropping the driver waits for the port to give back what it was lent.
const GIVE_BACK: Duration = Duration::from_secs(5);
/// Requests in flight at once: the room the slab of them reserves.
const REQUESTS: u32 = 1 << 18;
/// Handles of files open at once: the cached ones and those of the writes at offsets in flight.
const FILES: u32 = 1 << 16;
/// Processes followed at once.
const SPAWNS: u32 = 1 << 14;
/// Connections open at once.
const CONNS: u32 = 1 << 16;
/// Buffers the kernel writes into at once: a watch's and a process's two outputs'.
const BUFFERS: u32 = 1 << 12;
/// Work at the driver's threads at once, and so the most of what they send back that waits;
/// more waits in the driver's backlog.
const WORK: usize = 1024;
/// Watches, journals, listens and processes by tag that the maps of them have room for from the
/// start.
const TAGGED: usize = 1024;
/// Completions made on the polling thread that wait for a poll without growing the list.
const READY: usize = 4 * ENTRIES;
/// Warm launchers the slab of them has room for: one runs at a time, and one that ended leaves
/// its entry at once, so this is only the room a generation needs to tell them apart.
const WARMS: u32 = 64;
/// The tag of the warm launcher's own requests, which end in no completion of the caller's.
const LAUNCHER: Tag = Tag(u64::MAX);

type Id = blaze_mem::Handle<Request>;
type FileId = blaze_mem::Handle<Cached>;
type SpawnId = blaze_mem::Handle<Spawned>;
type ConnId = blaze_mem::Handle<Connection>;
type WarmId = blaze_mem::Handle<Warm>;

/// What a request in flight is doing.
enum Op {
    /// `want` bytes from `at` into the spare room of `bytes`, which the kernel writes and the
    /// completion carries as it is: all of them, or fewer at the end of the file. On `file`,
    /// whose handle `raw` is open while the request is on it.
    Read {
        file: FileId,
        raw: Handle,
        bytes: Vec<u8>,
        at: u64,
        want: usize,
    },
    /// `bytes` written at `at`, or at the end where `None` (an append).
    Write {
        file: FileId,
        raw: Handle,
        bytes: Vec<u8>,
        at: Option<u64>,
        put: usize,
    },
    Watch(watch::Watching),
    /// A read of the USN journal.
    Journal(Box<usn::Journal>),
    /// A process's output, `err` its standard error, read into `buffer`.
    Output {
        spawn: SpawnId,
        err: bool,
        pipe: OwnedHandle,
        buffer: Buffer,
    },
    Input {
        spawn: SpawnId,
        pipe: OwnedHandle,
        bytes: Vec<u8>,
        put: usize,
    },
    /// The frames of the runs handed to the warm launcher `warm`, written to its control pipe
    /// one at a time in the order of their spawns: `frame` from `put`. The pipe is the
    /// request's while it is in flight and the launcher's between frames.
    Frames {
        warm: WarmId,
        pipe: OwnedHandle,
        frame: warm::Frame,
        put: usize,
    },
    /// The warm launcher's answers, read into `buffer`: one read always in flight while it runs.
    Answers {
        warm: WarmId,
        pipe: OwnedHandle,
        buffer: Buffer,
    },
    Accept(net::Accepting),
    Connect {
        connecting: net::Connecting,
        at: Address,
    },
    /// Into `most` bytes of the spare room of `bytes` after its length (reserved as it is
    /// asked for), which the kernel writes and the completion appends; `flags` are Winsock's
    /// to write as it completes. On the socket of `conn`, which stays open while the request
    /// is on it.
    Recv {
        conn: ConnId,
        socket: Socket,
        bytes: Vec<u8>,
        most: usize,
        flags: UnsafeCell<u32>,
    },
    Send {
        conn: ConnId,
        socket: Socket,
        bytes: Vec<u8>,
        put: usize,
    },
}

impl Op {
    /// What the request is on: what cancelling it names.
    fn handle(&self) -> Handle {
        match self {
            Op::Read { raw, .. } | Op::Write { raw, .. } => *raw,
            Op::Watch(watching) => watching.raw(),
            Op::Journal(journal) => journal.raw(),
            Op::Output { pipe, .. }
            | Op::Input { pipe, .. }
            | Op::Frames { pipe, .. }
            | Op::Answers { pipe, .. } => handle_of(pipe),
            Op::Accept(accepting) => net::raw(&accepting.listener.socket).as_handle(),
            Op::Connect { connecting, .. } => connecting.raw().as_handle(),
            Op::Recv { socket, .. } | Op::Send { socket, .. } => socket.as_handle(),
        }
    }
}

/// An overlapped request: its head, whose `OVERLAPPED` the kernel holds while a step is in
/// flight, and its op, which owns the bytes and what it is on. It lives in its entry of
/// [`Iocp::requests`], which never moves while it is there, and every step is asked for in
/// place; the entry is let go only once the completion of the last step is taken.
struct Request {
    tag: Tag,
    head: Head,
    op: Op,
}

impl Request {
    /// Asks the kernel for the op's next step. `Ok(false)`: its completion comes to the port.
    /// `Ok(true)`: it ended as it was asked, on a file's handle, which skips the port on
    /// success (`Port::associate_skipping`): no packet comes, and the caller ends it now.
    fn ask(&mut self) -> io::Result<bool> {
        let Request { head, op, .. } = self;
        let write_pipe = |pipe: &OwnedHandle, bytes: &[u8], put: usize| -> io::Result<()> {
            let rest = bytes.get(put..)
                .ok_or_else(|| io::Error::other("invalid write position"))?;
            let overlapped = head.reset(0);
            // SAFETY: both call sites use the request's own pipe and storage. Neither
            // the input nor a queued frame is replaced before the write completes.
            sys::pending(unsafe {
                WriteFile(
                    handle_of(pipe),
                    rest.as_ptr(),
                    len(rest.len()),
                    core::ptr::null_mut(),
                    overlapped,
                )
            })
        };
        let pending = match op {
            Op::Read { raw, bytes, at, want, .. } => {
                let filled = bytes.len();
                let rest = want.checked_sub(filled)
                    .ok_or_else(|| io::Error::other("read exceeded its requested length"))?
                    .min(bytes.capacity() - filled);
                let into = bytes.spare_capacity_mut().as_mut_ptr().cast::<u8>();
                let overlapped = head.reset(at.checked_add(crate::wide_len(filled))
                    .ok_or_else(|| io::Error::other("read offset overflow"))?);
                // SAFETY: an open overlapped handle (the file's, open while the request is on
                // it), the `Vec`'s spare room of at least `rest` bytes, which the kernel only
                // writes, and an `OVERLAPPED`, both in the request's entry, which is kept until
                // the completion is taken, or, ended at once, until it is ended here (see
                // `Request`).
                return sys::started(unsafe {
                    ReadFile(*raw, into, len(rest), core::ptr::null_mut(), overlapped)
                });
            }
            Op::Write { raw, bytes, at, put, .. } => {
                let rest = bytes.get(*put..)
                    .ok_or_else(|| io::Error::other("invalid write position"))?;
                // All ones: at the end of the file, wherever that is when it is written.
                let offset = match at {
                    Some(start) => start.checked_add(crate::wide_len(*put))
                        .ok_or_else(|| io::Error::other("write offset overflow"))?,
                    None => u64::MAX,
                };
                let overlapped = head.reset(offset);
                // SAFETY: as for a read; the bytes are only read.
                return sys::started(unsafe {
                    WriteFile(
                        *raw,
                        rest.as_ptr(),
                        len(rest.len()),
                        core::ptr::null_mut(),
                        overlapped,
                    )
                });
            }
            // SAFETY: the head made ready for this step, and the watch with its buffer in the
            // request's entry, which is kept in place until the completion is taken (`Request`).
            Op::Watch(watching) => unsafe { watching.read(head.reset(0)) },
            // SAFETY: as above, the journal with its buffer and input.
            Op::Journal(journal) => unsafe { journal.read(head.reset(0)) },
            Op::Output { pipe, buffer, .. } | Op::Answers { pipe, buffer, .. } => {
                let overlapped = head.reset(0);
                // SAFETY: as for a read; the buffer is the request's until it ends (`let_go`).
                sys::pending(unsafe {
                    ReadFile(
                        handle_of(pipe),
                        buffer.ptr(),
                        len(BUFFER),
                        core::ptr::null_mut(),
                        overlapped,
                    )
                })
            }
            Op::Input { pipe, bytes, put, .. } => write_pipe(pipe, bytes, *put),
            Op::Frames { pipe, frame, put, .. } => write_pipe(pipe, frame.bytes(), *put),
            // SAFETY: as above, the `Accepting` with its address buffer.
            Op::Accept(accepting) => unsafe { accepting.accept(head.reset(0)) },
            Op::Recv { socket, bytes, most, flags, .. } => {
                let into = bytes.spare_capacity_mut().as_mut_ptr().cast::<u8>();
                let len = (*most).min(bytes.capacity() - bytes.len());
                // SAFETY: `into` is the `Vec`'s spare room of at least `len` bytes, `flags` the
                // op's cell, both in the request's entry with the head, kept in place until the
                // completion is taken (`Request`); the socket is open while the request is on it.
                unsafe { net::recv(*socket, into, len, flags.get(), head.reset(0)) }
            }
            // SAFETY: as for a receive; the bytes are the op's, unwritten until it ends.
            Op::Send { socket, bytes, put, .. } => unsafe {
                let rest = bytes.get(*put..)
                    .ok_or_else(|| io::Error::other("invalid send position"))?;
                net::send(*socket, rest, head.reset(0))
            },
            Op::Connect { .. } => Err(io::Error::other("a connect cannot be issued twice")),
        };
        pending.map(|()| false)
    }

    /// Asks the kernel to end it early; its completion still comes, as cancelled or as it
    /// ended before.
    fn cancel(&self) {
        // SAFETY: the handle the request is on and its `OVERLAPPED`, both alive (the
        // request's). Failing (`ERROR_NOT_FOUND`) means it has ended already.
        unsafe { CancelIoEx(self.op.handle(), self.head.overlapped()) };
    }
}

/// A length as a call takes one: a step moves at most this much, and the next asks for the rest.
fn len(bytes: usize) -> u32 {
    u32::try_from(bytes).unwrap_or(u32::MAX)
}

/// What the end of a request's step comes to.
enum After {
    /// Its next step, asked for in place.
    Again,
    /// The warm launcher `warm` answered `got` bytes into `buffer`: they are taken, then the
    /// next read asked for in place (the kernel writes the buffer only once it is).
    Answers { warm: WarmId, buffer: Buffer, got: usize },
    /// The request let go, then what follows of it.
    Over(Then),
}

enum Then {
    Nothing,
    /// The process may have ended.
    Spawn(SpawnId),
    /// The connection may take its next receive, or close.
    Recv(ConnId),
    /// Its next send, or close.
    Send(ConnId),
    /// The warm launcher's fault: it ends now.
    Unwarm(WarmId, io::Error),
    /// The warm launcher's answers ended: it ends once its process has.
    Unanswered(WarmId, io::Error),
}

/// A handle the port's reads and writes are on: kept by its name (`readers`, `appenders`)
/// while `named`, and open while it is named or a request is on it.
struct Cached {
    handle: OwnedHandle,
    users: u32,
    named: bool,
}

/// A request on `id` ended.
fn release(files: &mut Slab<Cached>, id: FileId) {
    let Some(cached) = files.get_mut(id) else { return };
    cached.users -= 1;
    if cached.users == 0 && !cached.named {
        files.remove(id);
    }
}

/// `id` no longer kept by its name: closed once no request is on it.
fn unname(files: &mut Slab<Cached>, id: FileId) {
    let Some(cached) = files.get_mut(id) else { return };
    cached.named = false;
    if cached.users == 0 {
        files.remove(id);
    }
}

/// What the driver's threads send back.
enum Back {
    Done { completion: Completion, changed: [Option<FileName>; 2] },
    /// A Unix socket's connect, made with a blocking call (see `net`).
    Connected {
        tag: Tag,
        at: Address,
        made: io::Result<OwnedSocket>,
    },
    /// A journal opened, or a read of it named: the journal to read on with, unless it ended.
    Journal {
        tag: Tag,
        journal: Option<Box<usn::Journal>>,
        taken: usn::Taken,
    },
    /// Where the volume of the journal `journal` ended as the flush `flush` was marked.
    Marked {
        journal: Tag,
        flush: Tag,
        mark: io::Result<At>,
    },
}

/// What the driver's threads are given.
enum Work {
    File { effect: Effect, changed: [Option<FileName>; 2] },
    Resolve { tag: Tag, name: String, port: u16 },
    Roots { tag: Tag, cert_file: Option<String>, cert_dir: Option<String> },
    Connect {
        tag: Tag,
        at: Address,
    },
    /// A journal to open, its volume to be put on the port.
    Open {
        tag: Tag,
        dir: FileName,
        since: Cursor,
    },
    /// What a read of a journal ended with, to be named.
    Took {
        tag: Tag,
        journal: Box<usn::Journal>,
        result: io::Result<u32>,
    },
    /// The flush `flush` of the journal `journal`, marked with where its volume's journal ends
    /// now, through the volume's synchronous handle.
    Mark {
        journal: Tag,
        flush: Tag,
        querier: Arc<OwnedHandle>,
    },
}

/// A journal's watch: whether its read is in flight (its request) or its journal is on the
/// driver's threads, whether it was asked to end, and its flushes.
struct Journaling {
    request: Option<Id>,
    stopping: bool,
    /// The volume's synchronous handle, once the journal has opened: what a flush is marked
    /// through.
    querier: Option<Arc<OwnedHandle>>,
    /// The watched directory as the system names it, once opened, for a flush's errors.
    shown: String,
    /// Flushes asked before the journal opened, marked once it has.
    unmarked: Vec<Tag>,
    /// The read in flight was cancelled so that a flush is told: its abort is no failure.
    hurrying: bool,
    barrier: Barrier,
}

impl Journaling {
    fn new() -> Journaling {
        Journaling {
            request: None,
            stopping: false,
            querier: None,
            // alloc: none until it opens.
            shown: String::new(),
            // alloc: none unless a flush is asked before it opens.
            unmarked: Vec::new(),
            hurrying: false,
            barrier: Barrier::new(),
        }
    }
}

struct Spawned {
    tag: Tag,
    /// Its process, of one the driver started; none of a run handed to the warm launcher, which
    /// has ended once its answer comes.
    process: Option<OwnedHandle>,
    job: OwnedHandle,
    waiting: Option<process::Waiting>,
    out: Vec<u8>,
    err: Vec<u8>,
    /// Of its two outputs, how many have not ended.
    outputs: u8,
    exited: bool,
    /// The code a handed run's answer said.
    answered: Option<i32>,
    /// The requests reading its output, as they were asked: what its warm launcher's end
    /// cancels.
    reads: [Option<Id>; 2],
    /// The request writing its input, while it is in flight.
    input: Option<Id>,
    /// Why its output or input could not all be moved, or why it ended with no answer.
    failed: Option<io::Error>,
    finish: process::Finish,
}

/// The warm launcher, while it runs: what the driver hands runs to.
struct Warm {
    process: OwnedHandle,
    pid: u32,
    waiting: Option<process::Waiting>,
    /// Its control pipe between frames; the writing request's while one is in flight.
    control: Option<OwnedHandle>,
    writing: Option<Id>,
    /// The read of its answers, in flight while they have not ended.
    answers: Option<Id>,
    cut: warm::Cut,
    exited: bool,
    /// Why its answers ended, once they have: it takes no more runs, and ends once its
    /// process has.
    unanswered: Option<io::Error>,
}

struct Connection {
    socket: OwnedSocket,
    /// Receives behind the one in flight, with their most and the buffer each appends to.
    recvs: VecDeque<(Tag, usize, Vec<u8>)>,
    sends: VecDeque<(Tag, Vec<u8>)>,
    /// One receive and one send in flight at a time, so their bytes keep their order.
    receiving: bool,
    sending: bool,
    /// Hung up: it names nothing to the caller, and closes once what is in flight on it ends.
    hung_up: bool,
}

struct Handback {
    /// One packet for all results between drains of the workers' return queue.
    woken: Wake,
    /// Avoid starting further blocking lookups after shutdown begins.
    closing: AtomicBool,
}

/// A wake belongs to the caller's queue. The port packet only interrupts a
/// wait. A poll can already have acknowledged the request when that packet
/// arrives, e.g. when a timer fired before the driver entered the kernel.
struct ExternalWake {
    port: Weak<Port>,
    asked: AtomicBool,
    queued: Wake,
}

impl crate::Wake for ExternalWake {
    fn wake(&self) {
        // A retained waker neither keeps the port open nor posts to a recycled handle.
        let Some(port) = self.port.upgrade() else { return };
        self.asked.swap(true, Ordering::AcqRel);
        if self.queued.wake() && let Err(error) = port.post(KEY_EXTERNAL, 0, 0) {
            self.queued.drain();
            panic!("posting an external wake to the completion port: {error}");
        }
    }
}

pub struct Iocp {
    start: Instant,
    root: Arc<Path>,
    paths: sys::Paths,
    port: Arc<Port>,
    back: Receiver<Back>,
    handback: Arc<Handback>,
    /// A poll with no effects may park once the first waker has been given out.
    external: OnceLock<Arc<ExternalWake>>,
    work: Option<Sender<Work>>,
    /// Work asked for beyond the [`WORK`] at the threads, in the order asked.
    backlog: VecDeque<Work>,
    at_threads: usize,
    workers: Vec<JoinHandle<()>>,
    // dyn: the caller's sandbox maker, asked once per sandboxed process.
    confine: Option<Arc<dyn Confine>>,
    /// The warm launcher the confine hands its runs to, where it has one: every sandboxed
    /// spawn goes to it then.
    warm: Option<Confined>,
    warms: Slab<Warm>,
    /// The launcher runs are handed to now.
    warm_now: Option<WarmId>,
    /// The runs in flight in it, by the run the frame names.
    runs: Map<u64, SpawnId, FixedState, Global>,
    /// The last run handed.
    run: u64,
    /// Frames not yet written to the launcher, in the order of their spawns.
    frames: VecDeque<warm::Frame>,
    /// The runs a launcher's end fails, gathered as it ends.
    failing: Vec<SpawnId>,
    dirs: RunDirs,
    files: Slab<Cached>,
    readers: Map<FileName, FileId, FixedState, Global>,
    appenders: Map<FileName, FileId, FixedState, Global>,
    /// Every request in flight. Dropped only once none is (`Drop`): the kernel may write any
    /// of their entries until its packet is taken.
    requests: ManuallyDrop<Slab<Request>>,
    /// Packets dropped as naming a request that had ended.
    stale: u64,
    /// As `requests`, as the kernel writes into them.
    buffers: ManuallyDrop<Buffers>,
    scratch: watch::Scratch,
    /// Completions made on the polling thread, in the order they happened.
    ready: Vec<Completion>,
    /// By ticks since `start`: due, then the order they were asked for.
    timers: Wheel<Tag>,
    watches: Map<Tag, Id, FixedState, Global>,
    journals: Map<Tag, Journaling, FixedState, Global>,
    listens: Map<Tag, Id, FixedState, Global>,
    spawns: Slab<Spawned>,
    spawning: Map<Tag, SpawnId, FixedState, Global>,
    conns: Slab<Connection>,
    entries: [OVERLAPPED_ENTRY; ENTRIES],
    /// The file locks of [`Effect::Lock`], each taken as it is asked for.
    locks: crate::locks::Locks,
    in_flight: usize,
    /// What the threads allocated doing their file effects.
    #[cfg(test)]
    thread_allocations: Arc<core::sync::atomic::AtomicU64>,
    /// Completions of requests the port handed back.
    #[cfg(test)]
    packets: u64,
}

// SAFETY: what is not `Send` in the driver is the raw handles and sockets its requests copy
// from what they are on and the buffers they point into, all of them the driver's own and none
// tied to the thread that made it; the driver is used from one thread at a time (`&mut self`).
unsafe impl Send for Iocp {}

fn reserved<K, V>() -> Map<K, V, FixedState, Global> {
    // alloc: setup, the room of a map of what is named by tag.
    Map::new(MapOpts { hasher: FixedState, alloc: Global, capacity: Some(TAGGED) })
}

impl Iocp {
    /// A driver whose files are under `root`, with `threads` threads for the calls that block.
    pub fn new(root: &Path, threads: usize) -> io::Result<Iocp> {
        let root: Arc<Path> = root.into();
        // alloc: setup, the port the driver's threads post to.
        let port = Arc::new(Port::new()?);
        // Every work sends one thing back, and at most `WORK` are at the threads: neither
        // channel is ever full.
        let (sender, back) = crate::chan::bounded(WORK);
        let (work, queue) = crate::chan::bounded::<Work>(WORK);
        // alloc: setup, the flag the threads share.
        let handback = Arc::new(Handback { woken: Wake::new(), closing: AtomicBool::new(false) });
        #[cfg(test)]
        let thread_allocations = Arc::new(core::sync::atomic::AtomicU64::new(0));
        // alloc: setup, the descriptors the threads keep for reads into memory.
        let descriptors = Arc::new(Descriptors::new());
        let workers = (0..threads.max(1))
            .map(|n| {
                let (root, queue, port, sender) =
                    (root.clone(), queue.clone(), port.clone(), sender.clone()); // clone: setup.
                let handback = handback.clone(); // clone: setup, what each thread is given.
                let kept = descriptors.clone(); // clone: as above.
                #[cfg(test)]
                let counted = thread_allocations.clone();
                std::thread::Builder::new()
                    // alloc: setup.
                    .name(format!("blaze-iocp-{n}"))
                    .spawn(move || {
                        #[cfg(test)]
                        work_on(&root, &kept, &queue, &port, &sender, &handback, &counted);
                        #[cfg(not(test))]
                        work_on(&root, &kept, &queue, &port, &sender, &handback);
                    })
            })
            .collect::<io::Result<Vec<_>>>()?;
        let mem = io::Error::other;
        let dirs = RunDirs::new(&root)?;
        let requests = Slab::new(REQUESTS, MemTag::Io).map_err(mem)?;
        let buffers = Buffers::new(BUFFERS).map_err(mem)?;
        Ok(Iocp {
            start: Instant::now(),
            paths: sys::Paths::new(&root),
            root,
            port,
            back,
            handback,
            external: OnceLock::new(),
            work: Some(work),
            // alloc: setup.
            backlog: VecDeque::with_capacity(WORK),
            at_threads: 0,
            workers,
            confine: None,
            warm: None,
            warms: Slab::new(WARMS, MemTag::Io).map_err(mem)?,
            warm_now: None,
            runs: reserved(),
            run: 0,
            // alloc: setup, room for as many frames waiting as runs the maps have room for.
            frames: VecDeque::with_capacity(TAGGED),
            // alloc: as above.
            failing: Vec::with_capacity(TAGGED),
            dirs,
            files: Slab::new(FILES, MemTag::Io).map_err(mem)?,
            // alloc: setup, room for every handle kept.
            readers: Map::new(MapOpts { hasher: FixedState, alloc: Global, capacity: Some(CACHED) }),
            // alloc: as above.
            appenders: Map::new(MapOpts { hasher: FixedState, alloc: Global, capacity: Some(CACHED) }),
            stale: 0,
            scratch: watch::Scratch::default(),
            // alloc: setup.
            ready: Vec::with_capacity(READY),
            timers: Wheel::try_new(wheel::MAX_TIMERS).map_err(mem)?,
            watches: reserved(),
            journals: reserved(),
            listens: reserved(),
            spawns: Slab::new(SPAWNS, MemTag::Io).map_err(mem)?,
            spawning: reserved(),
            conns: Slab::new(CONNS, MemTag::Io).map_err(mem)?,
            // SAFETY: all zeros is an entry of nothing, written over before it is read.
            entries: unsafe { core::mem::zeroed() },
            locks: crate::locks::Locks::new(),
            in_flight: 0,
            #[cfg(test)]
            thread_allocations,
            #[cfg(test)]
            packets: 0,
            // Only a live driver can lend these to the kernel. Keep ordinary ownership
            // through every fallible initializer above.
            requests: ManuallyDrop::new(requests),
            buffers: ManuallyDrop::new(buffers),
        })
    }

    /// The driver, starting each process whose sandbox is on as `confine` makes it, or, where
    /// it has a warm launcher, handing each to it.
    // dyn: as the field.
    pub fn confined(mut self, confine: Arc<dyn Confine>) -> Iocp {
        self.warm = confine.warm();
        self.confine = Some(confine);
        self
    }

    /// The driver, making each sandboxed run's own directory under `dir`, made here.
    pub fn scratch(mut self, dir: impl Into<PathBuf>) -> io::Result<Iocp> {
        let dir = dir.into();
        std::fs::create_dir_all(&dir)?;
        self.dirs = RunDirs::under(dir)?;
        Ok(self)
    }

    /// Where the TCP listen `listen` listens, for one asked of port 0.
    pub fn local_addr(&self, listen: Tag) -> Option<core::net::SocketAddr> {
        let id = self.listens.get(&listen)?;
        let Op::Accept(accepting) = &self.requests.get(*id)?.op else { return None };
        accepting.listener.local_addr()
    }

    /// Packets the port handed back that named a request already ended, dropped.
    pub fn stale(&self) -> u64 {
        self.stale
    }

    /// A request of `op` for `tag`, in place in the slab and not yet asked for.
    fn request(&mut self, tag: Tag, op: Op) -> Id {
        self.requests.insert_with(|id| Request { tag, head: Head::new(id.to_bits()), op })
    }

    /// Issue successive steps until one posts a packet or the work ends. A reset socket
    /// may refuse its entire queue synchronously, so keep that queue off the call stack.
    fn put(&mut self, mut id: Id) {
        loop {
            let Some(request) = self.requests.get_mut(id) else { return };
            let result = match request.ask() {
                Ok(false) => return,
                Ok(true) => request.head.result().map_err(|code| {
                    io::Error::from_raw_os_error(i32::from_ne_bytes(code.to_ne_bytes()))
                }),
                Err(error) => Err(error),
            };
            let Some(next) = self.ended(id, result) else { return };
            id = next;
        }
    }

    fn fail(&mut self, tag: Tag, why: impl fmt::Display) {
        self.ready.push(failed(tag, why));
    }

    /// `work` to the threads, or, where [`WORK`] are there already, to the backlog.
    fn to_threads(&mut self, work: Work) {
        match self.at_threads < WORK && self.backlog.is_empty() {
            true => self.send_work(work),
            // alloc: past `WORK` at the threads the backlog grows, once, to the most asked.
            false => self.backlog.push_back(work),
        }
    }

    /// `work` onto the threads' queue, which has room: at most [`WORK`] are there.
    fn send_work(&mut self, work: Work) {
        let (work, why) = match &self.work {
            Some(queue) => match queue.try_send(work) {
                Ok(()) => {
                    self.at_threads += 1;
                    return;
                }
                Err(TrySendError::Full(work)) => (work, "the driver's work queue is full"),
                Err(TrySendError::Disconnected(work)) => (work, "the driver's threads stopped"),
            },
            None => (work, "the driver's work queue is closed"),
        };
        match work {
            Work::File { effect, .. } => self.fail(effect.tag(), why),
            Work::Connect { tag, at } => self.connected(tag, &at, Err(io::Error::other(why))),
            Work::Open { tag, .. } | Work::Took { tag, .. } => {
                self.unjournal(tag, why);
                self.fail(tag, why);
            }
            Work::Mark { journal, flush, .. } => {
                self.marked(journal, flush, Err(io::Error::other(why)))
            }
        }
    }

    /// The handles of `file` let go, so the next request opens the file now there: it is
    /// replaced, renamed or removed, or what is under it is.
    fn forget(&mut self, file: &FileName) {
        let files = &mut self.files;
        for names in [&mut self.readers, &mut self.appenders] {
            names.retain(|name, id| {
                let keep = !name.is_under(file);
                if !keep {
                    unname(files, *id);
                }
                keep
            });
        }
    }

    /// `file` opened for the port's requests; the error names it.
    fn open(&mut self, file: &FileName, access: files::Access) -> io::Result<OwnedHandle> {
        if access == files::Access::Append {
            // alloc: a file's first append opens it, made with its directories if missing.
            crate::fs::make_parent_unsynced(&self.root.join(file.as_str()))?;
        }
        let wide = self.paths.of(file)?;
        files::open(wide, access).map_err(|error| {
            // alloc: an error path.
            io::Error::new(
                error.kind(),
                format!("{}: {error}", self.root.join(file.as_str()).display()),
            )
        })
    }

    /// The handle `file` is read or appended through, opened and kept by its name if it is
    /// not yet, with a request on it: [`release`] it as the request ends.
    fn cached(&mut self, file: &FileName, access: files::Access) -> io::Result<(FileId, Handle)> {
        let names = match access {
            files::Access::Append => &self.appenders,
            files::Access::Read => &self.readers,
            files::Access::WriteAt => return Err(io::Error::other("positional writes use uncached handles")),
        };
        if let Some(&id) = names.get(file) {
            let cached = self.files.get_mut(id).ok_or_else(|| io::Error::other("stale cached file handle"))?;
            cached.users += 1;
            return Ok((id, handle_of(&cached.handle)));
        }
        let handle = self.open(file, access)?;
        self.port.associate_skipping(handle_of(&handle))?;
        let names = match access {
            files::Access::Append => &mut self.appenders,
            files::Access::Read => &mut self.readers,
            files::Access::WriteAt => return Err(io::Error::other("positional writes use uncached handles")),
        };
        if names.len() >= CACHED {
            for (_, id) in names.drain() {
                unname(&mut self.files, id);
            }
        }
        let raw = handle_of(&handle);
        let id = self.files.insert(Cached { handle, users: 1, named: true });
        // clone: a handle opened, kept by its name.
        names.insert(file.clone(), id);
        Ok((id, raw))
    }

    fn begin(&mut self, effect: Effect) -> io::Result<()> {
        match effect {
            Effect::Read { file, at, len, tag } => self.read(&file, at, len, tag),
            Effect::Append { file, bytes, tag } => {
                let (id, raw) = self.cached(&file, files::Access::Append)?;
                if bytes.is_empty() {
                    release(&mut self.files, id);
                    self.ready.push(Completion { tag, done: Done::Appended });
                    return Ok(());
                }
                let request =
                    self.request(tag, Op::Write { file: id, raw, bytes, at: None, put: 0 });
                self.put(request);
                Ok(())
            }
            Effect::WriteAt { file, at, bytes, tag } => {
                // Only Append may use the all-ones OVERLAPPED offset.
                if !crate::valid_positional_span(at, bytes.len()) {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidInput,
                        "write exceeds i64 offsets",
                    ));
                }
                let handle = self.open(&file, files::Access::WriteAt)?;
                if bytes.is_empty() {
                    self.ready.push(Completion { tag, done: Done::Written });
                    return Ok(());
                }
                self.port.associate_skipping(handle_of(&handle))?;
                let raw = handle_of(&handle);
                let id = self.files.insert(Cached { handle, users: 1, named: false });
                let request =
                    self.request(tag, Op::Write { file: id, raw, bytes, at: Some(at), put: 0 });
                self.put(request);
                Ok(())
            }
            // On this thread, as the port's files are opened: its path made in the driver's
            // buffers, where a thread's `sys::path` would allocate one per call.
            Effect::Times { file, modified_ns, tag } => {
                let set =
                    self.paths.of(&file).and_then(|wide| files::set_times_of(wide, modified_ns));
                set.map_err(|error| {
                    // alloc: an error path.
                    io::Error::new(
                        error.kind(),
                        format!("{}: {error}", self.root.join(file.as_str()).display()),
                    )
                })?;
                self.ready.push(Completion { tag, done: Done::Timed });
                Ok(())
            }
            // `LockFileEx` without waiting is one call that never blocks: here, as a file's
            // times are set.
            Effect::Lock { file, mode, tag } => {
                let done = self.locks.lock(&self.root, &file, mode, tag)?;
                self.ready.push(Completion { tag, done });
                Ok(())
            }
            Effect::Unlock { lock, tag } => {
                let done = self.locks.unlock(lock)?;
                self.ready.push(Completion { tag, done });
                Ok(())
            }
            effect @ (Effect::Write { .. }
            | Effect::WriteUnsynced { .. }
            | Effect::Rename { .. }
            | Effect::RenameUnsynced { .. }
            | Effect::Swap { .. }
            | Effect::Clone { .. }
            | Effect::CopyData { .. }
            | Effect::Link { .. }
            | Effect::Remove { .. }
            // A read into memory of the asker's, or a write from it, on a file thread
            // (`threads::run`), `FILE_FLAG_NO_BUFFERING` where it bypasses the cache; an idle
            // one fails there, as Windows has no IO class per read.
            | Effect::ReadAll { .. }
            | Effect::ReadInto { .. }
            | Effect::ReadMany { .. }
            | Effect::WriteFrom { .. }
            | Effect::WriteMany { .. }
            | Effect::ReadLink { .. }
            | Effect::Sync { .. }
            | Effect::SyncExisting { .. }
            | Effect::Barrier { .. }
            | Effect::WriteBack { .. }
            | Effect::Prewarm { .. }
            | Effect::ReadAdvise { .. }
            | Effect::SyncDir { .. }
            | Effect::Truncate { .. }
            | Effect::TruncateExisting { .. }
            | Effect::Allocate { .. }
            | Effect::Discard { .. }
            | Effect::Stat { .. }
            | Effect::Lstat { .. }
            | Effect::List { .. }
            | Effect::Mode { .. }
            | Effect::Seal { .. }
            | Effect::Private { .. }
            | Effect::Map { .. }
            | Effect::MapWrite { .. }
            | Effect::Stamp { .. }
            | Effect::Entries { .. }
            | Effect::MakeDir { .. }
            | Effect::RemoveDir { .. }
            | Effect::Ancestors { .. }
            | Effect::Above { .. }) => {
                let changed = crate::threads::changes(&effect);
                for name in changed.iter().flatten() {
                    self.forget(name);
                }
                self.to_threads(Work::File { effect, changed });
                Ok(())
            }
            Effect::Now { tag } => {
                self.ready.push(Completion { tag, done: crate::host::wall() });
                Ok(())
            }
            Effect::Random { len, tag } => {
                self.ready.push(Completion { tag, done: crate::host::random(len) });
                Ok(())
            }
            Effect::Resolve { name, port, tag } => {
                self.to_threads(Work::Resolve { tag, name, port });
                Ok(())
            }
            Effect::Roots { cert_file, cert_dir, tag } => {
                self.to_threads(Work::Roots { tag, cert_file, cert_dir });
                Ok(())
            }
            // Not yet: a datagram socket or a standard stream waited on here needs its overlapped
            // form (`WSARecvFrom`, an overlapped console or pipe read) on the port. Until then each
            // ends at once, naming why ([`crate::host::refused`]).
            effect @ (Effect::Bind { .. }
            | Effect::SendTo { .. }
            | Effect::RecvFrom { .. }
            | Effect::Unbind { .. }
            | Effect::ReadStdin { .. }
            | Effect::WriteOut { .. }) => {
                let tag = effect.tag();
                self.ready.push(Completion { tag, done: crate::host::refused(effect) });
                Ok(())
            }
            Effect::Timer { after, tag } => {
                // A timer past what a tick count can say is due in some 584 years: never, here.
                let due = wheel::ticks(self.start.elapsed()).saturating_add(wheel::ticks(after));
                self.timers.try_insert(due, tag).map_err(io::Error::other)?;
                Ok(())
            }
            // The USN reader resolves names against a watched directory's handle; the root's
            // journal is not built here yet: refused by name, never narrowed.
            Effect::Journal { dir: crate::DirName::Root, .. } => Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "a journal of the driver's root: the IOCP driver journals named directories only",
            )),
            Effect::Journal { dir: crate::DirName::Named(dir), since, tag } => {
                if self.watches.contains_key(&tag) || self.journals.contains_key(&tag) {
                    return Err(watched_already(tag));
                }
                self.journals.insert(tag, Journaling::new());
                self.to_threads(Work::Open { tag, dir, since });
                Ok(())
            }
            Effect::Watch { dir, tag } => {
                if self.watches.contains_key(&tag) || self.journals.contains_key(&tag) {
                    return Err(watched_already(tag));
                }
                let buffer = self.buffers.take()?;
                let watching = watch::Watching::new(&mut self.paths, dir, buffer)
                    .and_then(|watching| self.port.associate(watching.raw()).map(|()| watching));
                let watching = match watching {
                    Ok(watching) => watching,
                    Err(error) => {
                        self.buffers.give(buffer);
                        return Err(error);
                    }
                };
                let request = self.request(tag, Op::Watch(watching));
                self.watches.insert(tag, request);
                self.put(request);
                Ok(())
            }
            Effect::Flush { watch, tag } => {
                if let Some(journaling) = self.journals.get_mut(&watch) {
                    if journaling.stopping {
                        // alloc: an error path.
                        return Err(io::Error::other(format!(
                            "flushing the watch {watch:?}: it is being stopped"
                        )));
                    }
                    let Some(querier) = journaling.querier.as_ref().map(Arc::clone) else {
                        // alloc: grown once to the flushes asked before the journal opened.
                        journaling.unmarked.push(tag);
                        return Ok(());
                    };
                    self.to_threads(Work::Mark { journal: watch, flush: tag, querier });
                    return Ok(());
                }
                if self.watches.contains_key(&watch) {
                    return Err(io::Error::new(
                        io::ErrorKind::Unsupported,
                        // alloc: an error path.
                        format!(
                            "flushing the watch {watch:?}: ReadDirectoryChangesW has no barrier that says every \
                             change made before it has been read; a journal's watch (Effect::Journal) has one, \
                             the USN journal's position"
                        ),
                    ));
                }
                // alloc: an error path.
                Err(io::Error::other(format!(
                    "flushing the watch {watch:?}: nothing is watched as it"
                )))
            }
            Effect::Spawn { command, tag } => self.spawn(command, tag),
            // Windows sets its own no-delay and takes no options yet (out of scope: no Windows
            // target now); the field is not read here.
            Effect::Listen { at, tag, .. } => self.listen(at, tag),
            Effect::Connect { at, tag, .. } => self.connect(at, tag),
            Effect::Recv { conn, most, into, tag } => {
                let (id, connection) = match self.connection(conn) {
                    Ok(it) => it,
                    Err(error) => {
                        self.ready.push(Completion { tag, done: Done::unread(into, error) });
                        return Ok(());
                    }
                };
                if connection.receiving || !connection.recvs.is_empty() {
                    // alloc: a receive behind one in flight; the queue's room is kept for the
                    // connection's life.
                    connection.recvs.push_back((tag, most, into));
                    return Ok(());
                }
                if let Some(request) = self.recv(id, tag, most, into) {
                    self.put(request);
                }
                Ok(())
            }
            Effect::Send { conn, bytes, tag } => {
                let (id, connection) = match self.connection(conn) {
                    Ok(it) => it,
                    Err(error) => {
                        self.ready.push(Completion { tag, done: Done::unsent(bytes, error) });
                        return Ok(());
                    }
                };
                if connection.sending || !connection.sends.is_empty() {
                    // alloc: as for a receive.
                    connection.sends.push_back((tag, bytes));
                    return Ok(());
                }
                if let Some(request) = self.send(id, tag, bytes) {
                    self.put(request);
                }
                Ok(())
            }
            Effect::Hangup { conn, tag } => self.hangup(conn, tag),
            // Not yet: `CreateMemoryResourceNotification` is the source to wait on here. Until
            // then it ends at once, naming why, and the daemon runs without it.
            Effect::Pressure { .. } => Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "the IOCP driver watches no memory pressure yet \
                 (CreateMemoryResourceNotification is not waited on)",
            )),
            Effect::Kill { .. } | Effect::Unwatch { .. } | Effect::Unlisten { .. } => {
                Err(io::Error::other("control effect passed to IOCP start"))
            }
        }
    }

    /// `len` bytes at `at` of `file`, through its kept handle. A whole file is read on the
    /// threads instead ([`files::read_whole`]): its open is most of its cost and has no
    /// overlapped form, and a handle kept by its name would read a file replaced by another
    /// process's rename as it was.
    fn read(&mut self, file: &FileName, at: u64, len: usize, tag: Tag) -> io::Result<()> {
        if !crate::valid_positional_span(at, len) {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "read exceeds i64 offsets"));
        }
        let (id, raw) = self.cached(file, files::Access::Read)?;
        if len == 0 {
            release(&mut self.files, id);
            self.ready.push(Completion { tag, done: Done::Read(Vec::new()) }); // alloc: none, an empty `Vec`.
            return Ok(());
        }
        // alloc: the bytes read, `Done::Read`'s payload, which the kernel writes in place.
        let mut bytes = Vec::new();
        if let Err(error) = bytes.try_reserve_exact(len) {
            release(&mut self.files, id);
            return Err(io::Error::other(error));
        }
        let request = self.request(tag, Op::Read { file: id, raw, bytes, at, want: len });
        self.put(request);
        Ok(())
    }

    fn spawn(&mut self, command: Box<Command>, tag: Tag) -> io::Result<()> {
        if self.spawning.contains_key(&tag) {
            // alloc: an error path.
            return Err(io::Error::other(format!("a process runs as {tag:?} already")));
        }
        let stdout_buffer = self.buffers.take()?;
        let stderr_buffer = match self.buffers.take() {
            Ok(buffer) => buffer,
            Err(error) => {
                self.buffers.give(stdout_buffer);
                return Err(error);
            }
        };
        let buffers = [stdout_buffer, stderr_buffer];
        // With a warm launcher every sandboxed spawn is handed to it, never confined here.
        let started = match (&self.warm, &command.sandbox) {
            (Some(_), Sandbox::On { .. }) => self.hand_spawn(command, tag, buffers),
            (None, Sandbox::On { .. }) | (Some(_), Sandbox::Off) | (None, Sandbox::Off) => {
                self.start_spawn(command, tag, buffers)
            }
        };
        if started.is_err() {
            self.buffers.give(stdout_buffer);
            self.buffers.give(stderr_buffer);
        }
        started
    }

    /// A spawn's entry: its process (none of a handed run) and job, its output not yet read.
    fn spawned(
        &mut self,
        tag: Tag,
        process: Option<OwnedHandle>,
        job: OwnedHandle,
        finish: process::Finish,
    ) -> SpawnId {
        self.spawns.insert(Spawned {
            tag,
            process,
            job,
            waiting: None,
            // alloc: none until output comes, `Exit`'s payload.
            out: Vec::new(),
            err: Vec::new(), // alloc: as above.
            outputs: 2,
            exited: false,
            answered: None,
            reads: [None, None],
            input: None,
            failed: None,
            finish,
        })
    }

    /// The process of `command` started and followed, its standard output and error read into
    /// `buffers` (theirs from here, unless it fails).
    fn start_spawn(
        &mut self,
        command: Box<Command>,
        tag: Tag,
        buffers: [Buffer; 2],
    ) -> io::Result<()> {
        let started = process::start(&mut self.dirs, command, self.confine.as_ref())?;
        let process::Started { process, thread, job, stdin, stdout, stderr, mut finish } = started;
        let port = &self.port;
        let associated = [Some(&stdout), Some(&stderr), stdin.as_ref()]
            .into_iter()
            .flatten()
            .try_for_each(|pipe| port.associate(handle_of(pipe)));
        if let Err(error) = associated {
            drop((stdin, stdout, stderr));
            abandon(Some(&process), &job, &mut finish, &mut self.dirs);
            return Err(error);
        }
        // The input the request writing it owns, as the kernel reads it until its completion.
        let input = core::mem::take(&mut finish.command.stdin);
        let spawn = self.spawned(tag, Some(process), job, finish);
        let spawned = self.spawns.get_mut(spawn)
            .ok_or_else(|| io::Error::other("missing new spawn"))?;
        let followed = process::follow(&spawned.job, &self.port, spawn.to_bits())
            .and_then(|()| {
                let process = spawned.process.as_ref()
                    .ok_or_else(|| io::Error::other("missing started process"))?;
                process::Waiting::new(process, &self.port, KEY_EXIT, spawn.to_bits())
            });
        let resumed = followed.and_then(|waiting| {
            spawned.waiting = Some(waiting);
            process::resume(thread, &spawned.job)
        });
        if let Err(error) = resumed {
            let Some(mut spawned) = self.end_wait(spawn) else { return Err(error) };
            abandon(spawned.process.as_ref(), &spawned.job, &mut spawned.finish, &mut self.dirs);
            return Err(error);
        }
        self.spawning.insert(tag, spawn);
        self.move_output(spawn, tag, [stdout, stderr], buffers, stdin, input);
        Ok(())
    }

    /// The requests that read the output of `spawn` into `buffers` and write its input.
    fn move_output(
        &mut self,
        spawn: SpawnId,
        tag: Tag,
        pipes: [OwnedHandle; 2],
        buffers: [Buffer; 2],
        stdin: Option<OwnedHandle>,
        input: Vec<u8>,
    ) {
        for (at, (pipe, buffer)) in pipes.into_iter().zip(buffers).enumerate() {
            let request = self.request(tag, Op::Output { spawn, err: at == 1, pipe, buffer });
            if let Some(spawned) = self.spawns.get_mut(spawn) {
                let [stdout, stderr] = &mut spawned.reads;
                let slot = if at == 1 { stderr } else { stdout };
                *slot = Some(request);
            }
            self.put(request);
        }
        if let Some(pipe) = stdin {
            let request = self.request(tag, Op::Input { spawn, pipe, bytes: input, put: 0 });
            if let Some(spawned) = self.spawns.get_mut(spawn) {
                spawned.input = Some(request);
            }
            self.put(request);
        }
    }

    /// The run of `command` handed to the warm launcher, started first if none runs: its job
    /// and pipes made and followed as a started process's are, its handles given the launcher,
    /// and its frame queued. Its end is its answer.
    fn hand_spawn(
        &mut self,
        command: Box<Command>,
        tag: Tag,
        buffers: [Buffer; 2],
    ) -> io::Result<()> {
        let launcher = match self.launcher() {
            Ok(launcher) => launcher,
            Err(error) => {
                let Some(warm) = self.warm.as_ref() else { return Err(error) };
                return Err(io::Error::new(
                    error.kind(),
                    // alloc: an error path.
                    format!(
                        "{}: starting the sandbox's warm launcher {}: {error}",
                        command.program.display(),
                        warm.program.display()
                    ),
                ));
            }
        };
        let confine = self.confine.as_ref().ok_or_else(|| io::Error::other("missing launcher confinement"))?;
        let program = &self.warm.as_ref()
            .ok_or_else(|| io::Error::other("missing warm launcher configuration"))?.program;
        let process = &self.warms.get(launcher).ok_or_else(|| io::Error::other("missing started launcher"))?.process;
        self.run = self.run.checked_add(1).ok_or_else(|| io::Error::other("run IDs exhausted"))?;
        let handing = warm::hand(&mut self.dirs, command, confine, process, program, self.run)?;
        let warm::Handing { job, stdin, stdout, stderr, frame, remote, mut finish } = handing;
        let port = &self.port;
        let associated = [Some(&stdout), Some(&stderr), stdin.as_ref()]
            .into_iter()
            .flatten()
            .try_for_each(|pipe| port.associate(handle_of(pipe)));
        if let Err(error) = associated {
            drop(remote);
            abandon(None, &job, &mut finish, &mut self.dirs);
            return Err(error);
        }
        let input = core::mem::take(&mut finish.command.stdin);
        let spawn = self.spawned(tag, None, job, finish);
        let spawned = self.spawns.get(spawn).ok_or_else(|| io::Error::other("missing new spawn"))?;
        if let Err(error) = process::follow(&spawned.job, &self.port, spawn.to_bits()) {
            drop(remote);
            let Some(mut spawned) = self.spawns.remove(spawn) else { return Err(error) };
            abandon(None, &spawned.job, &mut spawned.finish, &mut self.dirs);
            return Err(error);
        }
        // Queued: the launcher may read the frame from here, so the handles it names are its own.
        let run = remote.handed.run;
        remote.keep();
        // alloc: none until more frames wait than `TAGGED`; the queue keeps its room.
        self.frames.push_back(frame);
        self.runs.insert(run, spawn);
        self.spawning.insert(tag, spawn);
        self.move_output(spawn, tag, [stdout, stderr], buffers, stdin, input);
        self.write_frames(launcher);
        Ok(())
    }

    /// The warm launcher runs are handed to: the one running, or, where it ended or is ending,
    /// a new one, its answers read and its end waited on. An error starts nothing and keeps
    /// nothing, and the next spawn tries again.
    fn launcher(&mut self) -> io::Result<WarmId> {
        if let Some(id) = self.warm_now {
            let running = self
                .warms
                .get(id)
                .map(|it| !it.exited && it.unanswered.is_none() && !warm::ended(&it.process));
            match running {
                Some(true) => return Ok(id),
                Some(false) => self.end_warm(id, None),
                None => self.warm_now = None,
            }
        }
        let confined = self.warm.as_ref().ok_or_else(|| io::Error::other("missing warm launcher configuration"))?;
        let warm::Launched { process, pid, control, answers } =
            warm::launch(confined, process::serial())?;
        self.port.associate(handle_of(&control))?;
        self.port.associate(handle_of(&answers))?;
        let buffer = self.buffers.take()?;
        let id = self.warms.insert(Warm {
            process,
            pid,
            waiting: None,
            control: Some(control),
            writing: None,
            answers: None,
            cut: warm::Cut::default(),
            exited: false,
            unanswered: None,
        });
        let Some(warm) = self.warms.get_mut(id) else {
            self.buffers.give(buffer);
            return Err(io::Error::other("missing new launcher"));
        };
        match process::Waiting::new(&warm.process, &self.port, KEY_WARM, id.to_bits()) {
            Ok(waiting) => warm.waiting = Some(waiting),
            Err(error) => {
                // Its input closes with it: it exits.
                self.warms.remove(id);
                self.buffers.give(buffer);
                return Err(error);
            }
        }
        let request = self.request(LAUNCHER, Op::Answers { warm: id, pipe: answers, buffer });
        let Some(warm) = self.warms.get_mut(id) else {
            self.requests.remove(request);
            self.buffers.give(buffer);
            return Err(io::Error::other("launcher disappeared before reading answers"));
        };
        warm.answers = Some(request);
        self.warm_now = Some(id);
        self.put(request);
        match self.warms.get(id).and_then(|it| it.unanswered.as_ref()) {
            None => Ok(id),
            Some(error) => {
                // alloc: an error path.
                let error = io::Error::new(error.kind(), format!("reading its answers: {error}"));
                self.end_warm(id, None);
                Err(error)
            }
        }
    }

    /// The next frame queued written to the launcher `id`, where none is being written.
    fn write_frames(&mut self, id: WarmId) {
        let Some(warm) = self.warms.get_mut(id) else { return };
        if warm.writing.is_some() || warm.unanswered.is_some() {
            return;
        }
        let Some(pipe) = warm.control.take() else { return };
        let Some(frame) = self.frames.pop_front() else {
            warm.control = Some(pipe);
            return;
        };
        let request = self.request(LAUNCHER, Op::Frames { warm: id, pipe, frame, put: 0 });
        let Some(warm) = self.warms.get_mut(id) else {
            self.requests.remove(request);
            return;
        };
        warm.writing = Some(request);
        self.put(request);
    }

    /// What the launcher `id` answered, `bytes` of its answers pipe: each whole answer ends its
    /// run. An answer for a run not in flight is the launcher's fault, which the error says.
    fn answered(&mut self, id: WarmId, mut bytes: &[u8]) -> io::Result<()> {
        loop {
            let Some(warm) = self.warms.get_mut(id) else { return Ok(()) };
            let Some(answer) = warm.cut.next(&mut bytes) else { return Ok(()) };
            let Some(spawn) = self.runs.remove(&answer.run) else {
                // alloc: an error path.
                return Err(io::Error::other(format!(
                    "it answered run {}, which is not in flight in it",
                    answer.run
                )));
            };
            if let Some(spawned) = self.spawns.get_mut(spawn) {
                spawned.exited = true;
                spawned.answered = Some(answer.code);
            }
            self.finish_spawn(spawn);
        }
    }

    /// The answers of the launcher `id` ended, as `why` says: it takes no more runs, its input
    /// is closed (so one still running stops), and it ends once its process has.
    fn unanswered(&mut self, id: WarmId, why: io::Error) {
        let Some(warm) = self.warms.get_mut(id) else { return };
        warm.answers = None;
        warm.unanswered = Some(why);
        drop(warm.control.take());
        if let Some(request) = warm.writing.and_then(|request| self.requests.get(request)) {
            request.cancel();
        }
        if warm.exited {
            self.end_warm(id, None);
        }
    }

    /// The launcher `id` let go: its wait unregistered, its pipes and process closed (what of
    /// its pipes a request is on closes as the request ends), frames not yet written dropped.
    /// Every run in flight in it fails, naming it and how it ended (`fault`, or its exit code),
    /// its job ended and its run directory removed. The next sandboxed spawn starts another.
    fn end_warm(&mut self, id: WarmId, fault: Option<io::Error>) {
        let Some(warm) = self.warms.get_mut(id) else { return };
        drop(warm.waiting.take());
        let Some(warm) = self.warms.remove(id) else { return };
        if self.warm_now == Some(id) {
            self.warm_now = None;
        }
        self.frames.clear();
        for request in [warm.writing, warm.answers].into_iter().flatten() {
            if let Some(request) = self.requests.get(request) {
                request.cancel();
            }
        }
        if self.runs.is_empty() {
            return;
        }
        let how = match (&fault, warm::ended(&warm.process)) {
            // alloc: an error path, once per launcher that ends.
            (Some(fault), _) => format!("({fault})"),
            (None, true) => match process::code(&warm.process) {
                // alloc: as above.
                Ok(code) => format!("with code {code}"),
                Err(error) => format!("({error})"), // alloc: as above.
            },
            (None, false) => match &warm.unanswered {
                // alloc: as above.
                Some(why) => format!("({why})"),
                None => "(it was let go)".to_owned(), // alloc: as above.
            },
        };
        let program = self.warm.as_ref().map_or(Path::new("<unknown>"), |it| it.program.as_path());
        // alloc: as above.
        let why = format!(
            "the sandbox's warm launcher {} (process {}) ended {how} before the run did",
            program.display(),
            warm.pid
        );
        drop(warm);
        let mut failing = core::mem::take(&mut self.failing);
        failing.extend(self.runs.drain().map(|(_, spawn)| spawn));
        failing.sort_unstable_by_key(|spawn| spawn.to_bits());
        for &spawn in &failing {
            let Some(spawned) = self.spawns.get_mut(spawn) else { continue };
            // The launcher may hold the job open: what of it runs is ended, not left to the close.
            process::terminate(&spawned.job, process::KILLED);
            spawned.exited = true;
            // clone: an error path, the message of each run the launcher took with it.
            spawned.failed.get_or_insert_with(|| io::Error::other(why.clone()));
            for read in spawned.reads.into_iter().flatten() {
                if let Some(request) = self.requests.get(read) {
                    request.cancel();
                }
            }
        }
        for &spawn in &failing {
            self.finish_spawn(spawn);
        }
        failing.clear();
        self.failing = failing;
    }

    /// Unregister the process wait before releasing the spawn's slot.
    fn end_wait(&mut self, id: SpawnId) -> Option<Spawned> {
        drop(self.spawns.get_mut(id)?.waiting.take());
        self.spawns.remove(id)
    }

    /// Ends the spawn `id` once it has exited and its output has ended.
    fn finish_spawn(&mut self, id: SpawnId) {
        match self.spawns.get(id) {
            Some(it) if it.exited && it.outputs == 0 => {}
            Some(_) | None => return,
        }
        let Some(spawned) = self.end_wait(id) else { return };
        // What it did not read of its input is not written.
        if let Some(request) = spawned.input.and_then(|request| self.requests.get(request)) {
            request.cancel();
        }
        let Spawned { tag, process, job, out, err, answered, failed, mut finish, .. } = spawned;
        self.spawning.remove(&tag);
        let code = match (&process, answered) {
            (Some(process), _) => process::code(process),
            (None, Some(code)) => Ok(code),
            // A handed run with no answer ended with its launcher, which `failed` says.
            (None, None) => Err(io::ErrorKind::BrokenPipe.into()),
        };
        let ended = finish.exited(code, &job, out, err);
        if let Some(dir) = finish.scratch.take() {
            self.dirs.remove(dir);
        }
        // Closing the job kills whatever of it is left (`KILL_ON_JOB_CLOSE`).
        drop(job);
        let done = match (failed, ended) {
            // alloc: `Done::Exited`'s payload.
            (None, Ok(exit)) => Done::Exited(Box::new(exit)),
            (Some(error), _) | (None, Err(error)) => {
                // alloc: an error path.
                Done::Failed(IoError(format!("{}: {error}", finish.program().display())))
            }
        };
        self.ready.push(Completion { tag, done });
    }

    fn listen(&mut self, at: Address, tag: Tag) -> io::Result<()> {
        if self.listens.contains_key(&tag) {
            // alloc: an error path.
            return Err(io::Error::other(format!("something listens as {tag:?} already")));
        }
        // alloc: an error path.
        let context = |error: io::Error| {
            io::Error::new(error.kind(), format!("listening at {at:?}: {error}"))
        };
        let listener = net::listen(&self.root, &at).map_err(context)?;
        self.port.associate(net::raw(&listener.socket).as_handle()).map_err(context)?;
        let request = self.request(tag, Op::Accept(net::Accepting::new(listener)));
        self.listens.insert(tag, request);
        self.put(request);
        Ok(())
    }

    fn connect(&mut self, at: Address, tag: Tag) -> io::Result<()> {
        if let Address::Unix(_) = at {
            self.to_threads(Work::Connect { tag, at });
            return Ok(());
        }
        // alloc: an error path.
        let context = |at: &Address, error: io::Error| {
            io::Error::new(error.kind(), format!("connecting to {at:?}: {error}"))
        };
        let connecting =
            net::Connecting::new(&self.root, &at).map_err(|error| context(&at, error))?;
        let id = self.request(tag, Op::Connect { connecting, at });
        let port = &self.port;
        let Some(Request { head, op: Op::Connect { connecting, at }, .. }) =
            self.requests.get_mut(id)
        else {
            self.requests.remove(id);
            return Err(io::Error::other("missing new connect request"));
        };
        let associate = |socket: &OwnedSocket| port.associate(net::raw(socket).as_handle());
        // SAFETY: the head of the request just made, and the `Connecting` in its entry, kept in
        // place until the connect's completion is taken; on an error none comes, and the request
        // is let go below.
        if let Err(error) = unsafe { connecting.start(associate, head.reset(0)) } {
            let error = context(at, error);
            // Refused before it was asked for: no completion comes.
            self.requests.remove(id);
            return Err(error);
        }
        Ok(())
    }

    /// A connect's end: `made`, its socket on the port, or why not.
    fn connected(&mut self, tag: Tag, at: &Address, made: io::Result<OwnedSocket>) {
        match made {
            Ok(socket) => {
                let conn = adopt(&mut self.conns, socket);
                self.ready.push(Completion { tag, done: Done::Connected { conn } });
            }
            Err(error) => self.fail(tag, format_args!("connecting to {at:?}: {error}")),
        }
    }

    fn connection(&mut self, conn: Conn) -> io::Result<(ConnId, &mut Connection)> {
        let id = ConnId::from_bits(conn.0);
        match self.conns.get_mut(id) {
            Some(connection) if !connection.hung_up => Ok((id, connection)),
            Some(_) | None => Err(no_connection(conn)),
        }
    }

    /// A receive of up to `most` bytes (at most [`RECV_MOST`]) on `id`, which has none in
    /// flight, appended to `into`.
    fn recv(&mut self, id: ConnId, tag: Tag, most: usize, mut into: Vec<u8>) -> Option<Id> {
        let Some(connection) = self.conns.get_mut(id) else {
            let done = Done::unread(into, no_connection(Conn(id.to_bits())));
            self.ready.push(Completion { tag, done });
            return None;
        };
        let socket = net::raw(&connection.socket);
        let most = most.min(RECV_MOST);
        // alloc: none once `into` has room for `most` more, as a buffer handed back has.
        if let Err(error) = into.try_reserve(most) {
            self.ready.push(Completion { tag, done: Done::unread(into, error) });
            return None;
        }
        connection.receiving = true;
        let op = Op::Recv { conn: id, socket, bytes: into, most, flags: UnsafeCell::new(0) };
        Some(self.request(tag, op))
    }

    /// A send of `bytes` on `id`, which has none in flight; a send of none is sent at once.
    fn send(&mut self, id: ConnId, tag: Tag, bytes: Vec<u8>) -> Option<Id> {
        if bytes.is_empty() {
            self.ready.push(Completion { tag, done: Done::Sent(bytes) });
            return None;
        }
        let Some(connection) = self.conns.get_mut(id) else {
            let done = Done::unsent(bytes, no_connection(Conn(id.to_bits())));
            self.ready.push(Completion { tag, done });
            return None;
        };
        connection.sending = true;
        let socket = net::raw(&connection.socket);
        Some(self.request(tag, Op::Send { conn: id, socket, bytes, put: 0 }))
    }

    /// The next receive asked of `id` asked for, now none is in flight; or, hung up, closed.
    fn serve_recvs(&mut self, id: ConnId) -> Option<Id> {
        loop {
            let connection = self.conns.get_mut(id)?;
            if connection.hung_up {
                self.close_if_idle(id);
                return None;
            }
            let (tag, most, into) = connection.recvs.pop_front()?;
            if let Some(request) = self.recv(id, tag, most, into) {
                return Some(request);
            }
        }
    }

    /// As [`Iocp::serve_recvs`], of sends.
    fn serve_sends(&mut self, id: ConnId) -> Option<Id> {
        loop {
            let connection = self.conns.get_mut(id)?;
            if connection.hung_up {
                self.close_if_idle(id);
                return None;
            }
            let (tag, bytes) = connection.sends.pop_front()?;
            if let Some(request) = self.send(id, tag, bytes) {
                return Some(request);
            }
        }
    }

    /// The connection `id` closed if it is hung up and nothing is in flight on it.
    fn close_if_idle(&mut self, id: ConnId) {
        if self.conns.get(id).is_some_and(|it| it.hung_up && !it.receiving && !it.sending) {
            self.conns.remove(id);
        }
    }

    fn hangup(&mut self, conn: Conn, tag: Tag) -> io::Result<()> {
        let id = ConnId::from_bits(conn.0);
        let Some(connection) = self.conns.get_mut(id).filter(|it| !it.hung_up) else {
            return Err(no_connection(conn));
        };
        connection.hung_up = true;
        let shut = net::hang_up(&connection.socket);
        // What is in flight on it ends now: a receive as empty, a send as failed (`ended`).
        // SAFETY: an open socket; no `OVERLAPPED` names every request on it.
        unsafe { CancelIoEx(net::raw(&connection.socket).as_handle(), core::ptr::null()) };
        for (recv, _, into) in connection.recvs.drain(..) {
            self.ready.push(Completion { tag: recv, done: Done::Read(into) });
        }
        for (send, bytes) in connection.sends.drain(..) {
            let done =
                Done::unsent(bytes, format_args!("{conn:?} hung up before all of it was sent"));
            self.ready.push(Completion { tag: send, done });
        }
        self.close_if_idle(id);
        shut?;
        self.ready.push(Completion { tag, done: Done::HungUp });
        Ok(())
    }

    /// Finish one step and return the next request to issue, if any.
    fn ended(&mut self, id: Id, result: io::Result<u32>) -> Option<Id> {
        let request = self.requests.get_mut(id)?;
        if matches!(request.op, Op::Connect { .. } | Op::Journal(_)) {
            let request = self.requests.remove(id)?;
            let tag = request.tag;
            match request.op {
                Op::Connect { connecting, at } => {
                    let made = result.and_then(|_| connecting.take());
                    self.connected(tag, &at, made);
                }
                Op::Journal(journal) => self.journal_read(tag, journal, result),
                Op::Read { .. } | Op::Write { .. } | Op::Watch(_) | Op::Output { .. }
                | Op::Input { .. } | Op::Frames { .. } | Op::Answers { .. }
                | Op::Accept(_) | Op::Recv { .. } | Op::Send { .. } => self.fail(tag, "unexpected IOCP completion type"),
            }
            return None;
        }
        let tag = request.tag;
        let result = result.map(|got| got.to_usize());
        let code = result.as_ref().err().and_then(io::Error::raw_os_error)
            .map(|it| u32::from_ne_bytes(it.to_ne_bytes()));
        let after = 'step: {
            match &mut request.op {
                Op::Read { bytes, want, .. } => {
                    let got = match result {
                        Ok(got) => got,
                        Err(_) if code == Some(ERROR_HANDLE_EOF) => 0,
                        Err(error) => {
                            self.ready.push(failed(tag, error));
                            break 'step After::Over(Then::Nothing);
                        }
                    };
                    let filled = bytes.len() + got.min(want.saturating_sub(bytes.len()));
                    // SAFETY: the read's completion was taken, or its call ended it at once
                    // (`Request::ask`): the kernel wrote `got` bytes from
                    // the start of the spare room it was given (at most `want` less what was
                    // there), and writes them no more.
                    unsafe { bytes.set_len(filled) };
                    if got > 0 && filled < *want {
                        break 'step After::Again;
                    }
                    let bytes = core::mem::take(bytes);
                    self.ready.push(Completion { tag, done: Done::Read(bytes) });
                    After::Over(Then::Nothing)
                }
                Op::Write { bytes, at, put, .. } => {
                    let done = match result {
                        Ok(0) if *put < bytes.len() => {
                            Done::Failed(IoError("the file took no more bytes".into()))
                        }
                        Ok(got) => {
                            *put += got;
                            if *put < bytes.len() {
                                break 'step After::Again;
                            }
                            match at {
                                Some(_) => Done::Written,
                                None => Done::Appended,
                            }
                        }
                        // alloc: an error path.
                        Err(error) => Done::Failed(IoError(error.to_string())),
                    };
                    self.ready.push(Completion { tag, done });
                    After::Over(Then::Nothing)
                }
                Op::Watch(watching) => {
                    let stopping = watching.stopping;
                    match result {
                        Ok(got) => {
                            // A buffer of nothing while stopping is the cancel, not a loss.
                            if !(stopping && got == 0) {
                                let changed =
                                    watching.take(got, &mut self.paths, &mut self.scratch);
                                self.ready.push(Completion { tag, done: changed });
                            }
                            if !stopping {
                                break 'step After::Again;
                            }
                        }
                        Err(_) if code == Some(ERROR_NOTIFY_ENUM_DIR) && !stopping => {
                            self.ready.push(Completion {
                                tag,
                                done: Done::Changed { files: Vec::new(), lost: true },
                            }); // alloc: none, an empty `Vec`.
                            break 'step After::Again;
                        }
                        Err(_) if stopping => {}
                        Err(error) => {
                            self.watches.remove(&tag);
                            self.ready.push(failed(tag, format_args!("watching: {error}")));
                            break 'step After::Over(Then::Nothing);
                        }
                    }
                    self.watches.remove(&tag);
                    self.ready.push(Completion { tag, done: Done::Unwatched });
                    After::Over(Then::Nothing)
                }
                Op::Output { spawn, err, buffer, .. } => {
                    let spawn = *spawn;
                    let Some(spawned) = self.spawns.get_mut(spawn) else {
                        break 'step After::Over(Then::Nothing);
                    };
                    match result {
                        Ok(got) => {
                            // SAFETY: the read's completion was taken, so the kernel writes the
                            // buffer no more; it wrote `got` bytes of it.
                            let read = unsafe {
                                core::slice::from_raw_parts(buffer.ptr(), got.min(BUFFER))
                            };
                            let into = if *err { &mut spawned.err } else { &mut spawned.out };
                            // alloc: the process's output, `Exit`'s payload, grown as it comes.
                            into.extend_from_slice(read);
                            break 'step After::Again;
                        }
                        // The last writer closed it: the end of the output.
                        Err(_) if code == Some(ERROR_BROKEN_PIPE) => {}
                        Err(error) => {
                            process::terminate(&spawned.job, process::KILLED);
                            spawned.failed.get_or_insert(error);
                        }
                    }
                    spawned.outputs -= 1;
                    After::Over(Then::Spawn(spawn))
                }
                Op::Input { spawn, bytes, put, .. } => {
                    let Some(spawned) = self.spawns.get_mut(*spawn) else {
                        break 'step After::Over(Then::Nothing);
                    };
                    match result {
                        Ok(got) => {
                            *put += got;
                            if got > 0 && *put < bytes.len() {
                                break 'step After::Again;
                            }
                        }
                        // It stopped reading: what is left of its input is not wanted.
                        Err(_)
                            if matches!(
                                code,
                                Some(ERROR_BROKEN_PIPE | ERROR_NO_DATA | ERROR_OPERATION_ABORTED)
                            ) => {}
                        Err(error) => {
                            process::terminate(&spawned.job, process::KILLED);
                            spawned.failed.get_or_insert(error);
                        }
                    }
                    // Closed with the request: the end of its input.
                    spawned.input = None;
                    After::Over(Then::Nothing)
                }
                Op::Frames { warm, frame, put, .. } => {
                    let warm = *warm;
                    // Of a launcher let go, or ending (the write cancelled as its answers ended):
                    // its pipe closes with the request.
                    if !self.warms.get(warm).is_some_and(|it| it.unanswered.is_none()) {
                        break 'step After::Over(Then::Nothing);
                    }
                    match result {
                        Ok(got) if got > 0 => {
                            *put += got;
                            if *put < frame.bytes().len() {
                                break 'step After::Again;
                            }
                            match self.frames.pop_front() {
                                Some(next) => {
                                    *frame = next;
                                    *put = 0;
                                    After::Again
                                }
                                // The pipe given back to the launcher until the next frame.
                                None => After::Over(Then::Nothing),
                            }
                        }
                        // alloc: an error path.
                        Ok(_) => After::Over(Then::Unwarm(
                            warm,
                            io::Error::other("its input took no more of a frame"),
                        )),
                        Err(error) => {
                            // alloc: an error path.
                            let error = io::Error::new(
                                error.kind(),
                                format!("writing a frame to its input: {error}"),
                            );
                            After::Over(Then::Unwarm(warm, error))
                        }
                    }
                }
                Op::Answers { warm, buffer, .. } => {
                    let warm = *warm;
                    if !self.warms.contains(warm) {
                        break 'step After::Over(Then::Nothing);
                    }
                    match result {
                        Ok(got) => After::Answers {
                            warm,
                            buffer: *buffer,
                            got: got.min(BUFFER),
                        },
                        // End of file (`ERROR_BROKEN_PIPE`) or an error: no more answers come.
                        Err(error) => After::Over(Then::Unanswered(warm, error)),
                    }
                }
                Op::Accept(accepting) => {
                    if accepting.stopping {
                        // A connection accepted as it was asked to stop closes with it.
                        self.listens.remove(&tag);
                        self.ready.push(Completion { tag, done: Done::Unlistened });
                        break 'step After::Over(Then::Nothing);
                    }
                    match result {
                        Ok(_) => {
                            let port = &self.port;
                            let taken = accepting.take().and_then(|socket| {
                                port.associate(net::raw(&socket).as_handle())?;
                                Ok(socket)
                            });
                            match taken {
                                Ok(socket) => {
                                    let conn = adopt(&mut self.conns, socket);
                                    self.ready
                                        .push(Completion { tag, done: Done::Accepted { conn } });
                                }
                                Err(error) => {
                                    self.listens.remove(&tag);
                                    self.ready.push(failed(
                                        tag,
                                        format_args!("accepting a connection: {error}"),
                                    ));
                                    break 'step After::Over(Then::Nothing);
                                }
                            }
                        }
                        // The peer went before it was accepted.
                        Err(_)
                            if matches!(
                                code,
                                Some(ERROR_NETNAME_DELETED | ERROR_CONNECTION_ABORTED)
                            ) || code == Some(u32::from_ne_bytes(WSAECONNRESET.to_ne_bytes())) => {}
                        Err(error) => {
                            self.listens.remove(&tag);
                            self.ready
                                .push(failed(tag, format_args!("accepting a connection: {error}")));
                            break 'step After::Over(Then::Nothing);
                        }
                    }
                    After::Again
                }
                Op::Connect { .. } | Op::Journal(_) => {
                    self.ready.push(failed(tag, "unexpected IOCP completion type"));
                    After::Over(Then::Nothing)
                },
                Op::Recv { conn, bytes, most, .. } => {
                    let done = match result {
                        Ok(got) => {
                            // SAFETY: the receive's completion was taken: the kernel wrote `got`
                            // bytes, at most `most`, from the start of the room it was given,
                            // `most` bytes of the spare room after the `Vec`'s length (reserved
                            // by `Iocp::recv`), and writes them no more.
                            unsafe { bytes.set_len(bytes.len() + got.min(*most)) };
                            Done::Read(core::mem::take(bytes))
                        }
                        // Hung up, here or by the peer: no more bytes.
                        Err(_)
                            if matches!(
                                code,
                                Some(
                                    ERROR_OPERATION_ABORTED
                                        | ERROR_NETNAME_DELETED
                                        | ERROR_CONNECTION_ABORTED
                                )
                            ) || code == Some(u32::from_ne_bytes(WSAECONNRESET.to_ne_bytes())) =>
                        {
                            Done::Read(core::mem::take(bytes))
                        }
                        Err(error) => Done::unread(core::mem::take(bytes), error),
                    };
                    self.ready.push(Completion { tag, done });
                    if let Some(connection) = self.conns.get_mut(*conn) {
                        connection.receiving = false;
                    }
                    After::Over(Then::Recv(*conn))
                }
                Op::Send { conn, bytes, put, .. } => {
                    let conn = *conn;
                    let shown = Conn(conn.to_bits());
                    let open = self.conns.get(conn).is_some_and(|it| !it.hung_up);
                    let done = match result {
                        Ok(got) => {
                            *put += got;
                            if got > 0 && *put < bytes.len() && open {
                                break 'step After::Again;
                            }
                            match *put == bytes.len() {
                                true => {
                                    bytes.clear();
                                    Done::Sent(core::mem::take(bytes))
                                }
                                false => Done::unsent(
                                    core::mem::take(bytes),
                                    format_args!("{shown:?} took no more bytes"),
                                ),
                            }
                        }
                        Err(_) if code == Some(ERROR_OPERATION_ABORTED) => Done::unsent(
                            core::mem::take(bytes),
                            format_args!("{shown:?} hung up before all of it was sent"),
                        ),
                        Err(error) => Done::unsent(core::mem::take(bytes), error),
                    };
                    self.ready.push(Completion { tag, done });
                    if let Some(connection) = self.conns.get_mut(conn) {
                        connection.sending = false;
                    }
                    After::Over(Then::Send(conn))
                }
            }
        };
        let then = match after {
            After::Again => return Some(id),
            After::Answers { warm, buffer, got } => {
                // SAFETY: the read's completion was taken, so the kernel writes the buffer no
                // more until the read is asked for again, after the bytes are taken; it wrote
                // `got` of them. The buffer is the request's, which stays in the slab.
                let read = unsafe { core::slice::from_raw_parts(buffer.ptr(), got) };
                match self.answered(warm, read) {
                    Ok(()) => return Some(id),
                    Err(fault) => Then::Unwarm(warm, fault),
                }
            }
            After::Over(then) => then,
        };
        if let Some(request) = self.requests.remove(id) {
            self.let_go(request);
        }
        match then {
            Then::Nothing => {}
            Then::Spawn(spawn) => self.finish_spawn(spawn),
            Then::Recv(conn) => return self.serve_recvs(conn),
            Then::Send(conn) => return self.serve_sends(conn),
            Then::Unwarm(warm, fault) => self.end_warm(warm, Some(fault)),
            Then::Unanswered(warm, why) => self.unanswered(warm, why),
        }
        None
    }

    /// What an ended request held of the driver's given back.
    fn let_go(&mut self, request: Request) {
        match request.op {
            Op::Read { file, .. } | Op::Write { file, .. } => release(&mut self.files, file),
            Op::Watch(watching) => self.buffers.give(watching.buffer),
            Op::Output { buffer, .. } => self.buffers.give(buffer),
            Op::Answers { warm, buffer, .. } => {
                self.buffers.give(buffer);
                if let Some(warm) = self.warms.get_mut(warm) {
                    warm.answers = None;
                }
            }
            // Its pipe is the launcher's again between frames, unless it is ending.
            Op::Frames { warm, pipe, .. } => {
                if let Some(warm) = self.warms.get_mut(warm) {
                    warm.writing = None;
                    if warm.unanswered.is_none() {
                        warm.control = Some(pipe);
                    }
                }
            }
            Op::Journal(_) | Op::Input { .. } | Op::Accept(_) | Op::Connect { .. }
            | Op::Recv { .. } | Op::Send { .. } => {}
        }
    }

    /// The request a [`KEY_IO`] packet is the completion of; `None` where it names one that
    /// has ended (its slot free, or another's since).
    fn owner(&self, entry: &OVERLAPPED_ENTRY) -> Option<Id> {
        // SAFETY: a `KEY_IO` packet hands back a head's `OVERLAPPED`: only handles `associate`d
        // with this port post that key, each request passes its head's, and safe `post`
        // refuses the key (a test's `post_head` is unsafe). The head is a request's, in the
        // slab, whose memory stays mapped while the driver lives (`requests`, leaked in `drop`
        // while any is in flight), or a test's own. What is read is then checked: the handle's
        // generation by `get`, and the address against the live request's head, so a late
        // packet of a reused slot is counted stale, never taken for the new request.
        let id = Id::from_bits(unsafe { Head::id_of(entry.lpOverlapped) });
        let request = self.requests.get(id)?;
        (request.head.overlapped().cast_const() == entry.lpOverlapped.cast_const()).then_some(id)
    }

    /// Takes what the port has, waiting until `until` (forever for `None`) for the first,
    /// and acts on it.
    fn wait(&mut self, until: Option<Deadline>) -> io::Result<()> {
        let clock = Monotonic::since(self.start);
        let got = self.port.take(&mut self.entries, until, &clock)?;
        for at in 0..got {
            let entry = self.entries.get(at).copied()
                .ok_or_else(|| io::Error::other("invalid IOCP entry count"))?;
            match entry.lpCompletionKey {
                KEY_IO => {
                    let Some(id) = self.owner(&entry) else {
                        self.stale = self.stale.saturating_add(1);
                        continue;
                    };
                    #[cfg(test)]
                    {
                        self.packets += 1;
                    }
                    let Some(request) = self.requests.get(id) else {
                        self.stale = self.stale.saturating_add(1);
                        continue;
                    };
                    let result = request
                        .head
                        .result()
                        .map_err(|code| io::Error::from_raw_os_error(i32::from_ne_bytes(code.to_ne_bytes())));
                    if let Some(next) = self.ended(id, result) {
                        self.put(next);
                    }
                }
                KEY_WAKE => {}
                KEY_EXTERNAL => {
                    // Clear before poll reads asked. A racing waker either
                    // published its request before this drain or posts anew.
                    if let Some(external) = self.external.get() {
                        external.queued.drain();
                    }
                }
                KEY_EXIT => {
                    let id = SpawnId::from_bits(crate::wide_len(entry.lpOverlapped.addr()));
                    let Some(spawned) = self.spawns.get_mut(id) else { continue };
                    spawned.exited = true;
                    self.finish_spawn(id);
                }
                // The warm launcher's process ended; one let go since is a stale handle. What it
                // answered before is read to the end of its answers, which ends it then.
                KEY_WARM => {
                    let id = WarmId::from_bits(crate::wide_len(entry.lpOverlapped.addr()));
                    let Some(warm) = self.warms.get_mut(id) else { continue };
                    warm.exited = true;
                    if warm.unanswered.is_some() {
                        self.end_warm(id, None);
                    }
                }
                key if key >= KEY_JOB => {
                    let Some(spawned) = self.spawns.get(SpawnId::from_bits(crate::wide_len(key))) else {
                        continue;
                    };
                    // Past its memory: the commit the job is refused is the backstop, and the
                    // kill makes it the end.
                    if entry.dwNumberOfBytesTransferred == JOB_OBJECT_MSG_JOB_MEMORY_LIMIT {
                        process::terminate(&spawned.job, process::OUT_OF_MEMORY);
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Every timer due fired, in the order they were due, and what the threads sent taken.
    fn gather(&mut self, out: &mut Vec<Completion>) {
        let ready = &mut self.ready;
        self.timers.advance(wheel::ticks(self.start.elapsed()), |_, tag| {
            ready.push(Completion { tag, done: Done::Fired });
        });
        // Cleared before the drain: a thread that finds it set after this sent before it, so
        // the drain sees what it sent (`Wake`, model-checked in `handoff`).
        self.handback.woken.drain();
        while let Ok(back) = self.back.try_recv() {
            self.at_threads -= 1;
            match back {
                Back::Done { completion, changed } => {
                    // A read or append can reopen the old file between submission and
                    // replacement. Unname it before exposing the change to the caller.
                    for name in changed.iter().flatten() {
                        self.forget(name);
                    }
                    self.ready.push(completion);
                }
                Back::Connected { tag, at, made } => {
                    let made = made.and_then(|socket| {
                        self.port.associate(net::raw(&socket).as_handle())?;
                        Ok(socket)
                    });
                    self.connected(tag, &at, made);
                }
                Back::Journal { tag, journal, taken } => self.journaled(tag, journal, taken),
                Back::Marked { journal, flush, mark } => self.marked(journal, flush, mark),
            }
        }
        while self.at_threads < WORK {
            let Some(work) = self.backlog.pop_front() else { break };
            self.send_work(work);
        }
        out.append(&mut self.ready);
    }

    /// A journal the threads handed back: its batch told, its flushes told what they may be,
    /// then its next read asked for (without waiting while a flush waits), or its end, or, asked
    /// to end meanwhile, its unwatch.
    fn journaled(&mut self, tag: Tag, journal: Option<Box<usn::Journal>>, taken: usn::Taken) {
        let Some(journaling) = self.journals.get_mut(&tag) else { return };
        let stopping = journaling.stopping;
        let mut opened = None;
        if let (Some(journal), None) = (&journal, &journaling.querier) {
            let querier = journal.querier();
            journaling.querier = Some(Arc::clone(&querier));
            // alloc: once per watch, as it opens.
            journaling.shown = journal.shown().to_owned();
            opened = Some((querier, core::mem::take(&mut journaling.unmarked)));
        }
        if let Some(batch) = taken.batch {
            self.ready.push(Completion { tag, done: Done::Journaled(batch) });
        }
        if let Some(why) = taken.end {
            self.unjournal(tag, &why);
            return self.fail(tag, why);
        }
        if stopping {
            self.unjournal(tag, "it was stopped");
            self.ready.push(Completion { tag, done: Done::Unwatched });
            return;
        }
        if let Some((querier, unmarked)) = opened {
            for flush in unmarked {
                self.to_threads(Work::Mark { journal: tag, flush, querier: Arc::clone(&querier) });
            }
        }
        let Some(journaling) = self.journals.get_mut(&tag) else { return };
        if let Some(read) = taken.read {
            journaling.barrier.read(read.told, read.stalled);
        }
        let hurry = journaling.barrier.hurried();
        self.decide(tag);
        let Some(mut journal) = journal else {
            let why = "journal worker returned neither a journal nor an end";
            self.unjournal(tag, why);
            return self.fail(tag, why);
        };
        journal.set_hurry(hurry);
        let request = self.request(tag, Op::Journal(journal));
        if let Some(journaling) = self.journals.get_mut(&tag) {
            journaling.request = Some(request);
        }
        self.put(request);
    }

    /// A read of the journal `tag` ended: its records to be named on the threads, or, asked to
    /// end, the journal let go. What it read as it was cancelled is after the last batch's
    /// cursor, so a watch from that cursor reads it again. A read cancelled so that a flush is
    /// told read nothing: it is asked again at once, without waiting.
    fn journal_read(&mut self, tag: Tag, mut journal: Box<usn::Journal>, result: io::Result<u32>) {
        let Some(journaling) = self.journals.get_mut(&tag) else { return };
        journaling.request = None;
        let hurried = core::mem::take(&mut journaling.hurrying);
        if journaling.stopping {
            drop(journal);
            self.unjournal(tag, "it was stopped");
            self.ready.push(Completion { tag, done: Done::Unwatched });
            return;
        }
        let code = result.as_ref().err().and_then(io::Error::raw_os_error)
            .map(|it| u32::from_ne_bytes(it.to_ne_bytes()));
        if hurried && code == Some(ERROR_OPERATION_ABORTED) {
            journal.set_hurry(true);
            let request = self.request(tag, Op::Journal(journal));
            if let Some(journaling) = self.journals.get_mut(&tag) {
                journaling.request = Some(request);
            }
            self.put(request);
            return;
        }
        self.to_threads(Work::Took { tag, journal, result });
    }

    /// The flush `flush` of the journal `tag` marked: told now, or once the journal's reads
    /// reach the mark.
    fn marked(&mut self, tag: Tag, flush: Tag, mark: io::Result<At>) {
        let Some(journaling) = self.journals.get_mut(&tag) else {
            return self.fail(
                flush,
                format_args!(
                    "flushing the watch {tag:?}: the watch ended before the flush was marked"
                ),
            );
        };
        match mark {
            Ok(mark) => journaling.barrier.mark(flush, mark),
            Err(error) => {
                // alloc: an error path.
                let why = format!(
                    "flushing the watch {tag:?} of {}: asking where its volume's USN journal ends: {error}",
                    journaling.shown,
                );
                return self.fail(flush, why);
            }
        }
        self.decide(tag);
    }

    /// What the barrier of the journal `tag` decided: flushes told or failed, and a read in
    /// flight that waits for a record cancelled, to be asked again without waiting.
    fn decide(&mut self, tag: Tag) {
        let Some(journaling) = self.journals.get_mut(&tag) else { return };
        let mut hurry = false;
        for decision in journaling.barrier.take_decisions() {
            match decision {
                Decision::Told(flush) => {
                    self.ready.push(Completion { tag: flush, done: Done::Flushed })
                }
                Decision::Failed { tag: flush, why } => {
                    self.ready.push(failed(
                        flush,
                        format_args!("flushing the watch {tag:?} of {}: {why}", journaling.shown),
                    ));
                }
                Decision::Hurry => hurry = true,
            }
        }
        if hurry && !journaling.hurrying && !journaling.stopping {
            if let Some(request) = journaling.request.and_then(|id| self.requests.get(id)) {
                if matches!(&request.op, Op::Journal(journal) if journal.waits()) {
                    request.cancel();
                    journaling.hurrying = true;
                }
            }
        }
    }

    /// The journal `tag` ended (`why`): let go, and its flushes, marked or not, failed first.
    fn unjournal(&mut self, tag: Tag, why: &str) {
        let Some(mut journaling) = self.journals.remove(&tag) else { return };
        journaling.barrier.end(why);
        for decision in journaling.barrier.take_decisions() {
            if let Decision::Failed { tag: flush, why } = decision {
                self.ready.push(failed(
                    flush,
                    format_args!("flushing the watch {tag:?} of {}: {why}", journaling.shown),
                ));
            }
        }
        for flush in journaling.unmarked {
            self.ready.push(failed(
                flush,
                format_args!("flushing the watch {tag:?}: the watch ended before it opened: {why}"),
            ));
        }
    }
}

impl Drop for Iocp {
    fn drop(&mut self) {
        self.handback.closing.store(true, Ordering::Release);
        // The warm launcher's input ends first: it ends its runs' jobs, takes their grants back
        // and exits. A frame being written is cancelled, and the pipe closes as it comes back.
        if let Some(warm) = self.warm_now.and_then(|id| self.warms.get_mut(id)) {
            drop(warm.control.take());
            if let Some(request) = warm.writing.and_then(|id| self.requests.get(id)) {
                request.cancel();
            }
        }
        for (_, spawned) in self.spawns.iter() {
            process::terminate(&spawned.job, process::KILLED);
        }
        for (_, request) in self.requests.iter() {
            request.cancel();
        }
        // Each request is let go only once the port gives it back: until then the kernel may
        // still write to what it lent.
        let clock = Monotonic::since(self.start);
        let deadline = Deadline::after(clock.now(), GIVE_BACK);
        while !self.requests.is_empty() {
            if deadline.passed(clock.now()) {
                break;
            }
            let Ok(got) = self.port.take(&mut self.entries, Some(deadline), &clock) else { break };
            for at in 0..got {
                let Some(&entry) = self.entries.get(at) else { break };
                if entry.lpCompletionKey == KEY_IO {
                    if let Some(id) = self.owner(&entry) {
                        drop(self.requests.remove(id));
                    }
                }
            }
        }
        // What never came back stays lent: the slab its heads are in and the buffers are left
        // mapped (leaked), so nothing the kernel may write is freed.
        if self.requests.is_empty() {
            // SAFETY: dropped once, here in `drop`, and never used after; no request is in
            // flight, so the kernel writes none of the heads it frees.
            unsafe { ManuallyDrop::drop(&mut self.requests) };
            // SAFETY: as above: once, unused after, and no read in flight fills a buffer.
            unsafe { ManuallyDrop::drop(&mut self.buffers) };
        }
        for (_, spawned) in self.spawns.iter_mut().filter(|(_, it)| it.process.is_some()) {
            drop(spawned.waiting.take());
            abandon(spawned.process.as_ref(), &spawned.job, &mut spawned.finish, &mut self.dirs);
        }
        // Handed runs are abandoned as started ones are, their run directories removed once
        // the launcher, which writes in them, has exited.
        for (_, warm) in self.warms.iter_mut() {
            // An open process; it exits once its input has ended, which it has. One that has
            // not by then is left to the job's end; what it wrote is removed with its dirs.
            let deadline = Deadline::after(clock.now(), GIVE_BACK);
            let what = "the warm launcher to exit as the driver is dropped";
            _ = wait::signaled(what, handle_of(&warm.process), Some(deadline), &clock);
            drop(warm.waiting.take());
        }
        for (_, spawned) in self.spawns.iter_mut().filter(|(_, it)| it.process.is_none()) {
            abandon(None, &spawned.job, &mut spawned.finish, &mut self.dirs);
        }
        self.work = None;
        for worker in self.workers.drain(..) {
            _ = worker.join();
        }
    }
}

impl Iocp {
    /// [`Driver::now`]'s clock as a value read with no `&self` (`Kqueue::clock`'s doc).
    pub fn clock(&self) -> crate::wait::Monotonic {
        crate::wait::Monotonic::since(self.start)
    }
}

impl Driver for Iocp {
    fn submit(&mut self, effects: &mut Vec<Effect>) {
        for effect in effects.drain(..) {
            let tag = effect.tag();
            match effect {
                Effect::Kill { tag } => {
                    if let Some(spawned) =
                        self.spawning.get(&tag).and_then(|id| self.spawns.get_mut(*id))
                    {
                        // A handed run's program may not have started: its job takes no process
                        // from here, so it never can. Either way its answer ends it.
                        if spawned.process.is_none() {
                            if let Err(error) = process::seal(&spawned.job) {
                                spawned.failed.get_or_insert(error);
                            }
                        }
                        process::terminate(&spawned.job, process::KILLED);
                    }
                }
                // The end of the watch or listen, in flight since it was asked for, comes with
                // its request's completion: after every change it heard. A journal on the
                // threads ends as they hand it back.
                Effect::Unwatch { tag } => {
                    if let Some(journaling) = self.journals.get_mut(&tag) {
                        journaling.stopping = true;
                        if let Some(request) = journaling.request.and_then(|id| self.requests.get(id)) {
                            request.cancel();
                        }
                        continue;
                    }
                    match self.watches.get(&tag).and_then(|id| self.requests.get_mut(*id)) {
                        Some(request) => {
                            if let Op::Watch(watching) = &mut request.op {
                                watching.stopping = true;
                            }
                            request.cancel();
                        }
                        None => {
                            self.in_flight += 1;
                            self.fail(tag, format_args!("nothing is watched as {tag:?}"));
                        }
                    }
                }
                Effect::Unlisten { tag } => {
                    match self.listens.get(&tag).and_then(|id| self.requests.get_mut(*id)) {
                        Some(request) => {
                            if let Op::Accept(accepting) = &mut request.op {
                                accepting.stopping = true;
                            }
                            request.cancel();
                        }
                        None => {
                            self.in_flight += 1;
                            self.fail(tag, format_args!("nothing listens as {tag:?}"));
                        }
                    }
                }
                effect => {
                    self.in_flight += 1;
                    if let Err(error) = self.begin(effect) {
                        self.fail(tag, error);
                    }
                }
            }
        }
    }

    fn poll(&mut self, out: &mut Vec<Completion>, until: Deadline) -> usize {
        let before = out.len();
        let clock = Monotonic::since(self.start);
        let mut waited = false;
        loop {
            self.gather(out);
            // Read even when a completion is ready: a wake and a completion
            // together end one poll. A late packet by itself ends no poll.
            let external = self.external.get();
            let asked = external.is_some_and(|wake| wake.asked.swap(false, Ordering::AcqRel));
            // A busy external queue must not starve already posted I/O.
            if asked && !waited && self.in_flight != 0 && out.len() == before {
                self.wait(Some(Deadline::PASSED));
                self.gather(out);
            }
            if out.len() > before || asked || (self.in_flight == 0 && external.is_none())
                || (waited && until.passed(clock.now()))
            {
                break;
            }
            // The caller's deadline or the next timer's, whichever is sooner.
            let wait = self
                .timers
                .next_deadline()
                .map_or(until, |due| until.min(Deadline::at(Duration::from_nanos(due))));
            if let Err(error) = self.wait(wait.finite()) {
                // Poll has no error channel. The kernel still owns pending buffers,
                // so report the fault and leave them in flight for the next poll.
                use std::io::Write as _;
                let _ = writeln!(io::stderr(), "waiting on the completion port: {error}");
                self.gather(out);
                break;
            }
            self.gather(out);
            if out.len() > before || until.passed(clock.now()) {
                break;
            }
        }
        let ended = out
            .iter()
            .skip(before)
            .filter(|it| {
                !matches!(
                    it.done,
                    Done::Changed { .. } | Done::Journaled(_) | Done::Accepted { .. }
                )
            })
            .count();
        self.in_flight = self.in_flight.saturating_sub(ended);
        out.len() - before
    }

    fn in_flight(&self) -> usize {
        self.in_flight
    }

    fn now(&self) -> Duration {
        self.start.elapsed()
    }

    fn wall_ns(&self) -> u64 {
        crate::system_wall_ns()
    }

    fn boot(&self) -> Result<crate::Boot, crate::NoBoot> {
        crate::boot::system()
    }

    fn waker(&self) -> Option<crate::Waker> {
        // alloc: once per driver, shared by every caller of waker.
        let wake = self.external.get_or_init(|| Arc::new(ExternalWake {
            port: Arc::downgrade(&self.port),
            asked: AtomicBool::new(false),
            queued: Wake::new(),
        }));
        // clone: a handle to the driver's single external wake.
        Some(crate::Waker::new(Arc::clone(wake) as Arc<dyn crate::Wake>))
    }

    fn direct_mmap_root(&self) -> Option<String> {
        self.root.to_str().map(str::to_owned)
    }
}

fn failed(tag: Tag, why: impl fmt::Display) -> Completion {
    // alloc: an error path.
    Completion { tag, done: Done::Failed(IoError(why.to_string())) }
}

fn watched_already(tag: Tag) -> io::Error {
    // alloc: an error path.
    io::Error::other(format!("something is watched as {tag:?} already"))
}

/// `socket` kept as a connection: what names it is its handle's bits.
fn adopt(conns: &mut Slab<Connection>, socket: OwnedSocket) -> Conn {
    let id = conns.insert(Connection {
        socket,
        recvs: VecDeque::new(),
        sends: VecDeque::new(),
        receiving: false,
        sending: false,
        hung_up: false,
    });
    Conn(id.to_bits())
}

/// What a thread keeps for its file effects, each grown once to the longest path.
struct Kept {
    at: PathBuf,
    to: PathBuf,
    /// Wide paths of names under the root, for the calls this thread makes on them itself.
    paths: sys::Paths,
}

fn work_on(
    root: &Path,
    descriptors: &Descriptors,
    queue: &Receiver<Work>,
    port: &Port,
    back: &Sender<Back>,
    handback: &Handback,
    #[cfg(test)] counted: &core::sync::atomic::AtomicU64,
) {
    let mut kept = Kept {
        // alloc: setup, the paths this thread's file effects are joined in, grown to the longest.
        at: PathBuf::with_capacity(512),
        to: PathBuf::with_capacity(512), // alloc: as above.
        paths: sys::Paths::new(root),
    };
    while let Ok(work) = queue.recv() {
        let sent = match work {
            // At most the already running lookups can delay a driver drop.
            Work::Resolve { .. } | Work::Roots { .. } if handback.closing.load(Ordering::Acquire) => continue,
            Work::Resolve { tag, name, port } => back.send(Back::Done {
                completion: Completion { tag, done: crate::host::resolve(name, port) },
                changed: [None, None],
            }),
            Work::Roots { tag, cert_file, cert_dir } => back.send(Back::Done {
                completion: Completion { tag, done: crate::host::roots(cert_file, cert_dir) },
                changed: [None, None],
            }),
            Work::File { effect, changed } => {
                let tag = effect.tag();
                #[cfg(test)]
                let (done, used) =
                    blaze_alloc_count::measure(|| file(root, descriptors, effect, &mut kept));
                #[cfg(test)]
                counted.fetch_add(used.allocations, core::sync::atomic::Ordering::Relaxed);
                #[cfg(not(test))]
                let done = file(root, descriptors, effect, &mut kept);
                // alloc: an error path.
                let done = done.unwrap_or_else(|error| Done::Failed(IoError(error.to_string())));
                for name in changed.iter().flatten() {
                    descriptors.forget(name);
                }
                back.send(Back::Done { completion: Completion { tag, done }, changed })
            }
            Work::Connect { tag, at } => {
                let made = net::connect_blocking(root, &at);
                back.send(Back::Connected { tag, at, made })
            }
            Work::Open { tag, dir, since } => {
                let opened = usn::Journal::open(root, &dir, since).and_then(|(journal, first)| {
                    port.associate(journal.raw())?;
                    Ok((journal, first))
                });
                let (journal, taken) = match opened {
                    Ok((journal, batch)) => {
                        let read = Some(journal.reached(false));
                        (Some(journal), usn::Taken { batch, end: None, read })
                    }
                    // alloc: an error path.
                    Err(error) => {
                        (None, usn::Taken { batch: None, end: Some(error.to_string()), read: None })
                    }
                };
                back.send(Back::Journal { tag, journal, taken })
            }
            Work::Took { tag, mut journal, result } => {
                let taken = journal.take(result);
                let journal = taken.end.is_none().then_some(journal);
                back.send(Back::Journal { tag, journal, taken })
            }
            Work::Mark { journal, flush, querier } => {
                let mark = usn::mark(&querier);
                back.send(Back::Marked { journal, flush, mark })
            }
        };
        if sent.is_err() {
            return;
        }
        if handback.woken.wake() && port.post(KEY_WAKE, 0, 0).is_err() {
            return;
        }
    }
}

/// `file` under `root`, joined in `into`.
fn joined<'a>(into: &'a mut PathBuf, root: &Path, file: &FileName) -> &'a Path {
    into.as_mut_os_string().clear();
    into.push(root);
    into.push(file.as_str());
    into
}

/// A file effect that blocks, as Windows does it.
fn file(root: &Path, descriptors: &Descriptors, effect: Effect, kept: &mut Kept) -> io::Result<Done> {
    let Kept { at, to, paths } = kept;
    match effect {
        Effect::ReadAll { file, .. } => match paths.of(&file).and_then(files::read_whole) {
            Ok(bytes) => Ok(Done::Read(bytes)),
            // A file that is not there reads as empty.
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(Done::Read(Vec::new())), // alloc: none, an empty `Vec`.
            Err(error) => {
                let path = joined(at, root, &file);
                // alloc: an error path.
                Err(io::Error::new(error.kind(), format!("{}: {error}", path.display())))
            }
        },
        Effect::Write { file, bytes, .. } => {
            // durable: carries out `Effect::Write`, whose asker said why
            files::write_atomically(joined(at, root, &file), &bytes).map(|()| Done::Written)
        }
        // Neither flushed nor written through: derived data, checked by its reader.
        Effect::WriteUnsynced { file, bytes, .. } => {
            files::write_unsynced(joined(at, root, &file), &bytes).map(|()| Done::Written)
        }
        Effect::Rename { from, to: into, .. } => {
            files::rename(joined(at, root, &from), joined(to, root, &into)).map(|()| Done::Renamed)
        }
        Effect::RenameUnsynced { from, to: into, .. } => {
            files::rename_unsynced(joined(at, root, &from), joined(to, root, &into))
                .map(|()| Done::Renamed)
        }
        Effect::Mode { file, mode, .. } => {
            files::set_mode(joined(at, root, &file), mode).map(|()| Done::Moded)
        }
        Effect::Seal { file, mode, .. } => {
            files::seal(joined(at, root, &file), mode).map(|()| Done::Moded)
        }
        Effect::Clone { from, to: into, .. } => {
            files::clone(joined(at, root, &from), joined(to, root, &into)).map(|()| Done::Cloned)
        }
        Effect::Map { file, extent, .. } => {
            files::map_extent(joined(at, root, &file), extent).map(Done::Mapped)
        }
        effect => crate::threads::run(root, descriptors, effect),
    }
}

/// A run the driver no longer follows: killed, its process (of one it started) waited for, and
/// its run directory removed.
fn abandon(
    process: Option<&OwnedHandle>,
    job: &OwnedHandle,
    finish: &mut process::Finish,
    dirs: &mut RunDirs,
) {
    process::terminate(job, process::KILLED);
    if let Some(process) = process {
        // An open process handle; a kill of its job ends it promptly. One that has not ended
        // by then is left as it is: its run directory is removed below either way.
        let clock = Monotonic::new();
        let deadline = Some(Deadline::after(clock.now(), GIVE_BACK));
        let what = "an abandoned run's process to exit after its job was killed";
        _ = wait::signaled(what, handle_of(process), deadline, &clock);
    }
    if let Some(dir) = finish.scratch.take() {
        dirs.remove(dir);
    }
}

fn no_connection(conn: Conn) -> io::Error {
    // alloc: an error path.
    io::Error::new(io::ErrorKind::NotConnected, format!("no connection {conn:?}"))
}

#[cfg(test)]
mod tests {
    use std::{
        alloc::Global,
        collections::BTreeMap,
        ffi::OsString,
        io::{Read as _, Write as _},
        os::windows::io::{FromRawHandle as _, OwnedHandle, OwnedSocket, RawHandle},
        path::{Path, PathBuf},
        process::Stdio,
        sync::Arc,
        time::{Duration, Instant},
    };

    use blaze_hash::{FixedState, Map, MapOpts};
    use blaze_mem::{Slab, Tag as MemTag};
    use blaze_sys::windows::threading::AssignProcessToJobObject;

    use super::{
        Head, Iocp, KEY_WARM, WORK, adopt, files, handle_of, net, process, release, stamps, sys,
    };
    use crate::{
        Address, Answer, Command, Completion, Confine, Confined, Conn, Cursor, Done, Driver, Effect,
        Exit, FileName, Handed, Journaled, Lost, Names, Sandbox, Stamp, Tag, Traced, run_until_idle,
        ok, some, threads::Threads, wait::Deadline,
    };

    use super::Iocp as NativeDriver;

    include!("driver_tests.rs");

    /// A new empty directory for the test `what`, removed when the guard drops: hold it for as
    /// long as a driver works in it.
    fn dir(what: &str) -> crate::temp::TempDir {
        crate::temp::TempDir::for_test(&format!("blaze-iocp-{what}-"))
    }

    #[test]
    fn external_wakes_coalesce_and_cannot_outlive_the_port() {
        let root = dir("external-wake");
        let mut driver = Iocp::new(&root, 1).unwrap();
        let mut out = Vec::new();
        let far = |d: &Iocp| Deadline::after(d.now(), Duration::from_secs(10));
        // Until the first waker is requested an idle poll returns immediately.
        let start = driver.now();
        assert_eq!(driver.poll(&mut out, far(&driver)), 0);
        assert!(driver.now() - start < Duration::from_secs(5));
        let first = driver.waker().unwrap();
        let second = driver.waker().unwrap();
        for _ in 0..128 {
            first.wake();
            second.wake();
        }
        let start = driver.now();
        assert_eq!(driver.poll(&mut out, far(&driver)), 0);
        assert!(driver.now() - start < Duration::from_secs(5));
        // An older packet, even one shared with a new request that meets a
        // ready completion, must not give an empty return on the next poll.
        first.wake();
        driver.submit(&mut vec![Effect::Timer { after: Duration::ZERO, tag: Tag(7) }]);
        assert_eq!(driver.poll(&mut out, far(&driver)), 1);
        assert_eq!((out[0].tag, &out[0].done), (Tag(7), &Done::Fired));
        assert_eq!(driver.in_flight(), 0);
        driver.port.post(KEY_WAKE, 0, 0).unwrap();
        let until = Deadline::after(driver.now(), Duration::from_millis(40));
        assert_eq!(driver.poll(&mut out, until), 0);
        assert!(until.passed(driver.now()), "a stale packet ended the next poll");
        let port = Arc::downgrade(&driver.port);
        drop(driver);
        assert!(port.upgrade().is_none());
        second.wake();
    }

    #[test]
    fn a_wake_ends_a_wait_parked_in_the_kernel() {
        const BOUND: Duration = Duration::from_secs(10);
        let root = dir("wake-parked");
        let mut driver = Iocp::new(&root, 1).unwrap();
        let wake = driver.waker().unwrap();
        let mut out = Vec::new();
        for timer in [false, true] {
            if timer {
                driver.submit(&mut vec![Effect::Timer { after: BOUND * 2, tag: Tag(1) }]);
            }
            let polling = Arc::new(AtomicBool::new(false));
            let (seen, other) = (Arc::clone(&polling), wake.clone());
            let waking = std::thread::spawn(move || {
                blaze_spin::SpinWait::within("IOCP poll to begin", BOUND, || seen.load(Ordering::Acquire));
                std::thread::sleep(Duration::from_millis(60));
                other.wake();
            });
            let start = driver.now();
            polling.store(true, Ordering::Release);
            assert_eq!(driver.poll(&mut out, Deadline::after(start, BOUND)), 0);
            let waited = driver.now() - start;
            waking.join().unwrap();
            assert!(waited >= Duration::from_millis(40) && waited < BOUND / 2, "{waited:?}");
            assert_eq!(driver.in_flight(), usize::from(timer));
            assert!(out.is_empty());
        }
    }

    #[test]
    fn resolve_uses_workers_and_preserves_name_port_and_tag() {
        let root = dir("resolve");
        let mut driver = Iocp::new(&root, 1).unwrap();
        let bad = "bad\0host";
        driver.submit(&mut vec![
            Effect::Resolve { tag: Tag(1), name: "localhost".into(), port: 443 },
            Effect::Resolve { tag: Tag(2), name: bad.into(), port: 123 },
        ]);
        assert_eq!(driver.at_threads, 2);
        let seen = run(&mut driver, Vec::new());
        assert!(matches!(&seen[&1], Done::Resolved(addrs)
            if addrs.iter().any(|a| a.ip().is_loopback() && a.port() == 443)), "{seen:?}");
        assert!(matches!(&seen[&2], Done::Unresolved(e)
            if e.name == bad && e.port == 123 && !e.why.is_empty()), "{seen:?}");
        assert_eq!(driver.at_threads, 0);
    }

    fn system() -> PathBuf {
        PathBuf::from(some(std::env::var_os("SystemRoot"))).join("System32")
    }

    /// `program` of System32 with `args`; its environment is only `SystemRoot`, which much of
    /// Windows needs to start.
    fn command(program: &str, args: &[&str], stdin: &[u8]) -> Box<Command> {
        Box::new(Command {
            program: system().join(program),
            args: args.iter().map(|it| OsString::from(*it)).collect(),
            env: vec![("SystemRoot".into(), some(std::env::var_os("SystemRoot")))],
            dir: crate::temp::base(),
            stdin: stdin.to_vec(),
            sandbox: Sandbox::Off,
            memory: None,
        })
    }

    #[test]
    fn processes_end_with_their_output_code_and_kill() {
        let root = dir("spawn");
        let mut driver = ok(Iocp::new(&root, 1));
        // More than a pipe holds each way, read back while it is written.
        let big: Vec<u8> =
            (0..40_000).flat_map(|n| format!("line {n:05}\r\n").into_bytes()).collect();
        let limit = 256 << 20;
        let hog = Box::new(Command {
            memory: Some(limit),
            ..*command(
                r"WindowsPowerShell\v1.0\powershell.exe",
                &[
                    "-NoProfile",
                    "-NonInteractive",
                    "-Command",
                    "$a = New-Object byte[] 1GB; $a.Length",
                ],
                b"",
            )
        });
        let mut on = command("cmd.exe", &["/d", "/c", "echo hi"], b"");
        on.sandbox = Sandbox::On {
            read: Vec::new(),
            write: Vec::new(),
            network: false,
            trace: false,
            services: Vec::new(),
        };
        let seen = run(
            &mut driver,
            vec![
                Effect::Spawn {
                    command: command("findstr.exe", &["/r", "^"], b"hello\r\n"),
                    tag: Tag(1),
                },
                Effect::Spawn {
                    command: command("cmd.exe", &["/d", "/c", "echo err>&2& exit /b 7"], b""),
                    tag: Tag(2),
                },
                Effect::Spawn {
                    command: command("PING.EXE", &["-n", "60", "127.0.0.1"], b""),
                    tag: Tag(3),
                },
                Effect::Kill { tag: Tag(3) },
                Effect::Spawn { command: on, tag: Tag(4) },
                Effect::Spawn { command: hog, tag: Tag(5) },
                Effect::Spawn { command: command("findstr.exe", &["/r", "^"], &big), tag: Tag(6) },
                Effect::Kill { tag: Tag(99) },
            ],
        );
        let one = exit(&seen[&1]);
        assert_eq!((one.code, one.signal), (Some(0), None));
        assert_eq!((one.stdout.as_slice(), one.stderr.as_slice()), (&b"hello\r\n"[..], &b""[..]));
        assert!(one.peak_memory > 0);
        let two = exit(&seen[&2]);
        assert_eq!(
            (two.code, two.stdout.as_slice(), two.stderr.as_slice()),
            (Some(7), &b""[..], &b"err\r\n"[..])
        );
        let three = exit(&seen[&3]);
        assert_eq!((three.code, three.signal), (Some(i32::from_ne_bytes(process::KILLED.to_ne_bytes())), None));
        assert!(
            matches!(&seen[&4], Done::Failed(why) if why.0.contains("Confine")),
            "{:?}",
            seen[&4]
        );
        // Refused its commit past the limit, or killed going past it: never all of it.
        let five = exit(&seen[&5]);
        assert_ne!(five.code, Some(0), "{five:?}");
        assert!(five.peak_memory > 0 && five.peak_memory <= limit, "{}", five.peak_memory);
        let six = exit(&seen[&6]);
        assert_eq!(six.code, Some(0));
        assert!(six.stdout == big, "{} bytes back of {}", six.stdout.len(), big.len());
        assert!(!seen.contains_key(&99));
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    /// Starts the program after a launcher that leaves a record in the scratch directory.
    struct Recording;

    impl Confine for Recording {
        fn confine(&self, command: &Command, scratch: &Path) -> Result<Confined, crate::ConfineError> {
            let mut line = format!("echo read>record& {}", command.program.display());
            for arg in &command.args {
                line.push(' ');
                line.push_str(&arg.to_string_lossy());
            }
            Confined::try_new(
                system().join("cmd.exe"),
                ["/d".into(), "/c".into(), line.into()],
                command.env.iter().cloned(),
                scratch.to_owned(),
            )
        }

        fn traced(&self, _: &Command, scratch: &Path) -> Result<Traced, crate::ConfineError> {
            fn trimmed(mut bytes: &[u8]) -> &[u8] {
                while let Some((byte, rest)) = bytes.split_first() {
                    if !byte.is_ascii_whitespace() { break; }
                    bytes = rest;
                }
                while let Some((byte, rest)) = bytes.split_last() {
                    if !byte.is_ascii_whitespace() { break; }
                    bytes = rest;
                }
                bytes
            }
            match std::fs::read(scratch.join("record")) {
                Ok(record) if trimmed(&record) == b"read" => Traced::try_new([(PathBuf::from(r"C:\Windows\win.ini"), None)], [], [], []),
                other => Err(crate::ConfineError::NoRecord {
                    code: other.err().and_then(|error| error.raw_os_error()).map(crate::OsCode),
                }),
            }
        }
    }

    #[test]
    fn a_sandboxed_process_runs_as_its_confine_says_and_its_trace_comes_back() {
        let root = dir("confine");
        let mut driver = ok(Iocp::new(&root, 1)).confined(Arc::new(Recording));
        let mut traced = command("cmd.exe", &["/d", "/c", "echo hi"], b"");
        traced.sandbox = Sandbox::On {
            read: Vec::new(),
            write: Vec::new(),
            network: false,
            trace: true,
            services: Vec::new(),
        };
        let seen = run(&mut driver, vec![Effect::Spawn { command: traced, tag: Tag(1) }]);
        let exit = exit(&seen[&1]);
        assert_eq!((exit.code, exit.stdout.as_slice()), (Some(0), &b"hi\r\n"[..]));
        let wanted = ok(Traced::try_new([(PathBuf::from(r"C:\Windows\win.ini"), None)], [], [], []));
        assert_eq!(exit.traced, Some(wanted));
        let left = ok(std::fs::read_dir(root.join(".blaze-spawn"))).count();
        assert_eq!(left, 0);
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    /// The variable that makes this test binary [`Tiny`]'s warm launcher.
    const TINY: &str = "BLAZE_IOCP_TEST_TINY_LAUNCHER";
    /// A frame of [`Tiny::hand`]: its length, the run, its four handles, the code to answer and
    /// the milliseconds to wait before.
    const TINY_FRAME: usize = 4 + 5 * 8 + 4 + 4;
    /// A run's code that has the launcher run `PING` in the run's job and answer its code: a
    /// run to kill.
    const HOLD: i32 = -100;
    /// A run's code that has the launcher exit with code 3 before it answers.
    const LEAVE: i32 = -101;
    /// A run's code that has the launcher answer a run not in flight.
    const ASTRAY: i32 = -102;

    /// A confine whose warm launcher is this test binary ([`tiny_launcher`]). A run's first
    /// argument is the code it is answered with (or [`HOLD`], [`LEAVE`], [`ASTRAY`]), its second
    /// how many milliseconds the launcher waits first.
    struct Tiny;

    impl Confine for Tiny {
        fn confine(&self, _: &Command, _: &Path) -> Result<Confined, crate::ConfineError> {
            Err(crate::ConfineError::NoSandbox { what: "confine asked of a sandbox with a warm launcher" })
        }

        fn traced(&self, _: &Command, _: &Path) -> Result<Traced, crate::ConfineError> {
            Ok(Traced::default())
        }

        fn warm(&self) -> Option<Confined> {
            Some(ok(Confined::try_new(
                ok(std::env::current_exe()),
                [],
                [
                    (TINY.into(), "1".into()),
                    ("SystemRoot".into(), some(std::env::var_os("SystemRoot"))),
                ],
                crate::temp::base(),
            )))
        }

        fn hand(
            &self,
            command: &Command,
            _: &Path,
            handed: &Handed,
            frame: &mut blaze_own::cap::Vec<u8>,
            alloc: blaze_own::Alloc<'_>,
        ) -> Result<(), crate::ConfineError> {
            let arg = |at: usize| {
                command
                    .args
                    .get(at)
                    .and_then(|it| it.to_str())
                    .and_then(|it| it.parse::<i64>().ok())
                    .unwrap_or(0)
            };
            with alloc = alloc {
                frame.try_reserve_exact(TINY_FRAME).map_err(crate::ConfineError::Allocation)?;
                let mut append = |bytes: &[u8]| {
                    frame.try_extend_from_slice(bytes).map_err(crate::ConfineError::Allocation)
                };
                append(&ok(u32::try_from(TINY_FRAME - 4)).to_le_bytes())?;
                for field in [handed.run, handed.stdin, handed.stdout, handed.stderr, handed.job] {
                    append(&field.to_le_bytes())?;
                }
                append(&arg(0).to_le_bytes()[..4])?;
                append(&arg(1).to_le_bytes()[..4])?;
            }
            Ok(())
        }
    }

    /// [`Tiny`]'s launcher, where this test binary is started as one: each frame on standard
    /// input is a run on a thread of its own, which waits as asked, writes the run's number to
    /// the run's standard output, closes the run's handles and answers on standard output.
    /// Before `main`, so the test harness writes nothing on the answers.
    extern "C" fn tiny_launcher() {
        if std::env::var_os(TINY).is_none() {
            return;
        }
        let mut input = std::io::stdin().lock();
        loop {
            let mut frame = [0u8; TINY_FRAME];
            if input.read_exact(&mut frame).is_err() {
                std::process::exit(0);
            }
            let word = |at: usize| u64::from_le_bytes(ok(frame[at..at + 8].try_into()));
            let (run, handles) = (word(4), [word(12), word(20), word(28), word(36)]);
            let code = i32::from_le_bytes(ok(frame[44..48].try_into()));
            let wait = u32::from_le_bytes(ok(frame[48..52].try_into()));
            if code == LEAVE {
                std::process::exit(3);
            }
            // SAFETY: the driver duplicated each into this process for this run alone, and named
            // it in this frame only, so each is adopted once.
            let [stdin, stdout, stderr, job] = handles.map(|it| {
                (it != 0).then(|| unsafe { OwnedHandle::from_raw_handle(it as RawHandle) })
            });
            std::thread::spawn(move || {
                drop((stdin, stderr));
                blaze_spin::busy(Duration::from_millis(wait.into()));
                let answered = if code == ASTRAY { run + 1_000_000 } else { run };
                let code = match code {
                    HOLD => {
                        drop(stdout);
                        hold(some(job.as_ref()))
                    }
                    code => {
                        if let Some(out) = stdout {
                            _ = std::fs::File::from(out).write_all(&run.to_le_bytes());
                        }
                        code
                    }
                };
                drop(job);
                let mut answers = std::io::stdout().lock();
                let written = answers
                    .write_all(&Answer { run: answered, code }.to_bytes())
                    .and_then(|()| answers.flush());
                if written.is_err() {
                    std::process::exit(2);
                }
            });
        }
    }

    /// `PING` run in `job` until it ends: its code, or [`crate::exit::Exit::CouldNot`] where it
    /// could not join the job.
    #[expect(
        blaze::untied_child,
        reason = "every path kills or waits for the ping with nothing that panics between; blaze-core is below stdx and cannot name `stdx::JodChild`"
    )]
    fn hold(job: &OwnedHandle) -> i32 {
        let could_not = crate::exit::Exit::CouldNot.code();
        let ping = std::process::Command::new(system().join("PING.EXE"))
            .args(["-n", "60", "127.0.0.1"])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn();
        let Ok(mut ping) = ping else { return could_not };
        // SAFETY: an open job and the process just made.
        if !unsafe { AssignProcessToJobObject(handle_of(job), handle_of(&ping)) }.is_true() {
            _ = ping.kill();
            _ = ping.wait();
            return could_not;
        }
        ping.wait().map_or(could_not, |status| status.code().unwrap_or(could_not))
    }

    // SAFETY: the C runtime calls each entry of this section as a function before `main`, on
    // the one thread the process has then. The entry is `tiny_launcher`, an `extern "C" fn()`,
    // which is what an entry is (`_PVFV`); anything but a function pointer there would be called
    // as code.
    #[used]
    #[unsafe(link_section = ".CRT$XCU")]
    static TINY_LAUNCHER: extern "C" fn() = tiny_launcher;

    /// A sandboxed run for [`Tiny`]: answered `code` after `wait_ms`.
    fn tiny(code: i32, wait_ms: u32, stdin: &[u8]) -> Box<Command> {
        Box::new(Command {
            program: PathBuf::from("tiny-run"),
            args: vec![code.to_string().into(), wait_ms.to_string().into()],
            env: Vec::new(),
            dir: crate::temp::base(),
            stdin: stdin.to_vec(),
            sandbox: Sandbox::On {
                read: Vec::new(),
                write: Vec::new(),
                network: false,
                trace: false,
                services: Vec::new(),
            },
            memory: None,
        })
    }

    /// The run's number, which [`tiny_launcher`] writes to its standard output.
    fn ran(exit: &Exit) -> u64 {
        u64::from_le_bytes(ok(exit.stdout.as_slice().try_into()))
    }

    #[test]
    fn runs_handed_to_the_warm_launcher_end_with_their_own_codes_and_outputs() {
        let root = dir("warm");
        let mut driver = ok(Iocp::new(&root, 1)).confined(Arc::new(Tiny));
        let mut effects = vec![
            Effect::Spawn { command: tiny(7, 400, b""), tag: Tag(1) },
            Effect::Spawn { command: tiny(9, 0, b"some input"), tag: Tag(2) },
            Effect::Spawn {
                command: command("cmd.exe", &["/d", "/c", "echo plain"], b""),
                tag: Tag(3),
            },
        ];
        let (mut order, mut seen) = (Vec::new(), BTreeMap::new());
        ok(run_until_idle(&mut driver, &mut effects, |done, _| {
            order.push(done.tag.0);
            seen.insert(done.tag.0, done.done);
        }));
        let (one, two) = (exit(&seen[&1]), exit(&seen[&2]));
        assert_eq!((one.code, two.code), (Some(7), Some(9)), "{seen:?}");
        assert_ne!(ran(one), ran(two));
        assert!(one.stderr.is_empty() && two.stderr.is_empty(), "{seen:?}");
        // Answered out of order: the second first.
        let at = |tag: u64| some(order.iter().position(|it| *it == tag));
        assert!(at(2) < at(1), "{order:?}");
        // A spawn with its sandbox off is started as ever.
        let three = exit(&seen[&3]);
        assert_eq!((three.code, three.stdout.as_slice()), (Some(0), &b"plain\r\n"[..]));
        // One launcher took both, and nothing of theirs is left.
        assert_eq!(driver.warms.len(), 1);
        assert!(driver.runs.is_empty() && driver.frames.is_empty());
        assert_eq!(ok(std::fs::read_dir(root.join(".blaze-spawn"))).count(), 0);
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    #[test]
    fn a_killed_handed_run_ends_and_the_launcher_takes_the_next() {
        let root = dir("warm-kill");
        let mut driver = ok(Iocp::new(&root, 1)).confined(Arc::new(Tiny));
        let mut out = Vec::new();
        driver.submit(&mut vec![Effect::Spawn { command: tiny(HOLD, 0, b""), tag: Tag(1) }]);
        // Long enough, mostly, for the launcher to start its program in the run's job.
        let began = Instant::now();
        while began.elapsed() < Duration::from_millis(500) {
            driver.poll(&mut out, Deadline::after(driver.now(), Duration::from_millis(50)));
        }
        assert!(out.is_empty(), "{out:?}");
        let seen = run(&mut driver, vec![Effect::Kill { tag: Tag(1) }]);
        let killed = exit(&seen[&1]);
        // Ended as it ran (the kill's code), or refused its start (the launcher's could-not).
        let could_not = crate::exit::Exit::CouldNot.code();
        assert!(
            [Some(i32::from_ne_bytes(process::KILLED.to_ne_bytes())), Some(could_not)].contains(&killed.code),
            "{killed:?}"
        );
        let seen = run(&mut driver, vec![Effect::Spawn { command: tiny(4, 0, b""), tag: Tag(2) }]);
        assert_eq!(exit(&seen[&2]).code, Some(4));
        assert_eq!(driver.warms.len(), 1);
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    #[test]
    fn a_launcher_that_ends_fails_its_runs_naming_it_and_the_next_run_starts_another() {
        let root = dir("warm-end");
        let mut driver = ok(Iocp::new(&root, 1)).confined(Arc::new(Tiny));
        let seen = run(&mut driver, vec![Effect::Spawn { command: tiny(0, 0, b""), tag: Tag(1) }]);
        assert_eq!(exit(&seen[&1]).code, Some(0));
        let first = some(driver.warm_now);
        let seen =
            run(&mut driver, vec![Effect::Spawn { command: tiny(LEAVE, 0, b""), tag: Tag(2) }]);
        let program = ok(std::env::current_exe()).display().to_string();
        match &seen[&2] {
            Done::Failed(why) => {
                assert!(why.0.starts_with("tiny-run: the sandbox's warm launcher "), "{why:?}");
                assert!(why.0.contains(&program), "{why:?}");
                assert!(why.0.ends_with("ended with code 3 before the run did"), "{why:?}");
            }
            other => panic!("{other:?}"),
        }
        assert!(driver.warm_now.is_none() && !driver.warms.contains(first));
        // The end of the launcher let go, posted late: a stale handle, dropped.
        ok(driver.port.post(KEY_WARM, 0, ok(usize::try_from(first.to_bits()))));
        let seen = run(&mut driver, vec![Effect::Spawn { command: tiny(5, 0, b""), tag: Tag(3) }]);
        assert_eq!(exit(&seen[&3]).code, Some(5));
        let second = some(driver.warm_now);
        assert_ne!(second, first);
        // An answer for a run not in flight is the launcher's fault: it ends, failing the run.
        let seen =
            run(&mut driver, vec![Effect::Spawn { command: tiny(ASTRAY, 0, b""), tag: Tag(4) }]);
        assert!(
            matches!(&seen[&4], Done::Failed(why) if why.0.contains("which is not in flight in it")),
            "{seen:?}"
        );
        assert!(!driver.warms.contains(second));
        let seen = run(&mut driver, vec![Effect::Spawn { command: tiny(6, 0, b""), tag: Tag(5) }]);
        assert_eq!(exit(&seen[&5]).code, Some(6));
        assert!(driver.runs.is_empty());
        assert_eq!(ok(std::fs::read_dir(root.join(".blaze-spawn"))).count(), 0);
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    /// A warm handed run: on the polling thread it allocates the frame `Tiny::hand` fills,
    /// the `Exit` its completion boxes and its output's bytes, and nothing of the driver's.
    #[test]
    fn a_warm_handed_run_allocates_only_its_frame_exit_and_output() {
        let root = dir("budget-warm");
        let mut driver = ok(Iocp::new(&root, 1)).confined(Arc::new(Tiny));
        let mut effects = Vec::with_capacity(4);
        let mut out = Vec::with_capacity(16);
        for round in 0..6 {
            let command = tiny(0, 0, b"");
            out.clear();
            let ((), used) = blaze_alloc_count::measure(|| {
                effects.push(Effect::Spawn { command, tag: Tag(round) });
                driver.submit(&mut effects);
                until(&mut driver, &mut out, 1);
            });
            let exit = exit(&out[0].done);
            assert_eq!(exit.code, Some(0), "{out:?}");
            // The first starts the launcher and grows the slabs, buffers and kept paths.
            if round > 1 {
                let payload = 2 + u64::from(exit.stdout.capacity() > 0);
                assert!(
                    used.allocations <= payload,
                    "a warm handed run made {} allocations; its frame, its exit and its output are {payload}",
                    used.allocations
                );
            }
        }
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    /// Listens, connects, sends each way, hangs up each end and stops listening.
    fn round_trip(root: &Path, at: Address) {
        let mut driver = ok(Iocp::new(root, 1));
        let effects = vec![
            Effect::Listen { at: at.clone(), options: crate::sockopt::Tcp::DEFAULT, tag: Tag(1) },
            Effect::Connect { at, options: crate::sockopt::Tcp::DEFAULT, tag: Tag(2) },
        ];
        exchange(&mut driver, effects, b"kept");
    }

    #[test]
    fn a_unix_socket_someone_listens_on_is_refused() {
        let root = dir("taken");
        let mut driver = ok(Iocp::new(&root, 1));
        let mut out = Vec::new();
        driver.submit(&mut vec![Effect::Listen { at: Address::Unix(name("s")), options: crate::sockopt::Tcp::DEFAULT, tag: Tag(1) }]);
        driver.poll(&mut out, Deadline::PASSED);
        assert!(out.is_empty(), "{out:?}");
        let seen = run(
            &mut driver,
            vec![
                Effect::Listen { at: Address::Unix(name("s")), options: crate::sockopt::Tcp::DEFAULT, tag: Tag(2) },
                Effect::Unlisten { tag: Tag(1) },
            ],
        );
        assert!(matches!(&seen[&2], Done::Failed(why) if why.0.contains("listens")), "{seen:?}");
        assert_eq!(seen[&1], Done::Unlistened);
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    #[test]
    fn a_tcp_round_trip() {
        let free = ok(std::net::TcpListener::bind("127.0.0.1:0"));
        let at = ok(free.local_addr());
        drop(free);
        let root = dir("tcp");
        round_trip(&root, Address::Tcp(at));
        ok(std::fs::remove_dir_all(root));
    }

    /// Exercise a cold store's barrier followed by its directory sync. A regular file
    /// can be opened with backup semantics too, but cannot stand in for its directory.
    #[test]
    fn sync_dir_flushes_the_store_and_root_and_refuses_non_directories() {
        let root = dir("sync-dir");
        let mut driver = Iocp::new(&root, 1).unwrap();
        let head = name("fresh/store/head");
        let created = run(&mut driver, vec![
            Effect::Write { file: head.clone(), bytes: b"first".to_vec(), tag: Tag(1) },
        ]);
        assert_eq!(created[&1], Done::Written);
        let ordered = run(&mut driver, vec![Effect::Barrier { file: head.clone(), tag: Tag(2) }]);
        assert_eq!(ordered[&2], Done::Ordered);
        let synced = run(&mut driver, vec![
            Effect::SyncDir { dir: name("fresh/store").into(), tag: Tag(3) },
            Effect::SyncDir { dir: crate::DirName::Root, tag: Tag(4) },
            Effect::SyncDir { dir: head.into(), tag: Tag(5) },
            Effect::SyncDir { dir: name("absent").into(), tag: Tag(6) },
        ]);
        assert_eq!(synced[&3], Done::Synced);
        assert_eq!(synced[&4], Done::Synced);
        assert!(matches!(synced[&5], Done::Failed(_)));
        assert!(matches!(synced[&6], Done::Failed(_)));
        assert!(!root.join("absent").exists());
        assert_eq!(std::fs::read(root.join("fresh/store/head")).unwrap(), b"first");
    }

    /// The file effects, one after another, end as on the threads driver (a mode Windows keeps
    /// is asked for after the script, alone).
    #[test]
    fn files_end_as_on_threads() {
        let file = name("vfs/journal");
        let (ours, theirs) = (dir("files"), dir("files-threads"));
        let mut iocp = ok(Iocp::new(&ours, 2));
        let ran = file_script(&mut iocp, &file);
        let threads = file_script(&mut Threads::new(&theirs, 2), &file);
        // Shared blocks on ReFS; elsewhere an error naming the file system.
        assert!(ran[8] == "failed" || ran[8] == format!("{:?}", Done::Cloned), "{}", ran[8]);
        assert_eq!(ran, threads);
        assert_eq!(ran[5], format!("{:?}", Done::Read(b"onet".to_vec())));
        assert_eq!(ran[3], format!("{:?}", Done::Read(b"etw".to_vec())));
        assert_eq!(ran[6], "stat 4 false");
        assert!(ran[7].starts_with("stat ") && ran[7].ends_with(" true"), "{}", ran[7]);
        assert_eq!(ran[14], "failed");
        assert_eq!(ran[16], format!("{:?}", Done::Read(b"onet\0\0!".to_vec())));
        // 0o600 asks others to read nothing, which a file's attributes cannot say.
        assert_eq!(ran[17], "failed");
        assert_eq!(ran[18], format!("{:?}", Done::Renamed));
        assert!(ran[19].starts_with("listed ") && ran[19].contains("moved"), "{}", ran[19]);
        assert!(!ran[19].contains("journal"), "{}", ran[19]);
        assert_eq!((ran[20].as_str(), ran[21].as_str()), ("failed", "failed"));
        let moved = name("vfs/moved");
        let seen = run(
            &mut iocp,
            vec![
                Effect::Mode { file: moved.clone(), mode: 0o555, tag: Tag(1) },
                Effect::Stat { file: moved.clone(), tag: Tag(2) },
            ],
        );
        assert_eq!(seen[&1], Done::Moded);
        assert!(ok(std::fs::metadata(ours.join("vfs/moved"))).permissions().readonly());
        let seen = run(&mut iocp, vec![Effect::Mode { file: moved, mode: 0o755, tag: Tag(3) }]);
        assert_eq!(seen[&3], Done::Moded);
        assert!(!ok(std::fs::metadata(ours.join("vfs/moved"))).permissions().readonly());
        drop(iocp);
        for it in [ours, theirs] {
            ok(std::fs::remove_dir_all(it));
        }
    }

    #[test]
    fn a_watch_hears_a_file_written_under_it_and_nothing_outside_then_ends() {
        let root = dir("watch");
        let mut driver = ok(Iocp::new(&root, 1));
        run(
            &mut driver,
            vec![Effect::Write { file: name("src/keep"), bytes: Vec::new(), tag: Tag(1) }],
        );
        driver.submit(&mut vec![Effect::Watch { dir: name("src"), tag: Tag(7) }]);
        let mut heard = Vec::new();
        let mut asked_end = false;
        let mut ended = false;
        let mut done = Vec::new();
        let deadline = Instant::now() + Duration::from_secs(10);
        let mut n = 0;
        while !ended && Instant::now() < deadline {
            if !asked_end {
                n += 1;
                ok(std::fs::write(root.join("outside"), b"not watched"));
                driver.submit(&mut vec![Effect::Write {
                    file: name("src/deep/lib.rs"),
                    bytes: b"fn f() {}".to_vec(),
                    tag: Tag(100 + n),
                }]);
            }
            driver.poll(&mut done, Deadline::after(driver.now(), Duration::from_millis(50)));
            for it in done.drain(..) {
                match it.done {
                    Done::Changed { files, .. } => {
                        assert!(!ended, "a change after the end");
                        heard.extend(files)
                    }
                    Done::Unwatched => ended = true,
                    Done::Written => {}
                    other => panic!("{other:?}"),
                }
            }
            if !asked_end && heard.contains(&name("src/deep/lib.rs")) {
                asked_end = true;
                driver.submit(&mut vec![Effect::Unwatch { tag: Tag(7) }]);
            }
        }
        assert!(ended, "the watch never ended; heard {heard:?}");
        assert!(heard.iter().all(|it| it.is_under(&name("src"))), "{heard:?}");
        run(&mut driver, Vec::new());
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    /// The batches of a journal of `dir` from `since` until `enough` says so of them (or 20
    /// seconds pass), then its unwatch.
    fn journal(
        driver: &mut Iocp,
        dir: &str,
        since: Cursor,
        enough: impl Fn(&[Journaled]) -> bool,
    ) -> Vec<Journaled> {
        driver.submit(&mut vec![Effect::Journal { dir: crate::DirName::Named(name(dir)), since, tag: Tag(7) }]);
        let mut batches = Vec::new();
        let mut out = Vec::new();
        let deadline = Instant::now() + Duration::from_secs(20);
        let mut asked_end = false;
        loop {
            driver.poll(&mut out, Deadline::after(driver.now(), Duration::from_millis(50)));
            for it in out.drain(..) {
                assert_eq!(it.tag, Tag(7));
                match it.done {
                    Done::Journaled(batch) => batches.push(*batch),
                    Done::Unwatched => {
                        assert_eq!(driver.in_flight(), 0);
                        return batches;
                    }
                    other => panic!("{other:?} after {batches:?}"),
                }
            }
            if !asked_end && (enough(&batches) || Instant::now() >= deadline) {
                asked_end = true;
                driver.submit(&mut vec![Effect::Unwatch { tag: Tag(7) }]);
            }
            assert!(
                Instant::now() < deadline + Duration::from_secs(10),
                "the journal never ended: {batches:?}"
            );
        }
    }

    fn usn(cursor: Cursor) -> (u64, u64, i64) {
        match cursor {
            Cursor::Usn { volume, journal, next } => (volume, journal, next),
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn a_journal_from_its_cursor_hears_what_changed_while_it_was_unwatched() {
        let root = dir("journal");
        let src = root.join("src");
        ok(std::fs::create_dir_all(&src));
        let mut driver = ok(Iocp::new(&root, 2));
        let first = journal(&mut driver, "src", Cursor::None, |it| !it.is_empty());
        assert_eq!(first.len(), 1, "{first:?}");
        assert!(
            first[0].caught_up && first[0].files.is_empty() && first[0].lost.is_empty(),
            "{first:?}"
        );
        let saved = first[0].cursor;
        let (volume, id, at) = usn(saved);
        ok(std::fs::write(src.join("a.rs"), b"fn a() {}"));
        ok(std::fs::rename(src.join("a.rs"), src.join("b.rs")));
        ok(std::fs::write(src.join("gone.rs"), b""));
        ok(std::fs::remove_file(src.join("gone.rs")));
        ok(std::fs::write(root.join("outside.rs"), b"not watched"));
        // A directory made, filled and renamed: its file is named where it is now.
        ok(std::fs::create_dir(src.join("new")));
        ok(std::fs::write(src.join("new/f.rs"), b"fn f() {}"));
        ok(std::fs::rename(src.join("new"), src.join("moved")));
        let batches = journal(&mut driver, "src", saved, |it| it.iter().any(|it| it.caught_up));
        let caught = some(batches.iter().position(|it| it.caught_up));
        assert!(batches[..caught].iter().all(|it| !it.caught_up));
        let files: Vec<&str> =
            batches.iter().flat_map(|it| &it.files).map(FileName::as_str).collect();
        for wanted in ["src/b.rs", "src/moved", "src/moved/f.rs"] {
            assert!(files.contains(&wanted), "{wanted} in {files:?}");
        }
        assert!(files.iter().all(|it| it.starts_with("src")), "{files:?}");
        // Unprivileged records have no names: a removal or an old name is its directory's.
        // The watched directory's own names lost are `whole` (one rule with the root's).
        let lost: Vec<_> = batches.iter().flat_map(|it| it.lost.iter().cloned()).collect();
        let whole: Vec<_> = batches.iter().filter_map(|it| it.whole).collect();
        assert!(whole.contains(&Lost::Unnamed), "{whole:?}");
        assert!(lost.iter().all(|(_, why)| *why == Lost::Unnamed) && whole.iter().all(|why| *why == Lost::Unnamed), "{lost:?} {whole:?}");
        let (volume_now, id_now, next) = usn(some(batches.last()).cursor);
        assert_eq!((volume_now, id_now), (volume, id));
        assert!(next > at);
        let cursors: Vec<i64> = batches.iter().map(|it| usn(it.cursor).2).collect();
        assert!(cursors.windows(2).all(|it| it[0] <= it[1]), "{cursors:?}");
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    #[test]
    fn a_cursor_of_another_journal_is_a_reset() {
        let root = dir("journal-reset");
        ok(std::fs::create_dir_all(root.join("src")));
        let mut driver = ok(Iocp::new(&root, 1));
        let first = journal(&mut driver, "src", Cursor::None, |it| !it.is_empty());
        let (volume, id, next) = usn(first[0].cursor);
        for since in [
            Cursor::Usn { volume, journal: id.wrapping_add(1), next },
            Cursor::Usn { volume: volume ^ 1, journal: id, next },
            Cursor::Sim { journal: 1, next: 2 },
        ] {
            let batches = journal(&mut driver, "src", since, |it| !it.is_empty());
            assert!(batches[0].caught_up, "{batches:?}");
            assert_eq!((batches[0].lost.as_slice(), batches[0].whole), (&[][..], Some(Lost::Reset)));
            let (volume_now, id_now, _) = usn(batches[0].cursor);
            assert_eq!((volume_now, id_now), (volume, id));
        }
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    #[test]
    fn stamps_of_a_file_a_directory_a_missing_name_and_links() {
        let root = dir("stamps");
        ok(std::fs::create_dir_all(root.join("a/d")));
        ok(std::fs::write(root.join("a/f"), b"hello"));
        // A junction needs no privilege; a symbolic link needs developer mode or elevation.
        let made = ok(std::process::Command::new(system().join("cmd.exe"))
            .args(["/d", "/c", "mklink", "/J"])
            .arg(root.join("a").join("j"))
            .arg(root.join("a").join("d"))
            .output());
        assert!(made.status.success(), "{made:?}");
        let symlink =
            std::os::windows::fs::symlink_file(root.join("a").join("f"), root.join("a").join("s"))
                .is_ok();
        let mut names = Names::default();
        for it in ["a/f", "a/d", "a/missing", "a/missing/deeper", "a/j", "a/s"] {
            assert!(names.push_str(it));
        }
        let stamps = ok(stamps(&root, &names));
        let (file, dir_, missing, deeper, junction, link) =
            (stamps[0], stamps[1], stamps[2], stamps[3], stamps[4], stamps[5]);
        assert!(
            file.is_file() && file.size == 5 && file.ino != 0 && file.mtime_ns != 0,
            "{file:?}"
        );
        assert_eq!(file.mode, 0o100644);
        assert!(dir_.is_dir() && dir_.mode == 0o040755, "{dir_:?}");
        assert_eq!((missing, deeper), (Stamp::GONE, Stamp::GONE));
        assert!(
            junction.is_link() && junction.mode == 0o120777 && junction.ino != dir_.ino,
            "{junction:?}"
        );
        match symlink {
            true => assert!(link.is_link() && link.ino != file.ino, "{link:?}"),
            false => assert_eq!(link, Stamp::GONE),
        }
        let mut driver = ok(Iocp::new(&root, 2));
        let seen = run(
            &mut driver,
            vec![
                Effect::Stamp { files: Arc::new(names.clone()), tag: Tag(1) },
                Effect::Entries { dir: name("a").into(), tag: Tag(2) },
                Effect::Entries { dir: name("a/missing").into(), tag: Tag(3) },
                Effect::Entries { dir: name("a/f").into(), tag: Tag(4) },
            ],
        );
        assert_eq!(seen[&1], Done::Stamped(stamps.clone()));
        // The listing's stamps are the ones a handle of each gives.
        let mut wanted = crate::ListingBuilder::new(name("a"));
        for (leaf, stamp) in [("d", dir_), ("f", file), ("j", junction)] {
            ok(wanted.push(leaf.as_bytes(), stamp));
        }
        if symlink {
            ok(wanted.push(b"s", link));
        }
        assert_eq!(seen[&2], Done::Entries(Box::new(ok(wanted.finish()))));
        assert!(
            matches!(seen[&3], Done::Failed(_)) && matches!(seen[&4], Done::Failed(_)),
            "{seen:?}"
        );
        // A write moves the file's stamp and no other.
        ok(std::fs::write(root.join("a/f"), b"hello, again"));
        let again = ok(super::stamps(&root, &names));
        assert!(again[0].moved(&file) && again[0].ino == file.ino && again[0].size == 12);
        assert_eq!(&again[1..5], &stamps[1..5]);
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    /// A flush of nothing watched, or of a `ReadDirectoryChangesW` watch, which has no
    /// position to wait for, fails naming why.
    #[test]
    fn a_flush_with_no_journal_fails_naming_why() {
        let root = dir("flush");
        ok(std::fs::create_dir_all(root.join("src")));
        let mut driver = ok(Iocp::new(&root, 1));
        let seen = run(&mut driver, vec![Effect::Flush { watch: Tag(7), tag: Tag(8) }]);
        assert!(
            matches!(&seen[&8], Done::Failed(why) if why.0.contains("nothing is watched")),
            "{seen:?}"
        );
        driver.submit(&mut vec![Effect::Watch { dir: name("src"), tag: Tag(7) }]);
        let mut effects =
            vec![Effect::Flush { watch: Tag(7), tag: Tag(9) }, Effect::Unwatch { tag: Tag(7) }];
        let (mut refused, mut ended) = (false, false);
        ok(run_until_idle(&mut driver, &mut effects, |it, _| match (it.tag.0, it.done) {
            (9, Done::Failed(why)) => refused = why.0.contains("no barrier"),
            (7, Done::Changed { .. }) => {}
            (7, Done::Unwatched) => ended = true,
            other => panic!("{other:?}"),
        }));
        assert!(refused && ended);
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    /// A flush of a journal's watch is told after the batch that names every file written
    /// before it, every round, with nothing written for it: one asked before the journal
    /// opened, one with a change before it, one with none (the live read is cancelled and
    /// asked again without waiting, as no record would wake it).
    #[test]
    fn a_journals_flush_follows_the_changes_before_it_and_writes_nothing() {
        let root = dir("journal-flush");
        let src = root.join("src");
        ok(std::fs::create_dir_all(&src));
        let mut driver = ok(Iocp::new(&root, 2));
        let mut out = Vec::new();
        let mut until = |driver: &mut Iocp, flush: Tag, heard: &mut Vec<FileName>| {
            let deadline = Instant::now() + Duration::from_secs(20);
            loop {
                assert!(
                    Instant::now() < deadline,
                    "the flush {flush:?} was never told; heard {heard:?}"
                );
                driver.poll(&mut out, Deadline::after(driver.now(), Duration::from_millis(50)));
                let mut told = false;
                for it in out.drain(..) {
                    match (it.tag, it.done) {
                        (Tag(7), Done::Journaled(batch)) => heard.extend(batch.files),
                        (tag, Done::Flushed) if tag == flush => told = true,
                        other => panic!("{other:?}"),
                    }
                }
                if told {
                    return;
                }
            }
        };
        let mut heard = Vec::new();
        driver.submit(&mut vec![
            Effect::Journal { dir: crate::DirName::Named(name("src")), since: Cursor::None, tag: Tag(7) },
            Effect::Flush { watch: Tag(7), tag: Tag(8) },
        ]);
        until(&mut driver, Tag(8), &mut heard);
        for round in 0..20u64 {
            let file = format!("src/deep/edit-{round}.rs");
            ok(std::fs::create_dir_all(src.join("deep")));
            ok(std::fs::write(root.join(&file), b"edited"));
            heard.clear();
            let flush = Tag(100 + round);
            driver.submit(&mut vec![Effect::Flush { watch: Tag(7), tag: flush }]);
            until(&mut driver, flush, &mut heard);
            assert!(heard.contains(&name(&file)), "round {round}: told before {file}: {heard:?}");
            // Nothing changed since: told all the same.
            let quiet = Tag(1000 + round);
            driver.submit(&mut vec![Effect::Flush { watch: Tag(7), tag: quiet }]);
            until(&mut driver, quiet, &mut heard);
        }
        let mut names: Vec<_> =
            ok(std::fs::read_dir(&src)).map(|it| ok(it).file_name()).collect();
        names.sort();
        assert_eq!(names, ["deep"], "a flush writes nothing into the watched directory");
        let mut effects = vec![Effect::Unwatch { tag: Tag(7) }];
        ok(run_until_idle(&mut driver, &mut effects, |it, _| {
            assert!(matches!(it.done, Done::Journaled(_) | Done::Unwatched), "{it:?}");
        }));
        assert_eq!(driver.in_flight(), 0);
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    /// The slab of requests answers as the map of serial ids it replaces, over random makes,
    /// ends and lookups, a lookup by an ended request's handle included; and the id a head
    /// carries, which is all a packet hands back, is its request's handle.
    #[test]
    fn requests_agree_with_the_map_they_replace() {
        struct Model {
            tag: Tag,
            head: Head,
        }
        type Of = blaze_mem::Handle<Model>;
        for seed in 0..64 {
            let mut rng = crate::sim::Rng::new(seed);
            let mut slab: Slab<Model> = ok(Slab::new(1 << 12, MemTag::Io));
            let mut map: Map<u64, Tag, FixedState, Global> = Map::new(MapOpts { hasher: FixedState, alloc: Global, capacity: None });
            let mut next = 0u64;
            let (mut live, mut ended): (Vec<(u64, Of)>, Vec<(u64, Of)>) = (Vec::new(), Vec::new());
            for _ in 0..2000 {
                match rng.below(4) {
                    0 | 1 if live.len() < 1000 => {
                        let tag = Tag(rng.next_u64());
                        let handle = slab
                            .insert_with(|handle| Model { tag, head: Head::new(handle.to_bits()) });
                        assert!(map.insert(next, tag).is_none());
                        live.push((next, handle));
                        next += 1;
                    }
                    2 if !live.is_empty() => {
                        let (id, handle) = live.swap_remove(rng.index(live.len()));
                        assert_eq!(slab.remove(handle).map(|it| it.tag), map.remove(&id));
                        ended.push((id, handle));
                    }
                    _ if !live.is_empty() => {
                        let (id, handle) = live[rng.index(live.len())];
                        let model = some(slab.get(handle));
                        assert_eq!(Some(&model.tag), map.get(&id));
                        // SAFETY: the head of a model in the slab, which is alive.
                        let bits = unsafe { Head::id_of(model.head.overlapped()) };
                        assert_eq!(Of::from_bits(bits), handle);
                    }
                    _ => {}
                }
                if !ended.is_empty() {
                    let (id, handle) = ended[rng.index(ended.len())];
                    assert!(slab.get(handle).is_none() && !slab.contains(handle));
                    assert!(!map.contains_key(&id));
                }
                assert_eq!(slab.len(), map.len());
            }
        }
    }

    /// A packet of a request that has ended, come after its slot was given to another, names
    /// the ended one: it is dropped and counted, and the request now in the slot goes on.
    #[test]
    fn a_packet_of_a_request_ended_and_its_slot_reused_is_stale() {
        let root = dir("stale");
        ok(std::fs::create_dir_all(root.join("src")));
        let mut driver = ok(Iocp::new(&root, 1));
        driver.submit(&mut vec![Effect::Watch { dir: name("src"), tag: Tag(1) }]);
        let ended = driver.watches[&Tag(1)];
        let seen = run(&mut driver, vec![Effect::Unwatch { tag: Tag(1) }]);
        assert_eq!(seen[&1], Done::Unwatched);
        assert!(!driver.requests.contains(ended));
        driver.submit(&mut vec![Effect::Watch { dir: name("src"), tag: Tag(2) }]);
        let now = driver.watches[&Tag(2)];
        assert_eq!(now.index(), ended.index(), "the ended request's slot is reused");
        assert_ne!(now, ended);
        // The ended request's completion as the port hands it back had it come late: through
        // an `OVERLAPPED` whose head carries the ended request's handle.
        let late = Head::new(ended.to_bits());
        // SAFETY: `late` lives on this frame until after the loop below has taken the packet
        // (or the test has failed), and does not move.
        ok(unsafe { sys::post_head(driver.port.raw(), late.overlapped()) });
        let mut out = Vec::new();
        let deadline = Instant::now() + Duration::from_secs(5);
        while driver.stale() == 0 && Instant::now() < deadline {
            driver.poll(&mut out, Deadline::after(driver.now(), Duration::from_millis(10)));
        }
        assert_eq!(driver.stale(), 1);
        assert!(out.iter().all(|it| matches!(it.done, Done::Changed { .. })), "{out:?}");
        assert!(driver.requests.contains(now));
        let seen = run(&mut driver, vec![Effect::Unwatch { tag: Tag(2) }]);
        assert_eq!(seen[&2], Done::Unwatched);
        assert_eq!(driver.stale(), 1);
        drop(driver);
        drop(late);
        ok(std::fs::remove_dir_all(root));
    }

    /// Polls until `out` holds `n` completions.
    fn until(driver: &mut Iocp, out: &mut Vec<Completion>, n: usize) {
        let deadline = Instant::now() + Duration::from_secs(10);
        while out.len() < n {
            assert!(Instant::now() < deadline, "{out:?}");
            driver.poll(out, Deadline::after(driver.now(), Duration::from_millis(100)));
        }
    }

    /// A warm sync, stat and read of a file whose handle is kept: the read's bytes are the
    /// one allocation on the polling thread (the sync and stat run on the driver's threads).
    #[test]
    fn a_warm_sync_stat_and_read_allocate_only_the_read() {
        let root = dir("budget-files");
        ok(std::fs::write(root.join("f"), b"hello"));
        let mut driver = ok(Iocp::new(&root, 2));
        let file = name("f");
        let mut effects = Vec::with_capacity(8);
        let mut out = Vec::with_capacity(64);
        for round in 0..4 {
            let mut asked = vec![
                Effect::Sync { file: file.clone(), tag: Tag(1) },
                Effect::Stat { file: file.clone(), tag: Tag(2) },
                Effect::Read { file: file.clone(), at: 0, len: 5, tag: Tag(3) },
            ];
            out.clear();
            let ((), used) = blaze_alloc_count::measure(|| {
                effects.append(&mut asked);
                driver.submit(&mut effects);
                until(&mut driver, &mut out, 3);
            });
            assert!(out.iter().all(|it| !matches!(it.done, Done::Failed(_))), "{out:?}");
            let read = some(out.iter().find(|it| it.tag == Tag(3)));
            assert_eq!(read.done, Done::Read(b"hello".to_vec()));
            if round > 0 {
                assert!(
                    used.allocations <= 1,
                    "a warm sync, stat and read made {} allocations; the read's bytes are one",
                    used.allocations
                );
            }
        }
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    #[test]
    fn synchronous_send_failures_drain_the_queue_in_order() {
        let root = dir("refused-sends");
        let mut driver = ok(Iocp::new(&root, 1));
        // A listening socket deterministically refuses sends without posting packets.
        let listener = ok(std::net::TcpListener::bind("127.0.0.1:0"));
        let socket: OwnedSocket = listener.into();
        ok(driver.port.associate(net::raw(&socket).as_handle()));
        let conn = adopt(&mut driver.conns, socket);
        let (id, connection) = ok(driver.connection(conn));
        const COUNT: usize = 4096;
        for n in 0..COUNT {
            connection.sends.push_back((Tag(ok(u64::try_from(n))), vec![1]));
        }
        let first = some(driver.serve_sends(id));
        driver.put(first);
        assert!(driver.requests.is_empty());
        assert_eq!(driver.ready.len(), COUNT);
        for (n, completion) in driver.ready.iter().enumerate() {
            assert_eq!(completion.tag, Tag(ok(u64::try_from(n))));
            assert!(matches!(completion.done, Done::Broken { .. }));
        }
    }

    #[test]
    fn positional_writes_cannot_select_overlapped_append() {
        let root = dir("positional");
        ok(std::fs::write(root.join("file"), b"before"));
        let mut driver = ok(Iocp::new(&root, 1));
        let seen = run(
            &mut driver,
            vec![
                Effect::WriteAt {
                    file: name("file"),
                    at: u64::MAX,
                    bytes: vec![1],
                    tag: Tag(1),
                },
                Effect::Read { file: name("file"), at: i64::MAX.unsigned_abs(), len: 1, tag: Tag(2) },
            ],
        );
        assert!(matches!(&seen[&1], Done::Failed(_)));
        assert!(matches!(&seen[&2], Done::Failed(_)));
        assert!(!driver.readers.contains_key(&name("file")));
        assert_eq!(ok(std::fs::read(root.join("file"))).as_slice(), b"before");
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    #[test]
    fn a_rename_forgets_handles_reopened_while_it_was_queued() {
        let root = dir("rename-overlap");
        ok(std::fs::write(root.join("old"), b"before"));
        let mut driver = ok(Iocp::new(&root, 1));
        let old = name("old");
        // Hold the rename in the backlog until both caches have reopened its source.
        driver.at_threads = WORK;
        driver.submit(&mut vec![Effect::RenameUnsynced {
            from: old.clone(),
            to: name("moved"),
            tag: Tag(1),
        }]);
        driver.at_threads = 0;
        let (read, _) = ok(driver.cached(&old, files::Access::Read));
        let (append, _) = ok(driver.cached(&old, files::Access::Append));
        release(&mut driver.files, append);

        let mut out = Vec::new();
        until(&mut driver, &mut out, 1);
        assert_eq!(out[0].done, Done::Renamed);
        assert!(!driver.readers.contains_key(&old));
        assert!(!driver.appenders.contains_key(&old));
        // The old read is still live until its last user releases it.
        assert!(driver.files.contains(read));
        release(&mut driver.files, read);
        assert!(!driver.files.contains(read));
        let seen = run(&mut driver, vec![Effect::Append {
            file: old,
            bytes: b"after".to_vec(),
            tag: Tag(2),
        }]);
        assert_eq!(seen[&2], Done::Appended);
        assert_eq!(ok(std::fs::read(root.join("old"))).as_slice(), b"after");
        assert_eq!(ok(std::fs::read(root.join("moved"))).as_slice(), b"before");
    }

    fn patterned(size: usize, salt: u8) -> Vec<u8> {
        (0..size)
            .map(|n| {
                let [lo, hi, ..] = n.to_le_bytes();
                lo.wrapping_mul(31) ^ hi ^ salt
            })
            .collect()
    }

    /// Whole reads, which run on the driver's threads, each opening the file it reads: every
    /// byte of a file of any size, nothing of a missing one, and the file a rename put over the
    /// name since, not the one a kept handle of the name's has open.
    #[test]
    fn whole_reads_are_exact_and_see_a_file_renamed_over_theirs() {
        let root = dir("whole");
        let sizes = [0, 1, 4096, (64 << 10) + 3];
        for (n, &size) in sizes.iter().enumerate() {
            ok(std::fs::write(root.join(format!("f{n}")), patterned(size, 0)));
        }
        let mut driver = ok(Iocp::new(&root, 2));
        let mut asked: Vec<_> = (0..sizes.len())
            .map(|n| Effect::ReadAll { file: name(&format!("f{n}")), tag: Tag(ok(u64::try_from(n))) })
            .collect();
        asked.push(Effect::ReadAll { file: name("missing"), tag: Tag(99) });
        let seen = run(&mut driver, asked);
        for (n, &size) in sizes.iter().enumerate() {
            assert_eq!(seen[&ok(u64::try_from(n))], Done::Read(patterned(size, 0)), "{size} bytes");
        }
        assert_eq!(seen[&99], Done::Read(Vec::new()));
        let last = name(&format!("f{}", sizes.len() - 1));
        let seen =
            run(&mut driver, vec![Effect::Read { file: last.clone(), at: 1, len: 2, tag: Tag(1) }]);
        assert_eq!(seen[&1], Done::Read(patterned(3, 0)[1..].to_vec()));
        assert!(driver.readers.contains_key(&last), "a read at an offset keeps its handle by name");
        ok(std::fs::write(root.join("new"), patterned(5000, 7)));
        ok(std::fs::rename(root.join("new"), root.join(last.as_str())));
        let seen = run(&mut driver, vec![Effect::ReadAll { file: last, tag: Tag(2) }]);
        assert_eq!(seen[&2], Done::Read(patterned(5000, 7)));
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    /// A warm batch of whole reads: the driver's threads allocate at most each one's bytes,
    /// the polling thread nothing.
    #[test]
    fn a_warm_batch_of_whole_reads_allocates_only_their_bytes() {
        let root = dir("budget-whole");
        const FILES: usize = 64;
        for n in 0..FILES {
            ok(std::fs::write(root.join(format!("f{n}")), patterned(20 << 10, ok(u8::try_from(n)))));
        }
        let files: Vec<_> = (0..FILES).map(|n| name(&format!("f{n}"))).collect();
        let mut driver = ok(Iocp::new(&root, 4));
        let mut effects = Vec::with_capacity(FILES);
        let mut out = Vec::with_capacity(FILES);
        for round in 0..4 {
            let mut asked: Vec<_> = files
                .iter()
                .enumerate()
                .map(|(n, file)| Effect::ReadAll { file: file.clone(), tag: Tag(ok(u64::try_from(n))) })
                .collect();
            out.clear();
            let before = driver.thread_allocations.load(core::sync::atomic::Ordering::Relaxed);
            let ((), used) = blaze_alloc_count::measure(|| {
                effects.append(&mut asked);
                driver.submit(&mut effects);
                until(&mut driver, &mut out, FILES);
            });
            let threads =
                driver.thread_allocations.load(core::sync::atomic::Ordering::Relaxed) - before;
            for done in &out {
                assert_eq!(done.done, Done::Read(patterned(20 << 10, ok(u8::try_from(done.tag.0)))));
            }
            if round > 0 {
                assert_eq!(used.allocations, 0, "the polling thread, for {FILES} whole reads");
                assert!(
                    threads <= ok(u64::try_from(FILES)),
                    "the threads made {threads} allocations for {FILES} whole reads"
                );
            }
        }
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    /// Reads at offsets of a file whose handle is kept, which the cache holds: their calls end
    /// them at once, so they post no packet, and each still gives its bytes.
    #[test]
    fn cached_reads_that_end_at_once_post_no_packet() {
        let root = dir("skip");
        let whole = patterned(4096, 3);
        ok(std::fs::write(root.join("f"), &whole));
        let mut driver = ok(Iocp::new(&root, 1));
        let file = name("f");
        const READS: u64 = 64;
        let asked = (0..READS)
            .map(|n| Effect::Read { file: file.clone(), at: n * 61, len: 16, tag: Tag(n) })
            .collect();
        let packets = driver.packets;
        let seen = run(&mut driver, asked);
        for n in 0..READS {
            let at = ok(usize::try_from(n * 61));
            assert_eq!(seen[&n], Done::Read(whole[at..at + 16].to_vec()), "read {n}");
        }
        let posted = driver.packets - packets;
        assert!(posted < READS / 2, "{posted} of {READS} cached reads posted a packet");
        let at_end = run(
            &mut driver,
            vec![Effect::Read { file: file.clone(), at: 4090, len: 16, tag: Tag(0) }],
        );
        assert_eq!(at_end[&0], Done::Read(whole[4090..].to_vec()));
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    #[test]
    fn a_warm_timer_allocates_nothing() {
        let root = dir("budget-timer");
        let mut driver = ok(Iocp::new(root.path(), 1));
        let mut effects = Vec::with_capacity(4);
        let mut out = Vec::with_capacity(16);
        for round in 0..4 {
            out.clear();
            let ((), used) = blaze_alloc_count::measure(|| {
                effects.push(Effect::Timer { after: Duration::ZERO, tag: Tag(round) });
                driver.submit(&mut effects);
                until(&mut driver, &mut out, 1);
            });
            assert_eq!(out[0].done, Done::Fired);
            if round > 0 {
                assert_eq!(used.allocations, 0, "a warm timer's arm and fire");
            }
        }
    }

    /// The allocations of what `out` carries of a watch's changes: each `Done::Changed`'s list
    /// and the names in it.
    fn changes(out: &[Completion]) -> u64 {
        out.iter()
            .map(|it| {
                if let Done::Changed { files, .. } = &it.done {
                    u64::from(files.capacity() > 0) + ok(u64::try_from(files.len()))
                } else {
                    0
                }
            })
            .sum()
    }

    /// A warm watch added, told of a file written under it, and removed: what it allocates on
    /// the polling thread is what its changes carry.
    #[test]
    fn a_warm_watch_allocates_only_its_changes() {
        let root = dir("budget-watch");
        ok(std::fs::create_dir_all(root.join("src")));
        let mut driver = ok(Iocp::new(&root, 1));
        let mut effects = Vec::with_capacity(4);
        let mut out = Vec::with_capacity(64);
        let wanted = name("src/f.rs");
        for round in 0..4u64 {
            let (watch, unwatch) =
                (Effect::Watch { dir: name("src"), tag: Tag(1) }, Effect::Unwatch { tag: Tag(1) });
            out.clear();
            let ((), added) = blaze_alloc_count::measure(|| {
                effects.push(watch);
                driver.submit(&mut effects);
                driver.poll(&mut out, Deadline::PASSED);
            });
            ok(std::fs::write(root.join("src/f.rs"), round.to_ne_bytes()));
            let mut used = added.allocations;
            let deadline = Instant::now() + Duration::from_secs(10);
            let heard = |out: &[Completion]| {
                out.iter().any(
                    |it| matches!(&it.done, Done::Changed { files, .. } if files.contains(&wanted)),
                )
            };
            while !heard(&out) {
                assert!(Instant::now() < deadline, "{out:?}");
                let until = Deadline::after(driver.now(), Duration::from_millis(50));
                let (_, polled) =
                    blaze_alloc_count::measure(|| driver.poll(&mut out, until));
                used += polled.allocations;
            }
            let ((), removed) = blaze_alloc_count::measure(|| {
                effects.push(unwatch);
                driver.submit(&mut effects);
                while !out.iter().any(|it| it.done == Done::Unwatched) {
                    assert!(Instant::now() < deadline + Duration::from_secs(10), "{out:?}");
                    driver.poll(&mut out, Deadline::after(driver.now(), Duration::from_millis(50)));
                }
            });
            used += removed.allocations;
            assert!(
                out.iter().all(|it| matches!(it.done, Done::Changed { .. } | Done::Unwatched)),
                "{out:?}"
            );
            if round > 0 {
                let payload = changes(&out);
                assert!(
                    used <= payload,
                    "a warm watch made {used} allocations; its changes carry {payload}"
                );
            }
        }
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }

    /// A warm send and receive on a connection, each handed the buffer the last gave back,
    /// allocate nothing.
    #[test]
    fn a_warm_connection_sends_and_receives_into_buffers_handed_back() {
        let root = dir("budget-conn");
        let mut driver = ok(Iocp::new(&root, 1));
        let mut out = Vec::with_capacity(16);
        driver.submit(&mut vec![Effect::Listen {
            at: Address::Tcp(ok("127.0.0.1:0".parse())),
            options: crate::sockopt::Tcp::DEFAULT,
            tag: Tag(1),
        }]);
        let at = some(driver.local_addr(Tag(1)));
        driver.submit(&mut vec![Effect::Connect { at: Address::Tcp(at), options: crate::sockopt::Tcp::DEFAULT, tag: Tag(2) }]);
        until(&mut driver, &mut out, 2);
        let (mut server, mut client) = (None, None);
        for it in out.drain(..) {
            match it.done {
                Done::Accepted { conn } => server = Some(conn),
                Done::Connected { conn } => client = Some(conn),
                other => panic!("{other:?}"),
            }
        }
        let (server, client) = (some(server), some(client));
        let mut effects = Vec::with_capacity(4);
        let (mut sending, mut receiving) = (Vec::new(), Vec::new());
        for round in 0..4 {
            sending.extend_from_slice(b"ping");
            receiving.clear();
            out.clear();
            let ((), used) = blaze_alloc_count::measure(|| {
                let (bytes, into) = (core::mem::take(&mut sending), core::mem::take(&mut receiving));
                effects.push(Effect::Send { conn: client, bytes, tag: Tag(3) });
                effects.push(Effect::Recv { conn: server, most: 64, into, tag: Tag(4) });
                driver.submit(&mut effects);
                until(&mut driver, &mut out, 2);
            });
            if round > 0 {
                assert_eq!(
                    used.allocations, 0,
                    "round {round}: a warm send and receive, their buffers reused"
                );
            }
            out.sort_by_key(|it| it.tag);
            match &mut out[..] {
                [
                    Completion { tag: Tag(3), done: Done::Sent(sent) },
                    Completion { tag: Tag(4), done: Done::Read(read) },
                ] if sent.is_empty() && read == b"ping" => {
                    (sending, receiving) = (core::mem::take(sent), core::mem::take(read));
                }
                other => panic!("{other:?}"),
            }
        }
        assert!(
            sending.capacity() >= 4 && receiving.capacity() >= 64,
            "the buffers keep their room"
        );
        let seen = run(
            &mut driver,
            vec![
                Effect::Hangup { conn: client, tag: Tag(5) },
                Effect::Hangup { conn: server, tag: Tag(6) },
                Effect::Unlisten { tag: Tag(1) },
            ],
        );
        assert_eq!(
            (&seen[&5], &seen[&6], &seen[&1]),
            (&Done::HungUp, &Done::HungUp, &Done::Unlistened)
        );
        assert!(driver.conns.is_empty(), "a hung-up connection is closed once nothing is on it");
        drop(driver);
        ok(std::fs::remove_dir_all(root));
    }
}
