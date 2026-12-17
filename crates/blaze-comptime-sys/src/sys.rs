//! THE CORE: the system layer's state and its one machine (C5), sans-IO. child.rs's C
//! functions are thin: each turns its C arguments into one call here, and when the call needs
//! the host, drives [`Sys::next_effect`] and [`Sys::step`] until [`Sys::state`] is
//! [`SysState::Done`], then takes [`Sys::result`]. Nothing here touches memory it was not
//! handed, a descriptor of the real process, or a clock.
//!
//! What the child holds (comptime-native.md, "The system layer"):
//!
//! - DESCRIPTORS: a table of at most [`Limits::most_fds`] numbers, each naming an open
//!   description (shared by `dup`, so an offset is shared as on the real system). A file opened
//!   for reading is looked up ONCE with [`Want::Read`] and held whole: `read`, `pread`, `lseek`
//!   and `fstat` are answered from those bytes, and nothing crosses again. A file is at most
//!   [`Limits::most_file`] bytes and all held bytes at most [`Limits::most_held`]: past either,
//!   `open` fails with `EFBIG` (the lookup is on the host's read list all the same, with what it
//!   saw, so a change to the file still reruns the call). A directory opened for reading is a
//!   stub until `fdopendir` lists it. A file opened for writing (the output root only: the host
//!   refuses the rest with `EROFS` and a finding) keeps a shadow of its bytes so `O_RDWR`,
//!   `O_APPEND` and `fstat` are answered here; each write crosses as `WriteFile`.
//! - DIRECTORY STREAMS: a listing, asked once ([`Want::List`]), served `.`, `..`, then the
//!   names in the host's (sorted) order; an entry's type is unknown (`DT_UNKNOWN`), as a listing
//!   carries none, so a caller that needs it stats, which is a recorded lookup.
//! - THE ENVIRONMENT: each `getenv` of a name not yet asked crosses as `Env`, so the host
//!   records the fact (present with its digest, or asked-and-absent: the decision of
//!   2026-11-20, so setting it later reruns the call); `setenv` and `unsetenv` change a local
//!   overlay only. Every answer is its own allocation, so a pointer `getenv` returned stays
//!   valid until that name is set again, as POSIX allows.
//! - THE WORKING DIRECTORY: asked once at the start; `chdir` is a lookup; every path that
//!   crosses is absolute (the cwd joined, `.` and `..` resolved lexically: a root holds no link).
//! - SPAWNED COMMANDS: std's `Command` on posix_spawn, emulated: `pipe` makes a local pipe,
//!   file actions are recorded, `posix_spawnp` crosses ONCE as `Spawn` and its answer fills the
//!   pipes its actions put on 1 and 2 (a stream left inherited is written to the run's own
//!   stream with `Write`); `poll`, `read` and `waitpid` are then local.

#![blaze::sans_io]

use blaze_comptime::{
    Answer, Call, ClockKind, FileKind, Guest, GuestEffect, GuestError, GuestEvent, GuestOpts, Nanos, Stream, SysError, Want,
    WireLimits, Words,
};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::{BTreeMap, Vec}, replace_linear, swap_linear, take_option};

use crate::errno::{Errno, Os};
use crate::plant::SysPlant;

/// The caps of one child's layer (D165: a field each).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Limits {
    /// Descriptors open at once (`EMFILE` past it).
    pub most_fds: u32 = 256,
    /// The bytes of one file held open (`EFBIG` past it).
    pub most_file: u64 = 64 << 20,
    /// The bytes of every file held open together (`EFBIG` past it).
    pub most_held: u64 = 512 << 20,
    /// The bytes of one path (`ENAMETOOLONG` past it), the wire's name cap.
    pub most_path: u32 = 4096,
    /// Variables asked or set (`ENOMEM` past it, from `setenv`; a fault from `getenv`).
    pub most_env: u32 = 4096,
    /// Commands spawned in one run (`EAGAIN` past it).
    pub most_spawns: u32 = 256,
    /// The page size `sysconf(_SC_PAGESIZE)` answers: the system's (16 KiB on macOS arm64; the
    /// kernel's on Linux, which the launcher reads from the auxiliary vector).
    pub page: u64,
}

/// The system's numbers the layer reads in C arguments and writes in answers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Consts {
    pub o_accmode: i32,
    pub o_wronly: i32,
    pub o_rdwr: i32,
    pub o_append: i32,
    pub o_creat: i32,
    pub o_trunc: i32,
    pub o_excl: i32,
    pub o_directory: i32,
    pub at_fdcwd: i32,
    pub at_removedir: i32,
    pub map_shared: i32,
    pub map_private: i32,
    pub map_fixed: i32,
    pub map_anon: i32,
    /// Flags allowed beside `MAP_PRIVATE | MAP_ANON`: `MAP_NORESERVE`, and `MAP_STACK` on Linux.
    pub map_harmless: i32,
    pub f_dupfd_cloexec: i32,
    pub sc_pagesize: i32,
    pub sc_nprocessors_conf: i32,
    pub sc_nprocessors_onln: i32,
    pub clock_realtime: i32,
    /// Every clock id read as the monotonic clock (monotonic, raw, uptime, boot, CPU time).
    pub clocks_monotonic: &'static [i32],
}

/// macOS arm64 (`sys/fcntl.h`, `sys/mman.h`, `unistd.h`, `time.h`).
pub const MAC: Consts = Consts {
    o_accmode: 3,
    o_wronly: 1,
    o_rdwr: 2,
    o_append: 0x8,
    o_creat: 0x200,
    o_trunc: 0x400,
    o_excl: 0x800,
    o_directory: 0x100000,
    at_fdcwd: -2,
    at_removedir: 0x80,
    map_shared: 0x1,
    map_private: 0x2,
    map_fixed: 0x10,
    map_anon: 0x1000,
    map_harmless: 0x40,
    f_dupfd_cloexec: 67,
    sc_pagesize: 29,
    sc_nprocessors_conf: 57,
    sc_nprocessors_onln: 58,
    clock_realtime: 0,
    // CLOCK_MONOTONIC_RAW, _RAW_APPROX, CLOCK_MONOTONIC, CLOCK_UPTIME_RAW, _RAW_APPROX,
    // CLOCK_PROCESS_CPUTIME_ID, CLOCK_THREAD_CPUTIME_ID.
    clocks_monotonic: &[4, 5, 6, 8, 9, 12, 16],
};

/// Linux glibc. The two supported architectures use different O_DIRECTORY bits.
pub const LINUX: Consts = Consts {
    o_accmode: 3,
    o_wronly: 1,
    o_rdwr: 2,
    o_append: 0x400,
    o_creat: 0x40,
    o_trunc: 0x200,
    o_excl: 0x80,
    o_directory: if cfg!(target_arch = "x86_64") { 0x10000 } else { 0x4000 },
    at_fdcwd: -100,
    at_removedir: 0x200,
    map_shared: 0x1,
    map_private: 0x2,
    map_fixed: 0x10,
    map_anon: 0x20,
    map_harmless: 0x4000 | 0x20000,
    f_dupfd_cloexec: 1030,
    sc_pagesize: 30,
    sc_nprocessors_conf: 83,
    sc_nprocessors_onln: 84,
    clock_realtime: 0,
    // CLOCK_MONOTONIC, _PROCESS_CPUTIME_ID, _THREAD_CPUTIME_ID, _MONOTONIC_RAW,
    // _MONOTONIC_COARSE, _BOOTTIME (CLOCK_REALTIME_COARSE, 5, is the wall clock: see `clock`).
    clocks_monotonic: &[1, 2, 3, 4, 6, 7],
};

pub const fn consts(os: Os) -> &'static Consts {
    match os {
        Os::Mac => &MAC,
        Os::Linux => &LINUX,
    }
}

pub const PROT_READ: i32 = 1;
pub const PROT_WRITE: i32 = 2;

/// Whether an `mmap` may reach the process's own definition: anonymous private memory only,
/// readable or writable or neither, at an address the kernel picks. Refused: a file mapping
/// (there is no real descriptor), `MAP_SHARED` (nothing is shared with anyone), `MAP_FIXED`
/// (it could replace the launcher's own pages), `MAP_JIT` and `PROT_EXEC` (code comes from
/// records only), each with `EPERM` and a finding (child.rs).
pub fn mmap_allowed(os: Os, prot: i32, flags: i32, fd: i32) -> Result<(), Errno> {
    let c = consts(os);
    let base = c.map_private | c.map_anon;
    if fd != -1 || prot & !(PROT_READ | PROT_WRITE) != 0 || flags & base != base || flags & !(base | c.map_harmless) != 0 {
        return Err(Errno::Perm);
    }
    Ok(())
}

/// Whether an `mprotect` may reach the process's own definition: no `PROT_EXEC`.
pub fn mprotect_allowed(prot: i32) -> Result<(), Errno> {
    if prot & !(PROT_READ | PROT_WRITE) != 0 { Err(Errno::Perm) } else { Ok(()) }
}

/// A descriptor's number.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Fd(pub i32);

impl Fd {
    fn index(self) -> Result<usize, Errno> {
        match usize::try_from(self.0) {
            Ok(index) => Ok(index),
            Err(_) => Err(Errno::BadF),
        }
    }
}

// Both conversions are exact for 32- and 64-bit targets.
fn byte_count(len: usize) -> u64 {
    u64::try_from(len).unwrap_or(u64::MAX)
}

fn native(value: u32) -> usize {
    usize::try_from(value).unwrap_or(usize::MAX)
}

/// What `fstat` and `stat` answer, before child.rs lays it out as the system's `struct stat`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StatOut {
    pub kind: Kind,
    pub len: u64,
    /// The first eight bytes of the digest of the path's one spelling: equal for one path on
    /// every host, and distinct paths differ (std's `same_file` and `walkdir` compare these).
    pub ino: u64,
}

/// A file's type as `st_mode` holds it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    File,
    Dir,
    /// A standard stream or `/dev/null` (`S_IFCHR`).
    Char,
    /// A pipe (`S_IFIFO`).
    Fifo,
}

/// One directory entry (`readdir`): its name, NUL-ended, borrowed from the stream.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DirEnt<'s> {
    pub name: &'s [u8],
    pub ino: u64,
    /// The entry's place, for `d_seekoff` and `telldir`.
    pub at: u64,
}

/// What a finished call answers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ret {
    /// A count, a descriptor, a pid or zero.
    Int(i64),
    Nanos(u64),
    Stat(StatOut),
    /// `getenv`: the index of the answer ([`Sys::env_value`]), or `None` when unset.
    Env(Option<u32>),
    /// The bytes are in [`Sys::scratch`] (random bytes, a resolved path).
    Scratch,
    /// `getcwd`, `environ`: answered from the layer's state, read with its accessor.
    State,
}

/// The layer's state.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SysState {
    /// `Hello` and `Cwd` not yet answered.
    Starting,
    /// No call in flight.
    Ready,
    /// A call is with the host.
    Asking,
    /// A call is finished: [`Sys::result`] takes its answer.
    Done,
    /// `exit` or `abort` sent: nothing more crosses, and the launcher ends the process.
    Ended { code: i32 },
    /// The protocol broke ([`Fault`]): the launcher ends the process.
    Broken,
}

/// Why the layer cannot go on: the run ends, and the launcher reports it (rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fault {
    /// The guest machine refused a frame or a call.
    Guest(GuestError),
    /// A call while another is in flight, or a step with none.
    Busy { state: SysState },
    /// The host answered `Hello` with another protocol.
    Protocol { host: u32 },
    /// More variables asked than [`Limits::most_env`]: `getenv` has no failure value but
    /// NULL, and NULL would be a lie ("unset"), so the run ends.
    EnvFull { most: u32 },
    /// A wait no thread can end: `poll` with no descriptor ready and no timeout, a `futex`
    /// wait on a word that holds the value waited for, `pthread_join` of a thread.
    Deadlock,
}

impl From<GuestError> for Fault {
    fn from(error: GuestError) -> Fault {
        Fault::Guest(error)
    }
}

/// One open description.
enum Desc {
    /// 0, 1, 2 as inherited: reading 0 is the end of input; 1 and 2 cross as `Write`.
    Std(Option<Stream>),
    /// `/dev/null`: reads end, writes vanish.
    Null { access: i32, append: bool },
    File { file: usize, at: u64, append: bool, access: i32 },
    /// A directory opened by `open`: `read` is `EISDIR`; `fdopendir` lists it.
    DirStub { path: Vec<u8> },
    /// A directory stream: `.` and `..`, then `names` (NUL-ended words), from `next`
    /// (`byte_pos` tracks the next unread byte in `names`; `dir_ino` caches `ino_of(&path)`).
    Dir { path: Vec<u8>, names: Vec<u8>, next: u64, byte_pos: usize, dir_ino: u64 },
    PipeRead { pipe: u32 },
    PipeWrite { pipe: u32 },
}

struct Open {
    desc: Desc,
    refs: u32,
}

/// Independent opens share bytes but not offsets. A removed or replaced
/// file stays readable until its last open description closes.
struct File {
    path: Vec<u8>,
    bytes: Vec<u8>,
    refs: u32,
    ino: u64,
}

impl<'a> DropWith<Alloc<'a>> for File {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        (self.path, self.bytes).drop_with(alloc);
    }
}

struct Files {
    slots: Vec<File>,
    free: Vec<usize>,
    buckets: Vec<Vec<usize>>,
}

impl Files {
    fn bucket(&self, path: &[u8]) -> usize {
        let bucket = (ino_of(path) >> 1) % byte_count(self.buckets.len());
        usize::try_from(bucket).unwrap_or(usize::MAX)
    }

    fn lookup(&self, path: &[u8]) -> Option<usize> {
        if self.buckets.is_empty() {
            return None;
        }
        self.buckets[self.bucket(path)].iter().copied().find(|&i| &self.slots[i].path[..] == path)
    }

    fn index(&mut self, i: usize) using alloc: Alloc<'_> {
        let bucket = self.bucket(&self.slots[i].path);
        self.buckets[bucket].push(i);
    }

    fn rebuild(&mut self) using alloc: Alloc<'_> {
        for bucket in self.buckets.iter_mut() {
            bucket.clear();
        }
        while self.buckets.len() < self.slots.len().next_power_of_two() {
            self.buckets.push(Vec::new());
        }
        for i in 0..self.slots.len() {
            if !self.slots[i].path.is_empty() {
                self.index(i);
            }
        }
    }

    fn detach(&mut self, i: usize) using alloc: Alloc<'_> {
        if !self.slots[i].path.is_empty() {
            let bucket = self.bucket(&self.slots[i].path);
            let entries = &mut self.buckets[bucket];
            if let Some(at) = entries.iter().position(|&entry| entry == i) {
                entries.remove_swap(at);
            }
            self.slots[i].path.clear_and_free();
        }
    }

    fn release(&mut self, i: usize) -> u64 using alloc: Alloc<'_> {
        self.slots[i].refs -= 1;
        if self.slots[i].refs != 0 {
            return 0;
        }
        self.detach(i);
        let file = &mut self.slots[i];
        let len = file.bytes.len();
        file.bytes.clear_and_free();
        self.free.push(i);
        byte_count(len)
    }
}

/// Update a live path only after the host commits a move or removal.
/// An empty path marks an unlinked object, never a new spelling of root.
fn relocate(path: &mut Vec<u8>, from: &[u8], to: Option<&[u8]>) using alloc: Alloc<'_> {
    if to == Some(&path[..]) {
        path.clear();
        return;
    }
    let Some(rest) = path.strip_prefix(from) else { return };
    if !rest.is_empty() && !rest.starts_with(b"/") {
        return;
    }
    if let Some(to) = to {
        let mut target = Vec::from_slice(to);
        target.extend_from_slice(rest);
        replace_linear(path, target).drop_with(alloc);
    } else {
        path.clear();
    }
}

/// A local pipe.
struct Pipe {
    bytes: Vec<u8>,
    at: usize,
    writers: u32,
    readers: u32,
}

/// One answered variable: `NAME=value\0` in its own allocation, or an unset name.
struct Var {
    previous: Option<usize>,
    text: Vec<u8>,
    name_len: usize,
    set: bool,
}

impl Var {
    fn assign(&mut self, name: &[u8], value: &[u8], set: bool) using alloc: Alloc<'_> {
        self.text.clear();
        self.text.extend_from_slice(name);
        self.text.push(b'=');
        self.text.extend_from_slice(value);
        self.text.push(0);
        self.name_len = name.len();
        self.set = set;
    }
}

/// A spawn's recorded file actions (`posix_spawn_file_actions_*`).
struct Actions {
    /// `(fd, newfd)` in order.
    dup2: Vec<(i32, i32)>,
    chdir: Option<Vec<u8>>,
}

impl<'a> DropWith<Alloc<'a>> for Desc {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            Desc::Dir { path, names, .. } => (path, names).drop_with(alloc),
            Desc::DirStub { path } => path.drop_with(alloc),
            Desc::Std(_) | Desc::Null { .. } | Desc::File { .. } | Desc::PipeRead { .. } | Desc::PipeWrite { .. } => {}
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for Open {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.desc.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for Pipe {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.bytes.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for Var {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.text.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for Actions {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        (self.dup2, self.chdir).drop_with(alloc);
    }
}

const FIRST_PID: i32 = 100;

/// A spawned command, after its one crossing.
#[derive(Clone, Copy)]
struct Child {
    pid: i32,
    status: i32,
    reaped: bool,
}

/// A resolved spawn destination. Never retain mutable action handles across a host call.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Sink {
    Pipe(u32),
    Forward(Stream),
    Discard,
}

/// The chain of steps one C call takes across the wire.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Pending {
    None,
    Hello,
    Cwd,
    /// `open` for reading: the lookup.
    OpenRead { flags: i32 },
    /// `open` for writing, step one: the file's bytes (or its absence).
    OpenWriteLook { flags: i32, want: Want },
    /// `open` for writing: creating/truncating the file (`truncated`: length is already 0).
    OpenWriteCreate { flags: i32, truncated: bool },
    Remove,
    Rename,
    /// `fdopendir` of a stub, or `open` with `O_DIRECTORY` (`opened`: the descriptor was made
    /// for this call, and is closed again if the lookup fails).
    List { fd: i32, opened: bool },
    Stat,
    Chdir,
    Readlink,
    Realpath,
    Getenv,
    Environ,
    Args,
    Clock,
    /// `mach_wait_until`: the clock, then a sleep to the deadline.
    WaitClock { deadline: u64 },
    Random { len: u32 },
    Done { ret: i64 },
    /// A write into an output file at `at`, `len` bytes.
    WriteOut { open: u32, len: usize, at: usize, moves: bool },
    SetLen { open: u32, len: usize },
    Thread,
    Socket,
    Denied { errno: Errno },
    Spawn { sinks: [Sink; 2] },
    /// A spawned command's inherited stream written to the run's own.
    SpawnForward { sinks: [Sink; 2], status: i32, stderr: Option<Stream> },
}

/// [`Sys::new`]'s arguments.
pub struct SysOpts<'a> {
    pub os: Os,
    pub limits: Limits,
    pub wire: WireLimits = WireLimits::SHIPPED,
    pub alloc: Alloc<'a>,
}

/// The layer.
pub struct Sys<'a, P: Planted<SysPlant> = NoPlant> {
    os: Os,
    limits: Limits,
    plant: P,
    guest: Guest<'a>,
    state: SysState,
    pending: Pending,
    result: Result<Option<Result<Ret, Errno>>, Fault>,
    held: u64,
    spawned_split: usize,
    first_unreaped: usize,
    buffers: LinearGuard<(Buffers, Alloc<'a>), fn((Buffers, Alloc<'a>))>,
}

/// One allocator for the entire layer, including descriptors still open at shutdown.
struct Buffers {
    files: Files,
    first_free: usize,
    free_opens: Vec<u32>,
    fds: Vec<Option<u32>>,
    opens: Vec<Option<Open>>,
    pipes: Vec<Pipe>,
    vars: Vec<Var>,
    var_heads: BTreeMap<u64, usize>,
    env_all: Option<Vec<u8>>,
    args: Option<Vec<u8>>,
    cwd: Vec<u8>,
    actions: Vec<Option<Actions>>,
    children: Vec<Child>,
    /// The path of the call in flight, absolute and lexically resolved.
    path: Vec<u8>,
    /// A second path (`rename`'s target), and the spare a join is built in.
    path2: Vec<u8>,
    scratch: Vec<u8>,
    /// The spawn in flight's answer: its stdout then stderr, and where they part.
    spawned: Vec<u8>,
}

impl Buffers {
    // Stable indices back Ret::Env. A digest selects the chain, full bytes decide equality.
    fn insert_var(&mut self, #[blaze::consumes] mut var: Var) using alloc: Alloc<'_> {
        var.previous = self.var_heads.insert(ino_of(&var.text[..var.name_len]), self.vars.len());
        self.vars.push(var);
    }
    fn release((buffers, alloc): (Self, Alloc<'_>)) {
        let Self {
            files, first_free: _, free_opens, fds, opens, pipes, vars, var_heads, env_all, args, cwd, actions, children, path, path2, scratch, spawned,
        } = buffers;
        free_opens.drop_with(alloc);
        fds.drop_with(alloc);
        files.slots.drop_with_alloc_elems(alloc);
        files.free.drop_with(alloc);
        files.buckets.drop_with_alloc_elems(alloc);
        opens.drop_with_alloc_elems(alloc);
        pipes.drop_with_alloc_elems(alloc);
        vars.drop_with_alloc_elems(alloc);
        var_heads.drop_with(alloc);
        env_all.drop_with(alloc);
        args.drop_with(alloc);
        cwd.drop_with(alloc);
        actions.drop_with_alloc_elems(alloc);
        children.drop_with(alloc);
        path.drop_with(alloc);
        path2.drop_with(alloc);
        scratch.drop_with(alloc);
        spawned.drop_with(alloc);
    }
}

impl<'a> Sys<'a> {
    pub fn new(opts: SysOpts<'a>) -> Sys<'a> {
        Sys::new_planted(opts, NoPlant)
    }
}

fn ino_of(path: &[u8]) -> u64 {
    let digest = blaze_blake3::derive_key("blaze comptime-sys inode", path);
    // Never 0, which `readdir` callers read as a deleted entry.
    u64::from_le_bytes([digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7]]) | 1
}

/// Split-borrow helper: sends `call` through `guest` so callers can borrow fields of `Sys`
/// (like `self.buffers.0.path`, `self.buffers.0.opens`, or `self.buffers.0.spawned`) without cloning into a temporary `Vec`.
fn ask_guest(
    guest: &mut Guest<'_>,
    state: &mut SysState,
    pending: &mut Pending,
    call: &Call<'_>,
    next: Pending,
) -> Result<(), Fault> {
    if let Err(error) = guest.call(call) {
        *state = SysState::Broken;
        return Err(Fault::Guest(error));
    }
    *pending = next;
    *state = SysState::Asking;
    Ok(())
}

/// Whether `words` (NUL-terminated `NAME=value` entries) contains a variable named `name`.
fn words_has_var(words: &[u8], name: &[u8]) -> bool {
    for word in words.split_inclusive(|b| *b == 0) {
        let entry = word.strip_suffix(&[0]).unwrap_or(word);
        if entry.strip_prefix(name).is_some_and(|suffix| suffix.starts_with(b"=")) {
            return true;
        }
    }
    false
}

impl<'a, P: Planted<SysPlant>> Sys<'a, P> {
    pub fn new_planted(opts: SysOpts<'a>, plant: P) -> Sys<'a, P> {
        let alloc = opts.alloc;
        let buffers = Buffers {
            files: Files { slots: Vec::new(), free: Vec::new(), buckets: Vec::new() },
            first_free: 3,
            free_opens: Vec::new(),
            fds: Vec::new(),
            opens: Vec::new(),
            pipes: Vec::new(),
            vars: Vec::new(),
            var_heads: BTreeMap::new(),
            env_all: None,
            args: None,
            cwd: Vec::new(),
            actions: Vec::new(),
            children: Vec::new(),
            path: Vec::new(),
            path2: Vec::new(),
            scratch: Vec::new(),
            spawned: Vec::new(),
        };
        let release: fn((Buffers, Alloc<'a>)) = Buffers::release;
        let mut sys = Sys {
            os: opts.os,
            limits: opts.limits,
            plant,
            guest: Guest::new(GuestOpts { wire: opts.wire, alloc }),
            state: SysState::Starting,
            pending: Pending::Hello,
            result: Ok(None),
            held: 0,
            spawned_split: 0,
            first_unreaped: 0,
            buffers: LinearGuard::new((buffers, alloc), release),
        };
        with alloc = alloc {
            for (at, stream) in [(0, None), (1, Some(Stream::Out)), (2, Some(Stream::Err))] {
                sys.buffers.0.opens.push(Some(Open { desc: Desc::Std(stream), refs: 1 }));
                sys.buffers.0.fds.push(Some(at));
            }
        }
        // Even Hello can exceed a caller-supplied frame limit.
        if let Err(error) = sys.guest.call(&Call::Hello { protocol: blaze_comptime::PROTOCOL }) {
            sys.broke(Fault::Guest(error));
        }
        sys
    }

    pub fn os(&self) -> Os {
        self.os
    }

    pub fn limits(&self) -> Limits {
        self.limits
    }

    pub fn state(&self) -> SysState {
        self.state
    }

    /// The layer waits only on the host, which bounds its answers (host.rs).
    pub fn next_deadline(&self) -> Option<Nanos> {
        None
    }

    /// The frame to send, once per call.
    pub fn next_effect(&mut self) -> Option<GuestEffect<'_>> {
        self.guest.next_effect()
    }

    /// The host's answer to the call in flight.
    pub fn step(&mut self, now: Nanos, event: GuestEvent<'_>) -> Result<(), Fault> {
        if !matches!(self.state, SysState::Starting | SysState::Asking) {
            return Err(self.broke(Fault::Busy { state: self.state }));
        }
        if let Err(error) = self.guest.step(now, event) {
            return Err(self.broke(Fault::Guest(error)));
        }
        with alloc = self.buffers.1 {
            let got = match self.take() {
                Ok(got) => got,
                Err(fault) => return Err(self.broke(fault)),
            };
            self.advance(got)
        }
    }

    /// Consume a completed answer or report the fault that broke the layer.
    pub fn result(&mut self) -> Result<Result<Ret, Errno>, Fault> {
        let result = self.result?.ok_or(Fault::Busy { state: self.state })?;
        self.result = Ok(None);
        self.state = SysState::Ready;
        Ok(result)
    }

    /// Bytes an answer left: random bytes, a resolved path.
    pub fn scratch(&self) -> &[u8] {
        &self.buffers.0.scratch
    }

    /// The working directory, absolute.
    pub fn cwd(&self) -> &[u8] {
        &self.buffers.0.cwd
    }

    /// The answer `getenv` returned: `value\0`, valid until the name is set again.
    pub fn env_value(&self, at: u32) -> Option<&[u8]> {
        let var = self.buffers.0.vars.get(native(at))?;
        var.set.then(|| &var.text[var.name_len + 1..])
    }

    /// Every variable after [`Sys::environ`]: `NAME=value` words, NUL-ended.
    pub fn environ_words(&self) -> Option<&[u8]> {
        self.buffers.0.env_all.as_deref()
    }

    /// Derive the C environment pointers from writable storage before publication.
    #[cfg(feature = "child")]
    pub(crate) fn environ_words_mut(&mut self) -> Option<&mut [u8]> {
        match &mut self.buffers.0.env_all {
            Some(words) => Some(words.as_mut_slice()),
            None => None,
        }
    }

    /// The arguments after [`Sys::args`], `argv[0]` first, NUL-ended words.
    pub fn args_words(&self) -> Option<&[u8]> {
        self.buffers.0.args.as_deref()
    }

    /// C main may modify its argument strings in place.
    #[cfg(feature = "child")]
    pub(crate) fn args_words_mut(&mut self) -> Option<&mut [u8]> {
        match &mut self.buffers.0.args {
            Some(words) => Some(words.as_mut_slice()),
            None => None,
        }
    }

    /// The arguments (`_NSGetArgv`, the launcher's `argv`): one `Args` call, the first time.
    pub fn args(&mut self) -> Result<(), Fault> {
        self.begin()?;
        if self.buffers.0.args.is_some() {
            return self.finish(Ok(Ret::State));
        }
        self.ask(&Call::Args, Pending::Args)
    }

    fn broke(&mut self, fault: Fault) -> Fault {
        self.state = SysState::Broken;
        self.result = Err(fault);
        fault
    }

    // ---- asking -------------------------------------------------------------------------

    fn ask(&mut self, call: &Call<'_>, pending: Pending) -> Result<(), Fault> {
        ask_guest(&mut self.guest, &mut self.state, &mut self.pending, call, pending)
    }

    fn begin(&mut self) -> Result<(), Fault> {
        match self.state {
            SysState::Ready => Ok(()),
            state => Err(Fault::Busy { state }),
        }
    }

    fn finish(&mut self, result: Result<Ret, Errno>) -> Result<(), Fault> {
        self.pending = Pending::None;
        self.result = Ok(Some(result));
        self.state = SysState::Done;
        Ok(())
    }

    /// The path `raw` (from `at`: a directory descriptor or `AT_FDCWD`) as it crosses:
    /// absolute, resolved, in `self.buffers.0.path`.
    fn resolve_into_path(&mut self, at: i32, raw: &[u8]) -> Result<(), Errno> using alloc: Alloc<'_> {
        if raw.is_empty() {
            return Err(Errno::NoEnt);
        }
        if raw.len() > native(self.limits.most_path) {
            return Err(Errno::NameTooLong);
        }
        let buffers = &mut self.buffers.0;
        buffers.path.clear();
        if raw[0] != b'/' && !self.plant.has(SysPlant::CwdIgnored) {
            if at == consts(self.os).at_fdcwd {
                if buffers.cwd.is_empty() { return Err(Errno::NoEnt); }
                buffers.path.extend_from_slice(&buffers.cwd);
            } else {
                let open = buffers.fds.get(Fd(at).index()?).copied().flatten().ok_or(Errno::BadF)?;
                match buffers.opens.get(native(open)).and_then(Option::as_ref).map(|open| &open.desc) {
                    Some(Desc::DirStub { path } | Desc::Dir { path, .. }) => {
                        if path.is_empty() { return Err(Errno::NoEnt); }
                        buffers.path.extend_from_slice(path);
                    }
                    Some(Desc::Std(_) | Desc::Null { .. } | Desc::File { .. }
                        | Desc::PipeRead { .. } | Desc::PipeWrite { .. }) => return Err(Errno::NotDir),
                    None => return Err(Errno::BadF),
                }
            }
        }
        buffers.path.push(b'/');
        buffers.path.extend_from_slice(raw);
        // Resolve lexically: `.` dropped, `..` takes back a segment and stops at `/`.
        buffers.path2.clear();
        for segment in buffers.path[..].split(|b| *b == b'/') {
            match segment {
                b"" | b"." => {}
                b".." => {
                    let keep = buffers.path2.iter().rposition(|b| *b == b'/').unwrap_or(0);
                    buffers.path2.truncate(keep);
                }
                _ if segment.contains(&0) => return Err(Errno::Inval),
                _ => {
                    buffers.path2.push(b'/');
                    buffers.path2.extend_from_slice(segment);
                }
            }
        }
        if buffers.path2.is_empty() {
            buffers.path2.push(b'/');
        }
        swap_linear(&mut buffers.path, &mut buffers.path2);
        if buffers.path.len() > native(self.limits.most_path) {
            return Err(Errno::NameTooLong);
        }
        Ok(())
    }

    /// The answer, owned: bytes moved into `self.buffers.0.scratch` (one copy, from the guest's frame).
    fn take(&mut self) -> Result<Got, Fault> using alloc: Alloc<'_> {
        let answer = self.guest.answer()?;
        let buffers = &mut self.buffers.0;
        let scratch = &mut buffers.scratch;
        scratch.clear();
        Ok(match answer {
            Answer::Hello { protocol } => Got::Hello(protocol),
            Answer::File { bytes } => {
                scratch.extend_from_slice(bytes);
                Got::File
            }
            Answer::Stat { kind, len } => Got::Stat { kind, len },
            Answer::Listing { names } => {
                scratch.extend_from_slice(names.as_bytes());
                Got::Listing
            }
            Answer::Value { value } => {
                if let Some(value) = value {
                    scratch.extend_from_slice(value);
                }
                Got::Value { set: value.is_some() }
            }
            Answer::Words { words } => {
                scratch.extend_from_slice(words.as_bytes());
                Got::Words
            }
            Answer::Clock { ns } => Got::Clock(ns),
            Answer::Random { bytes } => {
                scratch.extend_from_slice(bytes);
                Got::Random
            }
            Answer::Done => Got::Done,
            Answer::Spawned { status, stdout, stderr } => {
                buffers.spawned.clear();
                buffers.spawned.extend_from_slice(stdout);
                buffers.spawned.extend_from_slice(stderr);
                self.spawned_split = stdout.len();
                Got::Spawned { status }
            }
            Answer::Bridge { .. } => Got::Done,
            Answer::Error(error) => Got::Error(error),
        })
    }

    fn scratch_owned(&mut self) -> Vec<u8> {
        replace_linear(&mut self.buffers.0.scratch, Vec::new())
    }

    fn path_owned(&self) -> Vec<u8> {
        with alloc = self.buffers.1 { Vec::from_slice(&self.buffers.0.path) }
    }

    /// The host has confirmed the open. Only now publish truncation to every alias.
    fn open_file(&mut self, flags: i32) -> Result<(), Fault> using alloc: Alloc<'_> {
        let c = consts(self.os);
        let buffers = &mut self.buffers.0;
        let files = &mut buffers.files;
        let file = if let Some(i) = files.lookup(&buffers.path) {
            let file = &mut files.slots[i];
            if flags & c.o_trunc != 0 {
                self.held -= byte_count(file.bytes.len());
                file.bytes.clear_and_free();
            }
            file.refs += 1;
            i
        } else {
            let len = byte_count(buffers.scratch.len());
            if len > self.limits.most_file || self.held.checked_add(len).is_none_or(|n| n > self.limits.most_held) {
                return self.finish(Err(Errno::FBig));
            }
            let file = File {
                ino: ino_of(&buffers.path),
                path: Vec::from_slice(&buffers.path),
                bytes: replace_linear(&mut buffers.scratch, Vec::new()),
                refs: 1,
            };
            let i = match files.free.pop() {
                Some(i) => {
                    replace_linear(&mut files.slots[i], file).drop_with(alloc);
                    i
                }
                None => {
                    files.slots.push(file);
                    files.slots.len() - 1
                }
            };
            if files.slots.len() > files.buckets.len() {
                files.rebuild();
            } else {
                files.index(i);
            }
            self.held += len;
            i
        };
        let desc = Desc::File { file, at: 0, append: flags & c.o_append != 0, access: flags & c.o_accmode };
        match self.install(desc) {
            Ok(fd) => self.finish(Ok(Ret::Int(i64::from(fd.0)))),
            Err(errno) => {
                self.held -= self.buffers.0.files.release(file);
                self.finish(Err(errno))
            }
        }
    }

    /// One step of the chain in flight, with the host's answer.
    fn advance(&mut self, got: Got) -> Result<(), Fault> using alloc: Alloc<'_> {
        let errno = |error: SysError| Errno::of(error);
        match (self.pending, got) {
            (Pending::Hello, Got::Hello(protocol)) if protocol == blaze_comptime::PROTOCOL => {
                self.ask(&Call::Cwd, Pending::Cwd)?;
                self.state = SysState::Starting;
                Ok(())
            }
            (Pending::Hello, Got::Hello(host)) => Err(self.broke(Fault::Protocol { host })),
            // Mounts::NONE deliberately has no working directory. Keep it empty
            // so relative lookups fail with ENOENT until an absolute chdir.
            (Pending::Cwd, Got::Value { set })
                if !set || (self.scratch().starts_with(b"/")
                    && !self.scratch().contains(&0)
                    && self.scratch().len() <= native(self.limits.most_path)) => {
                let buffers = &mut self.buffers.0;
                buffers.cwd.clear();
                buffers.cwd.extend_from_slice(&buffers.scratch);
                self.pending = Pending::None;
                self.state = SysState::Ready;
                Ok(())
            }
            (Pending::OpenRead { flags }, Got::File) => self.open_file(flags),
            // A directory opened without `O_DIRECTORY` opens, as on the real system; reading it
            // is `EISDIR` and `fdopendir` lists it.
            (Pending::OpenRead { .. }, Got::Error(SysError::IsADir)) => {
                let path = self.path_owned();
                let opened = self.install(Desc::DirStub { path });
                self.finish(opened.map(|fd| Ret::Int(i64::from(fd.0))))
            }
            (Pending::List { fd, opened }, Got::Listing) => {
                let len = byte_count(self.buffers.0.scratch.len());
                if len > self.limits.most_file || self.held.checked_add(len).is_none_or(|total| total > self.limits.most_held) {
                    if opened {
                        self.close_pending(Fd(fd))?;
                    }
                    return self.finish(Err(Errno::FBig));
                }
                let Some(at) = usize::try_from(fd).ok().and_then(|fd| self.buffers.0.fds.get(fd).copied().flatten()) else {
                    return self.finish(Err(Errno::BadF));
                };
                let buffers = &mut self.buffers.0;
                let Some(open) = buffers.opens.get_mut_at(native(at)).and_then(Option::as_mut) else {
                    return self.finish(Err(Errno::BadF));
                };
                let Desc::DirStub { path } = &mut open.desc else {
                    return self.finish(Err(Errno::BadF));
                };
                let dir_ino = ino_of(path);
                let dir = Desc::Dir {
                    path: replace_linear(path, Vec::new()),
                    names: replace_linear(&mut buffers.scratch, Vec::new()),
                    next: 0,
                    byte_pos: 0,
                    dir_ino,
                };
                replace_linear(&mut open.desc, dir).drop_with(alloc);
                self.held += len;
                self.finish(Ok(Ret::Int(i64::from(fd))))
            }
            (Pending::List { fd, opened: true }, Got::Error(error)) => {
                self.close_pending(Fd(fd))?;
                self.finish(Err(errno(error)))
            }
            (Pending::OpenWriteLook { flags, want: Want::Read }, Got::File) => self.open_file(flags),
            (Pending::OpenWriteLook { flags, want: Want::Stat }, Got::Stat { kind, .. }) => {
                let c = consts(self.os);
                if flags & c.o_excl != 0 && flags & c.o_creat != 0 {
                    return self.finish(Err(Errno::Exist));
                }
                match kind {
                    FileKind::Dir => self.finish(Err(Errno::IsDir)),
                    FileKind::File => ask_guest(
                        &mut self.guest,
                        &mut self.state,
                        &mut self.pending,
                        &Call::SetLen { path: &self.buffers.0.path, len: 0 },
                        Pending::OpenWriteCreate { flags, truncated: true },
                    ),
                }
            }
            (Pending::OpenWriteLook { flags, .. }, Got::Error(SysError::NotFound)) if flags & consts(self.os).o_creat != 0 => {
                if flags & consts(self.os).o_trunc != 0 {
                    ask_guest(
                        &mut self.guest,
                        &mut self.state,
                        &mut self.pending,
                        &Call::SetLen { path: &self.buffers.0.path, len: 0 },
                        Pending::OpenWriteCreate { flags, truncated: true },
                    )
                } else {
                    let call = Call::WriteFile { path: &self.buffers.0.path, at: 0, bytes: &[] };
                    if !self.guest.wire_limits().call_fits(&call) {
                        return self.finish(Err(Errno::NameTooLong));
                    }
                    ask_guest(
                        &mut self.guest,
                        &mut self.state,
                        &mut self.pending,
                        &call,
                        Pending::OpenWriteCreate { flags, truncated: false },
                    )
                }
            }
            (Pending::OpenWriteCreate { flags, .. }, Got::Done) => self.open_file(flags),
            (Pending::Remove | Pending::Rename, Got::Done) => {
                let buffers = &mut self.buffers.0;
                let files = &mut buffers.files;
                if self.pending == Pending::Rename && buffers.path[..] == buffers.path2[..] {
                    return self.finish(Ok(Ret::Int(0)));
                }
                if self.pending == Pending::Rename {
                    if let Some(i) = files.lookup(&buffers.path2) {
                        files.detach(i);
                    }
                }
                if let Some(i) = files.lookup(&buffers.path) {
                    files.detach(i);
                    if self.pending == Pending::Rename {
                        swap_linear(&mut files.slots[i].path, &mut buffers.path2);
                        files.index(i);
                    }
                } else {
                    let from = &buffers.path[..];
                    let to = (self.pending == Pending::Rename).then_some(&buffers.path2[..]);
                    relocate(&mut buffers.cwd, from, to);
                    for open in buffers.opens.iter_mut().flatten() {
                        match &mut open.desc {
                            Desc::Dir { path, .. } | Desc::DirStub { path } => relocate(path, from, to),
                            Desc::File { .. } | Desc::Null { .. } | Desc::PipeRead { .. }
                            | Desc::PipeWrite { .. } | Desc::Std(_) => {}
                        }
                    }
                    if to.is_some() {
                        for file in files.slots.iter_mut() {
                            relocate(&mut file.path, from, to);
                        }
                        files.rebuild();
                    }
                }
                self.finish(Ok(Ret::Int(0)))
            }
            (Pending::Stat, Got::Stat { kind, len }) => {
                let kind = match kind {
                    FileKind::File => Kind::File,
                    FileKind::Dir => Kind::Dir,
                };
                let buffers = &self.buffers.0;
                let ino = match buffers.files.lookup(&buffers.path) {
                    Some(i) => buffers.files.slots[i].ino,
                    None => ino_of(&buffers.path),
                };
                self.finish(Ok(Ret::Stat(StatOut { kind, len, ino })))
            }
            (Pending::Chdir, Got::Stat { kind: FileKind::Dir, .. }) => {
                let buffers = &mut self.buffers.0;
                buffers.cwd.clear();
                buffers.cwd.extend_from_slice(&buffers.path);
                self.finish(Ok(Ret::Int(0)))
            }
            (Pending::Chdir, Got::Stat { kind: FileKind::File, .. }) => self.finish(Err(Errno::NotDir)),
            (Pending::Readlink, Got::Stat { .. }) => self.finish(Err(Errno::Inval)),
            (Pending::Realpath, Got::Stat { .. }) => {
                let buffers = &mut self.buffers.0;
                buffers.scratch.clear();
                buffers.scratch.extend_from_slice(&buffers.path);
                self.finish(Ok(Ret::Scratch))
            }
            (Pending::Getenv, Got::Value { set }) => {
                if self.buffers.0.scratch.contains(&0) {
                    return self.finish(Err(Errno::Inval));
                }
                let value = self.scratch_owned();
                let at = self.remember(&value, set);
                value.drop_with(alloc);
                let at = at?;
                self.finish(Ok(Ret::Env(set.then_some(at))))
            }
            (Pending::Environ, Got::Words) => {
                let words = if self.buffers.0.vars.is_empty() {
                    self.scratch_owned()
                } else {
                    let mut merged = Vec::new();
                    for word in self.buffers.0.scratch.split_inclusive(|b| *b == 0) {
                        let entry = word.strip_suffix(&[0]).unwrap_or(word);
                        let key = match entry.iter().position(|b| *b == b'=') {
                            Some(eq) => &entry[..eq],
                            None => entry,
                        };
                        if self.find_var(key).is_none() {
                            merged.extend_from_slice(word);
                        }
                    }
                    for var in self.buffers.0.vars.iter() {
                        if var.set {
                            merged.extend_from_slice(&var.text);
                        }
                    }
                    merged
                };
                replace_linear(&mut self.buffers.0.env_all, Some(words)).drop_with(alloc);
                self.finish(Ok(Ret::State))
            }
            (Pending::Args, Got::Words) => {
                let words = self.scratch_owned();
                replace_linear(&mut self.buffers.0.args, Some(words)).drop_with(alloc);
                self.finish(Ok(Ret::State))
            }
            (Pending::Clock, Got::Clock(ns)) => self.finish(Ok(Ret::Nanos(ns))),
            (Pending::WaitClock { deadline }, Got::Clock(now)) if deadline > now => {
                self.ask(&Call::Sleep { ns: deadline - now }, Pending::Done { ret: 0 })
            }
            (Pending::WaitClock { .. }, Got::Clock(_)) => self.finish(Ok(Ret::Int(0))),
            (Pending::Random { len }, Got::Random) if self.scratch().len() == native(len) => self.finish(Ok(Ret::Scratch)),
            (Pending::Done { ret }, Got::Done) => self.finish(Ok(Ret::Int(ret))),
            (Pending::WriteOut { open, len, at: data_at, moves }, Got::Done) => {
                let held = &mut self.held;
                let buffers = &mut self.buffers.0;
                let Some(Some(Open { desc: Desc::File { file, at: offset, .. }, .. })) = buffers.opens.get_mut_at(native(open)) else {
                    return self.finish(Err(Errno::BadF));
                };
                let shadow = &mut buffers.files.slots[*file].bytes;
                let end = data_at + len;
                if shadow.len() < end {
                    *held += byte_count(end - shadow.len());
                    shadow.resize(end, 0);
                }
                shadow[data_at..end].copy_from_slice(&buffers.path2[..len]);
                if moves {
                    *offset = byte_count(end);
                }
                self.finish(Ok(Ret::Int(byte_count(len).cast_signed())))
            }
            (Pending::SetLen { open, len }, Got::Done) => {
                let buffers = &mut self.buffers.0;
                let Some(Some(Open { desc: Desc::File { file, .. }, .. })) = buffers.opens.get(native(open)) else {
                    return self.finish(Err(Errno::BadF));
                };
                let shadow = &mut buffers.files.slots[*file].bytes;
                self.held = self.held - byte_count(shadow.len()) + byte_count(len);
                shadow.resize(len, 0);
                self.finish(Ok(Ret::Int(0)))
            }
            // The host refuses threads and sockets; the C caller is told what the real system
            // says when it cannot make one.
            (Pending::Thread, _) => self.finish(Err(Errno::Again)),
            (Pending::Socket, _) => self.finish(Err(Errno::Perm)),
            // The table's errno, whatever the host answered (call.rs `Denied`).
            (Pending::Denied { errno }, _) => self.finish(Err(errno)),
            (Pending::Spawn { sinks }, Got::Spawned { status }) => self.spawned_answer(sinks, status),
            (Pending::SpawnForward { sinks, status, stderr: Some(stream) }, Got::Done) => ask_guest(
                &mut self.guest,
                &mut self.state,
                &mut self.pending,
                &Call::Write { stream, bytes: &self.buffers.0.spawned[self.spawned_split..] },
                Pending::SpawnForward { sinks, status, stderr: None },
            ),
            (Pending::SpawnForward { sinks, status, stderr: None }, Got::Done) => {
                self.deliver_pipes(sinks);
                let Ok(index) = i32::try_from(self.buffers.0.children.len()) else {
                    return self.finish(Err(Errno::Again));
                };
                let pid = FIRST_PID + index;
                self.buffers.0.children.push(Child { pid, status, reaped: false });
                self.finish(Ok(Ret::Int(i64::from(pid))))
            }
            // Cwd is part of startup. There is no caller to consume an errno here.
            (Pending::Cwd, Got::Error(_)) => Err(self.broke(Fault::Guest(GuestError::Mismatch { on: blaze_comptime::CallKind::Cwd }))),
            (_, Got::Error(error)) => self.finish(Err(errno(error))),
            (pending, _) => Err(self.broke(Fault::Guest(GuestError::Mismatch { on: pending_kind(pending) }))),
        }
    }

    // ---- descriptors --------------------------------------------------------------------

    fn open_of(&self, fd: Fd) -> Option<&Open> {
        let at = (*self.buffers.0.fds.get(fd.index().ok()?)?)?;
        self.buffers.0.opens.get(native(at))?.as_ref()
    }

    fn open_of_mut(&mut self, fd: Fd) -> Option<&mut Open> {
        let at = (*self.buffers.0.fds.get(fd.index().ok()?)?)?;
        self.buffers.0.opens.get_mut_at(native(at))?.as_mut()
    }

    /// The lowest free number, as POSIX gives (`EMFILE` past the cap).
    fn lowest_free(&self, from: usize) -> Result<(usize, Fd), Errno> {
        let fds = &self.buffers.0.fds;
        let from = from.max(self.buffers.0.first_free);
        let free = (from..fds.len()).find(|at| fds[*at].is_none()).unwrap_or(fds.len().max(from));
        if free >= native(self.limits.most_fds) {
            return Err(Errno::MFile);
        }
        match i32::try_from(free) {
            Ok(fd) => Ok((free, Fd(fd))),
            Err(_) => Err(Errno::MFile),
        }
    }

    fn bind(&mut self, number: usize, open: u32) {
        while self.buffers.0.fds.len() <= number {
            with alloc = self.buffers.1 { self.buffers.0.fds.push(None); }
        }
        let buffers = &mut self.buffers.0;
        buffers.fds[number] = Some(open);
        if number == buffers.first_free {
            while buffers.first_free < buffers.fds.len() && buffers.fds[buffers.first_free].is_some() {
                buffers.first_free += 1;
            }
        }
    }

    fn install(&mut self, #[blaze::consumes] desc: Desc) -> Result<Fd, Errno> {
        let (number, fd) = match self.lowest_free(0) {
            Ok(number) => number,
            Err(errno) => {
                desc.drop_with(self.buffers.1);
                return Err(errno);
            }
        };
        let open = match self.buffers.0.free_opens.pop() {
            Some(at) => {
                replace_linear(&mut self.buffers.0.opens[native(at)], Some(Open { desc, refs: 1 })).drop_with(self.buffers.1);
                at
            }
            None => {
                let Ok(at) = u32::try_from(self.buffers.0.opens.len()) else {
                    desc.drop_with(self.buffers.1);
                    return Err(Errno::MFile);
                };
                with alloc = self.buffers.1 { self.buffers.0.opens.push(Some(Open { desc, refs: 1 })); }
                at
            }
        };
        self.bind(number, open);
        Ok(fd)
    }

    /// `close`.
    pub fn close(&mut self, fd: Fd) -> Result<(), Errno> {
        // Pending operations retain indices into fds and opens until their reply.
        if self.state == SysState::Asking {
            return Err(Errno::Again);
        }
        self.close_local(fd)
    }

    // A pending directory owns its descriptor. EBADF here means the state
    // machine lost that ownership, so the layer must stay broken.
    fn close_pending(&mut self, fd: Fd) -> Result<(), Fault> {
        self.close_local(fd).map_err(|_| self.broke(Fault::Busy { state: self.state }))
    }

    fn close_local(&mut self, fd: Fd) -> Result<(), Errno> {
        let alloc = self.buffers.1;
        let number = fd.index()?;
        let slot = self.buffers.0.fds.get_mut(number).and_then(Option::take).ok_or(Errno::BadF)?;
        let at = native(slot);
        self.buffers.0.first_free = self.buffers.0.first_free.min(number);
        let Some(open) = self.buffers.0.opens[at].as_mut() else { return Err(Errno::BadF) };
        open.refs -= 1;
        if open.refs == 0 {
            let open = take_option(&mut self.buffers.0.opens[at]).ok_or(Errno::BadF)?;
            with alloc = alloc { self.buffers.0.free_opens.push(slot); }
            match &open.desc {
                Desc::File { file, .. } => {
                    with alloc = alloc { self.held -= self.buffers.0.files.release(*file); }
                }
                Desc::Dir { names: bytes, .. } => {
                    self.held -= byte_count(bytes.len());
                }
                Desc::PipeRead { pipe } => {
                    let p = &mut self.buffers.0.pipes[native(*pipe)];
                    p.readers -= 1;
                    if p.readers == 0 {
                        self.held -= byte_count(p.bytes.len() - p.at);
                        with alloc = alloc { p.bytes.clear_and_free(); }
                        p.at = 0;
                    }
                }
                Desc::PipeWrite { pipe } => {
                    let p = &mut self.buffers.0.pipes[native(*pipe)];
                    p.writers -= 1;
                    if p.writers == 0 && p.readers == 0 {
                        self.held -= byte_count(p.bytes.len() - p.at);
                        with alloc = alloc { p.bytes.clear_and_free(); }
                        p.at = 0;
                    }
                }
                Desc::Std(_) | Desc::Null { .. } | Desc::DirStub { .. } => {}
            }
            open.drop_with(alloc);
        }
        Ok(())
    }

    /// `dup` (`min` 0) and `fcntl(F_DUPFD, min)`: the lowest free number at least `min`.
    pub fn dup(&mut self, fd: Fd, min: i32) -> Result<Fd, Errno> {
        if self.state == SysState::Asking {
            return Err(Errno::Again);
        }
        let alloc = self.buffers.1;
        let at = self.buffers.0.fds.get(fd.index()?).copied().flatten().ok_or(Errno::BadF)?;
        let Ok(min) = usize::try_from(min) else { return Err(Errno::Inval) };
        if min >= native(self.limits.most_fds) {
            return Err(Errno::Inval);
        }
        let (number, duplicate) = self.lowest_free(min)?;
        if self.plant.has(SysPlant::DupCopies) {
            // The plant: a copy of the description, so the offset is no longer shared.
            if let Some(Open { desc: Desc::File { file, at: offset, append, access }, .. }) = self.buffers.0.opens[native(at)].as_ref() {
                let Ok(fresh) = u32::try_from(self.buffers.0.opens.len()) else { return Err(Errno::MFile) };
                let file = *file;
                let desc = Desc::File { file, at: *offset, append: *append, access: *access };
                self.buffers.0.files.slots[file].refs += 1;
                with alloc = alloc {
                    self.buffers.0.opens.push(Some(Open { desc, refs: 1 }));
                }
                self.bind(number, fresh);
                return Ok(duplicate);
            }
        }
        self.bump(at);
        self.bind(number, at);
        Ok(duplicate)
    }

    fn bump(&mut self, at: u32) {
        // A duplicate shares one open description. Its pipe endpoint is released
        // once, on the last close of that description.
        if let Some(Some(open)) = self.buffers.0.opens.get_mut_at(native(at)) {
            open.refs += 1;
        }
    }

    /// `dup2`.
    pub fn dup2(&mut self, fd: Fd, to: Fd) -> Result<Fd, Errno> {
        if self.state == SysState::Asking {
            return Err(Errno::Again);
        }
        let at = self.buffers.0.fds.get(fd.index()?).copied().flatten().ok_or(Errno::BadF)?;
        let number = to.index()?;
        if number >= native(self.limits.most_fds) {
            return Err(Errno::BadF);
        }
        if fd == to {
            return Ok(to);
        }
        if self.buffers.0.fds.get(number).copied().flatten().is_some() {
            self.close(to)?;
        }
        self.bump(at);
        self.bind(number, at);
        Ok(to)
    }

    /// `read` (`at` `None`) and `pread`.
    pub fn read(&mut self, fd: Fd, buf: &mut [u8], place: Option<u64>) -> Result<usize, Errno> {
        self.read_into(fd, buf.len(), place, |start, bytes| {
            buf[start..start + bytes.len()].copy_from_slice(bytes);
        })
    }

    /// Supply only the initialized prefix to the sink. In particular the C caller
    /// can pass uninitialized output storage and expects a short read to leave its tail alone.
    pub(crate) fn read_into(
        &mut self, fd: Fd, len: usize, place: Option<u64>, mut copy: impl FnMut(usize, &[u8]),
    ) -> Result<usize, Errno> {
        let past_end = self.plant.has(SysPlant::ReadPastEnd);
        let buffers = &mut self.buffers.0;
        let pipes = &mut buffers.pipes;
        let held = &mut self.held;
        let number = fd.index()?;
        let open = buffers.fds.get(number).copied().flatten().ok_or(Errno::BadF)?;
        // A pending sequential write owns the offset, including through dup aliases.
        if place.is_none() && matches!(self.pending, Pending::WriteOut { open: target, moves: true, .. } if target == open) {
            return Err(Errno::Again);
        }
        let open = buffers.opens.get_mut_at(native(open)).and_then(Option::as_mut).ok_or(Errno::BadF)?;
        let (bytes, offset): (&[u8], &mut u64) = match &mut open.desc {
            Desc::Null { access, .. } | Desc::File { access, .. } if *access == consts(self.os).o_wronly => return Err(Errno::BadF),
            Desc::Std(None) if place.is_some() => return Err(Errno::SPipe),
            Desc::Std(None) | Desc::Null { .. } => return Ok(0),
            Desc::Std(Some(_)) | Desc::PipeWrite { .. } => return Err(Errno::BadF),
            Desc::DirStub { .. } | Desc::Dir { .. } => return Err(Errno::IsDir),
            Desc::File { file, at, .. } => (&buffers.files.slots[*file].bytes[..], at),
            Desc::PipeRead { pipe } => {
                if place.is_some() {
                    return Err(Errno::SPipe);
                }
                let pipe = &mut pipes[native(*pipe)];
                let avail = pipe.bytes.len() - pipe.at;
                let n = len.min(avail);
                copy(0, &pipe.bytes[pipe.at..pipe.at + n]);
                pipe.at += n;
                *held -= byte_count(n);
                if pipe.at == pipe.bytes.len() {
                    pipe.bytes.clear();
                    pipe.at = 0;
                } else if pipe.at >= 4096 && pipe.at * 2 >= pipe.bytes.len() {
                    let rem = pipe.bytes.len() - pipe.at;
                    pipe.bytes.copy_within(pipe.at.., 0);
                    pipe.bytes.truncate(rem);
                    pipe.at = 0;
                }
                // An empty pipe with a writer open would block forever: one thread.
                return if n == 0 && pipe.writers > 0 && len != 0 { Err(Errno::Again) } else { Ok(n) };
            }
        };
        let from = place.unwrap_or(*offset);
        let start = usize::try_from(from).unwrap_or(usize::MAX).min(bytes.len());
        let end = if past_end {
            start.saturating_add(len).min(bytes.len() + 1)
        } else {
            start.saturating_add(len).min(bytes.len())
        };
        let n = end - start;
        if !past_end || end <= bytes.len() {
            copy(0, &bytes[start..end]);
        } else {
            let valid = bytes.len() - start;
            copy(0, &bytes[start..]);
            copy(valid, &[0]);
        }
        if place.is_none() {
            *offset += byte_count(n);
        }
        Ok(n)
    }

    /// `lseek`: `whence` 0 (`SEEK_SET`), 1 (`SEEK_CUR`), 2 (`SEEK_END`), the same on both.
    pub fn lseek(&mut self, fd: Fd, by: i64, whence: i32) -> Result<u64, Errno> {
        if self.state == SysState::Asking {
            return Err(Errno::Again);
        }
        let buffers = &mut self.buffers.0;
        let number = fd.index()?;
        let open = buffers.fds.get(number).copied().flatten().ok_or(Errno::BadF)?;
        let open = buffers.opens.get_mut_at(native(open)).and_then(Option::as_mut).ok_or(Errno::BadF)?;
        let (len, offset) = match &mut open.desc {
            Desc::File { file, at, .. } => (byte_count(buffers.files.slots[*file].bytes.len()).cast_signed(), at),
            Desc::Null { .. } => return Ok(0),
            Desc::Std(_) | Desc::PipeRead { .. } | Desc::PipeWrite { .. } => return Err(Errno::SPipe),
            Desc::DirStub { .. } | Desc::Dir { .. } => return Err(Errno::IsDir),
        };
        let base = match whence {
            0 => 0,
            1 => offset.cast_signed(),
            2 => len,
            _ => return Err(Errno::Inval),
        };
        let to = base.checked_add(by).filter(|to| *to >= 0).ok_or(Errno::Inval)?;
        *offset = to.cast_unsigned();
        Ok(*offset)
    }

    /// `fstat`.
    pub fn fstat(&self, fd: Fd) -> Result<StatOut, Errno> {
        let open = self.open_of(fd).ok_or(Errno::BadF)?;
        Ok(match &open.desc {
            Desc::Std(stream) => StatOut {
                kind: Kind::Char,
                len: 0,
                ino: match stream {
                    None => 1,
                    Some(Stream::Out) => 2,
                    Some(Stream::Err) => 3,
                },
            },
            Desc::Null { .. } => StatOut { kind: Kind::Char, len: 0, ino: ino_of(b"/dev/null") },
            Desc::File { file, .. } => {
                let file = &self.buffers.0.files.slots[*file];
                StatOut { kind: Kind::File, len: byte_count(file.bytes.len()), ino: file.ino }
            }
            Desc::DirStub { path } => StatOut { kind: Kind::Dir, len: 0, ino: ino_of(path) },
            Desc::Dir { dir_ino, .. } => StatOut { kind: Kind::Dir, len: 0, ino: *dir_ino },
            Desc::PipeRead { pipe } | Desc::PipeWrite { pipe } => StatOut { kind: Kind::Fifo, len: 0, ino: u64::from(*pipe) + 1 },
        })
    }

    /// The path a descriptor was opened by (`fcntl(F_GETPATH)` on macOS).
    pub fn path_of(&self, fd: Fd) -> Result<&[u8], Errno> {
        match &self.open_of(fd).ok_or(Errno::BadF)?.desc {
            Desc::File { file, .. } => {
                let path = &self.buffers.0.files.slots[*file].path;
                if path.is_empty() { Err(Errno::NoEnt) } else { Ok(path) }
            }
            Desc::DirStub { path } | Desc::Dir { path, .. } => {
                if path.is_empty() { Err(Errno::NoEnt) } else { Ok(path) }
            }
            Desc::Null { .. } => Ok(b"/dev/null"),
            Desc::Std(_) | Desc::PipeRead { .. } | Desc::PipeWrite { .. } => Err(Errno::Inval),
        }
    }

    #[cfg(feature = "child")]
    pub(crate) fn status_flags(&self, fd: Fd) -> Result<i32, Errno> {
        let c = consts(self.os);
        Ok(match &self.open_of(fd).ok_or(Errno::BadF)?.desc {
            Desc::File { access, append, .. } | Desc::Null { access, append } => *access | if *append { c.o_append } else { 0 },
            Desc::Std(None) | Desc::PipeRead { .. } => 0,
            Desc::Std(Some(_)) | Desc::PipeWrite { .. } => c.o_wronly,
            Desc::DirStub { .. } | Desc::Dir { .. } => c.o_directory,
        })
    }

    #[cfg(feature = "child")]
    pub(crate) fn set_status_flags(&mut self, fd: Fd, flags: i32) -> Result<(), Errno> {
        let c = consts(self.os);
        let desc = &mut self.open_of_mut(fd).ok_or(Errno::BadF)?.desc;
        if let Desc::File { append, .. } | Desc::Null { append, .. } = desc {
            *append = flags & c.o_append != 0;
        }
        Ok(())
    }

    /// Whether `fd` is open (socket calls answer `ENOTSOCK` for it, `EBADF` otherwise).
    pub fn is_open(&self, fd: Fd) -> bool {
        self.open_of(fd).is_some()
    }

    /// `open` and `openat`: a lookup; `Ok(())` when a call is in flight.
    pub fn open(&mut self, at: i32, path: &[u8], flags: i32) -> Result<(), Fault> {
        self.begin()?;
        let c = consts(self.os);
        let resolved = with alloc = self.buffers.1 { self.resolve_into_path(at, path) };
        if let Err(errno) = resolved {
            return self.finish(Err(errno));
        }
        // Linux O_PATH ignores O_TRUNC and O_CREAT. Treating it as an ordinary
        // read-only open could mutate the very file being inspected.
        if self.os == Os::Linux && flags & (0x200000 | 0x400000) != 0 {
            return self.finish(Err(Errno::NotSup));
        }
        let access = flags & c.o_accmode;
        if access != 0 && access != c.o_rdwr && access != c.o_wronly {
            return self.finish(Err(Errno::Inval));
        }
        let directory = flags & c.o_directory != 0 || path.ends_with(b"/") || path.ends_with(b"/.");
        if directory && (access != 0 || flags & (c.o_creat | c.o_trunc) != 0) {
            return self.finish(Err(Errno::IsDir));
        }
        // Reserve capacity before any host operation can create or truncate a file.
        if let Err(errno) = self.lowest_free(0) {
            return self.finish(Err(errno));
        }
        if self.buffers.0.path[..] == b"/dev/null"[..] {
            if directory {
                return self.finish(Err(Errno::NotDir));
            }
            if flags & c.o_creat != 0 && flags & c.o_excl != 0 {
                return self.finish(Err(Errno::Exist));
            }
            let opened = self.install(Desc::Null { access, append: flags & c.o_append != 0 });
            return self.finish(opened.map(|fd| Ret::Int(i64::from(fd.0))));
        }
        // Every initial open request has the same size (Look or SetLen(0)).
        // Check before installing a directory stub. /dev/null never crosses.
        if !self.guest.wire_limits().call_fits(&Call::Look { path: &self.buffers.0.path, want: Want::Read }) {
            return self.finish(Err(Errno::NameTooLong));
        }
        let writes = access != 0 || flags & (c.o_creat | c.o_trunc) != 0;
        if !writes {
            if directory {
                // Listed at once: the descriptor is a stream already, as `fdopendir` wants.
                let stub_path = self.path_owned();
                let stub = self.install(Desc::DirStub { path: stub_path });
                return match stub {
                    Ok(fd) => ask_guest(
                        &mut self.guest,
                        &mut self.state,
                        &mut self.pending,
                        &Call::Look { path: &self.buffers.0.path, want: Want::List },
                        Pending::List { fd: fd.0, opened: true },
                    ),
                    Err(errno) => self.finish(Err(errno)),
                };
            }
            return ask_guest(
                &mut self.guest,
                &mut self.state,
                &mut self.pending,
                &Call::Look { path: &self.buffers.0.path, want: Want::Read },
                Pending::OpenRead { flags },
            );
        }
        if flags & c.o_creat != 0 && flags & c.o_trunc != 0 && flags & c.o_excl == 0 {
            // `SetLen(0)` creates if absent and truncates if present in one round trip.
            return ask_guest(
                &mut self.guest,
                &mut self.state,
                &mut self.pending,
                &Call::SetLen { path: &self.buffers.0.path, len: 0 },
                Pending::OpenWriteCreate { flags, truncated: true },
            );
        }
        // `O_TRUNC` (without `O_CREAT`) and `O_CREAT | O_EXCL` never keep existing file bytes:
        // stat instead of reading up to 64 MiB over the wire only to discard it.
        let want = if flags & c.o_trunc != 0 || (flags & c.o_creat != 0 && flags & c.o_excl != 0) {
            Want::Stat
        } else {
            Want::Read
        };
        ask_guest(
            &mut self.guest,
            &mut self.state,
            &mut self.pending,
            &Call::Look { path: &self.buffers.0.path, want },
            Pending::OpenWriteLook { flags, want },
        )
    }

    /// `opendir`: a listing.
    pub fn opendir(&mut self, path: &[u8]) -> Result<(), Fault> {
        let directory = consts(self.os).o_directory;
        self.open(consts(self.os).at_fdcwd, path, directory)
    }

    /// `fdopendir`: a stub is listed; a stream is itself.
    pub fn fdopendir(&mut self, fd: Fd) -> Result<(), Fault> {
        self.begin()?;
        let Some(open) = usize::try_from(fd.0).ok().and_then(|n| self.buffers.0.fds.get(n).copied().flatten()) else {
            return self.finish(Err(Errno::BadF));
        };
        match self.buffers.0.opens.get(native(open)).and_then(Option::as_ref).map(|open| &open.desc) {
            Some(Desc::Dir { .. }) => self.finish(Ok(Ret::Int(i64::from(fd.0)))),
            Some(Desc::DirStub { path }) if path.is_empty() => self.finish(Err(Errno::NoEnt)),
            Some(Desc::DirStub { path }) if !self.guest.wire_limits().call_fits(&Call::Look { path, want: Want::List }) => {
                self.finish(Err(Errno::NameTooLong))
            }
            Some(Desc::DirStub { path }) => ask_guest(
                &mut self.guest,
                &mut self.state,
                &mut self.pending,
                &Call::Look { path, want: Want::List },
                Pending::List { fd: fd.0, opened: false },
            ),
            Some(Desc::Std(_) | Desc::Null { .. } | Desc::File { .. }
                | Desc::PipeRead { .. } | Desc::PipeWrite { .. }) => self.finish(Err(Errno::NotDir)),
            None => self.finish(Err(Errno::BadF)),
        }
    }

    /// `readdir`: the next entry, or `None` at the end, in O(1) per entry.
    pub fn readdir(&mut self, fd: Fd) -> Result<Option<DirEnt<'_>>, Errno> {
        let open = self.open_of_mut(fd).ok_or(Errno::BadF)?;
        let Desc::Dir { names, next, byte_pos, dir_ino, .. } = &mut open.desc else { return Err(Errno::BadF) };
        let at = *next;
        let name: &[u8] = match at {
            0 => b".\0",
            1 => b"..\0",
            _ => {
                if *byte_pos >= names.len() {
                    return Ok(None);
                }
                let rest = &names[*byte_pos..];
                let len = rest.iter().position(|b| *b == 0).map_or(rest.len(), |p| p + 1);
                let word = &rest[..len];
                *byte_pos += len;
                word
            }
        };
        *next += 1;
        let ino = *dir_ino ^ (at << 1);
        Ok(Some(DirEnt { name, ino, at }))
    }

    /// `rewinddir`.
    pub fn rewinddir(&mut self, fd: Fd) -> Result<(), Errno> {
        match &mut self.open_of_mut(fd).ok_or(Errno::BadF)?.desc {
            Desc::Dir { next, byte_pos, .. } => {
                *next = 0;
                *byte_pos = 0;
                Ok(())
            }
            Desc::Std(_) | Desc::Null { .. } | Desc::DirStub { .. } | Desc::File { .. }
            | Desc::PipeRead { .. } | Desc::PipeWrite { .. } => Err(Errno::BadF),
        }
    }

    /// `stat`, `lstat`, `fstatat` (a root has no links: the two are one).
    pub fn stat(&mut self, at: i32, path: &[u8]) -> Result<(), Fault> {
        self.look(at, path, Pending::Stat)
    }

    /// `chdir`.
    pub fn chdir(&mut self, path: &[u8]) -> Result<(), Fault> {
        self.look(consts(self.os).at_fdcwd, path, Pending::Chdir)
    }

    /// `readlink`.
    pub fn readlink(&mut self, at: i32, path: &[u8]) -> Result<(), Fault> {
        self.look(at, path, Pending::Readlink)
    }

    /// `realpath`: the resolved spelling, once the host has seen it exist.
    pub fn realpath(&mut self, path: &[u8]) -> Result<(), Fault> {
        self.look(consts(self.os).at_fdcwd, path, Pending::Realpath)
    }

    fn look(&mut self, at: i32, path: &[u8], pending: Pending) -> Result<(), Fault> {
        self.begin()?;
        let resolved = with alloc = self.buffers.1 { self.resolve_into_path(at, path) };
        if let Err(errno) = resolved {
            return self.finish(Err(errno));
        }
        let call = Call::Look { path: &self.buffers.0.path, want: Want::Stat };
        if !self.guest.wire_limits().call_fits(&call) {
            return self.finish(Err(Errno::NameTooLong));
        }
        ask_guest(&mut self.guest, &mut self.state, &mut self.pending, &call, pending)
    }

    /// `write`, `pwrite` (`at` given) and `writev` (gathered by the caller).
    pub fn write(&mut self, fd: Fd, bytes: &[u8], at: Option<u64>) -> Result<(), Fault> {
        let alloc = self.buffers.1;
        self.begin()?;
        let number = match fd.index() {
            Ok(number) => number,
            Err(errno) => return self.finish(Err(errno)),
        };
        let Some(open) = self.buffers.0.fds.get(number).copied().flatten() else { return self.finish(Err(Errno::BadF)) };
        let len = bytes.len();
        let buffers = &mut self.buffers.0;
        let count = byte_count(len);
        match buffers.opens[native(open)].as_mut().map(|open| &mut open.desc) {
            Some(Desc::Std(Some(_)) | Desc::PipeWrite { .. }) if at.is_some() => self.finish(Err(Errno::SPipe)),
            Some(Desc::Null { access: 0, .. } | Desc::File { access: 0, .. }) => self.finish(Err(Errno::BadF)),
            Some(Desc::File { .. }) if bytes.is_empty() => self.finish(Ok(Ret::Int(0))),
            Some(Desc::Std(Some(stream))) => {
                let call = Call::Write { stream: *stream, bytes };
                if !self.guest.wire_limits().call_fits(&call) {
                    return self.finish(Err(Errno::FBig));
                }
                self.ask(&call, Pending::Done { ret: count.cast_signed() })
            }
            Some(Desc::Null { .. }) => self.finish(Ok(Ret::Int(count.cast_signed()))),
            Some(Desc::PipeWrite { pipe }) => {
                let pipe = &mut buffers.pipes[native(*pipe)];
                if pipe.readers == 0 {
                    return self.finish(Err(Errno::Pipe));
                }
                let live = byte_count(pipe.bytes.len() - pipe.at);
                let Some(next_live) = live.checked_add(count) else {
                    return self.finish(Err(Errno::FBig));
                };
                if next_live > self.limits.most_file
                    || self.held.checked_add(count).is_none_or(|total| total > self.limits.most_held)
                {
                    return self.finish(Err(Errno::FBig));
                }
                if pipe.at > 0 {
                    if pipe.at == pipe.bytes.len() {
                        pipe.bytes.clear();
                        pipe.at = 0;
                    } else if pipe.at >= 4096 && pipe.at * 2 >= pipe.bytes.len() {
                        let rem = pipe.bytes.len() - pipe.at;
                        pipe.bytes.copy_within(pipe.at.., 0);
                        pipe.bytes.truncate(rem);
                        pipe.at = 0;
                    }
                }
                with alloc = alloc { pipe.bytes.extend_from_slice(bytes); }
                self.held += count;
                self.finish(Ok(Ret::Int(count.cast_signed())))
            }
            Some(Desc::File { file, at: offset, append, .. }) => {
                let File { path, bytes: shadow, .. } = &buffers.files.slots[*file];
                let shadow_len = byte_count(shadow.len());
                let place = match (at, *append) {
                    (Some(_), true) if self.os == Os::Linux => shadow_len,
                    (Some(at), _) => at,
                    (None, true) => shadow_len,
                    (None, false) => *offset,
                };
                let Some(end) = place.checked_add(count) else {
                    return self.finish(Err(Errno::FBig));
                };
                let growth = end.saturating_sub(shadow_len);
                let Ok(data_at) = usize::try_from(place) else { return self.finish(Err(Errno::FBig)) };
                if end > self.limits.most_file || isize::try_from(end).is_err()
                    || self.held.checked_add(growth).is_none_or(|total| total > self.limits.most_held)
                {
                    return self.finish(Err(Errno::FBig));
                }
                let call = Call::WriteFile { path, at: place, bytes };
                if !path.is_empty() && !self.guest.wire_limits().call_fits(&call) {
                    return self.finish(Err(Errno::FBig));
                }
                // The bytes are kept for the shadow until the host says done.
                buffers.path2.clear();
                with alloc = alloc { buffers.path2.extend_from_slice(bytes); }
                let pending = Pending::WriteOut { open, len, at: data_at, moves: at.is_none() };
                if path.is_empty() {
                    self.pending = pending;
                    return with alloc = alloc { self.advance(Got::Done) };
                }
                ask_guest(
                    &mut self.guest,
                    &mut self.state,
                    &mut self.pending,
                    &call,
                    pending,
                )
            }
            Some(Desc::DirStub { .. } | Desc::Dir { .. }) => self.finish(Err(Errno::IsDir)),
            Some(Desc::Std(None) | Desc::PipeRead { .. }) => self.finish(Err(Errno::BadF)),
            None => self.finish(Err(Errno::BadF)),
        }
    }

    /// `ftruncate`: an output file's length.
    pub fn ftruncate(&mut self, fd: Fd, len: u64) -> Result<(), Fault> {
        self.begin()?;
        let Some(open) = usize::try_from(fd.0).ok().and_then(|n| self.buffers.0.fds.get(n).copied().flatten()) else {
            return self.finish(Err(Errno::BadF));
        };
        match self.buffers.0.opens[native(open)].as_ref().map(|open| &open.desc) {
            Some(Desc::File { access: 0, .. }) => self.finish(Err(Errno::Inval)),
            Some(Desc::File { file, .. }) => {
                let File { path, bytes: shadow, .. } = &self.buffers.0.files.slots[*file];
                let growth = len.saturating_sub(byte_count(shadow.len()));
                let Ok(size) = isize::try_from(len) else { return self.finish(Err(Errno::FBig)) };
                if len > self.limits.most_file
                    || self.held.checked_add(growth).is_none_or(|total| total > self.limits.most_held)
                {
                    return self.finish(Err(Errno::FBig));
                }
                let pending = Pending::SetLen { open, len: size.cast_unsigned() };
                if path.is_empty() {
                    self.pending = pending;
                    return with alloc = self.buffers.1 { self.advance(Got::Done) };
                }
                let call = Call::SetLen { path, len };
                if !self.guest.wire_limits().call_fits(&call) {
                    return self.finish(Err(Errno::FBig));
                }
                ask_guest(
                    &mut self.guest,
                    &mut self.state,
                    &mut self.pending,
                    &call,
                    pending,
                )
            }
            Some(Desc::Std(_) | Desc::Null { .. } | Desc::DirStub { .. } | Desc::Dir { .. }
                | Desc::PipeRead { .. } | Desc::PipeWrite { .. }) => self.finish(Err(Errno::Inval)),
            None => self.finish(Err(Errno::BadF)),
        }
    }

    /// `mkdir`, `unlink`, `rmdir`, `rename`: one call each, the output root's (host.rs).
    pub fn create_dir(&mut self, at: i32, path: &[u8]) -> Result<(), Fault> {
        self.path_call(at, path, |path| Call::CreateDir { path })
    }

    pub fn remove(&mut self, at: i32, path: &[u8]) -> Result<(), Fault> {
        self.path_call(at, path, |path| Call::Remove { path })
    }

    pub fn rename(&mut self, from_at: i32, from: &[u8], to_at: i32, to: &[u8]) -> Result<(), Fault> {
        self.begin()?;
        let resolved = with alloc = self.buffers.1 { self.resolve_into_path(to_at, to) };
        if let Err(errno) = resolved {
            return self.finish(Err(errno));
        }
        // Stash resolved `to` in `self.buffers.0.scratch` (unused while sending) so `resolve_into_path`
        // can reuse `self.buffers.0.path` and `self.buffers.0.path2` for `from` without any heap allocation.
        let buffers = &mut self.buffers.0;
        swap_linear(&mut buffers.path, &mut buffers.scratch);
        let resolved = with alloc = self.buffers.1 { self.resolve_into_path(from_at, from) };
        if let Err(errno) = resolved {
            return self.finish(Err(errno));
        }
        // The reply reuses scratch, so retain the target in the spare path buffer.
        let buffers = &mut self.buffers.0;
        swap_linear(&mut buffers.scratch, &mut buffers.path2);
        let call = Call::Rename { from: &buffers.path, to: &buffers.path2 };
        if !self.guest.wire_limits().call_fits(&call) {
            return self.finish(Err(Errno::NameTooLong));
        }
        ask_guest(
            &mut self.guest,
            &mut self.state,
            &mut self.pending,
            &call,
            Pending::Rename,
        )
    }

    fn path_call(&mut self, at: i32, path: &[u8], call: impl for<'p> Fn(&'p [u8]) -> Call<'p>) -> Result<(), Fault> {
        self.begin()?;
        let resolved = with alloc = self.buffers.1 { self.resolve_into_path(at, path) };
        if let Err(errno) = resolved {
            return self.finish(Err(errno));
        }
        let call = call(&self.buffers.0.path);
        if !self.guest.wire_limits().call_fits(&call) {
            return self.finish(Err(Errno::NameTooLong));
        }
        let pending = if matches!(call, Call::Remove { .. }) { Pending::Remove } else { Pending::Done { ret: 0 } };
        ask_guest(&mut self.guest, &mut self.state, &mut self.pending, &call, pending)
    }

    // ---- the environment ----------------------------------------------------------------

    fn find_var(&self, name: &[u8]) -> Option<usize> {
        let buffers = &self.buffers.0;
        let mut next = buffers.var_heads.get(&ino_of(name)).copied();
        while let Some(index) = next {
            let var = &buffers.vars[index];
            if &var.text[..var.name_len] == name {
                return Some(index);
            }
            next = var.previous;
        }
        None
    }

    #[cfg(feature = "child")]
    pub(crate) fn env_needs_host_check(&self, name: &[u8]) -> bool {
        if name.is_empty() || name.contains(&b'=') || name.contains(&0) {
            return false;
        }
        if self.find_var(name).is_some() {
            return false;
        }
        if self.buffers.0.env_all.as_ref().is_some_and(|words| words_has_var(words, name)) {
            return false;
        }
        self.buffers.0.vars.len() < native(self.limits.most_env)
    }

    fn env_index(&mut self, at: usize) -> Result<u32, Fault> {
        match u32::try_from(at) {
            Ok(index) => Ok(index),
            Err(_) => Err(self.broke(Fault::EnvFull { most: self.limits.most_env })),
        }
    }

    fn remember(&mut self, value: &[u8], set: bool) -> Result<u32, Fault> using alloc: Alloc<'_> {
        if let Some(at) = self.find_var(&self.buffers.0.path2) {
            let buffers = &mut self.buffers.0;
            buffers.vars[at].assign(&buffers.path2, value, set);
            return self.env_index(at);
        }
        if self.buffers.0.vars.len() >= native(self.limits.most_env) {
            return Err(self.broke(Fault::EnvFull { most: self.limits.most_env }));
        }
        // `self.buffers.0.path2` holds the name the call asked (see `getenv`).
        let mut var = Var { previous: None, text: Vec::new(), name_len: 0, set };
        var.assign(&self.buffers.0.path2, value, set);
        self.buffers.0.insert_var(var);
        self.env_index(self.buffers.0.vars.len() - 1)
    }

    /// `getenv`: the overlay or an earlier answer, else one `Env` call (the host records the
    /// fact, asked-and-absent included).
    pub fn getenv(&mut self, name: &[u8]) -> Result<(), Fault> {
        self.begin()?;
        if name.is_empty() || name.contains(&b'=') || name.contains(&0) {
            return self.finish(Ok(Ret::Env(None)));
        }
        if let Some(at) = self.find_var(name) {
            if !self.plant.has(SysPlant::EnvAskedTwice) {
                let set = self.buffers.0.vars[at].set;
                let index = self.env_index(at)?;
                return self.finish(Ok(Ret::Env(set.then_some(index))));
            }
        }
        let call = Call::Env { name };
        if !self.guest.wire_limits().call_fits(&call) {
            return self.finish(Err(Errno::NameTooLong));
        }
        self.buffers.0.path2.clear();
        with alloc = self.buffers.1 { self.buffers.0.path2.extend_from_slice(name); }
        self.ask(&call, Pending::Getenv)
    }

    /// `setenv` (`value` `Some`) and `unsetenv`: the overlay only; nothing crosses, nothing is
    /// recorded (the run's own value is no fact of the world).
    pub fn setenv(&mut self, name: &[u8], value: Option<&[u8]>, overwrite: bool) -> Result<(), Errno> {
        let alloc = self.buffers.1;
        if self.state == SysState::Asking {
            return Err(Errno::Again);
        }
        if value.is_some_and(|bytes| bytes.contains(&0)) {
            return Err(Errno::Inval);
        }
        if name.is_empty() || name.contains(&b'=') || name.contains(&0) {
            return Err(Errno::Inval);
        }
        if let Some(at) = self.find_var(name) {
            if !overwrite && self.buffers.0.vars[at].set {
                return Ok(());
            }
            with alloc = alloc {
                self.buffers.0.vars[at].assign(name, value.unwrap_or(&[]), value.is_some());
            }
            take_option(&mut self.buffers.0.env_all).drop_with(alloc);
            return Ok(());
        }
        if !overwrite && self.buffers.0.env_all.as_ref().is_some_and(|words| words_has_var(words, name)) {
            return Ok(());
        }
        if self.buffers.0.vars.len() >= native(self.limits.most_env) {
            return Err(Errno::NoMem);
        }
        with alloc = alloc {
            let mut var = Var { previous: None, text: Vec::new(), name_len: 0, set: false };
            var.assign(name, value.unwrap_or(&[]), value.is_some());
            self.buffers.0.insert_var(var);
        }
        take_option(&mut self.buffers.0.env_all).drop_with(alloc);
        Ok(())
    }

    /// Every variable (`environ`, `_NSGetEnviron`): one `EnvAll` call, the first time.
    pub fn environ(&mut self) -> Result<(), Fault> {
        self.begin()?;
        if self.buffers.0.env_all.is_some() {
            return self.finish(Ok(Ret::State));
        }
        self.ask(&Call::EnvAll, Pending::Environ)
    }

    // ---- time and chance ----------------------------------------------------------------

    /// `clock_gettime`, `gettimeofday` (`CLOCK_REALTIME`), `mach_absolute_time` (monotonic).
    pub fn clock(&mut self, id: i32) -> Result<(), Fault> {
        self.begin()?;
        let c = consts(self.os);
        let which = if id == c.clock_realtime || (self.os == Os::Linux && id == 5) {
            ClockKind::Wall
        } else if c.clocks_monotonic.contains(&id) {
            ClockKind::Monotonic
        } else {
            return self.finish(Err(Errno::Inval));
        };
        self.ask(&Call::Clock { which }, Pending::Clock)
    }

    /// `nanosleep`, `clock_nanosleep` (relative).
    pub fn sleep(&mut self, ns: u64) -> Result<(), Fault> {
        self.begin()?;
        self.ask(&Call::Sleep { ns }, Pending::Done { ret: 0 })
    }

    /// `mach_wait_until`: the monotonic clock, then a sleep to `deadline`.
    pub fn wait_until(&mut self, deadline: u64) -> Result<(), Fault> {
        self.begin()?;
        self.ask(&Call::Clock { which: ClockKind::Monotonic }, Pending::WaitClock { deadline })
    }

    /// Maximum random bytes in one request on this guest's wire.
    pub fn most_random(&self) -> u32 {
        self.guest.wire_limits().random_payload_limit()
    }

    /// `getentropy` (at most 256), `getrandom`, `arc4random_buf`, `CCRandomGenerateBytes`.
    pub fn random(&mut self, len: u32) -> Result<(), Fault> {
        self.begin()?;
        if len > self.most_random() {
            return self.finish(Err(Errno::FBig));
        }
        self.ask(&Call::Random { len }, Pending::Random { len })
    }

    // ---- refusals and ends --------------------------------------------------------------

    /// A table refusal: `Denied` crosses so the host records the finding; the caller gets
    /// `errno`.
    pub fn denied(&mut self, name: &[u8], errno: Errno) -> Result<(), Fault> {
        self.begin()?;
        self.ask(&Call::Denied { name }, Pending::Denied { errno })
    }

    pub fn thread(&mut self) -> Result<(), Fault> {
        self.begin()?;
        self.ask(&Call::Thread, Pending::Thread)
    }

    pub fn socket(&mut self) -> Result<(), Fault> {
        self.begin()?;
        self.ask(&Call::Socket, Pending::Socket)
    }

    /// `exit`, `_exit` (`code`), `abort` (134, as a shell reports `SIGABRT`).
    pub fn exit(&mut self, code: i32) -> Result<(), Fault> {
        self.begin()?;
        if let Err(error) = self.guest.call(&Call::Exit { code }) {
            return Err(self.broke(Fault::Guest(error)));
        }
        self.state = SysState::Ended { code };
        Ok(())
    }

    /// A proc macro's other calls (the bridge, `Return`) go through the same guest machine.
    pub fn call(&mut self, call: &Call<'_>) -> Result<(), Fault> {
        self.begin()?;
        if let Call::Exit { code } = call {
            return self.exit(*code);
        }
        if let Call::Return { .. } = call {
            if let Err(error) = self.guest.call(call) {
                return Err(self.broke(Fault::Guest(error)));
            }
            self.state = SysState::Ended { code: 0 };
            return Ok(());
        }
        self.ask(call, Pending::Done { ret: 0 })
    }

    /// The bridge's reply to the last [`Sys::call`], read from the guest's frame.
    pub fn bridge_reply(&self) -> Result<&[u8], Fault> {
        let Answer::Bridge { reply } = self.guest.answer()? else {
            return Err(Fault::Guest(GuestError::Mismatch { on: blaze_comptime::CallKind::Bridge }));
        };
        Ok(reply)
    }

    // ---- pipes and spawned commands ------------------------------------------------------

    /// `pipe`: `(read, write)`.
    pub fn pipe(&mut self) -> Result<(Fd, Fd), Errno> {
        if self.state == SysState::Asking {
            return Err(Errno::Again);
        }
        let pipe = match self.buffers.0.pipes.iter().position(|p| p.readers == 0 && p.writers == 0) {
            Some(at) => {
                let Ok(index) = u32::try_from(at) else { return Err(Errno::MFile) };
                let p = &mut self.buffers.0.pipes[at];
                p.bytes.clear();
                p.at = 0;
                p.writers = 1;
                p.readers = 1;
                index
            }
            None => {
                let Ok(index) = u32::try_from(self.buffers.0.pipes.len()) else { return Err(Errno::MFile) };
                with alloc = self.buffers.1 { self.buffers.0.pipes.push(Pipe { bytes: Vec::new(), at: 0, writers: 1, readers: 1 }); }
                index
            }
        };
        let read = match self.install(Desc::PipeRead { pipe }) {
            Ok(fd) => fd,
            Err(errno) => {
                let p = &mut self.buffers.0.pipes[native(pipe)];
                p.readers = 0;
                p.writers = 0;
                return Err(errno);
            }
        };
        match self.install(Desc::PipeWrite { pipe }) {
            Ok(write) => Ok((read, write)),
            Err(errno) => {
                self.close_local(read)?;
                self.buffers.0.pipes[native(pipe)].writers = 0;
                Err(errno)
            }
        }
    }

    /// `posix_spawn_file_actions_init`: a handle child.rs writes into the caller's object.
    /// Returns `u32::MAX` without changing the table when all handles are in use.
    pub fn actions_new(&mut self) -> u32 {
        let len = self.buffers.0.actions.len();
        let index = self.buffers.0.actions.iter().position(Option::is_none).unwrap_or(len);
        let handle = match u32::try_from(index) {
            Ok(u32::MAX) | Err(_) => return u32::MAX,
            Ok(handle) => handle,
        };
        let fresh = Actions { dup2: Vec::new(), chdir: None };
        if index == len {
            with alloc = self.buffers.1 { self.buffers.0.actions.push(Some(fresh)); }
        } else {
            replace_linear(&mut self.buffers.0.actions[index], Some(fresh)).drop_with(self.buffers.1);
        }
        handle
    }

    /// `posix_spawn_file_actions_destroy`: reclaims the recorded action slot and its buffers.
    pub fn actions_destroy(&mut self, actions: u32) -> Result<(), Errno> {
        let alloc = self.buffers.1;
        let slot = self.buffers.0.actions.get_mut_at(native(actions)).ok_or(Errno::Inval)?;
        take_option(slot).ok_or(Errno::Inval)?.drop_with(alloc);
        Ok(())
    }

    pub fn actions_dup2(&mut self, actions: u32, fd: i32, to: i32) -> Result<(), Errno> {
        if fd < 0 || to < 0 || fd.cast_unsigned() >= self.limits.most_fds || to.cast_unsigned() >= self.limits.most_fds {
            return Err(Errno::BadF);
        }
        let alloc = self.buffers.1;
        let action = self.buffers.0.actions.get_mut_at(native(actions)).and_then(Option::as_mut).ok_or(Errno::Inval)?;
        with alloc = alloc { action.dup2.push((fd, to)); }
        Ok(())
    }

    pub fn actions_chdir(&mut self, actions: u32, path: &[u8]) -> Result<(), Errno> {
        if path.contains(&0) {
            return Err(Errno::Inval);
        }
        if path.len() > native(self.limits.most_path) {
            return Err(Errno::NameTooLong);
        }
        let alloc = self.buffers.1;
        let action = self.buffers.0.actions.get_mut_at(native(actions)).and_then(Option::as_mut).ok_or(Errno::Inval)?;
        with alloc = alloc {
            if let Some(dir) = &mut action.chdir {
                if path.starts_with(b"/") {
                    dir.clear();
                } else {
                    if path.is_empty() || dir.is_empty() {
                        return Err(Errno::NoEnt);
                    }
                    if dir.len().saturating_add(1).saturating_add(path.len()) > native(self.limits.most_path) {
                        return Err(Errno::NameTooLong);
                    }
                    dir.push(b'/');
                }
                dir.extend_from_slice(path);
            } else {
                replace_linear(&mut action.chdir, Some(Vec::from_slice(path))).drop_with(alloc);
            }
        }
        Ok(())
    }

    /// `posix_spawn` and `posix_spawnp`: ONE `Spawn`. `args` are `argv[1..]`, `env` the
    /// `envp` words, both NUL-ended (`Words`).
    pub fn spawn(&mut self, program: &[u8], args: &[u8], env: &[u8], actions: Option<u32>) -> Result<(), Fault> {
        self.begin()?;
        if program.is_empty() {
            return self.finish(Err(Errno::NoEnt));
        }
        if program.contains(&0) {
            return self.finish(Err(Errno::Inval));
        }
        let wire = self.guest.wire_limits();
        if program.len() > native(self.limits.most_path.min(wire.most_name)) {
            return self.finish(Err(Errno::NameTooLong));
        }
        if self.buffers.0.children.len() >= native(self.limits.most_spawns)
            || self.buffers.0.children.len() > native((i32::MAX - FIRST_PID).cast_unsigned())
        {
            return self.finish(Err(Errno::Again));
        }
        let (Some(args), Some(env)) = (Words::new(args), Words::new(env)) else { return self.finish(Err(Errno::Inval)) };
        let alloc = self.buffers.1;
        let act = match actions {
            Some(at) => match self.buffers.0.actions.get(native(at)).and_then(Option::as_ref) {
                Some(act) => Some(act),
                None => return self.finish(Err(Errno::Inval)),
            },
            None => None,
        };
        let resolved = with alloc = alloc { self.spawn_sinks(act) };
        let sinks = match resolved {
            Ok(sinks) => sinks,
            Err(errno) => return self.finish(Err(errno)),
        };
        let buffers = &mut self.buffers.0;
        let dir = actions.and_then(|at| buffers.actions[native(at)].as_ref()).and_then(|action| action.chdir.as_ref());
        let cwd = if let Some(path) = dir {
            buffers.scratch.clear();
            with alloc = alloc { buffers.scratch.extend_from_slice(path); }
            let raw = self.scratch_owned();
            let res = with alloc = alloc { self.resolve_into_path(consts(self.os).at_fdcwd, &raw) };
            replace_linear(&mut self.buffers.0.scratch, raw).drop_with(alloc);
            if let Err(errno) = res {
                return self.finish(Err(errno));
            }
            &self.buffers.0.path
        } else {
            &self.buffers.0.cwd
        };
        if cwd.is_empty() {
            return self.finish(Err(Errno::NoEnt));
        }
        if cwd.len() > native(wire.most_name) {
            return self.finish(Err(Errno::NameTooLong));
        }
        let call = Call::Spawn { program, args, env, cwd };
        if !wire.call_fits(&call) {
            return self.finish(Err(Errno::FBig));
        }
        ask_guest(&mut self.guest, &mut self.state, &mut self.pending, &call, Pending::Spawn { sinks })
    }

    /// Replay dup2 in order. A later action can name an earlier destination.
    fn spawn_sinks(&self, act: Option<&Actions>) -> Result<[Sink; 2], Errno> using alloc: Alloc<'_> {
        let mut fds = LinearGuard::new(Vec::from_slice(&self.buffers.0.fds), |fds| fds.drop_with(alloc));
        if let Some(act) = act {
            for &(from, to) in act.dup2.iter() {
                let open = fds.get(Fd(from).index()?).copied().flatten().ok_or(Errno::BadF)?;
                let to = Fd(to).index()?;
                if to >= fds.len() {
                    fds.resize(to + 1, None);
                }
                fds[to] = Some(open);
            }
        }
        let desc = |n: usize| {
            let open = fds.get(n).copied().flatten()?;
            self.buffers.0.opens[native(open)].as_ref().map(|open| &open.desc)
        };
        // The wire cannot carry stdin or writes to an arbitrary open file.
        if !matches!(desc(0), None | Some(Desc::Std(None) | Desc::Null { .. })) {
            return Err(Errno::NotSup);
        }
        let mut sinks = [Sink::Discard; 2];
        for (at, sink) in sinks.iter_mut().enumerate() {
            *sink = match desc(at + 1) {
                Some(Desc::PipeWrite { pipe }) => Sink::Pipe(*pipe),
                Some(Desc::Std(Some(stream))) => Sink::Forward(*stream),
                None | Some(Desc::Null { .. }) => Sink::Discard,
                Some(Desc::File { .. } | Desc::DirStub { .. } | Desc::Dir { .. }
                    | Desc::PipeRead { .. } | Desc::Std(None)) => return Err(Errno::NotSup),
            };
        }
        Ok(sinks)
    }

    fn spawned_answer(&mut self, sinks: [Sink; 2], status: i32) -> Result<(), Fault> using alloc: Alloc<'_> {
        let split = self.spawned_split;
        let len = self.buffers.0.spawned.len();
        let sizes = [split, len - split];
        let mut forward = [None; 2];
        let mut held = self.held;
        // Preflight both streams together, including a shared destination.
        for (i, sink) in sinks.iter().enumerate() {
            match *sink {
                Sink::Pipe(pipe) => {
                    let p = &self.buffers.0.pipes[native(pipe)];
                    if p.readers != 0 {
                        let add = if i == 1 && sinks[0] == sinks[1] { len } else { sizes[i] };
                        let live = byte_count(p.bytes.len() - p.at);
                        let size = byte_count(sizes[i]);
                        if live.checked_add(byte_count(add)).is_none_or(|n| n > self.limits.most_file)
                            || held.checked_add(size).is_none_or(|n| n > self.limits.most_held)
                        {
                            return self.finish(Err(Errno::FBig));
                        }
                        held += size;
                    }
                }
                Sink::Forward(stream) => forward[i] = (sizes[i] > 0).then_some(stream),
                Sink::Discard => {}
            }
        }
        let next = Pending::SpawnForward { sinks, status, stderr: forward[1] };
        if let Some(stream) = forward[0] {
            return ask_guest(
                &mut self.guest,
                &mut self.state,
                &mut self.pending,
                &Call::Write { stream, bytes: &self.buffers.0.spawned[..split] },
                next,
            );
        }
        self.pending = next;
        self.advance(Got::Done)
    }

    /// Publish bytes only once every inherited write succeeded. While asking, readers
    /// may consume old bytes but the descriptor bindings and writer caps cannot change.
    fn deliver_pipes(&mut self, sinks: [Sink; 2]) using alloc: Alloc<'_> {
        let split = self.spawned_split;
        let len = self.buffers.0.spawned.len();
        for (sink, range) in [(sinks[0], 0..split), (sinks[1], split..len)] {
            if let Sink::Pipe(pipe) = sink {
                let buffers = &mut self.buffers.0;
                let p = &mut buffers.pipes[native(pipe)];
                if p.readers != 0 {
                    if p.at >= 4096 && p.at >= p.bytes.len() - p.at {
                        let rem = p.bytes.len() - p.at;
                        p.bytes.copy_within(p.at.., 0);
                        p.bytes.truncate(rem);
                        p.at = 0;
                    }
                    self.held += byte_count(range.len());
                    p.bytes.extend_from_slice(&buffers.spawned[range]);
                }
            }
        }
    }

    /// `waitpid` and `waitid`: the status as `wait` encodes it (`WEXITSTATUS` in bits 8..16; a
    /// negative status from the host is the signal that ended the command).
    pub fn waitpid(&mut self, pid: i32) -> Result<(i32, i32), Errno> {
        // The table is append-only with consecutive pids. Targeted waits index it
        // directly and a sequence of wait-any calls scans each reaped slot once.
        let children = &mut self.buffers.0.children;
        let at = if pid == -1 {
            while children.get(self.first_unreaped).is_some_and(|child| child.reaped) {
                self.first_unreaped += 1;
            }
            self.first_unreaped
        } else if pid >= FIRST_PID {
            native((pid - FIRST_PID).cast_unsigned())
        } else {
            return Err(Errno::Child);
        };
        let child = children.get_mut_at(at).ok_or(Errno::Child)?;
        if child.reaped {
            return Err(Errno::Child);
        }
        child.reaped = true;
        let encoded = if child.status >= 0 { (child.status & 0xff) << 8 } else { child.status.wrapping_neg() & 0x7f };
        Ok((child.pid, encoded))
    }

    /// `poll`'s answer for one descriptor: `POLLIN` (1) when a read would not wait, `POLLHUP`
    /// (16) at a pipe's end, `POLLOUT` (4) for a write; `POLLNVAL` (32) when closed.
    pub fn poll_one(&self, fd: Fd, events: i16) -> i16 {
        match self.open_of(fd).map(|open| &open.desc) {
            None => 32,
            Some(Desc::PipeRead { pipe }) => {
                let pipe = &self.buffers.0.pipes[native(*pipe)];
                let ready = if pipe.at < pipe.bytes.len() { events & 1 } else { 0 };
                ready | if pipe.writers == 0 { 16 } else { 0 }
            }
            Some(Desc::PipeWrite { pipe }) => {
                let pipe = &self.buffers.0.pipes[native(*pipe)];
                (events & 4) | if pipe.readers == 0 { 8 } else { 0 }
            }
            Some(Desc::Std(_) | Desc::Null { .. } | Desc::File { .. }
                | Desc::DirStub { .. } | Desc::Dir { .. }) => events & (1 | 4),
        }
    }
}

/// An answer, owned.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Got {
    Hello(u32),
    /// In `scratch`.
    File,
    Listing,
    /// Only a validated Words reply can back argv or environ.
    Words,
    Random,
    Stat { kind: FileKind, len: u64 },
    Value { set: bool },
    Clock(u64),
    Done,
    Spawned { status: i32 },
    Error(SysError),
}

fn pending_kind(pending: Pending) -> blaze_comptime::CallKind {
    use blaze_comptime::CallKind as K;
    match pending {
        Pending::None | Pending::Done { .. } => K::Write,
        Pending::Hello => K::Hello,
        Pending::Cwd => K::Cwd,
        Pending::OpenRead { .. } | Pending::OpenWriteLook { .. } | Pending::List { .. } | Pending::Stat => K::Look,
        Pending::Chdir | Pending::Readlink | Pending::Realpath => K::Look,
        Pending::Remove => K::Remove,
        Pending::Rename => K::Rename,
        Pending::OpenWriteCreate { truncated: true, .. } | Pending::SetLen { .. } => K::SetLen,
        Pending::OpenWriteCreate { truncated: false, .. } | Pending::WriteOut { .. } => K::WriteFile,
        Pending::Getenv => K::Env,
        Pending::Environ => K::EnvAll,
        Pending::Args => K::Args,
        Pending::Clock | Pending::WaitClock { .. } => K::Clock,
        Pending::Random { .. } => K::Random,
        Pending::Thread => K::Thread,
        Pending::Socket => K::Socket,
        Pending::Denied { .. } => K::Denied,
        Pending::Spawn { .. } => K::Spawn,
        Pending::SpawnForward { .. } => K::Write,
    }
}
