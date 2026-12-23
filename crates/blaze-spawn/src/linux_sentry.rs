//! Kernel-less EL0 Linux AArch64 Syscall State Machine (`LinuxSentry`)
//! (`#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`).
//!
//! Runs unmodified Linux ARM64 ELF binaries (Node.js / V8 / bash / git / ripgrep / toolchains)
//! directly at EL0 with ZERO guest Linux kernel on both macOS (`Hypervisor.framework`) and
//! Linux (`KVM`), plus a pure-software [`SimGuest`] harness for deterministic simulation tests.
//!
//! Key guarantees:
//! - **Unified with `blaze-spawn::sentry` (Rule 30):** Reuses [`ReadLog`], [`GUEST_UNAME_*`],
//!   [`MACHINE_V1`], [`Machine`], [`VIRTUAL_COUNTER_FREQ_HZ`], [`VIRTUAL_COUNTER_TICKS_PER_STEP`],
//!   and [`VIRTUAL_NS_PER_STEP`] with zero duplication.
//! - **Deterministic by construction (Rules 14, 21, 75):** Virtual monotonic/realtime clock,
//!   BLAKE3 counter-mode `getrandom`/`AT_RANDOM`/`/dev/urandom`, deterministic PIDs/TIDs/inodes,
//!   deterministic sorted directory listings, and zero ambient host calls.
//! - **Zero-trust virtual sockets:** Local Unix stream pairs stay in the sentry under either policy.
//!   Under [`NetPolicy::RefuseAll`], external sockets return `-EPERM`.
//!   Under [`NetPolicy::EmitEffects`], socket syscalls emit typed [`SentryEffect::Net`] actions
//!   for the host egress/secret-injection proxy or `ix` actor bridge.
//! - **O(1) COW Snapshot & Fork ([`SentrySnapshot`]):** Snapshots and restores the complete
//!   multi-process state, COW VFS overlay, and `ARc`-shared guest physical frames in O(1) per page.

#![forbid(unsafe_code)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::fmt::Write as _;

use blaze_ids::ContentId;
use blaze_own::{ABTreeMap, ARc, Alloc};

use crate::digest::{dir_digest, file_digest};
use crate::el1_stub::{GuestTrapCause, decode_esr_el1};
use crate::elf64::{
    ElfError, LINUX_PAGE_SIZE, ProcessImage, build_process_image, page_align_up,
};
use crate::guarded::{ByteQueue, GuardedString, GuardedVec};
use crate::linux_abi::{
    AF_UNIX, Aarch64Syscall, CLONE_CHILD_CLEARTID, CLONE_CHILD_SETTID, CLONE_FILES, CLONE_PARENT_SETTID,
    CLONE_SETTLS, CLONE_THREAD, CLONE_VFORK, CLONE_VM, DT_CHR, DT_DIR, DT_LNK, DT_REG, EACCES,
    EAGAIN, EBADF, ECHILD, EEXIST, EFAULT, EINVAL, EISDIR, ELOOP, EMFILE, ENOENT, ENOEXEC, ENOMEM,
    ENOSPC, ENOSYS, ENOTCONN, ENOTDIR, ENOTSOCK, ENOTTY, EPERM, EPIPE, EPOLL_CTL_ADD,
    EPOLL_CTL_DEL, EPOLL_CTL_MOD, EPOLLERR, EPOLLET, EPOLLHUP, EPOLLIN, EPOLLONESHOT, EPOLLOUT, EPOLLRDHUP,
    ERANGE, ESPIPE, ESRCH, ETIMEDOUT, F_DUPFD, F_DUPFD_CLOEXEC, F_GETFD, F_GETFL, F_GETLK,
    F_GETPIPE_SZ, F_SETFD, F_SETFL, F_SETLK, F_SETLKW, F_SETPIPE_SZ, FD_CLOEXEC, FIOCLEX, FIONBIO,
    FIONCLEX, FIONREAD, FUTEX_BITSET_MATCH_ANY, FUTEX_CMD_MASK, FUTEX_CMP_REQUEUE, FUTEX_REQUEUE,
    FUTEX_WAIT, FUTEX_WAIT_BITSET, FUTEX_WAKE, FUTEX_WAKE_BITSET, LinuxCloneArgs, LinuxEpollEvent,
    LinuxIovec, LinuxItimerspec, LinuxMsghdr, LinuxPollfd, LinuxSigAction, LinuxStat, LinuxSysinfo,
    LinuxTermios, LinuxTimespec, LinuxUtsname, LinuxWinsize, MADV_DONTDUMP,
    MADV_DONTNEED, MADV_FREE, MADV_HUGEPAGE, MADV_NOHUGEPAGE, MADV_NORMAL, MADV_RANDOM,
    MADV_SEQUENTIAL, MADV_WILLNEED, MAP_ANONYMOUS, MAP_FIXED_NOREPLACE, MAP_PRIVATE, O_ACCMODE,
    O_APPEND, O_CLOEXEC, O_CREAT, O_DIRECTORY,
    O_EXCL, O_NOFOLLOW, O_NONBLOCK, O_RDONLY, O_RDWR, O_TRUNC, O_WRONLY, POLLERR, POLLHUP, POLLIN,
    POLLNVAL, POLLOUT, PR_GET_DUMPABLE, PR_GET_NAME, PR_GET_NO_NEW_PRIVS, PR_GET_PDEATHSIG,
    PR_SET_DUMPABLE, PR_SET_NAME, PR_SET_NO_NEW_PRIVS, PR_SET_PDEATHSIG, PR_SET_VMA, PROT_EXEC,
    PROT_READ, PROT_WRITE, S_IFCHR, S_IFDIR, S_IFIFO, S_IFLNK, S_IFREG, S_IFSOCK, SEEK_CUR,
    SEEK_END, SEEK_SET, SHUT_RD, SHUT_RDWR, SHUT_WR, SIG_BLOCK, SIG_DFL, SIG_IGN, SIG_SETMASK,
    SIG_UNBLOCK, SIGKILL, SIGSEGV, SIGSTOP, SOCK_CLOEXEC, SOCK_NONBLOCK, SOCK_TYPE_MASK, TCGETS,
    TCSETS, TCSETSF, TCSETSW, TFD_TIMER_ABSTIME, TIOCGPGRP, TIOCGWINSZ, TIOCSPGRP, TIOCSWINSZ,
    WNOHANG, encode_linux_dirent64, get_field, i64_to_u64, low_i32, low_u32, neg_errno, put_field, u64_to_i64,
};
use crate::linux_vm::{
    Aarch64Regs, CowVfs, EpollInterest, FdSlot, FileDescId, GuestAddressSpace, MAX_EPOLL_INTERESTS,
    MAX_FDS_PER_PROC, MAX_PATH_LEN, MAX_PIPE_BYTES, MAX_SOCKETS, NetOp, NetPolicy, NetReply,
    OpenFileDesc, OpenFileKind, PageFaultOutcome, PipeId, PipeState, SocketId, StdioKind,
    VfsEntryKind, VirtualSocketState, allocation_errno,
};
use crate::request::{MACHINE_V1, Machine};
use crate::sentry::{
    GUEST_DEV, GUEST_GID, GUEST_PID, GUEST_UID, GUEST_UNAME_MACHINE, GUEST_UNAME_NODENAME,
    GUEST_UNAME_RELEASE, GUEST_UNAME_SYSNAME, GUEST_UNAME_VERSION, ReadLog,
    VIRTUAL_COUNTER_FREQ_HZ, VIRTUAL_COUNTER_TICKS_PER_STEP, VIRTUAL_NS_PER_STEP,
};

// ---------------------------------------------------------------------------
// Constants & Limits
// ---------------------------------------------------------------------------

const LINUX_PRNG_DOMAIN: &str = "blaze v2 linux sentry prng 1";
const POLLRDHUP: i16 = 0x2000;
pub const MAX_PROCESSES: usize = 256;
pub const MAX_THREADS: usize = 512;
pub const MAX_EXEC_ARGS: usize = 512;
pub const MAX_IOV_COUNT: usize = 1024;
pub const MAX_POLL_FDS: usize = 1024;
pub const MAX_SIGNALS: usize = 64;

const MAX_NET_BYTES: usize = 1024 * 1024;
const MAX_SOCKADDR_LEN: usize = 128;
const MSG_PEEK: u32 = 0x02;
const MSG_DONTWAIT: u32 = 0x40;
const MSG_NOSIGNAL: u32 = 0x4000;

impl Aarch64Regs {
    fn x0(&self) -> u64 {
        let [value, ..] = self.x;
        value
    }

    fn set_x0(&mut self, value: u64) {
        let [x0, ..] = &mut self.x;
        *x0 = value;
    }
}

// ---------------------------------------------------------------------------
// Public Trap Input, Effects, Options, Errors, and Snapshot Types
// ---------------------------------------------------------------------------

/// Input event delivered from a hypervisor driver (`hv_macos`, `hv_linux_kvm`) or [`SimGuest`]
/// into [`LinuxSentry::step`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TrapInput {
    /// EL0 `SVC #0` Linux AArch64 syscall (`regs.x[8]` = syscall nr, `x[0..6]` = args).
    Syscall { regs: Aarch64Regs },
    /// EL0 Data Abort (`ESR_EL1.EC == 0x24`): lazy page allocation or COW write fault.
    DataAbort { regs: Aarch64Regs, far: u64, is_write: bool },
    /// EL0 Instruction Abort (`ESR_EL1.EC == 0x20`): lazy code fetch or NX violation.
    InstructionAbort { regs: Aarch64Regs, far: u64 },
    /// Raw EL1 exception syndrome (`ESR_EL1` + `FAR_EL1`) decoded automatically via [`decode_esr_el1`].
    El1Exception { regs: Aarch64Regs, esr_el1: u64, far_el1: u64 },
    /// Trapped EL0 `CNTVCT_EL0` / `CNTFRQ_EL0` read (for deterministic virtual time).
    CounterTrap { regs: Aarch64Regs, target_reg: u8, is_freq: bool },
}

/// Sans-IO effect returned by [`LinuxSentry::step`] instructing the driver what to do next.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SentryEffect<'a> {
    /// Resume executing the active thread (`tid`) with updated AArch64 EL0 registers.
    Resume { tid: u32, regs: Aarch64Regs },
    /// Active thread resolved a lazy/COW page fault; driver should map/update `page_va` and resume.
    PageFaultResolved {
        tid: u32,
        regs: Aarch64Regs,
        page_va: u64,
        cow_split: bool,
        lazy_alloc: bool,
    },
    /// Active thread switched to another runnable thread (after `clone`, `futex`, `sched_yield`, `exit`).
    SwitchThread { from_tid: u32, to_tid: u32, regs: Aarch64Regs },
    /// Zero-trust virtual socket request for the host egress/secret-injection proxy or `ix` actor bridge.
    ///
    /// Driver completes it by calling [`LinuxSentry::complete_net_op`].
    Net { tid: u32, op: NetOp<'a> },
    /// Root guest process exited cleanly with `exit_code` (or signal).
    Exited { pid: u32, exit_code: i32, signal: Option<u32> },
    /// Unrecoverable guest fault (`SIGSEGV`, unsupported trap, out of memory).
    Fault { tid: u32, signal: u32, addr: u64, reason: &'static str },
}

impl<'a> SentryEffect<'a> {
    /// Returns the updated EL0 register file carried by a resumable effect, if any.
    pub fn regs(&self) -> Option<&Aarch64Regs> {
        match self {
            SentryEffect::Resume { regs, .. }
            | SentryEffect::PageFaultResolved { regs, .. }
            | SentryEffect::SwitchThread { regs, .. } => Some(regs),
            SentryEffect::Net { .. }
            | SentryEffect::Exited { .. }
            | SentryEffect::Fault { .. } => None,
        }
    }
}

/// Configuration for creating a [`LinuxSentry`].
#[derive(Clone, Copy, Debug)]
pub struct LinuxSentryOpts<'o, 'a> {
    pub step_key: ContentId,
    pub machine: Machine,
    pub net_policy: NetPolicy,
    pub cwd: &'o str,
    pub alloc: Alloc<'a>,
}

fn exec_errno(error: ElfError) -> u16 {
    match error {
        ElfError::Allocation(why) => allocation_errno(why),
        ElfError::TooShort
        | ElfError::BadMagic
        | ElfError::NotElf64
        | ElfError::NotLittleEndian
        | ElfError::UnsupportedMachine { .. }
        | ElfError::UnsupportedType { .. }
        | ElfError::BadPhdrTable
        | ElfError::TooManyPhdrs { .. }
        | ElfError::SegmentOutOfBounds
        | ElfError::SegmentFileExceedsMem
        | ElfError::AddressOverflow
        | ElfError::NoLoadSegments
        | ElfError::InterpInvalidUtf8
        | ElfError::InterpTooLong
        | ElfError::StackOverflow => ENOEXEC,
    }
}

/// Typed initialization / spawn error for [`LinuxSentry`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinuxSentryError {
    Elf(ElfError),
    MissingInterpreter,
    VfsError(u16),
    NoActiveThread,
    TooManyProcesses,
}

// ---------------------------------------------------------------------------
// Thread, Process, Signal & Futex State
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ThreadState {
    Runnable,
    PollWait { epoll: Option<FileDescId>, deadline_ns: Option<u64>, saved_mask: u64 },
    SocketWait { desc_id: FileDescId, writing: bool },
    FutexWait { uaddr: u64, bitset: u32, deadline_ns: Option<u64> },
    WaitChild { target_pid: i32, status_ptr: u64, options: u32 },
    SleepUntil { wake_ns: u64 },
    PendingNet { sock_id: SocketId, fd: i32, buf_va: u64, max_len: usize, addr_va: u64, addrlen_va: u64, op_kind: PendingNetKind },
    Exited { code: i32 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PendingNetKind {
    Socket,
    SimpleZero,
    Accept { flags: u32 },
    Send,
    Recv,
    GetSockOpt,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SavedSignalFrame {
    regs: Aarch64Regs,
    sig_mask: u64,
}

#[derive(Clone, Debug)]
struct ThreadStateRec<'a> {
    tid: u32,
    pid: u32,
    // An exited leader retains its wait status but no descriptor table.
    fd_table: Option<u64>,
    regs: Aarch64Regs,
    state: ThreadState,
    clear_child_tid: u64,
    robust_list_head: u64,
    robust_list_len: u64,
    sig_mask: u64,
    pending_signals: u64,
    alt_stack_sp: u64,
    alt_stack_size: u64,
    alt_stack_flags: i32,
    pdeathsig: u32,
    name: [u8; 16],
    signal_frames: GuardedVec<'a, SavedSignalFrame>,
    socket_change: Option<SocketChange<'a>>,
}

// Keep the operation's original bytes until the proxy acknowledges it.
#[derive(Clone, Debug)]
enum SocketChange<'a> {
    Bind(GuardedVec<'a, u8>),
    Listen(i32),
    Connect(GuardedVec<'a, u8>),
    Shutdown(u32),
}

#[derive(Clone, Debug)]
struct FdTable<'a> {
    // Each slot owns one open-description reference, regardless of task count.
    owners: usize,
    fds: ABTreeMap<'a, i32, FdSlot>,
}

#[derive(Clone, Debug)]
struct ProcessRec<'a> {
    pid: u32,
    ppid: u32,
    pgid: u32,
    sid: u32,
    umask: u32,
    cwd: GuardedString<'a>,
    exec_path: GuardedString<'a>,
    argv: GuardedVec<'a, GuardedString<'a>>,
    addr_space: ARc<'a, GuestAddressSpace<'a>>,
    sig_actions: [LinuxSigAction; MAX_SIGNALS],
    exit_status: Option<i32>,
    exit_signal: Option<u32>,
    vfork_parent_tid: Option<u32>,
}

// The task can disappear during exit. Keep proxy close obligations
// and the effect to deliver afterwards outside the thread table.
#[derive(Clone, Debug)]
struct ProxySockets<'a> {
    confirmed: ABTreeMap<'a, FileDescId, SocketId>,
    // Each of at most MAX_SOCKETS confirmed descriptions queues once.
    // A failed accept queues its peer instead of installing it.
    closing: GuardedVec<'a, SocketId>,
    after_close: Option<(u32, SentryEffect<'a>)>,
}

impl<'a> ProxySockets<'a> {
    fn drain(&mut self, tid: u32, effect: SentryEffect<'a>) -> SentryEffect<'a> {
        if let Some(sock_id) = self.closing.pop() {
            self.after_close = Some((tid, effect));
            SentryEffect::Net { tid, op: NetOp::Close { sock_id } }
        } else {
            effect
        }
    }
}

/// Complete O(1) Copy-on-Write snapshot of a [`LinuxSentry`], enabling ~5ms warm-process forks,
/// hibernation, and deterministic replay.
///
/// Cloning a `SentrySnapshot` bumps `ARc` refcounts on all untouched 4 KiB guest RAM frames and
/// the immutable VFS base tree — zero eager page copying!
#[derive(Clone, Debug)]
pub struct SentrySnapshot<'a> {
    initialization: Result<(), LinuxSentryError>,
    step_key: ContentId,
    machine: Machine,
    net_policy: NetPolicy,
    vfs: CowVfs<'a>,
    open_files: ABTreeMap<'a, FileDescId, OpenFileDesc<'a>>,
    local_peers: ABTreeMap<'a, FileDescId, FileDescId>,
    epoll_cursors: ABTreeMap<'a, FileDescId, usize>,
    pipes: ABTreeMap<'a, PipeId, PipeState<'a>>,
    fd_tables: ABTreeMap<'a, u64, FdTable<'a>>,
    next_fd_table: u64,
    processes: ABTreeMap<'a, u32, ProcessRec<'a>>,
    threads: ABTreeMap<'a, u32, ThreadStateRec<'a>>,
    active_tid: u32,
    root_pid: u32,
    next_pid: u32,
    next_desc_id: u64,
    next_pipe_id: u64,
    next_sock_id: u64,
    proxy: ProxySockets<'a>,
    virtual_ns: u64,
    prng_counter: u64,
    stdin_buf: ByteQueue<'a>,
    stdout_buf: GuardedVec<'a, u8>,
    stderr_buf: GuardedVec<'a, u8>,
    read_log: ReadLog<'a>,
    syscall_count: u64,
    refusal_count: u64,
}

// ---------------------------------------------------------------------------
// LinuxSentry State Machine
// ---------------------------------------------------------------------------

/// Comprehensive `#![no_std]` `#![forbid(unsafe_code)]` `#![blaze::sans_io]` kernel-less EL0
/// Linux AArch64 syscall state machine.
#[derive(Debug)]
pub struct LinuxSentry<'a> {
    alloc: Alloc<'a>,
    initialization: Result<(), LinuxSentryError>,
    step_key: ContentId,
    machine: Machine,
    net_policy: NetPolicy,
    vfs: CowVfs<'a>,
    open_files: ABTreeMap<'a, FileDescId, OpenFileDesc<'a>>,
    // Open descriptions survive dup/fork. A missing peer description means peer EOF,
    // never a transition to an external socket (even under EmitEffects).
    local_peers: ABTreeMap<'a, FileDescId, FileDescId>,
    epoll_cursors: ABTreeMap<'a, FileDescId, usize>,
    pipes: ABTreeMap<'a, PipeId, PipeState<'a>>,
    fd_tables: ABTreeMap<'a, u64, FdTable<'a>>,
    next_fd_table: u64,
    processes: ABTreeMap<'a, u32, ProcessRec<'a>>,
    threads: ABTreeMap<'a, u32, ThreadStateRec<'a>>,
    active_tid: u32,
    root_pid: u32,
    next_pid: u32,
    next_desc_id: u64,
    next_pipe_id: u64,
    next_sock_id: u64,
    proxy: ProxySockets<'a>,
    virtual_ns: u64,
    prng_counter: u64,
    stdin_buf: ByteQueue<'a>,
    stdout_buf: GuardedVec<'a, u8>,
    stderr_buf: GuardedVec<'a, u8>,
    read_log: ReadLog<'a>,
    syscall_count: u64,
    refusal_count: u64,
}

impl<'a> LinuxSentry<'a> {
    /// Creates an empty kernel-less Linux AArch64 Sentry ready to seed VFS files and load an ELF64 image.
    /// Invalid options are reported by [`Self::spawn_root_elf`] before loading any guest image.
    pub fn new(opts: LinuxSentryOpts<'_, 'a>) -> LinuxSentry<'a> {
        let initialization = if opts.cwd.len() >= MAX_PATH_LEN {
            Err(LinuxSentryError::VfsError(crate::linux_abi::ENAMETOOLONG))
        } else if !crate::guest_path_ok(opts.cwd)
            || !opts.machine.is_valid() || opts.machine.cpus > 64
            || !matches!(opts.machine.page, 4096 | 16384 | 65536)
            || opts.machine.memory.checked_rem(u64::from(opts.machine.page)) != Some(0)
        {
            Err(LinuxSentryError::VfsError(EINVAL))
        } else {
            Ok(())
        };
        let alloc = opts.alloc;
        let mut vfs = CowVfs::new(alloc);
        if initialization.is_ok() && opts.cwd != "/" {
            vfs.seed_base_dir(opts.cwd, false);
        }
        LinuxSentry {
            alloc,
            initialization,
            step_key: opts.step_key,
            machine: opts.machine,
            net_policy: opts.net_policy,
            vfs,
            open_files: ABTreeMap::new_in(alloc),
            local_peers: ABTreeMap::new_in(alloc),
            epoll_cursors: ABTreeMap::new_in(alloc),
            pipes: ABTreeMap::new_in(alloc),
            fd_tables: ABTreeMap::new_in(alloc),
            next_fd_table: 1,
            processes: ABTreeMap::new_in(alloc),
            threads: ABTreeMap::new_in(alloc),
            active_tid: 0,
            root_pid: GUEST_PID,
            next_pid: GUEST_PID,
            next_desc_id: 1,
            next_pipe_id: 1,
            next_sock_id: 1,
            proxy: ProxySockets {
                confirmed: ABTreeMap::new_in(alloc),
                closing: GuardedVec::new_in(alloc),
                after_close: None,
            },
            virtual_ns: 0,
            prng_counter: 0,
            stdin_buf: ByteQueue::new_in(alloc),
            stdout_buf: GuardedVec::new_in(alloc),
            stderr_buf: GuardedVec::new_in(alloc),
            read_log: ReadLog::new(alloc),
            syscall_count: 0,
            refusal_count: 0,
        }
    }

    /// Convenience constructor using [`MACHINE_V1`] and [`NetPolicy::RefuseAll`].
    pub fn hermetic(step_key: ContentId, cwd: &str, alloc: Alloc<'a>) -> LinuxSentry<'a> {
        LinuxSentry::new(LinuxSentryOpts {
            step_key,
            machine: MACHINE_V1,
            net_policy: NetPolicy::RefuseAll,
            cwd,
            alloc,
        })
    }

    pub fn vfs_mut(&mut self) -> &mut CowVfs<'a> {
        &mut self.vfs
    }

    pub fn vfs(&self) -> &CowVfs<'a> {
        &self.vfs
    }

    pub fn read_log(&self) -> &ReadLog<'a> {
        &self.read_log
    }

    pub fn push_stdin(&mut self, data: &[u8]) -> Result<(), blaze_own::AllocFailure> {
        self.stdin_buf.append(data)
    }

    pub fn stdout(&self) -> &[u8] {
        self.stdout_buf.as_slice()
    }

    pub fn stderr(&self) -> &[u8] {
        self.stderr_buf.as_slice()
    }

    pub fn active_tid(&self) -> u32 {
        self.active_tid
    }

    pub fn active_regs(&self) -> Option<Aarch64Regs> {
        self.threads.get(&self.active_tid).map(|t| t.regs)
    }

    pub fn syscall_count(&self) -> u64 {
        self.syscall_count
    }

    pub fn refusal_count(&self) -> u64 {
        self.refusal_count
    }

    pub fn virtual_ns(&self) -> u64 {
        self.virtual_ns
    }

    pub fn active_address_space(&self) -> Option<&GuestAddressSpace<'a>> {
        let tid = self.active_tid;
        let pid = self.threads.get(&tid)?.pid;
        Some(self.processes.get(&pid)?.addr_space.as_ref())
    }

    pub fn active_address_space_mut(&mut self) -> Option<&mut GuestAddressSpace<'a>> {
        let tid = self.active_tid;
        let pid = self.threads.get(&tid)?.pid;
        let proc_rec = self.processes.get_mut(&pid)?;
        Some(ARc::make_mut(&mut proc_rec.addr_space))
    }

    /// Loads an AArch64 ELF64 binary (and its `PT_INTERP` dynamic linker from VFS if present) as
    /// the root process and returns its initial EL0 registers (`pc = _start`, `sp = 16B aligned`).
    pub fn spawn_root_elf(
        &mut self,
        exec_path: &str,
        elf_bytes: &[u8],
        argv: &[&str],
        envp: &[&str],
        cwd: &str,
    ) -> Result<Aarch64Regs, LinuxSentryError> {
        self.initialization?;
        if self.next_pid != GUEST_PID || self.next_desc_id.checked_add(3).is_none()
            || self.next_fd_table == u64::MAX
        {
            return Err(LinuxSentryError::TooManyProcesses);
        }
        if exec_path.len() >= MAX_PATH_LEN || cwd.len() >= MAX_PATH_LEN {
            return Err(LinuxSentryError::VfsError(crate::linux_abi::ENAMETOOLONG));
        }
        if !crate::guest_path_ok(exec_path) || !crate::guest_path_ok(cwd) {
            return Err(LinuxSentryError::VfsError(EINVAL));
        }
        if argv.len() > MAX_EXEC_ARGS || envp.len() > MAX_EXEC_ARGS {
            return Err(LinuxSentryError::VfsError(crate::linux_abi::E2BIG));
        }
        let cwd = self.vfs.resolve_path("/", cwd, true).map_err(LinuxSentryError::VfsError)?;
        let dir = self.vfs.lookup_raw(cwd.as_str()).ok_or(LinuxSentryError::VfsError(ENOENT))?;
        if dir.kind != VfsEntryKind::Dir {
            return Err(LinuxSentryError::VfsError(ENOTDIR));
        }
        let (random, next_counter) = self.next_random_16().map_err(LinuxSentryError::VfsError)?;
        let probe = with alloc = self.alloc {
            crate::elf64::load_elf64(elf_bytes, crate::elf64::DEFAULT_PIE_BASE, LINUX_PAGE_SIZE)
        }
        .map_err(LinuxSentryError::Elf)?;

        let interp_bytes = match &probe.interp_path {
            Some(path) => {
                let resolved_interp = self
                    .vfs
                    .resolve_path("/", path.as_str(), true)
                    .map_err(LinuxSentryError::VfsError)?;
                let Some(entry) = self.vfs.lookup_raw(resolved_interp.as_str()) else {
                    self.read_log.record_miss(resolved_interp.as_str())
                        .map_err(|e| LinuxSentryError::VfsError(e.to_u16()))?;
                    return Err(LinuxSentryError::MissingInterpreter);
                };
                self.read_log.record_read(resolved_interp.as_str(), file_digest(entry.bytes.as_slice()))
                    .map_err(|e| LinuxSentryError::VfsError(e.to_u16()))?;
                if entry.kind != VfsEntryKind::File || entry.mode & 0o111 == 0 {
                    return Err(LinuxSentryError::VfsError(EACCES));
                }
                Some(entry.bytes.as_slice())
            }
            None => None,
        };

        drop(probe);
        let image = with alloc = self.alloc {
            build_process_image(
                elf_bytes,
                interp_bytes,
                exec_path,
                argv,
                envp,
                random,
                u64::from(GUEST_UID),
                u64::from(GUEST_GID),
            )
        }
        .map_err(LinuxSentryError::Elf)?;

        let mut space = GuestAddressSpace::new(self.alloc);
        let Ok(limit) = u64::try_from(space.max_resident_pages) else {
            return Err(LinuxSentryError::VfsError(ENOMEM));
        };
        let pages = (self.machine.memory / LINUX_PAGE_SIZE).min(limit);
        let Ok(budget) = usize::try_from(pages) else {
            return Err(LinuxSentryError::VfsError(ENOMEM));
        };
        space.max_resident_pages = budget;
        Self::install_process_image(&mut space, &image, exec_path)
            .map_err(LinuxSentryError::VfsError)?;

        let mut argv_owned = GuardedVec::with_capacity_in(argv.len(), self.alloc)
            .map_err(allocation_errno).map_err(LinuxSentryError::VfsError)?;
        for &a in argv {
            let arg = with alloc = self.alloc { GuardedString::try_from_str(a) }
                .map_err(allocation_errno).map_err(LinuxSentryError::VfsError)?;
            argv_owned.push(arg);
        }

        self.prng_counter = next_counter;
        let pid = self.alloc_pid();
        self.root_pid = pid;

        let mut fds = ABTreeMap::new_in(self.alloc);
        let stdin_id = self.alloc_open_file(
            OpenFileKind::Stdio {
                kind: StdioKind::Stdin,
                termios: LinuxTermios::DEFAULT_CANONICAL,
                winsize: LinuxWinsize::DEFAULT_80X24,
            },
            O_RDONLY,
        );
        let stdout_id = self.alloc_open_file(
            OpenFileKind::Stdio {
                kind: StdioKind::Stdout,
                termios: LinuxTermios::DEFAULT_CANONICAL,
                winsize: LinuxWinsize::DEFAULT_80X24,
            },
            O_WRONLY,
        );
        let stderr_id = self.alloc_open_file(
            OpenFileKind::Stdio {
                kind: StdioKind::Stderr,
                termios: LinuxTermios::DEFAULT_CANONICAL,
                winsize: LinuxWinsize::DEFAULT_80X24,
            },
            O_WRONLY,
        );
        fds.insert(0, FdSlot { desc_id: stdin_id, cloexec: false });
        fds.insert(1, FdSlot { desc_id: stdout_id, cloexec: false });
        fds.insert(2, FdSlot { desc_id: stderr_id, cloexec: false });

        let proc_rec = ProcessRec {
            pid,
            ppid: 1,
            pgid: pid,
            sid: pid,
            umask: 0o022,
            cwd,
            exec_path: GuardedString::from_str_in(exec_path, self.alloc),
            argv: argv_owned,
            addr_space: ARc::new_in(space, self.alloc),
            sig_actions: [LinuxSigAction::default(); MAX_SIGNALS],
            exit_status: None,
            exit_signal: None,
            vfork_parent_tid: None,
        };
        self.processes.insert(pid, proc_rec);
        let fd_table = self.new_fd_table(fds);

        let regs = Aarch64Regs {
            x: [0u64; 31],
            sp: image.start_sp,
            pc: image.start_pc,
            pstate: 0,
            tpidr_el0: 0,
        };
        let mut name = [0u8; 16];
        let base_name = exec_path.rsplit('/').next().unwrap_or("guest").as_bytes();
        for (dst, &src) in name.iter_mut().take(15).zip(base_name) {
            *dst = src;
        }

        self.threads.insert(
            pid,
            ThreadStateRec {
                tid: pid,
                pid,
                fd_table: Some(fd_table),
                regs,
                state: ThreadState::Runnable,
                clear_child_tid: 0,
                robust_list_head: 0,
                robust_list_len: 0,
                sig_mask: 0,
                pending_signals: 0,
                alt_stack_sp: 0,
                alt_stack_size: 0,
                alt_stack_flags: 2, // SS_DISABLE
                pdeathsig: 0,
                name,
                signal_frames: GuardedVec::new_in(self.alloc),
                socket_change: None,
            },
        );
        self.active_tid = pid;
        Ok(regs)
    }

    /// Captures an O(1) COW snapshot of the entire Sentry state (guest frames & base VFS shared via `ARc`).
    pub fn snapshot(&self) -> SentrySnapshot<'a> {
        SentrySnapshot {
            initialization: self.initialization,
            step_key: self.step_key,
            machine: self.machine,
            net_policy: self.net_policy,
            vfs: self.vfs.clone(),
            open_files: self.open_files.clone(),
            local_peers: self.local_peers.clone(),
            epoll_cursors: self.epoll_cursors.clone(),
            pipes: self.pipes.clone(),
            fd_tables: self.fd_tables.clone(),
            next_fd_table: self.next_fd_table,
            processes: self.processes.clone(),
            threads: self.threads.clone(),
            active_tid: self.active_tid,
            root_pid: self.root_pid,
            next_pid: self.next_pid,
            next_desc_id: self.next_desc_id,
            next_pipe_id: self.next_pipe_id,
            next_sock_id: self.next_sock_id,
            proxy: self.proxy.clone(),
            virtual_ns: self.virtual_ns,
            prng_counter: self.prng_counter,
            stdin_buf: self.stdin_buf.clone(),
            stdout_buf: self.stdout_buf.clone(),
            stderr_buf: self.stderr_buf.clone(),
            read_log: self.read_log.clone(),
            syscall_count: self.syscall_count,
            refusal_count: self.refusal_count,
        }
    }

    /// Restores `self` cleanly from an O(1) COW [`SentrySnapshot`].
    pub fn restore_from(&mut self, snap: &SentrySnapshot<'a>) {
        self.initialization = snap.initialization;
        self.step_key = snap.step_key;
        self.machine = snap.machine;
        self.net_policy = snap.net_policy;
        self.vfs = snap.vfs.clone();
        self.open_files = snap.open_files.clone();
        self.local_peers = snap.local_peers.clone();
        self.epoll_cursors = snap.epoll_cursors.clone();
        self.pipes = snap.pipes.clone();
        self.fd_tables = snap.fd_tables.clone();
        self.next_fd_table = snap.next_fd_table;
        self.processes = snap.processes.clone();
        self.threads = snap.threads.clone();
        self.active_tid = snap.active_tid;
        self.root_pid = snap.root_pid;
        self.next_pid = snap.next_pid;
        self.next_desc_id = snap.next_desc_id;
        self.next_pipe_id = snap.next_pipe_id;
        self.next_sock_id = snap.next_sock_id;
        self.proxy = snap.proxy.clone();
        self.virtual_ns = snap.virtual_ns;
        self.prng_counter = snap.prng_counter;
        self.stdin_buf = snap.stdin_buf.clone();
        self.stdout_buf = snap.stdout_buf.clone();
        self.stderr_buf = snap.stderr_buf.clone();
        self.read_log = snap.read_log.clone();
        self.syscall_count = snap.syscall_count;
        self.refusal_count = snap.refusal_count;
    }

    /// Creates an independent warm-forked [`LinuxSentry`] sharing all untouched guest RAM pages COW.
    pub fn fork_snapshot(&self) -> LinuxSentry<'a> {
        let snap = self.snapshot();
        let mut child = LinuxSentry::new(LinuxSentryOpts {
            step_key: snap.step_key,
            machine: snap.machine,
            net_policy: snap.net_policy,
            cwd: "/",
            alloc: self.alloc,
        });
        child.restore_from(&snap);
        child
    }

    // -----------------------------------------------------------------------
    // Primary Sans-IO Step Entry Point
    // -----------------------------------------------------------------------

    /// Advances the state machine by one EL0 trap (syscall, page fault, or counter trap).
    pub fn step(&mut self, input: &TrapInput) -> SentryEffect<'a> {
        let tid = self.active_tid;
        if self.proxy.after_close.is_some() {
            return SentryEffect::Fault {
                tid, signal: SIGKILL, addr: 0, reason: "trap before proxy close acknowledgement",
            };
        }
        let effect = self.handle_trap(input);
        self.proxy.drain(tid, effect)
    }

    fn handle_trap(&mut self, input: &TrapInput) -> SentryEffect<'a> {
        if !self.threads.get(&self.active_tid).is_some_and(|t| t.state == ThreadState::Runnable) {
            return SentryEffect::Fault {
                tid: self.active_tid,
                signal: SIGSEGV,
                addr: 0,
                reason: "trap without a runnable guest thread",
            };
        }
        match *input {
            TrapInput::El1Exception { regs, esr_el1, far_el1 } => {
                match decode_esr_el1(esr_el1, far_el1) {
                    GuestTrapCause::Syscall { .. } => with alloc = self.alloc { self.handle_syscall(&regs) },
                    GuestTrapCause::DataAbort { far, is_write, .. } => {
                        self.handle_abort(&regs, far, is_write, false)
                    }
                    GuestTrapCause::InstructionAbort { far, .. } => {
                        self.handle_abort(&regs, far, false, true)
                    }
                    GuestTrapCause::SysRegTrap { iss } => {
                        // ARMv8 ESR_EL1.ISS for EC=0x18 (MSR/MRS):
                        // Op0 = [21:20], Op2 = [19:17], Op1 = [16:14], CRn = [13:10],
                        // Rt = [9:5], CRm = [4:1], Direction = [0] (1 = MRS read).
                        let is_read = (iss & 1) != 0;
                        let op0 = (iss >> 20) & 0x3;
                        let op2 = (iss >> 17) & 0x7;
                        let op1 = (iss >> 14) & 0x7;
                        let crn = (iss >> 10) & 0xF;
                        let [low, ..] = (iss >> 5).to_le_bytes();
                        let rt = low & 0x1F;
                        let crm = (iss >> 1) & 0xF;
                        if is_read && op0 == 3 && op1 == 3 && crn == 14 && crm == 0 && (op2 == 0 || op2 == 1 || op2 == 2) {
                            let is_freq = op2 == 0;
                            self.handle_trap(&TrapInput::CounterTrap { regs, target_reg: rt, is_freq })
                        } else {
                            SentryEffect::Fault {
                                tid: self.active_tid,
                                signal: 4, // SIGILL
                                addr: regs.pc,
                                reason: "disallowed EL0 system register access",
                            }
                        }
                    }
                    GuestTrapCause::Breakpoint { .. } => SentryEffect::Fault {
                        tid: self.active_tid,
                        signal: 5, // SIGTRAP
                        addr: regs.pc,
                        reason: "EL0 breakpoint",
                    },
                    GuestTrapCause::Other { far, .. } => SentryEffect::Fault {
                        tid: self.active_tid,
                        signal: 4, // SIGILL
                        addr: far,
                        reason: "unhandled EL0 synchronous exception",
                    },
                }
            }
            TrapInput::CounterTrap { mut regs, target_reg, is_freq } => {
                let tid = self.active_tid;
                let Some(pc) = regs.pc.checked_add(4)
                    .filter(|&pc| pc < crate::elf64::LINUX_USER_END && pc & 3 == 0)
                else {
                    return SentryEffect::Fault { tid, signal: SIGSEGV, addr: regs.pc, reason: "invalid counter trap PC" };
                };
                if target_reg > 31 {
                    return SentryEffect::Fault { tid, signal: 4, addr: regs.pc, reason: "invalid counter register" };
                }
                let val = if is_freq {
                    VIRTUAL_COUNTER_FREQ_HZ
                } else {
                    let step_idx = self.virtual_ns / VIRTUAL_NS_PER_STEP;
                    let Some(next_ns) = self.virtual_ns.checked_add(VIRTUAL_NS_PER_STEP) else {
                        return SentryEffect::Fault { tid, signal: SIGKILL, addr: regs.pc, reason: "virtual clock exhausted" };
                    };
                    let Some(ticks) = step_idx.checked_mul(VIRTUAL_COUNTER_TICKS_PER_STEP) else {
                        return SentryEffect::Fault { tid, signal: SIGKILL, addr: regs.pc, reason: "counter exhausted" };
                    };
                    self.virtual_ns = next_ns;
                    ticks
                };
                // Rt=31 denotes XZR, which discards the result.
                if let Some(dst) = regs.x.get_mut(usize::from(target_reg)) {
                    *dst = val;
                }
                regs.pc = pc;
                if let Some(t) = self.threads.get_mut(&self.active_tid) {
                    t.regs = regs;
                }
                SentryEffect::Resume { tid: self.active_tid, regs }
            }
            TrapInput::DataAbort { regs, far, is_write } => {
                self.handle_abort(&regs, far, is_write, false)
            }
            TrapInput::InstructionAbort { regs, far } => self.handle_abort(&regs, far, false, true),
            TrapInput::Syscall { regs } => with alloc = self.alloc { self.handle_syscall(&regs) },
        }
    }

    /// Completes a previously emitted [`SentryEffect::Net`] action with the host's [`NetReply`].
    pub fn complete_net_op(&mut self, tid: u32, reply: NetReply<'_>) -> SentryEffect<'a> {
        if let Some((owner, effect)) = self.proxy.after_close.take() {
            if owner != tid {
                self.proxy.after_close = Some((owner, effect));
                return SentryEffect::Fault {
                    tid, signal: SIGKILL, addr: 0, reason: "proxy close reply for wrong task",
                };
            }
            let deferred = if matches!(reply, NetReply::Ok) {
                effect
            } else {
                SentryEffect::Fault {
                    tid, signal: SIGKILL, addr: 0, reason: "proxy close failed or returned invalid reply",
                }
            };
            return self.proxy.drain(owner, deferred);
        }
        let effect = self.finish_net_op(tid, reply);
        self.proxy.drain(tid, effect)
    }

    fn finish_net_op(&mut self, tid: u32, reply: NetReply<'_>) -> SentryEffect<'a> {
        let Some(thread) = self.threads.get_mut(&tid) else {
            return SentryEffect::Fault {
                tid,
                signal: SIGSEGV,
                addr: 0,
                reason: "complete_net_op for unknown tid",
            };
        };
        let pending = thread.state;
        let ThreadState::PendingNet { sock_id, fd, op_kind, .. } = pending else {
            return SentryEffect::Fault {
                tid,
                signal: SIGSEGV,
                addr: thread.regs.pc,
                reason: "complete_net_op when thread is not awaiting net reply",
            };
        };

        let pid = thread.pid;
        let change = thread.socket_change.take();
        let mut accepted = None;
        if let NetReply::Accepted { peer_sock_id, .. } = &reply {
            // Proxy IDs need not arrive in order. Never close a live socket
            // on a duplicate reply, or claim the local socketpair sentinel.
            if matches!(op_kind, PendingNetKind::Accept { .. }) && peer_sock_id.0 != 0
                && !self.open_files.iter().any(|(_, desc)| {
                    matches!(&desc.kind, OpenFileKind::Socket(socket) if socket.sock_id == *peer_sock_id)
                })
            {
                accepted = Some(*peer_sock_id);
            }
        }
        self.active_tid = tid;
        let ret_val = if self.lookup_socket_id(pid, fd) != Some(sock_id) {
            // A shared table may have closed or reused this slot while parked.
            neg_errno(EBADF)
        } else {
            let result = self.apply_net_reply(pid, pending, change, reply, accepted);
            match result {
                Ok(value) => value,
                Err(e) if op_kind == PendingNetKind::Socket => {
                    let closed = self.sys_close(pid, fd);
                    if closed == 0 { neg_errno(e) } else { closed }
                }
                Err(e) => neg_errno(e),
            }
        };
        if u64_to_i64(ret_val) < 0 {
            if let Some(peer) = accepted {
                self.proxy.closing.push(peer);
            }
        }
        if let Some(t) = self.threads.get_mut(&tid) {
            t.state = ThreadState::Runnable;
            t.regs.set_x0(ret_val);
            let regs_out = t.regs;
            SentryEffect::Resume { tid, regs: regs_out }
        } else {
            SentryEffect::Fault {
                tid,
                signal: SIGSEGV,
                addr: 0,
                reason: "thread vanished during net completion",
            }
        }
    }

    fn apply_net_reply(
        &mut self,
        pid: u32,
        pending: ThreadState,
        change: Option<SocketChange<'a>>,
        reply: NetReply<'_>,
        accepted: Option<SocketId>,
    ) -> Result<u64, u16> {
        use crate::linux_abi::EIO;
        let ThreadState::PendingNet { sock_id, fd, buf_va, max_len, addr_va, addrlen_va, op_kind } = pending else {
            return Err(EIO);
        };
        match reply {
            NetReply::Errno(e) => Err(if (1..=4095).contains(&e) { e } else { EIO }),
            NetReply::Ok => match op_kind {
                PendingNetKind::Socket => {
                    let id = self.lookup_desc_id(pid, fd).ok_or(EBADF)?;
                    self.proxy.confirmed.insert(id, sock_id);
                    Ok(i64_to_u64(i64::from(fd)))
                }
                PendingNetKind::SimpleZero => {
                    let id = self.lookup_desc_id(pid, fd).ok_or(EBADF)?;
                    let desc = self.open_files.get_mut(&id).ok_or(EBADF)?;
                    let OpenFileKind::Socket(s) = &mut desc.kind else {
                        return Err(ENOTSOCK);
                    };
                    match change {
                        Some(SocketChange::Bind(addr)) => {
                            s.local_addr = addr;
                            s.bound = true;
                        }
                        Some(SocketChange::Connect(addr)) => {
                            s.peer_addr = addr;
                            s.connected = true;
                        }
                        Some(SocketChange::Listen(_)) => s.listening = true,
                        Some(SocketChange::Shutdown(how)) => {
                            s.shutdown_rd |= how != SHUT_WR;
                            s.shutdown_wr |= how != SHUT_RD;
                        }
                        None => {} // setsockopt has no local state.
                    }
                    Ok(0)
                }
                PendingNetKind::Accept { .. } | PendingNetKind::Send
                | PendingNetKind::Recv | PendingNetKind::GetSockOpt => Err(EIO),
            },
            NetReply::Sent { bytes } => {
                if op_kind != PendingNetKind::Send || bytes > max_len {
                    return Err(EIO);
                }
                let Ok(count) = u64::try_from(bytes) else { return Err(EIO) };
                Ok(count)
            }
            NetReply::Received { data, src_addr } => {
                if op_kind != PendingNetKind::Recv || data.len() > max_len
                    || src_addr.as_ref().is_some_and(|src| src.len() > MAX_SOCKADDR_LEN)
                {
                    return Err(EIO);
                }
                let p = self.processes.get_mut(&pid).ok_or(EFAULT)?;
                let space = ARc::make_mut(&mut p.addr_space);
                space.write_bytes(buf_va, data.as_slice(), true)?;
                if addr_va != 0 {
                    let addr = src_addr.as_ref().map(GuardedVec::as_slice).unwrap_or_default();
                    write_sockaddr_to_space(space, addr_va, addrlen_va, addr)?;
                }
                let Ok(count) = u64::try_from(data.len()) else { return Err(EIO) };
                Ok(count)
            }
            NetReply::Accepted { peer_sock_id, peer_addr } => {
                let PendingNetKind::Accept { flags } = op_kind else {
                    return Err(EIO);
                };
                if self.proxy.confirmed.len() >= MAX_SOCKETS || self.next_desc_id == u64::MAX {
                    return Err(EMFILE);
                }
                if peer_addr.len() > MAX_SOCKADDR_LEN || accepted != Some(peer_sock_id) {
                    return Err(EIO);
                }
                let next = peer_sock_id.0.checked_add(1).ok_or(EIO)?;
                let (domain, sock_type, protocol) = self.find_socket_meta(pid, fd).ok_or(EBADF)?;
                self.find_free_fd(pid, 0)?;
                if addr_va != 0 {
                    let p = self.processes.get_mut(&pid).ok_or(EFAULT)?;
                    let space = ARc::make_mut(&mut p.addr_space);
                    write_sockaddr_to_space(space, addr_va, addrlen_va, peer_addr.as_slice())?;
                }
                let socket = VirtualSocketState {
                    sock_id: peer_sock_id,
                    domain,
                    sock_type,
                    protocol,
                    bound: false,
                    listening: false,
                    connected: true,
                    shutdown_rd: false,
                    shutdown_wr: false,
                    local_addr: GuardedVec::new_in(self.alloc),
                    peer_addr: GuardedVec::from_slice_in(peer_addr.as_slice(), self.alloc),
                    rx_buf: ByteQueue::new_in(self.alloc),
                };
                let open_flags = O_RDWR | (flags & SOCK_NONBLOCK);
                let desc_id = self.alloc_open_file(OpenFileKind::Socket(socket), open_flags);
                let new_fd = self.install_fd(pid, desc_id, flags & SOCK_CLOEXEC != 0)?;
                self.proxy.confirmed.insert(desc_id, peer_sock_id);
                self.next_sock_id = self.next_sock_id.max(next);
                Ok(i64_to_u64(i64::from(new_fd)))
            }
            NetReply::SockOptValue { optval } => {
                if op_kind != PendingNetKind::GetSockOpt || optval.len() > max_len {
                    return Err(EIO);
                }
                let p = self.processes.get_mut(&pid).ok_or(EFAULT)?;
                let space = ARc::make_mut(&mut p.addr_space);
                let Ok(cap) = usize::try_from(space.read_u32(addrlen_va)?) else { return Err(EINVAL) };
                let bytes = optval.as_slice().get(..cap.min(optval.len())).ok_or(EIO)?;
                write_sockaddr_to_space(space, buf_va, addrlen_va, bytes)?;
                Ok(0)
            }
        }
    }

    // -----------------------------------------------------------------------
    // Abort & Syscall Dispatch
    // -----------------------------------------------------------------------

    fn handle_abort(
        &mut self,
        regs: &Aarch64Regs,
        far: u64,
        is_write: bool,
        is_exec: bool,
    ) -> SentryEffect<'a> {
        let tid = self.active_tid;
        let Some(pid) = self.threads.get(&tid).map(|t| t.pid) else {
            return SentryEffect::Fault { tid, signal: SIGSEGV, addr: far, reason: "no active thread" };
        };
        if let Some(t) = self.threads.get_mut(&tid) {
            t.regs = *regs;
        }
        let outcome = match self.processes.get_mut(&pid) {
            Some(proc_rec) => {
                let space = ARc::make_mut(&mut proc_rec.addr_space);
                space.handle_page_fault(far, is_write, is_exec)
            }
            None => PageFaultOutcome::Segfault { addr: far },
        };
        match outcome {
            PageFaultOutcome::Resolved { page_va, cow_split, lazy_alloc } => {
                SentryEffect::PageFaultResolved {
                    tid,
                    regs: *regs,
                    page_va,
                    cow_split,
                    lazy_alloc,
                }
            }
            PageFaultOutcome::Segfault { addr } => {
                SentryEffect::Fault { tid, signal: SIGSEGV, addr, reason: "guest page fault (SIGSEGV)" }
            }
            PageFaultOutcome::OutOfMemory => {
                SentryEffect::Fault { tid, signal: SIGKILL, addr: far, reason: "resident guest page limit exceeded" }
            }
        }
    }

    fn handle_syscall(&mut self, regs: &Aarch64Regs) -> SentryEffect<'a> using alloc: Alloc<'a> {
        let tid = self.active_tid;
        let Some(thread) = self.threads.get_mut(&tid) else {
            return SentryEffect::Fault { tid, signal: SIGSEGV, addr: regs.pc, reason: "no active thread" };
        };
        let pid = thread.pid;
        thread.regs = *regs;
        self.syscall_count = self.syscall_count.saturating_add(1);
        self.advance_timers();
        self.dispatch_syscall(tid, pid, regs)
    }

    fn dispatch_syscall(&mut self, tid: u32, pid: u32, regs: &Aarch64Regs) -> SentryEffect<'a> using alloc: Alloc<'a> {
        let [a0, a1, a2, a3, a4, a5, _, _, nr, ..] = regs.x;

        let Some(syscall) = Aarch64Syscall::from_nr(nr) else {
            self.refusal_count = self.refusal_count.saturating_add(1);
            return self.resume_with_x0(tid, neg_errno(ENOSYS));
        };

        // Reject unsupported arguments before any guest-visible mutation.
        match syscall {
            // --- VFS & File I/O ---
            Aarch64Syscall::Openat => {
                let r = self.sys_openat(pid, low_i32(a0), a1, low_u32(a2), low_u32(a3));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Openat2 => {
                // struct open_how: flags(u64), mode(u64), resolve(u64)
                if a3 != 24 {
                    return self.resume_with_x0(tid, neg_errno(if a3 < 24 { EINVAL } else { crate::linux_abi::E2BIG }));
                }
                let (flags, mode) = match self.read_guest_u64_pair(pid, a2) {
                    Ok((f, m)) if f <= u64::from(u32::MAX) && m <= 0o7777 => (low_u32(f), low_u32(m)),
                    Ok(_) => return self.resume_with_x0(tid, neg_errno(EINVAL)),
                    Err(e) => return self.resume_with_x0(tid, neg_errno(e)),
                };
                if mode != 0 && flags & O_CREAT == 0 {
                    return self.resume_with_x0(tid, neg_errno(EINVAL));
                }
                let Some(resolve_va) = a2.checked_add(16) else {
                    return self.resume_with_x0(tid, neg_errno(EFAULT));
                };
                match self.read_guest_u64(pid, resolve_va) {
                    Ok(0) => {}
                    Ok(_) => return self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOPNOTSUPP)),
                    Err(e) => return self.resume_with_x0(tid, neg_errno(e)),
                }
                let r = self.sys_openat(pid, low_i32(a0), a1, flags, mode);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Close => {
                let r = self.sys_close(pid, low_i32(a0));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::CloseRange => {
                let r = self.sys_close_range(pid, low_u32(a0), low_u32(a1), low_u32(a2));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Read => {
                let fd = low_i32(a0);
                if self.net_policy == NetPolicy::EmitEffects && self.lookup_socket_id(pid, fd).is_some() {
                    return self.sys_recvfrom(tid, pid, fd, a1, a2, 0, 0, 0);
                }
                let r = self.sys_read(pid, fd, a1, a2, None, None);
                self.finish_socket_io(tid, pid, fd, 0, false, r)
            }
            Aarch64Syscall::Pread64 => {
                let r = self.sys_read(pid, low_i32(a0), a1, a2, Some(u64_to_i64(a3)), None);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Write => {
                let fd = low_i32(a0);
                if self.net_policy == NetPolicy::EmitEffects && self.lookup_socket_id(pid, fd).is_some() {
                    return self.sys_sendto(tid, pid, fd, a1, a2, 0, 0, 0);
                }
                let r = self.sys_write(pid, fd, a1, a2, None);
                self.finish_socket_io(tid, pid, fd, 0, true, r)
            }
            Aarch64Syscall::Pwrite64 => {
                let r = self.sys_write(pid, low_i32(a0), a1, a2, Some(u64_to_i64(a3)));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Readv => {
                let r = self.sys_readv(pid, low_i32(a0), a1, a2, None, false);
                self.finish_socket_io(tid, pid, low_i32(a0), 0, false, r)
            }
            Aarch64Syscall::Preadv => {
                let r = self.sys_readv(pid, low_i32(a0), a1, a2, Some(u64_to_i64(a3)), false);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Writev => {
                let r = self.sys_writev(pid, low_i32(a0), a1, a2, None);
                self.finish_socket_io(tid, pid, low_i32(a0), 0, true, r)
            }
            Aarch64Syscall::Pwritev => {
                let r = self.sys_writev(pid, low_i32(a0), a1, a2, Some(u64_to_i64(a3)));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Lseek => {
                let r = self.sys_lseek(pid, low_i32(a0), u64_to_i64(a1), low_u32(a2));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Fstat => {
                let r = self.sys_fstat(pid, low_i32(a0), a1);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Newfstatat => {
                // AT_NO_AUTOMOUNT (0x800) is implicit in the in-memory VFS.
                if low_u32(a3) & !(crate::linux_abi::AT_SYMLINK_NOFOLLOW | crate::linux_abi::AT_EMPTY_PATH | 0x800) != 0 {
                    return self.resume_with_x0(tid, neg_errno(EINVAL));
                }
                let r = self.sys_newfstatat(pid, low_i32(a0), a1, a2, low_u32(a3));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Statx => {
                // The two AT_STATX_SYNC_TYPE bits are mutually exclusive.
                let flags = low_u32(a2);
                if flags & !(crate::linux_abi::AT_SYMLINK_NOFOLLOW | crate::linux_abi::AT_EMPTY_PATH | 0x6800) != 0
                    || flags & 0x6000 == 0x6000 || low_u32(a3) & 0x8000_0000 != 0
                {
                    return self.resume_with_x0(tid, neg_errno(EINVAL));
                }
                let r = self.sys_statx(pid, low_i32(a0), a1, low_u32(a2), a4);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Getdents64 => {
                let r = self.sys_getdents64(pid, low_i32(a0), a1, a2);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Mkdirat => {
                let r = self.sys_mkdirat(pid, low_i32(a0), a1, low_u32(a2));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Unlinkat => {
                if low_u32(a2) & !crate::linux_abi::AT_REMOVEDIR != 0 {
                    return self.resume_with_x0(tid, neg_errno(EINVAL));
                }
                let r = self.sys_unlinkat(pid, low_i32(a0), a1, low_u32(a2));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Renameat2 | Aarch64Syscall::Execveat
                if low_u32(a4) != 0 => self.resume_with_x0(tid, neg_errno(EINVAL)),
            Aarch64Syscall::Renameat | Aarch64Syscall::Renameat2 => {
                let r = self.sys_renameat2(pid, low_i32(a0), a1, low_i32(a2), a3);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Symlinkat => {
                let r = self.sys_symlinkat(pid, a0, low_i32(a1), a2);
                self.resume_with_x0(tid, r)
            }
            // The path-keyed overlay cannot represent shared inode identity.
            Aarch64Syscall::Linkat => self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOPNOTSUPP)),
            Aarch64Syscall::Readlinkat => {
                let r = self.sys_readlinkat(pid, low_i32(a0), a1, a2, a3);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Getcwd => {
                let r = self.sys_getcwd(pid, a0, a1);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Chdir => {
                let r = self.sys_chdir(pid, a0);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Fchdir => {
                let r = self.sys_fchdir(pid, low_i32(a0));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Faccessat2 if low_u32(a3) != 0 => self.resume_with_x0(tid, neg_errno(EINVAL)),
            Aarch64Syscall::Faccessat | Aarch64Syscall::Faccessat2 => {
                if low_u32(a2) & !7 != 0 {
                    return self.resume_with_x0(tid, neg_errno(EINVAL));
                }
                let r = self.sys_faccessat(pid, low_i32(a0), a1, low_u32(a2));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Fcntl => {
                let r = self.sys_fcntl(pid, low_i32(a0), low_u32(a1), a2);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Dup => {
                let r = self.sys_dup(pid, low_i32(a0), 0, false);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Dup3 => {
                let r = self.sys_dup3(pid, low_i32(a0), low_i32(a1), low_u32(a2));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Pipe2 => {
                let r = self.sys_pipe2(pid, a0, low_u32(a1));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Ioctl => {
                let r = self.sys_ioctl(pid, low_i32(a0), a1, a2);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Truncate => {
                let r = self.sys_truncate(pid, a0, a1);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Ftruncate => {
                let r = self.sys_ftruncate(pid, low_i32(a0), a1);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Fchmod => {
                let r = self.sys_fchmod(pid, low_i32(a0), low_u32(a1));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Fchmodat => {
                let r = self.sys_fchmodat(pid, low_i32(a0), a1, low_u32(a2));
                self.resume_with_x0(tid, r)
            }
            // The in-memory VFS has no dirty host buffers to flush.
            Aarch64Syscall::Getgroups if low_i32(a0) < 0 => self.resume_with_x0(tid, neg_errno(EINVAL)),
            Aarch64Syscall::Sync | Aarch64Syscall::Getgroups => self.resume_with_x0(tid, 0),
            Aarch64Syscall::Fsync | Aarch64Syscall::Fdatasync | Aarch64Syscall::Fstatfs
                if self.lookup_desc_id(pid, low_i32(a0)).is_none() => self.resume_with_x0(tid, neg_errno(EBADF)),
            Aarch64Syscall::Fsync | Aarch64Syscall::Fdatasync => self.resume_with_x0(tid, 0),
            Aarch64Syscall::Fchown
            | Aarch64Syscall::Fchownat
            | Aarch64Syscall::Utimensat
            | Aarch64Syscall::Flock
            | Aarch64Syscall::Fallocate
            | Aarch64Syscall::Fadvise64
            | Aarch64Syscall::Msync
            | Aarch64Syscall::SchedSetaffinity
            | Aarch64Syscall::Capget => self.resume_with_x0(tid, neg_errno(ENOSYS)),
            Aarch64Syscall::Statfs | Aarch64Syscall::Fstatfs => {
                if syscall == Aarch64Syscall::Statfs {
                    if let Err(e) = self.stat_at(pid, crate::linux_abi::AT_FDCWD, a0, 0) {
                        return self.resume_with_x0(tid, neg_errno(e));
                    }
                }
                let r = self.sys_statfs(pid, a1);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Sendfile => {
                if a2 != 0 {
                    return self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOPNOTSUPP));
                }
                let r = self.sys_copy_fd_range(pid, low_i32(a0), low_i32(a1), a3);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::CopyFileRange => {
                if low_u32(a5) != 0 {
                    return self.resume_with_x0(tid, neg_errno(EINVAL));
                }
                if a1 != 0 || a3 != 0 {
                    return self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOPNOTSUPP));
                }
                let r = self.sys_copy_fd_range(pid, low_i32(a2), low_i32(a0), a4);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::MemfdCreate => {
                let r = self.sys_memfd_create(pid, a0, low_u32(a1));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Mknodat | Aarch64Syscall::InotifyInit1 | Aarch64Syscall::Rseq => {
                self.resume_with_x0(tid, neg_errno(ENOSYS))
            }

            // --- Virtual Memory (V8-Ready) ---
            Aarch64Syscall::Brk => {
                let r = match self.processes.get_mut(&pid) {
                    Some(p) => ARc::make_mut(&mut p.addr_space).set_brk(a0),
                    None => neg_errno(ENOMEM),
                };
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Mmap => {
                let r = self.sys_mmap(pid, a0, a1, low_u32(a2), low_u32(a3), low_i32(a4), a5);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Munmap => {
                let r = match self.processes.get_mut(&pid) {
                    Some(p) => match ARc::make_mut(&mut p.addr_space).unmap_region(a0, a1) {
                        Ok(()) => 0,
                        Err(e) => neg_errno(e),
                    },
                    None => neg_errno(ENOMEM),
                };
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Mprotect => {
                let r = match self.processes.get_mut(&pid) {
                    Some(p) => {
                        match ARc::make_mut(&mut p.addr_space).protect_region(a0, a1, low_u32(a2)) {
                            Ok(()) => 0,
                            Err(e) => neg_errno(e),
                        }
                    }
                    None => neg_errno(ENOMEM),
                };
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Madvise => {
                let r = self.sys_madvise(pid, a0, a1, low_u32(a2));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Mremap => {
                let r = self.sys_mremap(pid, a0, a1, a2, low_u32(a3), a4);
                self.resume_with_x0(tid, r)
            }

            // --- Processes, Threads & Futex Scheduler ---
            Aarch64Syscall::Clone => self.sys_clone(tid, pid, a0, a1, a2, a3, a4),
            Aarch64Syscall::Clone3 => self.sys_clone3(tid, pid, a0, a1),
            Aarch64Syscall::Execve => self.sys_execve(tid, pid, crate::linux_abi::AT_FDCWD, a0, a1, a2),
            Aarch64Syscall::Execveat => self.sys_execve(tid, pid, low_i32(a0), a1, a2, a3),
            Aarch64Syscall::Wait4 if a3 != 0 => self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOPNOTSUPP)),
            Aarch64Syscall::Wait4 => self.sys_wait4(tid, pid, low_i32(a0), a1, low_u32(a2)),
            Aarch64Syscall::Waitid => self.resume_with_x0(tid, neg_errno(ENOSYS)),
            Aarch64Syscall::Exit => self.sys_exit(tid, pid, low_i32(a0), false, None),
            Aarch64Syscall::ExitGroup => self.sys_exit(tid, pid, low_i32(a0), true, None),
            Aarch64Syscall::Futex => self.sys_futex(tid, pid, a0, low_u32(a1), low_u32(a2), a3, a4, low_u32(a5)),
            Aarch64Syscall::SetTidAddress => {
                if let Some(t) = self.threads.get_mut(&tid) {
                    t.clear_child_tid = a0;
                }
                self.resume_with_x0(tid, u64::from(tid))
            }
            Aarch64Syscall::SetRobustList => {
                if a1 != 24 {
                    return self.resume_with_x0(tid, neg_errno(EINVAL));
                }
                if let Some(t) = self.threads.get_mut(&tid) {
                    t.robust_list_head = a0;
                    t.robust_list_len = a1;
                }
                self.resume_with_x0(tid, 0)
            }
            Aarch64Syscall::GetRobustList => {
                let target = if low_u32(a0) == 0 { tid } else { low_u32(a0) };
                let Some(thread) = self.threads.get(&target) else {
                    return self.resume_with_x0(tid, neg_errno(ESRCH));
                };
                let (head, len) = (thread.robust_list_head, thread.robust_list_len);
                let res = self.write_guest_u64(pid, a1, head).and_then(|()| {
                    self.write_guest_u64(pid, a2, len)
                });
                self.resume_with_x0(tid, match res { Ok(()) => 0, Err(e) => neg_errno(e) })
            }
            Aarch64Syscall::Prctl => {
                let r = self.sys_prctl(tid, pid, low_u32(a0), a1);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::SchedYield => self.schedule_next_after(tid, 0),
            Aarch64Syscall::SchedGetaffinity => {
                if low_u32(a0) != 0 && !self.threads.contains_key(&low_u32(a0)) {
                    return self.resume_with_x0(tid, neg_errno(ESRCH));
                }
                if a1 < 8 || a1 % 8 != 0 {
                    return self.resume_with_x0(tid, neg_errno(EINVAL));
                }
                let mask = u64::MAX.strict_shr(64u32.strict_sub(u32::from(self.machine.cpus.clamp(1, 64))));
                let res = self.write_guest_u64(pid, a2, mask);
                self.resume_with_x0(tid, match res { Ok(()) => 8, Err(e) => neg_errno(e) })
            }
            Aarch64Syscall::Getpid => self.resume_with_x0(tid, u64::from(pid)),
            Aarch64Syscall::Gettid => self.resume_with_x0(tid, u64::from(tid)),
            Aarch64Syscall::Getppid => {
                let ppid = self.processes.get(&pid).map_or(1, |p| p.ppid);
                self.resume_with_x0(tid, u64::from(ppid))
            }
            Aarch64Syscall::Getuid | Aarch64Syscall::Geteuid => {
                self.resume_with_x0(tid, u64::from(GUEST_UID))
            }
            Aarch64Syscall::Getgid | Aarch64Syscall::Getegid => {
                self.resume_with_x0(tid, u64::from(GUEST_GID))
            }
            Aarch64Syscall::Getpgid | Aarch64Syscall::Getsid => {
                let target = if low_u32(a0) == 0 { pid } else { low_u32(a0) };
                let target = self.threads.get(&target).map_or(target, |thread| thread.pid);
                let Some(p) = self.processes.get(&target) else {
                    return self.resume_with_x0(tid, neg_errno(ESRCH));
                };
                let id = if syscall == Aarch64Syscall::Getpgid { p.pgid } else { p.sid };
                self.resume_with_x0(tid, u64::from(id))
            }
            Aarch64Syscall::Setpgid => {
                if low_i32(a1) < 0 {
                    return self.resume_with_x0(tid, neg_errno(EINVAL));
                }
                let target = if low_u32(a0) == 0 { pid } else { low_u32(a0) };
                let pgid = if low_u32(a1) == 0 { target } else { low_u32(a1) };
                let Some(child) = self.processes.get(&target) else {
                    return self.resume_with_x0(tid, neg_errno(ESRCH));
                };
                if target != pid && child.ppid != pid {
                    return self.resume_with_x0(tid, neg_errno(ESRCH));
                }
                let sid = child.sid;
                if sid == target || self.processes.get(&pid).map(|p| p.sid) != Some(sid)
                    || (pgid != target && !self.processes.iter().any(|(_, p)| p.pgid == pgid && p.sid == sid))
                {
                    return self.resume_with_x0(tid, neg_errno(EPERM));
                }
                let Some(p) = self.processes.get_mut(&target) else {
                    return self.resume_with_x0(tid, neg_errno(ESRCH));
                };
                p.pgid = pgid;
                self.resume_with_x0(tid, 0)
            }
            Aarch64Syscall::Setsid => {
                if self.processes.iter().any(|(_, p)| p.pgid == pid) {
                    return self.resume_with_x0(tid, neg_errno(EPERM));
                }
                let Some(p) = self.processes.get_mut(&pid) else {
                    return self.resume_with_x0(tid, neg_errno(ESRCH));
                };
                p.sid = pid;
                p.pgid = pid;
                self.resume_with_x0(tid, u64::from(pid))
            }
            Aarch64Syscall::Umask => {
                let old = self.processes.get(&pid).map_or(0o022, |p| p.umask);
                if let Some(p) = self.processes.get_mut(&pid) {
                    p.umask = low_u32(a0) & 0o777;
                }
                self.resume_with_x0(tid, u64::from(old))
            }
            Aarch64Syscall::Uname => {
                let uts = LinuxUtsname::from_fields(
                    GUEST_UNAME_SYSNAME,
                    GUEST_UNAME_NODENAME,
                    GUEST_UNAME_RELEASE,
                    GUEST_UNAME_VERSION,
                    GUEST_UNAME_MACHINE,
                    "(none)",
                );
                let res = self.write_guest_bytes(pid, a0, &uts.to_le_bytes());
                self.resume_with_x0(tid, match res { Ok(()) => 0, Err(e) => neg_errno(e) })
            }
            Aarch64Syscall::Sysinfo => {
                let Ok(procs) = u16::try_from(self.threads.len()) else {
                    return self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOVERFLOW));
                };
                let info = LinuxSysinfo {
                    uptime: LinuxTimespec::from_total_ns(self.virtual_ns).tv_sec,
                    loads: [0; 3],
                    totalram: self.machine.memory,
                    freeram: self.machine.memory / 2,
                    sharedram: 0,
                    bufferram: 0,
                    totalswap: 0,
                    freeswap: 0,
                    procs,
                    _pad: 0,
                    totalhigh: 0,
                    freehigh: 0,
                    mem_unit: 1,
                };
                let res = self.write_guest_bytes(pid, a0, &info.to_le_bytes());
                self.resume_with_x0(tid, match res { Ok(()) => 0, Err(e) => neg_errno(e) })
            }
            Aarch64Syscall::Getrusage => {
                if !matches!(low_i32(a0), -1 | 0 | 1) {
                    return self.resume_with_x0(tid, neg_errno(EINVAL));
                }
                let zeros = [0u8; 144];
                let res = self.write_guest_bytes(pid, a1, &zeros);
                self.resume_with_x0(tid, match res { Ok(()) => 0, Err(e) => neg_errno(e) })
            }
            Aarch64Syscall::Prlimit64 => {
                let target = low_u32(a0);
                if target != 0 && !self.processes.contains_key(&target) && !self.threads.contains_key(&target) {
                    return self.resume_with_x0(tid, neg_errno(ESRCH));
                }
                if a2 != 0 {
                    return self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOPNOTSUPP));
                }
                let r = self.sys_prlimit64(pid, low_u32(a1), a3);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Getcpu => {
                let mut res = Ok(());
                if a0 != 0 {
                    res = self.write_guest_u32(pid, a0, 0);
                }
                if res.is_ok() && a1 != 0 {
                    res = self.write_guest_u32(pid, a1, 0);
                }
                self.resume_with_x0(tid, match res { Ok(()) => 0, Err(e) => neg_errno(e) })
            }

            // --- Event Loop, Signals, Deterministic Time & RNG ---
            Aarch64Syscall::EpollCreate1 => {
                let r = self.sys_epoll_create1(pid, low_u32(a0));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::EpollCtl => {
                let r = self.sys_epoll_ctl(pid, low_i32(a0), low_u32(a1), low_i32(a2), a3);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::EpollPwait | Aarch64Syscall::EpollPwait2 | Aarch64Syscall::Ppoll => {
                let epoll = if matches!(syscall, Aarch64Syscall::Ppoll) {
                    None
                } else {
                    let Some(id) = self.lookup_desc_id(pid, low_i32(a0)) else {
                        return self.resume_with_x0(tid, neg_errno(EBADF));
                    };
                    Some(id)
                };
                let timeout_ns = if matches!(syscall, Aarch64Syscall::EpollPwait) {
                    match u64::try_from(low_i32(a3)) {
                        Ok(ms) => match ms.checked_mul(1_000_000) {
                            Some(ns) => Some(ns),
                            None => return self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOVERFLOW)),
                        },
                        Err(_) => None, // Any negative timeout waits indefinitely.
                    }
                } else {
                    let va = if epoll.is_some() { a3 } else { a2 };
                    if va == 0 {
                        None
                    } else {
                        let mut raw = [0u8; 16];
                        if let Err(e) = self.read_guest_bytes(pid, va, &mut raw) {
                            return self.resume_with_x0(tid, neg_errno(e));
                        }
                        let Some(ns) = LinuxTimespec::from_le_bytes(&raw).to_total_ns() else {
                            return self.resume_with_x0(tid, neg_errno(EINVAL));
                        };
                        Some(ns)
                    }
                };
                let deadline_ns = match timeout_ns {
                    Some(ns) => match self.virtual_ns.checked_add(ns) {
                        Some(deadline) => Some(deadline),
                        None => return self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOVERFLOW)),
                    },
                    None => None,
                };
                let (sigmask_va, sigsetsize) = if epoll.is_some() { (a4, a5) } else { (a3, a4) };
                let saved_mask = self.threads.get(&tid).map_or(0, |t| t.sig_mask);
                if sigmask_va != 0 {
                    if sigsetsize != 8 {
                        return self.resume_with_x0(tid, neg_errno(EINVAL));
                    }
                    let result = self.sys_rt_sigprocmask(tid, pid, SIG_SETMASK, sigmask_va, 0);
                    if result != 0 {
                        return self.resume_with_x0(tid, result);
                    }
                }
                if let Some(t) = self.threads.get_mut(&tid) {
                    t.state = ThreadState::PollWait { epoll, deadline_ns, saved_mask };
                }
                if let Some(sig) = self.take_pending_signal(tid) {
                    return self.deliver_signal(tid, tid, sig, neg_errno(crate::linux_abi::EINTR));
                }
                let result = self.scan_poll(tid, pid, regs, epoll, &mut None);
                if result != 0 || timeout_ns == Some(0) {
                    if let Some(t) = self.threads.get_mut(&tid) {
                        t.state = ThreadState::Runnable;
                        t.sig_mask = saved_mask;
                    }
                    return self.resume_with_pending(tid, result);
                }
                self.schedule_next_thread(tid)
            }
            Aarch64Syscall::Pselect6 => {
                // Only an immediate readiness scan is implemented.
                if a4 == 0 || a5 != 0 {
                    return self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOPNOTSUPP));
                }
                let mut raw = [0u8; 16];
                if let Err(e) = self.read_guest_bytes(pid, a4, &mut raw) {
                    return self.resume_with_x0(tid, neg_errno(e));
                }
                match LinuxTimespec::from_le_bytes(&raw).to_total_ns() {
                    Some(0) => {}
                    Some(_) => return self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOPNOTSUPP)),
                    None => return self.resume_with_x0(tid, neg_errno(EINVAL)),
                }
                let r = self.sys_pselect6(pid, low_i32(a0), a1, a2, a3);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Eventfd2 => {
                let r = self.sys_eventfd2(pid, low_u32(a0), low_u32(a1));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::TimerfdCreate => {
                let r = self.sys_timerfd_create(pid, low_u32(a0), low_u32(a1));
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::TimerfdSettime => {
                let r = self.sys_timerfd_settime(pid, low_i32(a0), low_u32(a1), a2, a3);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::TimerfdGettime => {
                let r = self.sys_timerfd_gettime(pid, low_i32(a0), a1);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::RtSigaction | Aarch64Syscall::RtSigprocmask if a3 != 8 => {
                self.resume_with_x0(tid, neg_errno(EINVAL))
            }
            Aarch64Syscall::RtSigaction => {
                let r = self.sys_rt_sigaction(pid, low_u32(a0), a1, a2);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::RtSigprocmask => {
                let r = self.sys_rt_sigprocmask(tid, pid, low_u32(a0), a1, a2);
                if r == 0 && a1 != 0 {
                    return self.resume_with_pending(tid, r);
                }
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::RtSigpending => {
                let Ok(size) = usize::try_from(a1) else {
                    return self.resume_with_x0(tid, neg_errno(EINVAL));
                };
                let pending = self.threads.get(&tid).map_or(0, |t| t.pending_signals & t.sig_mask).to_le_bytes();
                let Some(bytes) = pending.get(..size) else {
                    return self.resume_with_x0(tid, neg_errno(EINVAL));
                };
                let res = self.write_guest_bytes(pid, a0, bytes);
                self.resume_with_x0(tid, match res { Ok(()) => 0, Err(e) => neg_errno(e) })
            }
            Aarch64Syscall::RtSigreturn => self.sys_rt_sigreturn(tid),
            Aarch64Syscall::RtSigsuspend => self.resume_with_x0(tid, neg_errno(ENOSYS)),
            Aarch64Syscall::Sigaltstack => {
                let r = self.sys_sigaltstack(tid, pid, a0, a1);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Kill | Aarch64Syscall::Tkill => {
                self.sys_signal_send(tid, low_i32(a0), low_u32(a1))
            }
            Aarch64Syscall::Tgkill => {
                if low_i32(a0) <= 0 || low_i32(a1) <= 0 {
                    return self.resume_with_x0(tid, neg_errno(EINVAL));
                }
                if self.threads.get(&low_u32(a1)).map(|t| t.pid) != Some(low_u32(a0)) {
                    return self.resume_with_x0(tid, neg_errno(ESRCH));
                }
                self.sys_signal_send(tid, low_i32(a1), low_u32(a2))
            }
            Aarch64Syscall::ClockGettime | Aarch64Syscall::ClockGetres
                if low_u32(a0) > crate::linux_abi::CLOCK_BOOTTIME => self.resume_with_x0(tid, neg_errno(EINVAL)),
            Aarch64Syscall::ClockGettime => {
                let now = self.virtual_ns;
                let Some(next) = now.checked_add(VIRTUAL_NS_PER_STEP) else {
                    return self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOVERFLOW));
                };
                self.virtual_ns = next;
                let ts = LinuxTimespec::from_total_ns(now);
                let res = self.write_guest_bytes(pid, a1, &ts.to_le_bytes());
                self.resume_with_x0(tid, match res { Ok(()) => 0, Err(e) => neg_errno(e) })
            }
            Aarch64Syscall::ClockGetres => {
                if a1 != 0 {
                    let ts = LinuxTimespec { tv_sec: 0, tv_nsec: 1 };
                    if let Err(e) = self.write_guest_bytes(pid, a1, &ts.to_le_bytes()) {
                        return self.resume_with_x0(tid, neg_errno(e));
                    }
                }
                self.resume_with_x0(tid, 0)
            }
            Aarch64Syscall::Gettimeofday => {
                let now = self.virtual_ns;
                let Some(next) = now.checked_add(VIRTUAL_NS_PER_STEP) else {
                    return self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOVERFLOW));
                };
                self.virtual_ns = next;
                let ts = LinuxTimespec::from_total_ns(now);
                let usec = ts.tv_nsec / 1000;
                let mut tv = [0u8; 16];
                put_field::<0, 16, 8>(&mut tv, ts.tv_sec.to_le_bytes());
                put_field::<8, 16, 8>(&mut tv, usec.to_le_bytes());
                let mut res = if a0 != 0 { self.write_guest_bytes(pid, a0, &tv) } else { Ok(()) };
                if res.is_ok() && a1 != 0 {
                    res = self.write_guest_bytes(pid, a1, &[0; 8]); // UTC, no DST
                }
                self.resume_with_x0(tid, match res { Ok(()) => 0, Err(e) => neg_errno(e) })
            }
            Aarch64Syscall::Nanosleep => {
                let r = self.sys_nanosleep(pid, a0);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::ClockNanosleep => {
                if !matches!(low_u32(a0), crate::linux_abi::CLOCK_REALTIME | crate::linux_abi::CLOCK_MONOTONIC | crate::linux_abi::CLOCK_BOOTTIME)
                    || low_u32(a1) != 0
                {
                    return self.resume_with_x0(tid, neg_errno(EINVAL));
                }
                let r = self.sys_nanosleep(pid, a2);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Getrandom => {
                // GRND_RANDOM and GRND_INSECURE are mutually exclusive.
                let flags = low_u32(a2);
                if flags & !7 != 0 || flags & 6 == 6 {
                    return self.resume_with_x0(tid, neg_errno(EINVAL));
                }
                let r = self.sys_getrandom(pid, a0, a1);
                self.resume_with_x0(tid, r)
            }

            // --- Zero-Trust Virtual Sockets (`NetOp` sans-IO actions) ---
            Aarch64Syscall::Socket => {
                self.sys_socket(tid, pid, low_u32(a0), low_u32(a1), low_u32(a2))
            }
            Aarch64Syscall::Socketpair => {
                let r = self.sys_socketpair(pid, low_u32(a0), low_u32(a1), low_u32(a2), a3);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Bind => self.sys_bind(tid, pid, low_i32(a0), a1, low_u32(a2)),
            Aarch64Syscall::Listen => self.sys_listen(tid, pid, low_i32(a0), low_i32(a1)),
            Aarch64Syscall::Accept => self.sys_accept4(tid, pid, low_i32(a0), a1, a2, 0),
            Aarch64Syscall::Accept4 => {
                self.sys_accept4(tid, pid, low_i32(a0), a1, a2, low_u32(a3))
            }
            Aarch64Syscall::Connect => self.sys_connect(tid, pid, low_i32(a0), a1, low_u32(a2)),
            Aarch64Syscall::Sendto => {
                self.sys_sendto(tid, pid, low_i32(a0), a1, a2, low_u32(a3), a4, low_u32(a5))
            }
            Aarch64Syscall::Recvfrom => {
                self.sys_recvfrom(tid, pid, low_i32(a0), a1, a2, low_u32(a3), a4, a5)
            }
            Aarch64Syscall::Sendmsg => self.sys_sendmsg(tid, pid, low_i32(a0), a1, low_u32(a2)),
            Aarch64Syscall::Recvmsg => self.sys_recvmsg(tid, pid, low_i32(a0), a1, low_u32(a2)),
            Aarch64Syscall::Getsockname => {
                let r = self.sys_getsock_or_peer_name(pid, low_i32(a0), a1, a2, false);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Getpeername => {
                let r = self.sys_getsock_or_peer_name(pid, low_i32(a0), a1, a2, true);
                self.resume_with_x0(tid, r)
            }
            Aarch64Syscall::Setsockopt => {
                self.sys_setsockopt(tid, pid, low_i32(a0), low_i32(a1), low_i32(a2), a3, low_u32(a4))
            }
            Aarch64Syscall::Getsockopt => {
                self.sys_getsockopt(tid, pid, low_i32(a0), low_i32(a1), low_i32(a2), a3, a4)
            }
            Aarch64Syscall::Shutdown => self.sys_shutdown(tid, pid, low_i32(a0), low_u32(a1)),
        }
    }

    // -----------------------------------------------------------------------
    // VFS, Pseudo-FS & Descriptor Syscalls
    // -----------------------------------------------------------------------

    fn sys_openat(&mut self, pid: u32, dirfd: i32, path_va: u64, flags: u32, mode: u32) -> u64 using alloc: Alloc<'a> {
        const SUPPORTED: u32 = O_ACCMODE | O_CREAT | O_EXCL | O_TRUNC | O_APPEND | O_NONBLOCK
            | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC | crate::linux_abi::O_NOCTTY | crate::linux_abi::O_LARGEFILE;
        if flags & !SUPPORTED != 0 || flags & O_ACCMODE == O_ACCMODE
            || flags & (O_CREAT | O_DIRECTORY) == (O_CREAT | O_DIRECTORY)
            || (flags & O_TRUNC != 0 && flags & O_ACCMODE == O_RDONLY)
        {
            return neg_errno(EINVAL);
        }
        // Do not create or truncate a file if no descriptor can be returned.
        let Some(table) = self.fd_table(pid) else {
            return neg_errno(EBADF);
        };
        if table.fds.len() >= MAX_FDS_PER_PROC || self.next_desc_id == u64::MAX {
            return neg_errno(EMFILE);
        }
        let raw_path = match self.read_guest_cstr(pid, path_va) {
            Ok(s) => s,
            Err(e) => return neg_errno(e),
        };
        let base_dir = if raw_path.as_str().starts_with('/') {
            GuardedString::from_str("/")
        } else {
            match self.dir_for_at(pid, dirfd) {
                Ok(d) => d,
                Err(e) => return neg_errno(e),
            }
        };
        let exclusive = flags & (O_CREAT | O_EXCL) == (O_CREAT | O_EXCL);
        let follow = !exclusive && (flags & O_NOFOLLOW) == 0;
        let resolved = match self.vfs.resolve_path(base_dir.as_str(), raw_path.as_str(), follow) {
            Ok(p) => p,
            Err(e) => return neg_errno(e),
        };
        let cloexec = (flags & O_CLOEXEC) != 0;
        let path_str = resolved.as_str();

        // Synthetic /dev/* and /proc/self/* devices.
        let pseudo = match self.open_pseudo_path(pid, path_str) {
            Ok(kind) => kind,
            Err(e) => return neg_errno(e),
        };
        if let Some(kind) = pseudo {
            if exclusive {
                return neg_errno(EEXIST);
            }
            if matches!(&kind, OpenFileKind::ProcFdDir { .. }) {
                if flags & O_ACCMODE != O_RDONLY || flags & O_CREAT != 0 {
                    return neg_errno(EISDIR);
                }
            } else if flags & O_DIRECTORY != 0 {
                return neg_errno(ENOTDIR);
            } else if matches!(&kind, OpenFileKind::ProcFile { .. }) && flags & O_ACCMODE != O_RDONLY {
                return neg_errno(EACCES);
            }
            let desc_id = self.alloc_open_file(kind, flags);
            return match self.install_fd(pid, desc_id, cloexec) {
                Ok(fd) => i64_to_u64(i64::from(fd)),
                Err(e) => neg_errno(e),
            };
        }

        let acc = flags & O_ACCMODE;
        let wants_write = acc == O_WRONLY || acc == O_RDWR;
        let existing = self.vfs.lookup_raw(path_str);

        match existing {
            Some(entry) => {
                if exclusive {
                    return neg_errno(EEXIST);
                }
                if !follow && entry.kind == VfsEntryKind::Symlink {
                    return neg_errno(ELOOP);
                }
                if (flags & O_DIRECTORY) != 0 && entry.kind != VfsEntryKind::Dir {
                    return neg_errno(ENOTDIR);
                }
                if entry.kind == VfsEntryKind::Dir {
                    if wants_write || flags & O_CREAT != 0 {
                        return neg_errno(EISDIR);
                    }
                    if let Err(e) = self.read_log.record_read(path_str, dir_digest()) {
                        return neg_errno(e.to_u16());
                    }
                    let desc_id = self.alloc_open_file(
                        OpenFileKind::Directory { path: resolved, dir_index: 0 },
                        flags,
                    );
                    return match self.install_fd(pid, desc_id, cloexec) {
                        Ok(fd) => i64_to_u64(i64::from(fd)),
                        Err(e) => neg_errno(e),
                    };
                }
                if wants_write && entry.readonly {
                    self.refusal_count = self.refusal_count.saturating_add(1);
                    return neg_errno(EACCES);
                }
                if wants_write && (flags & O_TRUNC) != 0 {
                    if let Err(e) = self.vfs.truncate_file(path_str, 0, self.virtual_ns) {
                        return neg_errno(e);
                    }
                } else {
                    if let Err(e) = self.read_log.record_read(path_str, file_digest(entry.bytes.as_slice())) {
                        return neg_errno(e.to_u16());
                    }
                }
                let desc_id = self.alloc_open_file(
                    OpenFileKind::RegularFile { path: resolved, offset: 0 },
                    flags,
                );
                match self.install_fd(pid, desc_id, cloexec) {
                    Ok(fd) => i64_to_u64(i64::from(fd)),
                    Err(e) => neg_errno(e),
                }
            }
            None => {
                if (flags & O_CREAT) == 0 {
                    if let Err(e) = self.read_log.record_miss(path_str) {
                        return neg_errno(e.to_u16());
                    }
                    return neg_errno(ENOENT);
                }
                let Some(p) = self.processes.get(&pid) else {
                    return neg_errno(ESRCH);
                };
                let eff_mode = mode & 0o7777 & !p.umask;
                if let Err(e) = self.vfs.write_file(path_str, &[], eff_mode, self.virtual_ns) {
                    return neg_errno(e);
                }
                let desc_id = self.alloc_open_file(
                    OpenFileKind::RegularFile { path: resolved, offset: 0 },
                    flags,
                );
                match self.install_fd(pid, desc_id, cloexec) {
                    Ok(fd) => i64_to_u64(i64::from(fd)),
                    Err(e) => neg_errno(e),
                }
            }
        }
    }

    fn open_pseudo_path(&self, pid: u32, path: &str) -> Result<Option<OpenFileKind<'a>>, u16> using alloc: Alloc<'a> {
        let p = self.processes.get(&pid).ok_or(ESRCH)?;
        Ok(match path {
            "/dev/null" => Some(OpenFileKind::DevNull),
            "/dev/zero" => Some(OpenFileKind::DevZero),
            "/dev/urandom" | "/dev/random" => Some(OpenFileKind::DevUrandom),
            "/dev/tty" => Some(OpenFileKind::DevTty {
                termios: LinuxTermios::DEFAULT_CANONICAL,
                winsize: LinuxWinsize::DEFAULT_80X24,
            }),
            "/proc/self/maps" => {
                let text = p.addr_space.format_proc_maps();
                Some(OpenFileKind::ProcFile {
                    content: GuardedVec::from_slice(text.as_bytes()),
                    offset: 0,
                })
            }
            "/proc/self/cmdline" => {
                let mut content = GuardedVec::new();
                for arg in p.argv.iter() {
                    content.extend_from_slice(arg.as_bytes());
                    content.push(0);
                }
                Some(OpenFileKind::ProcFile { content, offset: 0 })
            }
            "/proc/self/stat" => {
                let mut line = GuardedString::new();
                let ppid = p.ppid;
                if writeln!(line, "{pid} (guest) R {ppid} {pid} {pid} 0 -1 0 0 0 0 0 0 0 0 0 20 0 1 0 0 0 0")
                    .is_err()
                {
                    return Err(ENOMEM);
                }
                Some(OpenFileKind::ProcFile {
                    content: GuardedVec::from_slice(line.as_bytes()),
                    offset: 0,
                })
            }
            "/proc/self/fd" => Some(OpenFileKind::ProcFdDir { dir_index: 0 }),
            _ => None,
        })
    }

    fn sys_close(&mut self, pid: u32, fd: i32) -> u64 {
        let Some(slot) = self.fd_table_mut(pid).and_then(|p| p.fds.remove(&fd)) else {
            return neg_errno(EBADF);
        };
        self.dec_open_file_ref(slot.desc_id);
        0
    }

    fn sys_close_range(&mut self, pid: u32, first: u32, last: u32, flags: u32) -> u64 using alloc: Alloc<'_> {
        const CLOSE_RANGE_CLOEXEC: u32 = 1 << 2;
        if first > last || flags & !CLOSE_RANGE_CLOEXEC != 0 {
            return neg_errno(EINVAL);
        }
        let mut to_close = GuardedVec::new();
        let Some(p) = self.fd_table_mut(pid) else {
            return neg_errno(EBADF);
        };
        for (&fd, slot) in p.fds.iter_mut() {
            let Ok(fd_u32) = u32::try_from(fd) else {
                return neg_errno(EBADF);
            };
            if fd_u32 >= first && fd_u32 <= last {
                if flags == CLOSE_RANGE_CLOEXEC {
                    slot.cloexec = true;
                } else {
                    to_close.push(fd);
                }
            }
        }
        for fd in to_close.iter() {
            let result = self.sys_close(pid, *fd);
            if result != 0 {
                return result;
            }
        }
        0
    }

    fn sys_read(
        &mut self,
        pid: u32,
        fd: i32,
        buf_va: u64,
        count: u64,
        explicit_off: Option<i64>,
        peek_offset: Option<usize>,
    ) -> u64 using alloc: Alloc<'_> {
        let Ok(want) = usize::try_from(count) else {
            return neg_errno(EINVAL);
        };
        let Some(desc_id) = self.lookup_desc_id(pid, fd) else {
            return neg_errno(EBADF);
        };
        // Borrow the description so short reads never clone an entire socket queue.
        let Some(desc) = self.open_files.get(&desc_id) else {
            return neg_errno(EBADF);
        };
        if desc.flags & crate::linux_abi::O_PATH != 0
            || !matches!(desc.flags & O_ACCMODE, O_RDONLY | O_RDWR)
        {
            return neg_errno(EBADF);
        }
        if want == 0 {
            return 0;
        }
        let capped = want.min(1024 * 1024);

        match desc.kind {
            OpenFileKind::DevNull => 0,
            OpenFileKind::DevZero => {
                let Ok(zeros) = GuardedVec::from_elem(0u8, capped) else {
                    return neg_errno(ENOMEM);
                };
                match self.write_guest_bytes(pid, buf_va, zeros.as_slice()) {
                    Ok(()) => u64::try_from(capped).unwrap_or(0),
                    Err(e) => neg_errno(e),
                }
            }
            OpenFileKind::DevUrandom => self.sys_getrandom(pid, buf_va, u64::try_from(capped).unwrap_or(0)),
            OpenFileKind::Stdio { kind: StdioKind::Stdin, .. } | OpenFileKind::DevTty { .. } => {
                let n = Self::read_queue(self.processes.get_mut(&pid), &mut self.stdin_buf, buf_va, capped, None);
                if self.stdin_buf.is_empty() {
                    self.record_read_drain(desc_id);
                }
                n
            }
            OpenFileKind::Stdio { .. } => neg_errno(EBADF),
            OpenFileKind::RegularFile { offset, .. }
            | OpenFileKind::ProcFile { offset, .. }
            | OpenFileKind::MemFd { offset, .. } => {
                let read_off = match explicit_off {
                    Some(o) => match u64::try_from(o) {
                        Ok(value) => value,
                        Err(_) => return neg_errno(EINVAL),
                    },
                    None => offset,
                };
                let bytes = if let OpenFileKind::RegularFile { path, .. } = &desc.kind {
                    let Some(entry) = self.vfs.lookup_raw(path.as_str()) else {
                        return neg_errno(ENOENT);
                    };
                    entry.bytes.as_slice()
                } else if let OpenFileKind::ProcFile { content, .. }
                    | OpenFileKind::MemFd { data: content, .. } = &desc.kind
                {
                    content.as_slice()
                } else {
                    return neg_errno(EBADF);
                };
                // A file offset past the end (including beyond host usize) is EOF.
                let Ok(start) = usize::try_from(read_off) else {
                    return 0;
                };
                let Some(tail) = bytes.get(start..) else {
                    return 0;
                };
                if tail.is_empty() {
                    return 0;
                }
                let Some(chunk) = tail.get(..tail.len().min(capped)) else {
                    return neg_errno(EINVAL);
                };
                let Ok(take) = u64::try_from(chunk.len()) else {
                    return neg_errno(crate::linux_abi::EOVERFLOW);
                };
                let Some(next) = read_off.checked_add(take) else {
                    return neg_errno(crate::linux_abi::EOVERFLOW);
                };
                let Some(process) = self.processes.get_mut(&pid) else {
                    return neg_errno(ESRCH);
                };
                if let Err(e) = ARc::make_mut(&mut process.addr_space).write_bytes(buf_va, chunk, true) {
                    return neg_errno(e);
                }
                if explicit_off.is_none() {
                    let Some(OpenFileKind::RegularFile { offset: off, .. }
                        | OpenFileKind::ProcFile { offset: off, .. }
                        | OpenFileKind::MemFd { offset: off, .. }) =
                        self.open_files.get_mut(&desc_id).map(|d| &mut d.kind)
                    else {
                        return neg_errno(EBADF);
                    };
                    *off = next;
                }
                take
            }
            OpenFileKind::Pipe { pipe_id, is_write_end } => {
                if is_write_end {
                    return neg_errno(EBADF);
                }
                if explicit_off.is_some() {
                    return neg_errno(ESPIPE);
                }
                let Some(pipe) = self.pipes.get_mut(&pipe_id) else {
                    return neg_errno(EBADF);
                };
                if pipe.buf.is_empty() {
                    return if pipe.writers == 0 { 0 } else { neg_errno(EAGAIN) };
                }
                let n = Self::read_queue(self.processes.get_mut(&pid), &mut pipe.buf, buf_va, capped, None);
                if pipe.buf.is_empty() {
                    self.record_read_drain(desc_id);
                }
                n
            }
            OpenFileKind::EventFd { counter, semaphore } => {
                if capped < 8 {
                    return neg_errno(EINVAL);
                }
                if counter == 0 {
                    return neg_errno(EAGAIN);
                }
                let (val, next) = if semaphore { (1u64, counter - 1) } else { (counter, 0u64) };
                if let Err(e) = self.write_guest_bytes(pid, buf_va, &val.to_le_bytes()) {
                    return neg_errno(e);
                }
                if let Some(d) = self.open_files.get_mut(&desc_id) {
                    if let OpenFileKind::EventFd { counter: c, .. } = &mut d.kind {
                        *c = next;
                        if next == 0 {
                            self.record_read_drain(desc_id);
                        }
                    }
                }
                8
            }
            OpenFileKind::TimerFd { expirations, .. } => {
                if capped < 8 {
                    return neg_errno(EINVAL);
                }
                if expirations == 0 {
                    return neg_errno(EAGAIN);
                }
                if let Err(e) = self.write_guest_bytes(pid, buf_va, &expirations.to_le_bytes()) {
                    return neg_errno(e);
                }
                if let Some(d) = self.open_files.get_mut(&desc_id) {
                    if let OpenFileKind::TimerFd { expirations: e, .. } = &mut d.kind {
                        *e = 0;
                        self.record_read_drain(desc_id);
                    }
                }
                8
            }
            OpenFileKind::Socket(_) => {
                if explicit_off.is_some() {
                    return neg_errno(ESPIPE);
                }
                let Some(d) = self.open_files.get_mut(&desc_id) else {
                    return neg_errno(EBADF);
                };
                let OpenFileKind::Socket(s) = &mut d.kind else {
                    return neg_errno(EBADF);
                };
                if s.rx_buf.is_empty() {
                    return if s.shutdown_rd { 0 } else { neg_errno(EAGAIN) };
                }
                let n = Self::read_queue(self.processes.get_mut(&pid), &mut s.rx_buf, buf_va, capped, peek_offset);
                if s.rx_buf.is_empty() && !s.shutdown_rd {
                    self.record_read_drain(desc_id);
                }
                n
            }
            OpenFileKind::Directory { .. } | OpenFileKind::ProcFdDir { .. } => neg_errno(EISDIR),
            OpenFileKind::Epoll { .. } => neg_errno(EINVAL),
        }
    }

    // Commit consumption only after the guest has received the bytes.
    fn read_queue(
        process: Option<&mut ProcessRec<'a>>,
        queue: &mut ByteQueue<'a>,
        buf_va: u64,
        capped: usize,
        peek_offset: Option<usize>,
    ) -> u64 using alloc: Alloc<'_> {
        let Some(p) = process else {
            return neg_errno(EFAULT);
        };
        let offset = peek_offset.unwrap_or(0);
        let take = capped.min(queue.len().saturating_sub(offset));
        let Ok(mut out) = GuardedVec::with_capacity(take) else {
            return neg_errno(ENOMEM);
        };
        for &byte in queue.iter().skip(offset).take(take) {
            out.push(byte);
        }
        if let Err(e) = ARc::make_mut(&mut p.addr_space).write_bytes(buf_va, out.as_slice(), true) {
            return neg_errno(e);
        }
        if peek_offset.is_none() {
            for _ in 0..take {
                let _ = queue.pop_front();
            }
        }
        u64::try_from(take).unwrap_or(neg_errno(crate::linux_abi::EOVERFLOW))
    }

    fn sys_write(
        &mut self,
        pid: u32,
        fd: i32,
        buf_va: u64,
        count: u64,
        explicit_off: Option<i64>,
    ) -> u64 using alloc: Alloc<'_> {
        let Ok(want) = usize::try_from(count) else {
            return neg_errno(EINVAL);
        };
        let Some(desc_id) = self.lookup_desc_id(pid, fd) else {
            return neg_errno(EBADF);
        };
        let Some(desc) = self.open_files.get(&desc_id) else {
            return neg_errno(EBADF);
        };
        if desc.flags & crate::linux_abi::O_PATH != 0
            || !matches!(desc.flags & O_ACCMODE, O_WRONLY | O_RDWR)
        {
            return neg_errno(EBADF);
        }
        // An eventfd consumes one counter even when the caller offers more.
        let capped = if matches!(&desc.kind, OpenFileKind::EventFd { .. }) {
            want.min(8)
        } else {
            want.min(1024 * 1024)
        };
        let Ok(mut data) = GuardedVec::from_elem(0u8, capped) else {
            return neg_errno(ENOMEM);
        };
        if capped > 0 {
            if let Err(e) = self.read_guest_bytes(pid, buf_va, data.as_mut_slice()) {
                return neg_errno(e);
            }
        }

        match desc.kind {
            OpenFileKind::DevNull | OpenFileKind::DevZero | OpenFileKind::DevUrandom => {
                u64::try_from(capped).unwrap_or(0)
            }
            OpenFileKind::Stdio { kind: StdioKind::Stdout | StdioKind::Stderr, .. }
            | OpenFileKind::DevTty { .. } => {
                let out = if matches!(&desc.kind, OpenFileKind::Stdio { kind: StdioKind::Stderr, .. }) {
                    &mut self.stderr_buf
                } else {
                    &mut self.stdout_buf
                };
                if capped > CowVfs::MAX_FILE_BYTES.saturating_sub(out.len()) {
                    return neg_errno(crate::linux_abi::EFBIG);
                }
                out.extend_from_slice(data.as_slice());
                u64::try_from(capped).unwrap_or(neg_errno(crate::linux_abi::EOVERFLOW))
            }
            OpenFileKind::Stdio { kind: StdioKind::Stdin, .. } => neg_errno(EBADF),
            OpenFileKind::RegularFile { offset, .. } | OpenFileKind::MemFd { offset, .. } => {
                let start = match explicit_off {
                    Some(o) => match u64::try_from(o) {
                        Ok(value) => value,
                        Err(_) => return neg_errno(EINVAL),
                    },
                    None => offset,
                };
                if data.is_empty() {
                    return 0;
                }
                let write_off = if desc.flags & O_APPEND != 0 {
                    if let OpenFileKind::RegularFile { path, .. } = &desc.kind {
                        let Some(entry) = self.vfs.lookup_raw(path.as_str()) else {
                            return neg_errno(ENOENT);
                        };
                        entry.bytes.len()
                    } else if let OpenFileKind::MemFd { data: buf, .. } = &desc.kind {
                        buf.len()
                    } else {
                        return neg_errno(EBADF);
                    }
                } else {
                    let Ok(value) = usize::try_from(start) else {
                        return neg_errno(crate::linux_abi::EFBIG);
                    };
                    value
                };
                let Some(end) = write_off.checked_add(data.len()) else {
                    return neg_errno(crate::linux_abi::EFBIG);
                };
                let Some(d) = self.open_files.get_mut(&desc_id) else {
                    return neg_errno(EBADF);
                };
                let (off, written) = if let OpenFileKind::RegularFile { path, offset } = &mut d.kind {
                    match self.vfs.pwrite_file(path.as_str(), write_off, data.as_slice(), self.virtual_ns) {
                        Ok(n) => (offset, n),
                        Err(e) => return neg_errno(e),
                    }
                } else if let OpenFileKind::MemFd { data: buf, offset, .. } = &mut d.kind {
                    if end > CowVfs::MAX_FILE_BYTES {
                        return neg_errno(crate::linux_abi::EFBIG);
                    }
                    if end > buf.len() && buf.resize(end, 0).is_err() {
                        return neg_errno(ENOMEM);
                    }
                    let Some(dst) = buf.as_mut_slice().get_mut(write_off..end) else {
                        return neg_errno(crate::linux_abi::EFBIG);
                    };
                    dst.copy_from_slice(data.as_slice());
                    (offset, data.len())
                } else {
                    return neg_errno(EBADF);
                };
                if explicit_off.is_none() {
                    let Some(next) = write_off.checked_add(written) else {
                        return neg_errno(crate::linux_abi::EOVERFLOW);
                    };
                    let Ok(value) = u64::try_from(next) else {
                        return neg_errno(crate::linux_abi::EOVERFLOW);
                    };
                    *off = value;
                }
                u64::try_from(written).unwrap_or(neg_errno(crate::linux_abi::EOVERFLOW))
            }
            OpenFileKind::Pipe { pipe_id, is_write_end } => {
                if !is_write_end {
                    return neg_errno(EBADF);
                }
                if explicit_off.is_some() {
                    return neg_errno(ESPIPE);
                }
                let Some(pipe) = self.pipes.get_mut(&pipe_id) else {
                    return neg_errno(EBADF);
                };
                if pipe.readers == 0 {
                    return neg_errno(EPIPE);
                }
                let space = MAX_PIPE_BYTES.saturating_sub(pipe.buf.len());
                if space == 0 {
                    return neg_errno(EAGAIN);
                }
                let take = capped.min(space);
                let Some(bytes) = data.as_slice().get(..take) else {
                    return neg_errno(EFAULT);
                };
                if pipe.buf.append(bytes).is_err() {
                    return neg_errno(ENOMEM);
                }
                if pipe.buf.len() == MAX_PIPE_BYTES {
                    self.record_write_full(desc_id);
                }
                u64::try_from(take).unwrap_or(0)
            }
            OpenFileKind::EventFd { .. } => {
                let Ok(raw) = <[u8; 8]>::try_from(data.as_slice()) else {
                    return neg_errno(EINVAL);
                };
                let add = u64::from_le_bytes(raw);
                if add == u64::MAX {
                    return neg_errno(EINVAL);
                }
                if let Some(d) = self.open_files.get_mut(&desc_id) {
                    if let OpenFileKind::EventFd { counter, .. } = &mut d.kind {
                        let Some(next) = counter.checked_add(add) else {
                            return neg_errno(EAGAIN);
                        };
                        if next == u64::MAX {
                            return neg_errno(EAGAIN);
                        }
                        *counter = next;
                        if next == u64::MAX - 1 {
                            self.record_write_full(desc_id);
                        }
                    }
                }
                8
            }
            OpenFileKind::Socket(ref sock) => {
                if explicit_off.is_some() {
                    return neg_errno(ESPIPE);
                }
                let Some(peer) = self.local_peers.get(&desc_id) else {
                    return neg_errno(ENOTCONN);
                };
                if sock.shutdown_wr {
                    return neg_errno(EPIPE);
                }
                let Some(OpenFileKind::Socket(other)) = self.open_files.get_mut(peer).map(|d| &mut d.kind) else {
                    return neg_errno(EPIPE);
                };
                if other.shutdown_rd {
                    return neg_errno(EPIPE);
                }
                let take = capped.min(MAX_PIPE_BYTES.saturating_sub(other.rx_buf.len()));
                if take == 0 && capped != 0 {
                    return neg_errno(EAGAIN);
                }
                let Some(bytes) = data.as_slice().get(..take) else {
                    return neg_errno(EFAULT);
                };
                if other.rx_buf.append(bytes).is_err() {
                    return neg_errno(ENOMEM);
                }
                if other.rx_buf.len() == MAX_PIPE_BYTES {
                    self.record_write_full(desc_id);
                }
                u64::try_from(take).unwrap_or(0)
            }
            OpenFileKind::Directory { .. } | OpenFileKind::ProcFdDir { .. } => neg_errno(EISDIR),
            OpenFileKind::ProcFile { .. }
            | OpenFileKind::TimerFd { .. }
            | OpenFileKind::Epoll { .. } => neg_errno(EINVAL),
        }
    }

    fn sys_readv(
        &mut self,
        pid: u32,
        fd: i32,
        iov_va: u64,
        iovcnt: u64,
        explicit_off: Option<i64>,
        peek: bool,
    ) -> u64 using alloc: Alloc<'_> {
        self.transfer_iov(pid, iov_va, iovcnt, explicit_off, |s, base, len, off, total| with alloc = alloc {
            // A peek spans the entire message, including all preceding vectors.
            let offset = if peek {
                let Ok(n) = usize::try_from(total) else {
                    return neg_errno(crate::linux_abi::EOVERFLOW);
                };
                Some(n)
            } else {
                None
            };
            s.sys_read(pid, fd, base, len, off, offset)
        })
    }

    fn sys_writev(
        &mut self,
        pid: u32,
        fd: i32,
        iov_va: u64,
        iovcnt: u64,
        explicit_off: Option<i64>,
    ) -> u64 using alloc: Alloc<'_> {
        self.transfer_iov(pid, iov_va, iovcnt, explicit_off, |s, base, len, off, _| with alloc = alloc {
            s.sys_write(pid, fd, base, len, off)
        })
    }

    // Preserve completed byte counts on later faults and cap the whole vector at one MiB.
    fn transfer_iov(
        &mut self,
        pid: u32,
        iov_va: u64,
        iovcnt: u64,
        mut explicit_off: Option<i64>,
        mut transfer: impl FnMut(&mut Self, u64, u64, Option<i64>, u64) -> u64,
    ) -> u64 {
        let Ok(cnt) = usize::try_from(iovcnt) else {
            return neg_errno(EINVAL);
        };
        if cnt > MAX_IOV_COUNT {
            return neg_errno(EINVAL);
        }
        let mut total: u64 = 0;
        let mut entry_va = iov_va;
        for _ in 0..cnt {
            let mut raw = [0u8; 16];
            let Some(next_va) = entry_va.checked_add(16) else {
                return if total > 0 { total } else { neg_errno(EFAULT) };
            };
            if let Err(e) = self.read_guest_bytes(pid, entry_va, &mut raw) {
                return if total > 0 { total } else { neg_errno(e) };
            }
            entry_va = next_va;
            let iov = LinuxIovec::from_le_bytes(&raw);
            if iov.iov_len == 0 {
                continue;
            }
            let Some(remaining) = (1024u64 * 1024).checked_sub(total) else {
                return neg_errno(crate::linux_abi::EOVERFLOW);
            };
            let r = transfer(self, iov.iov_base, iov.iov_len.min(remaining), explicit_off, total);
            let r_signed = u64_to_i64(r);
            if r_signed < 0 {
                return if total > 0 { total } else { r };
            }
            let Some(next_total) = total.checked_add(r) else {
                return neg_errno(crate::linux_abi::EOVERFLOW);
            };
            total = next_total;
            if let Some(ref mut off) = explicit_off {
                let Some(next) = off.checked_add(r_signed) else {
                    return total;
                };
                *off = next;
            }
            if r < iov.iov_len || r == remaining {
                break;
            }
        }
        total
    }

    fn sys_lseek(&mut self, pid: u32, fd: i32, offset: i64, whence: u32) -> u64 {
        let Some(desc_id) = self.lookup_desc_id(pid, fd) else {
            return neg_errno(EBADF);
        };
        let Some(desc) = self.open_files.get(&desc_id) else {
            return neg_errno(EBADF);
        };
        if desc.flags & crate::linux_abi::O_PATH != 0 {
            return neg_errno(EBADF);
        }
        let (cur, size): (u64, u64) = match desc.kind {
            OpenFileKind::RegularFile { ref path, offset: cur } => {
                let Some(entry) = self.vfs.lookup_raw(path.as_str()) else {
                    return neg_errno(ENOENT);
                };
                (cur, u64::try_from(entry.bytes.len()).unwrap_or(u64::MAX))
            }
            OpenFileKind::ProcFile { ref content, offset: cur } => {
                (cur, u64::try_from(content.len()).unwrap_or(0))
            }
            OpenFileKind::MemFd { ref data, offset: cur, .. } => {
                (cur, u64::try_from(data.len()).unwrap_or(0))
            }
            OpenFileKind::Pipe { .. }
            | OpenFileKind::Socket(_)
            | OpenFileKind::Stdio { .. }
            | OpenFileKind::EventFd { .. }
            | OpenFileKind::TimerFd { .. }
            | OpenFileKind::Epoll { .. } => return neg_errno(ESPIPE),
            OpenFileKind::Directory { dir_index, .. }
            | OpenFileKind::ProcFdDir { dir_index } => {
                if whence == SEEK_END {
                    return neg_errno(EINVAL);
                }
                (u64::try_from(dir_index).unwrap_or(u64::MAX), 0)
            }
            OpenFileKind::DevNull
            | OpenFileKind::DevZero
            | OpenFileKind::DevUrandom
            | OpenFileKind::DevTty { .. } => return 0,
        };
        let base: i64 = match whence {
            SEEK_SET => 0,
            SEEK_CUR => i64::try_from(cur).unwrap_or(i64::MAX),
            SEEK_END => i64::try_from(size).unwrap_or(i64::MAX),
            _ => return neg_errno(EINVAL),
        };
        let Some(next) = base.checked_add(offset) else {
            return neg_errno(EINVAL);
        };
        if next < 0 {
            return neg_errno(EINVAL);
        }
        let next_u64 = u64::try_from(next).unwrap_or(0);
        if let Some(d) = self.open_files.get_mut(&desc_id) {
            if let OpenFileKind::RegularFile { offset: off, .. }
            | OpenFileKind::ProcFile { offset: off, .. }
            | OpenFileKind::MemFd { offset: off, .. } = &mut d.kind
            {
                *off = next_u64;
            } else if let OpenFileKind::Directory { dir_index, .. }
                | OpenFileKind::ProcFdDir { dir_index } = &mut d.kind
            {
                let Ok(index) = usize::try_from(next_u64) else {
                    return neg_errno(crate::linux_abi::EOVERFLOW);
                };
                *dir_index = index;
            }
        }
        next_u64
    }

    fn sys_fstat(&mut self, pid: u32, fd: i32, stat_va: u64) -> u64 {
        let Some(desc_id) = self.lookup_desc_id(pid, fd) else {
            return neg_errno(EBADF);
        };
        let Some(desc) = self.open_files.get(&desc_id) else {
            return neg_errno(EBADF);
        };
        let st = match self.stat_for_desc(desc) {
            Ok(st) => st,
            Err(e) => return neg_errno(e),
        };
        match self.write_guest_bytes(pid, stat_va, &st.to_le_bytes()) {
            Ok(()) => 0,
            Err(e) => neg_errno(e),
        }
    }

    fn sys_newfstatat(
        &mut self,
        pid: u32,
        dirfd: i32,
        path_va: u64,
        stat_va: u64,
        flags: u32,
    ) -> u64 {
        let st = match self.stat_at(pid, dirfd, path_va, flags) {
            Ok(s) => s,
            Err(e) => return neg_errno(e),
        };
        match self.write_guest_bytes(pid, stat_va, &st.to_le_bytes()) {
            Ok(()) => 0,
            Err(e) => neg_errno(e),
        }
    }

    fn sys_statx(
        &mut self,
        pid: u32,
        dirfd: i32,
        path_va: u64,
        flags: u32,
        statx_va: u64,
    ) -> u64 {
        let st = match self.stat_at(pid, dirfd, path_va, flags) {
            Ok(s) => s,
            Err(e) => return neg_errno(e),
        };
        match self.write_guest_bytes(pid, statx_va, &st.to_statx_le_bytes()) {
            Ok(()) => 0,
            Err(e) => neg_errno(e),
        }
    }

    fn stat_at(&mut self, pid: u32, dirfd: i32, path_va: u64, flags: u32) -> Result<LinuxStat, u16> {
        let raw_path = self.read_guest_cstr(pid, path_va)?;
        if raw_path.is_empty() && (flags & crate::linux_abi::AT_EMPTY_PATH) != 0 {
            let desc_id = self.lookup_desc_id(pid, dirfd).ok_or(EBADF)?;
            let desc = self.open_files.get(&desc_id).ok_or(EBADF)?;
            return self.stat_for_desc(desc);
        }
        let base_dir = self.dir_for_path(pid, dirfd, raw_path.as_str())?;
        let follow = (flags & crate::linux_abi::AT_SYMLINK_NOFOLLOW) == 0;
        let resolved = self.vfs.resolve_path(base_dir.as_str(), raw_path.as_str(), follow)?;
        let path_str = resolved.as_str();

        if let Some(pseudo) = self.stat_pseudo(pid, path_str) {
            return Ok(pseudo);
        }
        let Some(entry) = self.vfs.lookup_raw(path_str) else {
            self.read_log.record_miss(path_str).map_err(|e| e.to_u16())?;
            return Err(ENOENT);
        };
        let digest = match entry.kind {
            VfsEntryKind::File => file_digest(entry.bytes.as_slice()),
            VfsEntryKind::Dir | VfsEntryKind::Symlink => dir_digest(),
        };
        self.read_log.record_read(path_str, digest).map_err(|e| e.to_u16())?;
        Ok(self.stat_from_vfs_entry(entry))
    }

    fn stat_pseudo(&self, pid: u32, path: &str) -> Option<LinuxStat> {
        match path {
            "/dev/null" | "/dev/zero" | "/dev/urandom" | "/dev/random" | "/dev/tty" => {
                Some(self.make_stat(0xD000, S_IFCHR | 0o666, 0, 0))
            }
            "/proc/self" | "/proc/self/fd" => Some(self.make_stat(0xF001, S_IFDIR | 0o555, 0, 0)),
            "/proc/self/exe" => {
                let len = self.processes.get(&pid).map_or(0, |p| p.exec_path.len());
                Some(self.make_stat(0xF002, S_IFLNK | 0o777, u64::try_from(len).unwrap_or(0), 0))
            }
            "/proc/self/maps" | "/proc/self/cmdline" | "/proc/self/stat" => {
                Some(self.make_stat(0xF003, S_IFREG | 0o444, 0, 0))
            }
            _ => None,
        }
    }

    fn stat_for_desc(&self, desc: &OpenFileDesc<'a>) -> Result<LinuxStat, u16> {
        Ok(match &desc.kind {
            OpenFileKind::RegularFile { path, .. } | OpenFileKind::Directory { path, .. } => {
                match self.vfs.lookup_raw(path.as_str()) {
                    Some(entry) => self.stat_from_vfs_entry(entry),
                    None => return Err(ENOENT),
                }
            }
            OpenFileKind::ProcFile { content, .. } => {
                self.make_stat(0xF010, S_IFREG | 0o444, u64::try_from(content.len()).unwrap_or(0), 0)
            }
            OpenFileKind::ProcFdDir { .. } => self.make_stat(0xF011, S_IFDIR | 0o555, 0, 0),
            OpenFileKind::Stdio { .. }
            | OpenFileKind::DevNull
            | OpenFileKind::DevZero
            | OpenFileKind::DevUrandom
            | OpenFileKind::DevTty { .. } => self.make_stat(0xD001, S_IFCHR | 0o666, 0, 0),
            OpenFileKind::Pipe { .. } => self.make_stat(0xB001, S_IFIFO | 0o600, 0, 0),
            OpenFileKind::Socket(_) => self.make_stat(0xA001, S_IFSOCK | 0o600, 0, 0),
            OpenFileKind::MemFd { data, .. } => {
                self.make_stat(0xC001, S_IFREG | 0o600, u64::try_from(data.len()).unwrap_or(0), 0)
            }
            OpenFileKind::EventFd { .. }
            | OpenFileKind::TimerFd { .. }
            | OpenFileKind::Epoll { .. } => self.make_stat(0xE001, S_IFCHR | 0o600, 0, 0),
        })
    }

    fn stat_from_vfs_entry(&self, entry: &crate::linux_vm::VfsEntry<'a>) -> LinuxStat {
        let size = match entry.kind {
            VfsEntryKind::File => u64::try_from(entry.bytes.len()).unwrap_or(0),
            VfsEntryKind::Symlink => u64::try_from(entry.symlink_target.len()).unwrap_or(0),
            VfsEntryKind::Dir => 4096,
        };
        self.make_stat(entry.inode, entry.mode, size, entry.mtime_ns)
    }

    fn make_stat(&self, inode: u64, mode: u32, size: u64, mtime_ns: u64) -> LinuxStat {
        let sec = i64::try_from(mtime_ns / 1_000_000_000).unwrap_or(0);
        let nsec = i64::try_from(mtime_ns % 1_000_000_000).unwrap_or(0);
        LinuxStat {
            st_dev: GUEST_DEV,
            st_ino: inode,
            st_mode: mode,
            st_nlink: if (mode & crate::linux_abi::S_IFMT) == S_IFDIR { 2 } else { 1 },
            st_uid: GUEST_UID,
            st_gid: GUEST_GID,
            st_rdev: 0,
            _pad1: 0,
            st_size: i64::try_from(size).unwrap_or(i64::MAX),
            st_blksize: 4096,
            _pad2: 0,
            st_blocks: i64::try_from(size.div_ceil(512)).unwrap_or(0),
            st_atime: sec,
            st_atime_nsec: nsec,
            st_mtime: sec,
            st_mtime_nsec: nsec,
            st_ctime: sec,
            st_ctime_nsec: nsec,
            _unused: [0; 2],
        }
    }

    fn sys_getdents64(&mut self, pid: u32, fd: i32, dirp_va: u64, count: u64) -> u64 using alloc: Alloc<'a> {
        let Ok(cap) = usize::try_from(count) else {
            return neg_errno(EINVAL);
        };
        let Some(desc_id) = self.lookup_desc_id(pid, fd) else {
            return neg_errno(EBADF);
        };
        let cap = cap.min(1024 * 1024);
        let Some(desc) = self.open_files.get(&desc_id) else {
            return neg_errno(EBADF);
        };

        if desc.flags & crate::linux_abi::O_PATH != 0 {
            return neg_errno(EBADF);
        }
        let (entries, cur_idx): (GuardedVec<'a, (GuardedString<'a>, u64, u8)>, usize) = match desc.kind {
            OpenFileKind::Directory { ref path, dir_index } => {
                let mut list = GuardedVec::new();
                list.push((GuardedString::from_str("."), 1, DT_DIR));
                list.push((GuardedString::from_str(".."), 1, DT_DIR));
                let children = match self.vfs.list_dir(path.as_str()) {
                    Ok(children) => children,
                    Err(errno) => return neg_errno(errno),
                };
                for (name, ino, kind) in children {
                    let dt = match kind {
                        VfsEntryKind::File => DT_REG,
                        VfsEntryKind::Dir => DT_DIR,
                        VfsEntryKind::Symlink => DT_LNK,
                    };
                    list.push((name, ino, dt));
                }
                if path.as_str() == "/dev" {
                    for dev_name in ["null", "zero", "urandom", "tty"] {
                        list.push((GuardedString::from_str(dev_name), 0xD000, DT_CHR));
                    }
                }
                (list, dir_index)
            }
            OpenFileKind::ProcFdDir { dir_index } => {
                let mut list = GuardedVec::new();
                if let Some(p) = self.fd_table(pid) {
                    for &open_fd in p.fds.keys() {
                        let mut s = GuardedString::new();
                        if write!(s, "{open_fd}").is_err() {
                            return neg_errno(ENOSPC);
                        }
                        let Ok(number) = u64::try_from(open_fd) else { return neg_errno(EBADF) };
                        list.push((s, number.strict_add(0xF100), DT_LNK));
                    }
                }
                (list, dir_index)
            }
            OpenFileKind::RegularFile { .. }
            | OpenFileKind::ProcFile { .. }
            | OpenFileKind::Stdio { .. }
            | OpenFileKind::DevNull
            | OpenFileKind::DevZero
            | OpenFileKind::DevUrandom
            | OpenFileKind::DevTty { .. }
            | OpenFileKind::Pipe { .. }
            | OpenFileKind::EventFd { .. }
            | OpenFileKind::TimerFd { .. }
            | OpenFileKind::Epoll { .. }
            | OpenFileKind::MemFd { .. }
            | OpenFileKind::Socket(_) => return neg_errno(ENOTDIR),
        };

        let mut buf = GuardedVec::new();
        let mut idx = cur_idx;
        while let Some((name, ino, dt)) = entries.get(idx) {
            let Some(next) = idx.checked_add(1) else {
                return neg_errno(crate::linux_abi::EOVERFLOW);
            };
            let Ok(next_off) = i64::try_from(next) else {
                return neg_errno(crate::linux_abi::EOVERFLOW);
            };
            let rec = match encode_linux_dirent64(*ino, next_off, *dt, name.as_str()) {
                Ok(rec) => rec,
                Err(errno) => return neg_errno(errno),
            };
            if rec.len() > cap.saturating_sub(buf.len()) {
                if buf.is_empty() {
                    return neg_errno(EINVAL);
                }
                break;
            }
            buf.extend_from_slice(rec.as_slice());
            idx = next;
        }

        if !buf.is_empty() {
            if let Err(e) = self.write_guest_bytes(pid, dirp_va, buf.as_slice()) {
                return neg_errno(e);
            }
        }
        if let Some(d) = self.open_files.get_mut(&desc_id) {
            if let OpenFileKind::Directory { dir_index, .. }
            | OpenFileKind::ProcFdDir { dir_index } = &mut d.kind
            {
                *dir_index = idx;
            }
        }
        u64::try_from(buf.len()).unwrap_or(0)
    }

    fn sys_mkdirat(&mut self, pid: u32, dirfd: i32, path_va: u64, mode: u32) -> u64 {
        let raw = match self.read_guest_cstr(pid, path_va) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let base = match self.dir_for_path(pid, dirfd, raw.as_str()) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let resolved = match self.vfs.resolve_path(base.as_str(), raw.as_str(), false) {
            Ok(p) => p,
            Err(e) => return neg_errno(e),
        };
        match self.vfs.mkdir(resolved.as_str(), mode, self.virtual_ns) {
            Ok(_) => 0,
            Err(e) => neg_errno(e),
        }
    }

    fn sys_unlinkat(&mut self, pid: u32, dirfd: i32, path_va: u64, flags: u32) -> u64 {
        if flags & !crate::linux_abi::AT_REMOVEDIR != 0 {
            return neg_errno(EINVAL);
        }
        let raw = match self.read_guest_cstr(pid, path_va) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let base = match self.dir_for_path(pid, dirfd, raw.as_str()) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let resolved = match self.vfs.resolve_path(base.as_str(), raw.as_str(), false) {
            Ok(p) => p,
            Err(e) => return neg_errno(e),
        };
        let remove_dir = (flags & crate::linux_abi::AT_REMOVEDIR) != 0;
        match self.vfs.unlink(resolved.as_str(), remove_dir) {
            Ok(()) => 0,
            Err(e) => neg_errno(e),
        }
    }

    fn sys_renameat2(
        &mut self,
        pid: u32,
        old_dirfd: i32,
        old_va: u64,
        new_dirfd: i32,
        new_va: u64,
    ) -> u64 {
        let old_raw = match self.read_guest_cstr(pid, old_va) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let new_raw = match self.read_guest_cstr(pid, new_va) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let old_base = match self.dir_for_path(pid, old_dirfd, old_raw.as_str()) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let new_base = match self.dir_for_path(pid, new_dirfd, new_raw.as_str()) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let old_res = match self.vfs.resolve_path(old_base.as_str(), old_raw.as_str(), false) {
            Ok(p) => p,
            Err(e) => return neg_errno(e),
        };
        let new_res = match self.vfs.resolve_path(new_base.as_str(), new_raw.as_str(), false) {
            Ok(p) => p,
            Err(e) => return neg_errno(e),
        };
        match self.vfs.rename(old_res.as_str(), new_res.as_str(), self.virtual_ns) {
            Ok(()) => 0,
            Err(e) => neg_errno(e),
        }
    }

    fn sys_symlinkat(&mut self, pid: u32, target_va: u64, dirfd: i32, link_va: u64) -> u64 {
        let target = match self.read_guest_cstr(pid, target_va) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let link_raw = match self.read_guest_cstr(pid, link_va) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let base = match self.dir_for_path(pid, dirfd, link_raw.as_str()) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let resolved = match self.vfs.resolve_path(base.as_str(), link_raw.as_str(), false) {
            Ok(p) => p,
            Err(e) => return neg_errno(e),
        };
        match self.vfs.symlink(resolved.as_str(), target.as_str(), self.virtual_ns) {
            Ok(_) => 0,
            Err(e) => neg_errno(e),
        }
    }


    fn sys_readlinkat(
        &mut self,
        pid: u32,
        dirfd: i32,
        path_va: u64,
        buf_va: u64,
        bufsiz: u64,
    ) -> u64 using alloc: Alloc<'a> {
        let raw = match self.read_guest_cstr(pid, path_va) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let base = match self.dir_for_path(pid, dirfd, raw.as_str()) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let resolved = match self.vfs.resolve_path(base.as_str(), raw.as_str(), false) {
            Ok(p) => p,
            Err(e) => return neg_errno(e),
        };
        let target: GuardedString<'a> = if resolved.as_str() == "/proc/self/exe" {
            match self.processes.get(&pid) {
                Some(p) => p.exec_path.clone(),
                None => return neg_errno(ESRCH),
            }
        } else if let Some(fd_str) = resolved.as_str().strip_prefix("/proc/self/fd/") {
            let Ok(fd_num) = fd_str.parse::<i32>() else {
                return neg_errno(ENOENT);
            };
            let Some(desc_id) = self.lookup_desc_id(pid, fd_num) else {
                return neg_errno(ENOENT);
            };
            match self.open_files.get(&desc_id).map(|d| &d.kind) {
                Some(OpenFileKind::RegularFile { path, .. } | OpenFileKind::Directory { path, .. }) => {
                    path.clone()
                }
                Some(OpenFileKind::Stdio { .. }) => GuardedString::from_str("/dev/tty"),
                Some(OpenFileKind::Pipe { .. }) => GuardedString::from_str("pipe:[0]"),
                Some(OpenFileKind::Socket(_)) => GuardedString::from_str("socket:[0]"),
                Some(OpenFileKind::DevNull) => GuardedString::from_str("/dev/null"),
                Some(OpenFileKind::DevZero) => GuardedString::from_str("/dev/zero"),
                Some(OpenFileKind::DevTty { .. }) => GuardedString::from_str("/dev/tty"),
                Some(OpenFileKind::DevUrandom) => GuardedString::from_str("/dev/urandom"),
                Some(OpenFileKind::ProcFdDir { .. }) => GuardedString::from_str("/proc/self/fd"),
                Some(OpenFileKind::ProcFile { .. }
                    | OpenFileKind::MemFd { .. }
                    | OpenFileKind::Epoll { .. }
                    | OpenFileKind::EventFd { .. }
                    | OpenFileKind::TimerFd { .. }) => GuardedString::from_str("anon_inode:[blaze]"),
                None => return neg_errno(ENOENT),
            }
        } else {
            let Some(entry) = self.vfs.lookup_raw(resolved.as_str()) else {
                return neg_errno(ENOENT);
            };
            if entry.kind != VfsEntryKind::Symlink {
                return neg_errno(EINVAL);
            }
            entry.symlink_target.clone()
        };

        let Ok(cap) = usize::try_from(bufsiz) else {
            return neg_errno(EINVAL);
        };
        if cap == 0 {
            return neg_errno(EINVAL);
        }
        let take = target.len().min(cap);
        let Some(bytes) = target.as_bytes().get(..take) else {
            return neg_errno(EINVAL);
        };
        match self.write_guest_bytes(pid, buf_va, bytes) {
            Ok(()) => u64::try_from(take).unwrap_or(0),
            Err(e) => neg_errno(e),
        }
    }

    fn sys_getcwd(&mut self, pid: u32, buf_va: u64, size: u64) -> u64 using alloc: Alloc<'_> {
        let Some(cwd) = self.processes.get(&pid).map(|p| p.cwd.as_str()) else {
            return neg_errno(ESRCH);
        };
        let Ok(cap) = usize::try_from(size) else {
            return neg_errno(EINVAL);
        };
        let Some(needed) = cwd.len().checked_add(1) else {
            return neg_errno(ERANGE);
        };
        if needed > MAX_PATH_LEN {
            return neg_errno(crate::linux_abi::ENAMETOOLONG);
        }
        if needed > cap {
            return neg_errno(ERANGE);
        }
        let Ok(mut bytes) = GuardedVec::with_capacity(needed) else {
            return neg_errno(ENOMEM);
        };
        bytes.extend_from_slice(cwd.as_bytes());
        bytes.push(0);
        match self.write_guest_bytes(pid, buf_va, bytes.as_slice()) {
            Ok(()) => u64::try_from(needed).unwrap_or(0),
            Err(e) => neg_errno(e),
        }
    }

    fn sys_chdir(&mut self, pid: u32, path_va: u64) -> u64 {
        let raw = match self.read_guest_cstr(pid, path_va) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let Some(cur_cwd) = self.processes.get(&pid).map(|p| p.cwd.as_str()) else {
            return neg_errno(ESRCH);
        };
        let resolved = match self.vfs.resolve_path(cur_cwd, raw.as_str(), true) {
            Ok(p) => p,
            Err(e) => return neg_errno(e),
        };
        match self.vfs.lookup_raw(resolved.as_str()) {
            Some(e) if e.kind == VfsEntryKind::Dir => {
                if let Some(p) = self.processes.get_mut(&pid) {
                    p.cwd = resolved;
                }
                0
            }
            Some(_) => neg_errno(ENOTDIR),
            None => neg_errno(ENOENT),
        }
    }

    fn sys_fchdir(&mut self, pid: u32, fd: i32) -> u64 {
        let Some(desc_id) = self.lookup_desc_id(pid, fd) else {
            return neg_errno(EBADF);
        };
        let Some(desc) = self.open_files.get(&desc_id) else {
            return neg_errno(EBADF);
        };
        let OpenFileKind::Directory { path, .. } = &desc.kind else {
            return neg_errno(ENOTDIR);
        };
        let Some(p) = self.processes.get_mut(&pid) else {
            return neg_errno(ESRCH);
        };
        p.cwd = path.clone();
        0
    }

    fn sys_faccessat(&mut self, pid: u32, dirfd: i32, path_va: u64, mode: u32) -> u64 {
        if mode & !7 != 0 {
            return neg_errno(EINVAL);
        }
        let raw = match self.read_guest_cstr(pid, path_va) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let base = match self.dir_for_path(pid, dirfd, raw.as_str()) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let resolved = match self.vfs.resolve_path(base.as_str(), raw.as_str(), true) {
            Ok(p) => p,
            Err(e) => return neg_errno(e),
        };
        if self.stat_pseudo(pid, resolved.as_str()).is_some() {
            return 0;
        }
        let Some(entry) = self.vfs.lookup_raw(resolved.as_str()) else {
            if let Err(e) = self.read_log.record_miss(resolved.as_str()) {
                return neg_errno(e.to_u16());
            }
            return neg_errno(ENOENT);
        };
        let digest = match entry.kind {
            VfsEntryKind::File => file_digest(entry.bytes.as_slice()),
            VfsEntryKind::Dir | VfsEntryKind::Symlink => dir_digest(),
        };
        if let Err(e) = self.read_log.record_read(resolved.as_str(), digest) {
            return neg_errno(e.to_u16());
        }
        if (mode & 2) != 0 && entry.readonly {
            return neg_errno(EACCES);
        }
        0
    }

    fn sys_fcntl(&mut self, pid: u32, fd: i32, cmd: u32, arg: u64) -> u64 {
        let Some(slot) = self.fd_table(pid).and_then(|p| p.fds.get(&fd).copied()) else {
            return neg_errno(EBADF);
        };
        match cmd {
            F_DUPFD | F_DUPFD_CLOEXEC => match i32::try_from(arg) {
                Ok(min_fd) => self.sys_dup(pid, fd, min_fd, cmd == F_DUPFD_CLOEXEC),
                Err(_) => neg_errno(EINVAL),
            },
            F_GETFD => u64::from(if slot.cloexec { FD_CLOEXEC } else { 0 }),
            F_SETFD => {
                let Some(s) = self.fd_table_mut(pid).and_then(|p| p.fds.get_mut(&fd)) else {
                    return neg_errno(EBADF);
                };
                s.cloexec = (low_u32(arg) & FD_CLOEXEC) != 0;
                0
            }
            F_GETFL => match self.open_files.get(&slot.desc_id) {
                Some(d) => u64::from(d.flags),
                None => neg_errno(EBADF),
            },
            F_SETFL => {
                let Some(d) = self.open_files.get_mut(&slot.desc_id) else {
                    return neg_errno(EBADF);
                };
                let settable = O_APPEND | O_NONBLOCK;
                d.flags = (d.flags & !settable) | (low_u32(arg) & settable);
                0
            }
            F_GETPIPE_SZ | F_SETPIPE_SZ => {
                if !matches!(self.open_files.get(&slot.desc_id).map(|d| &d.kind), Some(OpenFileKind::Pipe { .. })) {
                    return neg_errno(EBADF);
                }
                let Ok(size) = u64::try_from(MAX_PIPE_BYTES) else {
                    return neg_errno(ERANGE);
                };
                if cmd == F_SETPIPE_SZ && arg != size {
                    return neg_errno(crate::linux_abi::EOPNOTSUPP);
                }
                size
            }
            F_GETLK | F_SETLK | F_SETLKW => neg_errno(crate::linux_abi::EOPNOTSUPP),
            _ => neg_errno(EINVAL),
        }
    }

    fn sys_dup(&mut self, pid: u32, old_fd: i32, min_fd: i32, cloexec: bool) -> u64 {
        if usize::try_from(min_fd).map_or(true, |fd| fd >= MAX_FDS_PER_PROC) {
            return neg_errno(EINVAL);
        }
        let Some(slot) = self.fd_table(pid).and_then(|p| p.fds.get(&old_fd).copied()) else {
            return neg_errno(EBADF);
        };
        let new_fd = match self.find_free_fd(pid, min_fd) {
            Ok(f) => f,
            Err(e) => return neg_errno(e),
        };
        self.duplicate_into(pid, slot.desc_id, new_fd, cloexec)
    }

    fn sys_dup3(&mut self, pid: u32, old_fd: i32, new_fd: i32, flags: u32) -> u64 {
        if old_fd == new_fd || flags & !O_CLOEXEC != 0 {
            return neg_errno(EINVAL);
        }
        if new_fd < 0 || usize::try_from(new_fd).map_or(true, |fd| fd >= MAX_FDS_PER_PROC) {
            return neg_errno(EBADF);
        }
        let Some(slot) = self.fd_table(pid).and_then(|p| p.fds.get(&old_fd).copied()) else {
            return neg_errno(EBADF);
        };
        self.duplicate_into(pid, slot.desc_id, new_fd, flags & O_CLOEXEC != 0)
    }

    fn duplicate_into(&mut self, pid: u32, desc_id: FileDescId, new_fd: i32, cloexec: bool) -> u64 {
        if !self.open_files.contains_key(&desc_id) {
            return neg_errno(EBADF);
        }
        let Some(table) = self.fd_table_mut(pid) else {
            return neg_errno(EBADF);
        };
        let replaced = table.fds.insert(new_fd, FdSlot { desc_id, cloexec });
        self.inc_open_file_ref(desc_id);
        if let Some(old) = replaced {
            self.dec_open_file_ref(old.desc_id);
        }
        i64_to_u64(i64::from(new_fd))
    }

    fn sys_pipe2(&mut self, pid: u32, pipefd_va: u64, flags: u32) -> u64 {
        if flags & !(O_CLOEXEC | O_NONBLOCK) != 0 {
            return neg_errno(EINVAL);
        }
        let Some(next_pipe) = self.next_pipe_id.checked_add(1) else { return neg_errno(EMFILE) };
        if self.next_desc_id.checked_add(2).is_none() {
            return neg_errno(EMFILE);
        }
        let pipe_id = PipeId(self.next_pipe_id);
        self.next_pipe_id = next_pipe;
        self.pipes.insert(pipe_id, PipeState { buf: ByteQueue::new_in(self.alloc), readers: 1, writers: 1 });
        let cloexec = (flags & O_CLOEXEC) != 0;
        let open_flags = flags & O_NONBLOCK;
        let r_desc = self.alloc_open_file(OpenFileKind::Pipe { pipe_id, is_write_end: false }, open_flags);
        let w_desc = self.alloc_open_file(OpenFileKind::Pipe { pipe_id, is_write_end: true }, open_flags | O_WRONLY);
        self.install_pair(pid, pipefd_va, r_desc, w_desc, cloexec)
    }

    fn install_pair(&mut self, pid: u32, pair_va: u64, r_desc: FileDescId, w_desc: FileDescId, cloexec: bool) -> u64 {
        let r_fd = match self.install_fd(pid, r_desc, cloexec) {
            Ok(f) => f,
            Err(e) => {
                self.dec_open_file_ref(w_desc);
                return neg_errno(e);
            }
        };
        let w_fd = match self.install_fd(pid, w_desc, cloexec) {
            Ok(f) => f,
            Err(e) => {
                let closed = self.sys_close(pid, r_fd);
                return if closed == 0 { neg_errno(e) } else { closed };
            }
        };
        let [a, b, c, d] = r_fd.to_le_bytes();
        let [e, f, g, h] = w_fd.to_le_bytes();
        let pair = [a, b, c, d, e, f, g, h];
        if let Err(e) = self.write_guest_bytes(pid, pair_va, &pair) {
            let r_close = self.sys_close(pid, r_fd);
            let w_close = self.sys_close(pid, w_fd);
            if r_close != 0 {
                return r_close;
            }
            if w_close != 0 {
                return w_close;
            }
            return neg_errno(e);
        }
        0
    }

    fn sys_ioctl(&mut self, pid: u32, fd: i32, req: u64, arg: u64) -> u64 {
        let Some(desc_id) = self.lookup_desc_id(pid, fd) else {
            return neg_errno(EBADF);
        };
        match req {
            FIONBIO => {
                let on = match self.read_guest_u32(pid, arg) {
                    Ok(v) => v != 0,
                    Err(e) => return neg_errno(e),
                };
                let Some(d) = self.open_files.get_mut(&desc_id) else {
                    return neg_errno(EBADF);
                };
                if on {
                    d.flags |= O_NONBLOCK;
                } else {
                    d.flags &= !O_NONBLOCK;
                }
                0
            }
            FIOCLEX | FIONCLEX => {
                let Some(s) = self.fd_table_mut(pid).and_then(|p| p.fds.get_mut(&fd)) else {
                    return neg_errno(EBADF);
                };
                s.cloexec = req == FIOCLEX;
                0
            }
            FIONREAD => {
                let Some(d) = self.open_files.get(&desc_id) else {
                    return neg_errno(EBADF);
                };
                let available = if let OpenFileKind::Pipe { pipe_id, .. } = &d.kind {
                    let Some(pipe) = self.pipes.get(pipe_id) else {
                        return neg_errno(EBADF);
                    };
                    pipe.buf.len()
                } else if let OpenFileKind::Socket(s) = &d.kind {
                    s.rx_buf.len()
                } else if matches!(d.kind, OpenFileKind::Stdio { kind: StdioKind::Stdin, .. }
                    | OpenFileKind::DevTty { .. })
                {
                    self.stdin_buf.len()
                } else if let OpenFileKind::RegularFile { path, offset } = &d.kind {
                    let Some(entry) = self.vfs.lookup_raw(path.as_str()) else {
                        return neg_errno(ENOENT);
                    };
                    entry.bytes.len().saturating_sub(usize::try_from(*offset).unwrap_or(usize::MAX))
                } else if let OpenFileKind::MemFd { data, offset, .. }
                    | OpenFileKind::ProcFile { content: data, offset } = &d.kind
                {
                    data.len().saturating_sub(usize::try_from(*offset).unwrap_or(usize::MAX))
                } else {
                    return neg_errno(ENOTTY);
                };
                let Ok(avail) = u32::try_from(available) else {
                    return neg_errno(crate::linux_abi::EOVERFLOW);
                };
                match self.write_guest_u32(pid, arg, avail) {
                    Ok(()) => 0,
                    Err(e) => neg_errno(e),
                }
            }
            TCGETS => {
                let Some(OpenFileKind::Stdio { termios, .. } | OpenFileKind::DevTty { termios, .. }) =
                    self.open_files.get(&desc_id).map(|d| &d.kind)
                else {
                    return neg_errno(ENOTTY);
                };
                let termios = *termios;
                match self.write_guest_bytes(pid, arg, &termios.to_le_bytes()) {
                    Ok(()) => 0,
                    Err(e) => neg_errno(e),
                }
            }
            TCSETS | TCSETSW | TCSETSF => {
                let mut raw = [0u8; 36];
                if let Err(e) = self.read_guest_bytes(pid, arg, &mut raw) {
                    return neg_errno(e);
                }
                let updated = LinuxTermios::from_le_bytes(&raw);
                if let Some(
                    OpenFileKind::Stdio { termios, .. } | OpenFileKind::DevTty { termios, .. },
                ) = self.open_files.get_mut(&desc_id).map(|d| &mut d.kind)
                {
                    *termios = updated;
                    0
                } else {
                    neg_errno(ENOTTY)
                }
            }
            TIOCGWINSZ => {
                let Some(OpenFileKind::Stdio { winsize, .. } | OpenFileKind::DevTty { winsize, .. }) =
                    self.open_files.get(&desc_id).map(|d| &d.kind)
                else {
                    return neg_errno(ENOTTY);
                };
                let ws = *winsize;
                match self.write_guest_bytes(pid, arg, &ws.to_le_bytes()) {
                    Ok(()) => 0,
                    Err(e) => neg_errno(e),
                }
            }
            TIOCSWINSZ => {
                let mut raw = [0u8; 8];
                if let Err(e) = self.read_guest_bytes(pid, arg, &mut raw) {
                    return neg_errno(e);
                }
                let updated = LinuxWinsize::from_le_bytes(&raw);
                if let Some(
                    OpenFileKind::Stdio { winsize, .. } | OpenFileKind::DevTty { winsize, .. },
                ) = self.open_files.get_mut(&desc_id).map(|d| &mut d.kind)
                {
                    *winsize = updated;
                    0
                } else {
                    neg_errno(ENOTTY)
                }
            }
            TIOCGPGRP => {
                let Some(pgid) = self.processes.get(&pid).map(|p| p.pgid) else {
                    return neg_errno(ESRCH);
                };
                match self.write_guest_u32(pid, arg, pgid) {
                    Ok(()) => 0,
                    Err(e) => neg_errno(e),
                }
            }
            TIOCSPGRP => neg_errno(crate::linux_abi::EOPNOTSUPP),
            _ => neg_errno(ENOTTY),
        }
    }

    fn sys_truncate(&mut self, pid: u32, path_va: u64, len: u64) -> u64 {
        let raw = match self.read_guest_cstr(pid, path_va) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let Some(cwd) = self.processes.get(&pid).map(|p| p.cwd.as_str()) else {
            return neg_errno(ESRCH);
        };
        let resolved = match self.vfs.resolve_path(cwd, raw.as_str(), true) {
            Ok(p) => p,
            Err(e) => return neg_errno(e),
        };
        let Ok(new_len) = usize::try_from(len) else {
            return neg_errno(EINVAL);
        };
        match self.vfs.truncate_file(resolved.as_str(), new_len, self.virtual_ns) {
            Ok(()) => 0,
            Err(e) => neg_errno(e),
        }
    }

    fn sys_ftruncate(&mut self, pid: u32, fd: i32, len: u64) -> u64 {
        let Ok(new_len) = usize::try_from(len) else {
            return neg_errno(EINVAL);
        };
        let Some(desc_id) = self.lookup_desc_id(pid, fd) else {
            return neg_errno(EBADF);
        };
        let Some(desc) = self.open_files.get_mut(&desc_id) else {
            return neg_errno(EBADF);
        };
        if let OpenFileKind::RegularFile { path, .. } = &desc.kind {
            if !matches!(desc.flags & O_ACCMODE, O_WRONLY | O_RDWR) {
                return neg_errno(EINVAL);
            }
            match self.vfs.truncate_file(path.as_str(), new_len, self.virtual_ns) {
                Ok(()) => 0,
                Err(e) => neg_errno(e),
            }
        } else if let OpenFileKind::MemFd { data, .. } = &mut desc.kind {
            if new_len > CowVfs::MAX_FILE_BYTES {
                return neg_errno(crate::linux_abi::EFBIG);
            }
            if data.resize(new_len, 0).is_err() { neg_errno(ENOMEM) } else { 0 }
        } else {
            neg_errno(EINVAL)
        }
    }

    fn sys_fchmod(&mut self, pid: u32, fd: i32, mode: u32) -> u64 {
        let Some(desc_id) = self.lookup_desc_id(pid, fd) else {
            return neg_errno(EBADF);
        };
        let Some(OpenFileKind::RegularFile { path, .. } | OpenFileKind::Directory { path, .. }) =
            self.open_files.get(&desc_id).map(|d| &d.kind)
        else {
            return neg_errno(crate::linux_abi::EOPNOTSUPP);
        };
        match self.vfs.chmod(path.as_str(), mode) {
            Ok(()) => 0,
            Err(e) => neg_errno(e),
        }
    }

    fn sys_fchmodat(&mut self, pid: u32, dirfd: i32, path_va: u64, mode: u32) -> u64 {
        let raw = match self.read_guest_cstr(pid, path_va) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let base = match self.dir_for_path(pid, dirfd, raw.as_str()) {
            Ok(value) => value,
            Err(e) => return neg_errno(e),
        };
        let resolved = match self.vfs.resolve_path(base.as_str(), raw.as_str(), true) {
            Ok(p) => p,
            Err(e) => return neg_errno(e),
        };
        match self.vfs.chmod(resolved.as_str(), mode) {
            Ok(()) => 0,
            Err(e) => neg_errno(e),
        }
    }

    fn sys_statfs(&mut self, pid: u32, buf_va: u64) -> u64 {
        // struct statfs on 64-bit Linux: 120 bytes (f_type=TMPFS_MAGIC 0x01021994, f_bsize=4096)
        let mut buf = [0u8; 120];
        let words = [0x0102_1994u64, 4096, 1_048_576, 524_288, 524_288, 0, 0, 0, 255];
        for (dst, word) in buf.chunks_exact_mut(8).zip(words) {
            dst.copy_from_slice(&word.to_le_bytes());
        }
        match self.write_guest_bytes(pid, buf_va, &buf) {
            Ok(()) => 0,
            Err(e) => neg_errno(e),
        }
    }

    fn sys_copy_fd_range(&mut self, pid: u32, out_fd: i32, in_fd: i32, count: u64) -> u64 using alloc: Alloc<'_> {
        let Ok(want) = usize::try_from(count) else {
            return neg_errno(EINVAL);
        };
        let Some(in_desc_id) = self.lookup_desc_id(pid, in_fd) else {
            return neg_errno(EBADF);
        };
        let Some(out_desc_id) = self.lookup_desc_id(pid, out_fd) else {
            return neg_errno(EBADF);
        };
        let Some(input) = self.open_files.get(&in_desc_id) else {
            return neg_errno(EBADF);
        };
        let Some(output) = self.open_files.get(&out_desc_id) else {
            return neg_errno(EBADF);
        };
        if (input.flags | output.flags) & crate::linux_abi::O_PATH != 0
            || !matches!(input.flags & O_ACCMODE, O_RDONLY | O_RDWR)
            || !matches!(output.flags & O_ACCMODE, O_WRONLY | O_RDWR)
        {
            return neg_errno(EBADF);
        }
        let OpenFileKind::RegularFile { path: in_path, offset: in_off } = &input.kind else {
            return neg_errno(EINVAL);
        };
        let OpenFileKind::RegularFile { path: out_path, offset: out_off } = &output.kind else {
            return neg_errno(EINVAL);
        };
        if output.flags & O_APPEND != 0 || in_desc_id == out_desc_id {
            return neg_errno(EINVAL);
        }
        let Some(entry) = self.vfs.lookup_raw(in_path.as_str()) else {
            return neg_errno(ENOENT);
        };
        let Ok(start) = usize::try_from(*in_off) else {
            return 0;
        };
        let Some(tail) = entry.bytes.as_slice().get(start..) else {
            return 0;
        };
        let take = tail.len().min(want).min(1024 * 1024);
        if take == 0 {
            return 0;
        }
        let Ok(dst_off) = usize::try_from(*out_off) else {
            return neg_errno(crate::linux_abi::EFBIG);
        };
        let Some(dst_end) = dst_off.checked_add(take) else {
            return neg_errno(crate::linux_abi::EFBIG);
        };
        let Some(src_end) = start.checked_add(take) else {
            return neg_errno(crate::linux_abi::EOVERFLOW);
        };
        if in_path.as_str() == out_path.as_str() && start < dst_end && dst_off < src_end {
            return neg_errno(EINVAL);
        }
        let Some(src) = tail.get(..take) else {
            return neg_errno(EINVAL);
        };
        let chunk = GuardedVec::from_slice(src);
        let written = match self.vfs.pwrite_file(out_path.as_str(), dst_off, chunk.as_slice(), self.virtual_ns) {
            Ok(n) => n,
            Err(e) => return neg_errno(e),
        };
        let Ok(amount) = u64::try_from(written) else {
            return neg_errno(crate::linux_abi::EOVERFLOW);
        };
        for id in [in_desc_id, out_desc_id] {
            let Some(OpenFileKind::RegularFile { offset, .. }) =
                self.open_files.get_mut(&id).map(|d| &mut d.kind)
            else {
                return neg_errno(EBADF);
            };
            let Some(next) = offset.checked_add(amount) else {
                return neg_errno(crate::linux_abi::EOVERFLOW);
            };
            *offset = next;
        }
        amount
    }

    fn sys_memfd_create(&mut self, pid: u32, name_va: u64, flags: u32) -> u64 using alloc: Alloc<'a> {
        const MFD_CLOEXEC: u32 = 1;
        if flags & !MFD_CLOEXEC != 0 {
            return neg_errno(EINVAL);
        }
        if self.next_desc_id == u64::MAX {
            return neg_errno(EMFILE);
        }
        let name = match self.read_guest_cstr(pid, name_va) {
            Ok(name) => name,
            Err(e) => return neg_errno(e),
        };
        if name.as_str().len() > 249 {
            return neg_errno(EINVAL);
        }
        let desc_id = self.alloc_open_file(
            OpenFileKind::MemFd { name, data: GuardedVec::new(), offset: 0 },
            O_RDWR,
        );
        let cloexec = (flags & MFD_CLOEXEC) != 0;
        match self.install_fd(pid, desc_id, cloexec) {
            Ok(fd) => i64_to_u64(i64::from(fd)),
            Err(e) => neg_errno(e),
        }
    }

    // -----------------------------------------------------------------------
    // Virtual Memory Syscalls (V8-Ready)
    // -----------------------------------------------------------------------

    fn sys_mmap(
        &mut self,
        pid: u32,
        addr_hint: u64,
        len: u64,
        prot: u32,
        flags: u32,
        fd: i32,
        offset: u64,
    ) -> u64 {
        if len == 0 || (offset & (LINUX_PAGE_SIZE - 1)) != 0 {
            return neg_errno(EINVAL);
        }
        if flags & MAP_ANONYMOUS != 0 {
            let Some(p) = self.processes.get_mut(&pid) else {
                return neg_errno(ESRCH);
            };
            return match ARc::make_mut(&mut p.addr_space).map_region(addr_hint, len, prot, flags, "[anon]") {
                Ok(va) => va,
                Err(e) => neg_errno(e),
            };
        }
        let Some(desc_id) = self.lookup_desc_id(pid, fd) else {
            return neg_errno(EBADF);
        };
        let Some(desc) = self.open_files.get(&desc_id) else {
            return neg_errno(EBADF);
        };
        if desc.flags & crate::linux_abi::O_PATH != 0 {
            return neg_errno(EBADF);
        }
        if !matches!(desc.flags & O_ACCMODE, O_RDONLY | O_RDWR) {
            return neg_errno(EACCES);
        }
        let (label, bytes) = if let OpenFileKind::RegularFile { path, .. } = &desc.kind {
            let Some(entry) = self.vfs.lookup_raw(path.as_str()) else {
                return neg_errno(EBADF);
            };
            (path.as_str(), entry.bytes.as_slice())
        } else if let OpenFileKind::MemFd { name, data, .. } = &desc.kind {
            (name.as_str(), data.as_slice())
        } else {
            return neg_errno(EBADF);
        };
        let Some(aligned) = page_align_up(len, LINUX_PAGE_SIZE) else {
            return neg_errno(ENOMEM);
        };
        let Some(end) = offset.checked_add(aligned) else {
            return neg_errno(crate::linux_abi::EOVERFLOW);
        };
        let (Ok(start), Ok(limit)) = (usize::try_from(offset), usize::try_from(end)) else {
            return neg_errno(crate::linux_abi::EOVERFLOW);
        };
        // The final partial file page is zero-padded. Whole pages past EOF
        // would require SIGBUS on access, which anonymous lazy faults cannot model.
        let Ok(file_len) = u64::try_from(bytes.len()) else {
            return neg_errno(crate::linux_abi::EOVERFLOW);
        };
        let Some(file_end) = page_align_up(file_len, LINUX_PAGE_SIZE) else {
            return neg_errno(crate::linux_abi::EOVERFLOW);
        };
        if end > file_end {
            return neg_errno(crate::linux_abi::EOPNOTSUPP);
        }
        let Some(data) = bytes.get(start..limit.min(bytes.len())) else {
            return neg_errno(EINVAL);
        };
        let Some(proc_rec) = self.processes.get_mut(&pid) else {
            return neg_errno(ESRCH);
        };
        // A failed page allocation must not destroy the old MAP_FIXED mapping.
        let mut space = (*proc_rec.addr_space).clone();
        let mapped_va = match space.map_region(addr_hint, len, prot, flags, label) {
            Ok(va) => va,
            Err(e) => return neg_errno(e),
        };
        if let Err(e) = space.write_bytes(mapped_va, data, false) {
            return neg_errno(e);
        }
        proc_rec.addr_space = ARc::new_in(space, self.alloc);
        mapped_va
    }

    fn sys_madvise(&mut self, pid: u32, addr: u64, len: u64, advice: u32) -> u64 {
        if (addr & (LINUX_PAGE_SIZE - 1)) != 0 {
            return neg_errno(EINVAL);
        }
        if advice == crate::linux_abi::MADV_DONTFORK {
            return neg_errno(crate::linux_abi::EOPNOTSUPP);
        }
        let valid_advice = matches!(
            advice,
            MADV_NORMAL
                | MADV_RANDOM
                | MADV_SEQUENTIAL
                | MADV_WILLNEED
                | MADV_DONTNEED
                | MADV_FREE
                | MADV_HUGEPAGE
                | MADV_NOHUGEPAGE
                | MADV_DONTDUMP
        );
        if !valid_advice {
            return neg_errno(EINVAL);
        }
        if len == 0 {
            return 0;
        }
        let Some(aligned) = page_align_up(len, LINUX_PAGE_SIZE) else {
            return neg_errno(EINVAL);
        };
        let Some(end) = addr.checked_add(aligned) else {
            return neg_errno(EINVAL);
        };
        let Some(p) = self.processes.get_mut(&pid) else {
            return neg_errno(ENOMEM);
        };
        if !p.addr_space.is_range_fully_mapped(addr, end) {
            return neg_errno(ENOMEM);
        }
        if advice == MADV_DONTNEED || advice == MADV_FREE {
            // File-backed pages cannot be faulted back from their backing file.
            if p.addr_space.vmas.iter().any(|v| v.start < end && addr < v.end && v.flags & MAP_ANONYMOUS == 0) {
                return neg_errno(crate::linux_abi::EOPNOTSUPP);
            }
            ARc::make_mut(&mut p.addr_space).drop_pages_in_range(addr, end);
        }
        0
    }

    fn sys_mremap(
        &mut self,
        pid: u32,
        old_addr: u64,
        old_size: u64,
        new_size: u64,
        flags: u32,
        _new_addr: u64,
    ) -> u64 {
        const MREMAP_MAYMOVE: u32 = 1;
        if flags & !MREMAP_MAYMOVE != 0 || old_size == 0 || new_size == 0
            || (old_addr & (LINUX_PAGE_SIZE - 1)) != 0
        {
            return neg_errno(EINVAL);
        }
        let Some(old_len) = page_align_up(old_size, LINUX_PAGE_SIZE) else {
            return neg_errno(EINVAL);
        };
        let Some(new_len) = page_align_up(new_size, LINUX_PAGE_SIZE) else {
            return neg_errno(ENOMEM);
        };
        let Some(old_end) = old_addr.checked_add(old_len) else {
            return neg_errno(EINVAL);
        };
        let Some(p) = self.processes.get_mut(&pid) else {
            return neg_errno(ESRCH);
        };
        let Some(vma) = p.addr_space.find_vma(old_addr) else {
            return neg_errno(EFAULT);
        };
        if old_end > vma.end {
            return neg_errno(EFAULT);
        }
        if old_len == new_len {
            return old_addr;
        }
        if new_len < old_len {
            let Some(tail) = old_addr.checked_add(new_len) else {
                return neg_errno(EFAULT);
            };
            let Some(drop_len) = old_end.checked_sub(tail) else {
                return neg_errno(EFAULT);
            };
            return match ARc::make_mut(&mut p.addr_space).unmap_region(tail, drop_len) {
                Ok(()) => old_addr,
                Err(e) => neg_errno(e),
            };
        }
        if vma.flags & MAP_ANONYMOUS == 0 {
            return neg_errno(crate::linux_abi::EOPNOTSUPP);
        }
        let mut staged = (*p.addr_space).clone();
        if let Err(e) = staged.unmap_region(old_addr, old_len) {
            return neg_errno(e);
        }
        let map_flags = vma.flags & !(crate::linux_abi::MAP_FIXED | MAP_FIXED_NOREPLACE);
        let new_va = match staged.map_region(
            old_addr, new_len, vma.prot, map_flags | MAP_FIXED_NOREPLACE, vma.label.as_str(),
        ) {
            Ok(addr) => addr,
            Err(EEXIST | ENOMEM) if flags & MREMAP_MAYMOVE != 0 => {
                match staged.map_region(0, new_len, vma.prot, map_flags, vma.label.as_str()) {
                    Ok(addr) => addr,
                    Err(e) => return neg_errno(e),
                }
            }
            Err(EEXIST) => return neg_errno(ENOMEM),
            Err(e) => return neg_errno(e),
        };
        // Rekey only resident pages. Holes stay lazy, even for multi-GB PROT_NONE reservations.
        let first = old_addr / LINUX_PAGE_SIZE;
        let limit = old_end / LINUX_PAGE_SIZE;
        let target = new_va / LINUX_PAGE_SIZE;
        for (&page, frame) in p.addr_space.pages.as_map().iter().filter(|(page, _)| (first..limit).contains(*page)) {
            let Some(dest) = page.checked_sub(first).and_then(|n| target.checked_add(n)) else {
                return neg_errno(EFAULT);
            };
            if let Err(e) = staged.pages.insert(dest, frame.clone()) {
                return neg_errno(e);
            }
        }
        p.addr_space = ARc::new_in(staged, self.alloc);
        new_va
    }

    // -----------------------------------------------------------------------
    // Process, Thread, Execve, Wait4 & Futex Syscalls
    // -----------------------------------------------------------------------

    fn sys_clone(
        &mut self,
        tid: u32,
        pid: u32,
        flags: u64,
        stack: u64,
        parent_tid_va: u64,
        tls: u64,
        child_tid_va: u64,
    ) -> SentryEffect<'a> {
        self.spawn_cloned_task(tid, pid, flags, stack, parent_tid_va, tls, child_tid_va)
    }

    fn sys_clone3(&mut self, tid: u32, pid: u32, args_va: u64, size: u64) -> SentryEffect<'a> using alloc: Alloc<'_> {
        let Ok(sz) = usize::try_from(size) else {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        };
        if sz < 64 || sz > 256 {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        }
        let Ok(mut raw) = GuardedVec::from_elem(0u8, sz) else {
            return self.resume_with_x0(tid, neg_errno(ENOMEM));
        };
        if let Err(e) = self.read_guest_bytes(pid, args_va, raw.as_mut_slice()) {
            return self.resume_with_x0(tid, neg_errno(e));
        }
        let Some(ca) = LinuxCloneArgs::from_le_bytes(raw.as_slice()) else {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        };
        if (ca.stack == 0) != (ca.stack_size == 0)
            || ca.flags & 0xff != 0 || ca.exit_signal > 0xff
            || ca.set_tid_size != 0 || ca.cgroup != 0 || ca.pidfd != 0
        {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        }
        let Some(child_sp) = ca.stack.checked_add(ca.stack_size) else {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        };
        self.spawn_cloned_task(tid, pid, ca.flags | ca.exit_signal, child_sp, ca.parent_tid, ca.tls, ca.child_tid)
    }

    fn spawn_cloned_task(
        &mut self,
        parent_tid: u32,
        parent_pid: u32,
        flags: u64,
        child_stack: u64,
        parent_tid_va: u64,
        tls: u64,
        child_tid_va: u64,
    ) -> SentryEffect<'a> {
        use crate::linux_abi::{CLONE_FS, CLONE_SIGHAND, SIGCHLD};
        let is_thread = flags & CLONE_THREAD != 0;
        let exit_signal = flags & 0xff;
        let supported = CLONE_FILES | CLONE_SETTLS | CLONE_CHILD_CLEARTID
            | CLONE_PARENT_SETTID | CLONE_CHILD_SETTID
            | if is_thread { CLONE_THREAD | CLONE_VM | CLONE_FS | CLONE_SIGHAND } else { CLONE_VFORK | 0xff };
        // Separate process records use copy-on-write. They cannot promise a
        // shared address space, cwd, or signal dispositions across processes.
        if flags & !supported != 0 || (is_thread && flags & CLONE_VM == 0)
            || (exit_signal != 0 && exit_signal != u64::from(SIGCHLD))
            || child_stack > crate::elf64::LINUX_USER_END
        {
            return self.resume_with_x0(parent_tid, neg_errno(EINVAL));
        }
        if self.threads.len() >= MAX_THREADS
            || (!is_thread && self.processes.len() >= MAX_PROCESSES)
        {
            return self.resume_with_x0(parent_tid, neg_errno(ENOMEM));
        }
        let Ok(wait_pid) = i32::try_from(self.next_pid) else {
            return self.resume_with_x0(parent_tid, neg_errno(EAGAIN));
        };
        if flags & CLONE_FILES == 0 && self.next_fd_table == u64::MAX {
            return self.resume_with_x0(parent_tid, neg_errno(EMFILE));
        }
        let Some(parent_thread) = self.threads.get(&parent_tid).cloned() else {
            return self.resume_with_x0(parent_tid, neg_errno(ESRCH));
        };
        let Some(parent_proc) = self.processes.get_mut(&parent_pid) else {
            return self.resume_with_x0(parent_tid, neg_errno(ESRCH));
        };

        let Some(parent_table) = parent_thread.fd_table else {
            return self.resume_with_x0(parent_tid, neg_errno(ESRCH));
        };
        let Some(table) = self.fd_tables.get_mut(&parent_table) else {
            return self.resume_with_x0(parent_tid, neg_errno(EBADF));
        };
        // Stage both TID stores before publishing a PID, taking a table
        // reference or changing guest memory. A failed clone leaves no child.
        let mut child_space = parent_proc.addr_space.clone();
        if flags & CLONE_CHILD_SETTID != 0 {
            if let Err(e) = ARc::make_mut(&mut child_space).write_u32(child_tid_va, self.next_pid) {
                return self.resume_with_x0(parent_tid, neg_errno(e));
            }
        }
        let mut parent_space = parent_proc.addr_space.clone();
        if flags & CLONE_PARENT_SETTID != 0 {
            let space = if is_thread { &mut child_space } else { &mut parent_space };
            if let Err(e) = ARc::make_mut(space).write_u32(parent_tid_va, self.next_pid) {
                return self.resume_with_x0(parent_tid, neg_errno(e));
            }
        }
        // CLONE_THREAD chooses a thread group independently of CLONE_FILES.
        let copied_fds = if flags & CLONE_FILES != 0 {
            let Some(owners) = table.owners.checked_add(1) else {
                return self.resume_with_x0(parent_tid, neg_errno(EMFILE));
            };
            table.owners = owners;
            None
        } else {
            Some(table.fds.clone())
        };
        let pending_pid = self.next_pid;
        let child_pid = if is_thread {
            parent_proc.addr_space = child_space;
            parent_pid
        } else {
            parent_proc.addr_space = parent_space;
            let child_proc = ProcessRec {
                pid: pending_pid,
                ppid: parent_pid,
                pgid: parent_proc.pgid,
                sid: parent_proc.sid,
                umask: parent_proc.umask,
                cwd: parent_proc.cwd.clone(),
                exec_path: parent_proc.exec_path.clone(),
                argv: parent_proc.argv.clone(),
                addr_space: child_space,
                sig_actions: parent_proc.sig_actions,
                exit_status: None,
                exit_signal: None,
                vfork_parent_tid: if (flags & CLONE_VFORK) != 0 { Some(parent_tid) } else { None },
            };
            self.processes.insert(pending_pid, child_proc);
            pending_pid
        };
        let child_table = match copied_fds {
            Some(fds) => self.install_copied_table(fds),
            None => parent_table,
        };
        let new_tid = self.alloc_pid();

        let mut child_regs = parent_thread.regs;
        child_regs.set_x0(0);
        if child_stack != 0 {
            child_regs.sp = child_stack;
        }
        if (flags & CLONE_SETTLS) != 0 {
            child_regs.tpidr_el0 = tls;
        }

        let clear_tid = if (flags & CLONE_CHILD_CLEARTID) != 0 { child_tid_va } else { 0 };
        self.threads.insert(
            new_tid,
            ThreadStateRec {
                tid: new_tid,
                pid: child_pid,
                fd_table: Some(child_table),
                regs: child_regs,
                state: ThreadState::Runnable,
                clear_child_tid: clear_tid,
                robust_list_head: 0,
                robust_list_len: 0,
                sig_mask: parent_thread.sig_mask,
                pending_signals: 0,
                alt_stack_sp: if is_thread { 0 } else { parent_thread.alt_stack_sp },
                alt_stack_size: if is_thread { 0 } else { parent_thread.alt_stack_size },
                alt_stack_flags: if is_thread { 2 } else { parent_thread.alt_stack_flags },
                pdeathsig: 0,
                name: parent_thread.name,
                signal_frames: if is_thread { GuardedVec::new_in(self.alloc) } else { parent_thread.signal_frames },
                socket_change: None,
            },
        );

        if (flags & CLONE_VFORK) != 0 {
            // Pause parent until child calls execve or exit, switch directly to child.
            if let Some(pt) = self.threads.get_mut(&parent_tid) {
                pt.regs.set_x0(u64::from(new_tid));
                pt.state = ThreadState::WaitChild { target_pid: wait_pid, status_ptr: 0, options: 0 };
            }
            self.active_tid = new_tid;
            return SentryEffect::SwitchThread {
                from_tid: parent_tid,
                to_tid: new_tid,
                regs: child_regs,
            };
        }

        self.resume_with_x0(parent_tid, u64::from(new_tid))
    }

    fn sys_execve(
        &mut self,
        tid: u32,
        pid: u32,
        dirfd: i32,
        path_va: u64,
        argv_va: u64,
        envp_va: u64,
    ) -> SentryEffect<'a> using alloc: Alloc<'a> {
        let raw_path = match self.read_guest_cstr(pid, path_va) {
            Ok(p) => p,
            Err(e) => return self.resume_with_x0(tid, neg_errno(e)),
        };
        if raw_path.as_str().is_empty() {
            return self.resume_with_x0(tid, neg_errno(ENOENT));
        }
        let base_fd = if raw_path.as_str().starts_with('/') { crate::linux_abi::AT_FDCWD } else { dirfd };
        let base_dir = match self.dir_for_at(pid, base_fd) {
            Ok(d) => d,
            Err(e) => return self.resume_with_x0(tid, neg_errno(e)),
        };
        let resolved = match self.vfs.resolve_path(base_dir.as_str(), raw_path.as_str(), true) {
            Ok(p) => p,
            Err(e) => return self.resume_with_x0(tid, neg_errno(e)),
        };

        let argv_owned = match self.read_cstr_array(pid, argv_va) {
            Ok(v) => v,
            Err(e) => return self.resume_with_x0(tid, neg_errno(e)),
        };
        let envp_owned = match self.read_cstr_array(pid, envp_va) {
            Ok(v) => v,
            Err(e) => return self.resume_with_x0(tid, neg_errno(e)),
        };

        let Some(entry) = self.vfs.lookup_raw(resolved.as_str()) else {
            if let Err(e) = self.read_log.record_miss(resolved.as_str()) {
                return self.resume_with_x0(tid, neg_errno(e.to_u16()));
            }
            return self.resume_with_x0(tid, neg_errno(ENOENT));
        };
        if entry.kind != VfsEntryKind::File || entry.mode & 0o111 == 0 {
            return self.resume_with_x0(tid, neg_errno(EACCES));
        }

        // Handle `#!` shebang scripts (e.g. `#!/bin/sh`) transparently!
        let (final_path, final_elf, final_argv) = if entry.bytes.as_slice().starts_with(b"#!") {
            if let Err(e) = self.read_log.record_read(resolved.as_str(), file_digest(entry.bytes.as_slice())) {
                return self.resume_with_x0(tid, neg_errno(e.to_u16()));
            }
            let line_end = entry
                .bytes
                .as_slice()
                .iter()
                .position(|&b| b == b'\n')
                .unwrap_or(entry.bytes.len());
            let Some(line) = entry.bytes.as_slice().get(2..line_end) else {
                return self.resume_with_x0(tid, neg_errno(ENOEXEC));
            };
            if line.len() > MAX_PATH_LEN || line.contains(&0) {
                return self.resume_with_x0(tid, neg_errno(ENOEXEC));
            }
            let Ok(shebang) = core::str::from_utf8(line) else {
                return self.resume_with_x0(tid, neg_errno(ENOEXEC));
            };
            let trimmed = shebang.trim();
            let mut parts = trimmed.splitn(2, char::is_whitespace);
            let Some(interp) = parts.next().filter(|s| !s.is_empty()) else {
                return self.resume_with_x0(tid, neg_errno(ENOEXEC));
            };
            let opt_arg = parts.next().map(str::trim).filter(|s| !s.is_empty());
            let Some(cwd) = self.processes.get(&pid).map(|p| p.cwd.as_str()) else {
                return self.resume_with_x0(tid, neg_errno(ESRCH));
            };
            let interp_path = match self.vfs.resolve_path(cwd, interp, true) {
                Ok(path) => path,
                Err(e) => return self.resume_with_x0(tid, neg_errno(e)),
            };
            let Some(interp_entry) = self.vfs.lookup_raw(interp_path.as_str()) else {
                if let Err(e) = self.read_log.record_miss(interp_path.as_str()) {
                    return self.resume_with_x0(tid, neg_errno(e.to_u16()));
                }
                return self.resume_with_x0(tid, neg_errno(ENOENT));
            };
            if interp_entry.kind != VfsEntryKind::File || interp_entry.mode & 0o111 == 0 {
                return self.resume_with_x0(tid, neg_errno(EACCES));
            }
            let mut new_argv = GuardedVec::new();
            new_argv.push(GuardedString::from_str(interp));
            if let Some(arg) = opt_arg {
                new_argv.push(GuardedString::from_str(arg));
            }
            new_argv.push(resolved);
            for arg in argv_owned.into_iter().skip(1) {
                new_argv.push(arg);
            }
            (interp_path, interp_entry.bytes.as_slice(), new_argv)
        } else {
            (resolved, entry.bytes.as_slice(), argv_owned)
        };

        if let Err(e) = self.read_log.record_read(final_path.as_str(), file_digest(final_elf)) {
            return self.resume_with_x0(tid, neg_errno(e.to_u16()));
        }

        let probe = match crate::elf64::load_elf64(
            final_elf,
            crate::elf64::DEFAULT_PIE_BASE,
            LINUX_PAGE_SIZE,
        ) {
            Ok(img) => img,
            Err(error) => return self.resume_with_x0(tid, neg_errno(exec_errno(error))),
        };
        let interp_bytes = match &probe.interp_path {
            Some(path) => {
                let resolved_interp = match self.vfs.resolve_path("/", path.as_str(), true) {
                    Ok(p) => p,
                    Err(e) => return self.resume_with_x0(tid, neg_errno(e)),
                };
                match self.vfs.lookup_raw(resolved_interp.as_str()) {
                    Some(e) => {
                        if e.kind != VfsEntryKind::File || e.mode & 0o111 == 0 {
                            return self.resume_with_x0(tid, neg_errno(EACCES));
                        }
                        let digest = file_digest(e.bytes.as_slice());
                        if let Err(error) = self.read_log.record_read(resolved_interp.as_str(), digest) {
                            return self.resume_with_x0(tid, neg_errno(error.to_u16()));
                        }
                        Some(e.bytes.as_slice())
                    }
                    None => {
                        if let Err(e) = self.read_log.record_miss(resolved_interp.as_str()) {
                            return self.resume_with_x0(tid, neg_errno(e.to_u16()));
                        }
                        return self.resume_with_x0(tid, neg_errno(ENOENT));
                    }
                }
            }
            None => None,
        };

        drop(probe);
        if final_argv.len() > MAX_EXEC_ARGS || envp_owned.len() > MAX_EXEC_ARGS {
            return self.resume_with_x0(tid, neg_errno(ENOSPC));
        }
        let Ok(mut argv_refs) = GuardedVec::with_capacity(final_argv.len()) else {
            return self.resume_with_x0(tid, neg_errno(ENOMEM));
        };
        for a in final_argv.iter() {
            argv_refs.push(a.as_str());
        }
        let Ok(mut envp_refs) = GuardedVec::with_capacity(envp_owned.len()) else {
            return self.resume_with_x0(tid, neg_errno(ENOMEM));
        };
        for e in envp_owned.iter() {
            envp_refs.push(e.as_str());
        }
        let (random, next_counter) = match self.next_random_16() {
            Ok(state) => state,
            Err(e) => return self.resume_with_x0(tid, neg_errno(e)),
        };
        let image = match build_process_image(
            final_elf,
            interp_bytes,
            final_path.as_str(),
            argv_refs.as_slice(),
            envp_refs.as_slice(),
            random,
            u64::from(GUEST_UID),
            u64::from(GUEST_GID),
        ) {
            Ok(img) => img,
            Err(error) => return self.resume_with_x0(tid, neg_errno(exec_errno(error))),
        };
        // Release the argument borrows before transferring ownership to the process.
        drop(argv_refs);
        drop(envp_refs);

        let Some(p) = self.processes.get_mut(&pid) else {
            return self.resume_with_x0(tid, neg_errno(ESRCH));
        };
        let mut new_space = GuestAddressSpace::new(self.alloc);
        new_space.max_resident_pages = p.addr_space.max_resident_pages;
        if let Err(e) = Self::install_process_image(&mut new_space, &image, final_path.as_str()) {
            return self.resume_with_x0(tid, neg_errno(e));
        }

        let Some(table_id) = self.threads.get(&tid).and_then(|task| task.fd_table) else {
            return self.resume_with_x0(tid, neg_errno(ESRCH));
        };
        let Some(table) = self.fd_tables.get_mut(&table_id) else {
            return self.resume_with_x0(tid, neg_errno(EBADF));
        };
        if table.owners > 1 && self.next_fd_table == u64::MAX {
            return self.resume_with_x0(tid, neg_errno(EMFILE));
        }
        // A successful exec replaces the thread group. A worker takes the leader's TID.
        let Some(mut survivor) = self.threads.remove(&tid) else {
            return SentryEffect::Fault { tid, signal: SIGSEGV, addr: 0, reason: "exec without thread" };
        };
        self.prng_counter = next_counter;
        p.addr_space = ARc::new_in(new_space, self.alloc);
        p.exec_path = final_path;
        p.argv = final_argv;
        for act in &mut p.sig_actions {
            if act.sa_handler != SIG_IGN {
                *act = LinuxSigAction::default();
            }
        }
        let vfork_parent = p.vfork_parent_tid.take();
        // A shared table keeps every old slot. Only the copied slots acquire
        // new references. For a private table release each removed slot once.
        if table.owners > 1 {
            table.owners -= 1;
            let mut fds = table.fds.clone();
            fds.retain(|_, slot| !slot.cloexec);
            survivor.fd_table = Some(self.install_copied_table(fds));
        } else {
            let mut closed = GuardedVec::new();
            table.fds.retain(|_, slot| {
                if slot.cloexec {
                    closed.push(slot.desc_id);
                }
                !slot.cloexec
            });
            for &desc_id in closed.iter() {
                self.dec_open_file_ref(desc_id);
            }
        }
        self.remove_threads(Some(pid));
        if let Some(pt) = vfork_parent {
            if let Some(parent_t) = self.threads.get_mut(&pt) {
                parent_t.state = ThreadState::Runnable;
            }
        }

        let regs = Aarch64Regs {
            x: [0u64; 31],
            sp: image.start_sp,
            pc: image.start_pc,
            pstate: 0,
            tpidr_el0: 0,
        };
        survivor.tid = pid;
        survivor.regs = regs;
        survivor.clear_child_tid = 0;
        survivor.robust_list_head = 0;
        survivor.robust_list_len = 0;
        survivor.alt_stack_sp = 0;
        survivor.alt_stack_size = 0;
        survivor.alt_stack_flags = 2; // SS_DISABLE
        survivor.signal_frames.clear();
        self.threads.insert(pid, survivor);
        self.active_tid = pid;
        if tid == pid {
            SentryEffect::Resume { tid, regs }
        } else {
            SentryEffect::SwitchThread { from_tid: tid, to_tid: pid, regs }
        }
    }

    fn sys_wait4(
        &mut self,
        tid: u32,
        pid: u32,
        target_pid: i32,
        status_ptr: u64,
        options: u32,
    ) -> SentryEffect<'a> {
        if options & !WNOHANG != 0 {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        }
        if let Some(result) = self.try_wait_child(pid, target_pid, status_ptr) {
            return self.resume_with_x0(tid, result);
        }
        if options & WNOHANG != 0 {
            return self.resume_with_x0(tid, 0);
        }
        if let Some(t) = self.threads.get_mut(&tid) {
            t.state = ThreadState::WaitChild { target_pid, status_ptr, options };
        }
        self.schedule_next_thread(tid)
    }

    // None means a matching child is still running. Both immediate and parked waits
    // consume the zombie only after the parent receives its status.
    fn try_wait_child(&mut self, pid: u32, target: i32, status_ptr: u64) -> Option<u64> {
        let Some(parent_group) = self.processes.get(&pid).map(|p| p.pgid) else {
            return Some(neg_errno(ESRCH));
        };
        let mut pending = false;
        let mut ready = None;
        for child in self.processes.values() {
            let matches_target = match target {
                -1 => true,
                0 => child.pgid == parent_group,
                group if group < -1 => child.pgid == group.unsigned_abs(),
                id => child.pid == id.unsigned_abs(),
            };
            if child.ppid == pid && matches_target {
                pending = true;
                if let Some(code) = child.exit_status {
                    let status = match child.exit_signal {
                        Some(sig) => sig & 0x7f,
                        None => (u32::from_le_bytes(code.to_le_bytes()) & 0xff) << 8,
                    };
                    ready = Some((child.pid, status));
                    break;
                }
            }
        }
        let Some((child_pid, status)) = ready else {
            return if pending { None } else { Some(neg_errno(ECHILD)) };
        };
        if status_ptr != 0 {
            if let Err(e) = self.write_guest_u32(pid, status_ptr, status) {
                return Some(neg_errno(e));
            }
        }
        if self.processes.remove(&child_pid).is_none() {
            return Some(neg_errno(ECHILD));
        }
        Some(u64::from(child_pid))
    }

    fn sys_exit(
        &mut self,
        tid: u32,
        pid: u32,
        exit_code: i32,
        whole_group: bool,
        signal: Option<u32>,
    ) -> SentryEffect<'a> {
        let from_tid = self.active_tid;
        let exit_code = exit_code & 0xff;
        let clear_addr = self.threads.get(&tid).map_or(0, |t| t.clear_child_tid);
        // Exit cannot return errno. An unmapped clear_child_tid must not
        // signal a successful store to a futex waiter.
        if clear_addr != 0 && self.write_guest_u32(pid, clear_addr, 0).is_ok() {
            let _ = self.wake_futex_waiters(pid, clear_addr, 1, FUTEX_BITSET_MATCH_ANY);
        }

        if whole_group {
            self.remove_threads(Some(pid));
        } else if tid == pid {
            // Keep a group leader addressable until the last worker exits.
            if let Some(t) = self.threads.get_mut(&tid) {
                t.state = ThreadState::Exited { code: exit_code };
                if let Some(id) = t.fd_table.take() {
                    self.release_fd_table(id);
                }
            }
        } else if let Some(id) = self.threads.remove(&tid).and_then(|t| t.fd_table) {
            self.release_fd_table(id);
        }
        let alive = self.threads.values().any(|t| {
            t.pid == pid && !matches!(t.state, ThreadState::Exited { .. })
        });
        if !alive {
            // Ordinary thread exits preserve the leader's status. Group exit
            // already removed the leader and supplies its own status.
            let exit_code = if let Some(ThreadState::Exited { code }) =
                self.threads.remove(&pid).map(|leader| leader.state)
            {
                code
            } else {
                exit_code
            };
            let Some(p) = self.processes.get_mut(&pid) else {
                return SentryEffect::Fault { tid, signal: SIGSEGV, addr: 0, reason: "exit without process" };
            };
            p.exit_status = Some(exit_code);
            p.exit_signal = signal;
            // Keep the wait record, not a full guest image for each zombie.
            p.addr_space = ARc::new_in(GuestAddressSpace::new(self.alloc), self.alloc);
            p.argv.clear();
            let ppid = p.ppid;
            let vfork_parent = p.vfork_parent_tid.take();
            if let Some(pt) = vfork_parent {
                if let Some(parent_t) = self.threads.get_mut(&pt) {
                    parent_t.state = ThreadState::Runnable;
                }
            }
            if pid == self.root_pid {
                self.remove_threads(None);
                self.processes.retain(|_, child| child.pid == pid);
                return SentryEffect::Exited { pid, exit_code, signal };
            }
            // Orphans belong to the virtual init process, which reaps immediately.
            self.processes.retain(|_, child| {
                if child.ppid == pid {
                    child.ppid = 1;
                    child.exit_status.is_none()
                } else {
                    true
                }
            });
            // Default SIGCHLD retains wait status unless SA_NOCLDWAIT is set.
            const SA_NOCLDWAIT: u64 = 2;
            let auto_reap = ppid == 1 || self.signal_action(ppid, crate::linux_abi::SIGCHLD)
                .is_some_and(|action| action.sa_handler == SIG_IGN || action.sa_flags & SA_NOCLDWAIT != 0);
            if auto_reap && self.processes.remove(&pid).is_none() {
                return SentryEffect::Fault { tid, signal: SIGSEGV, addr: 0, reason: "missing zombie" };
            }
            if ppid != 1 {
                self.wake_waiters_for_child(ppid);
            }
        }
        self.schedule_next_thread(from_tid)
    }

    fn wake_waiters_for_child(&mut self, parent_pid: u32) {
        // Re-evaluate every waiter in TID order. Only one can consume a given child.
        let mut after: Option<u32> = None;
        loop {
            let waiter = self.threads.iter().find_map(|(&id, t)| {
                if t.pid == parent_pid && after.map_or(true, |last| id > last) {
                    if let ThreadState::WaitChild { target_pid, status_ptr, .. } = t.state {
                        if self.processes.values().any(|p| p.vfork_parent_tid == Some(id)) {
                            return None;
                        }
                        return Some((id, target_pid, status_ptr));
                    }
                }
                None
            });
            let Some((tid, target, status_ptr)) = waiter else {
                break;
            };
            after = Some(tid);
            if let Some(result) = self.try_wait_child(parent_pid, target, status_ptr) {
                if let Some(t) = self.threads.get_mut(&tid) {
                    t.state = ThreadState::Runnable;
                    t.regs.set_x0(result);
                }
            }
        }
    }

    fn sys_futex(
        &mut self,
        tid: u32,
        pid: u32,
        uaddr: u64,
        op: u32,
        val: u32,
        val2_or_timeout: u64,
        uaddr2: u64,
        val3: u32,
    ) -> SentryEffect<'a> {
        let cmd = op & FUTEX_CMD_MASK;
        if uaddr % 4 != 0 || (matches!(cmd, FUTEX_REQUEUE | FUTEX_CMP_REQUEUE) && uaddr2 % 4 != 0) {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        }
        if op & crate::linux_abi::FUTEX_CLOCK_REALTIME != 0 && cmd != FUTEX_WAIT_BITSET {
            return self.resume_with_x0(tid, neg_errno(ENOSYS));
        }
        match cmd {
            FUTEX_WAIT | FUTEX_WAIT_BITSET => {
                let bitset = if cmd == FUTEX_WAIT_BITSET { val3 } else { FUTEX_BITSET_MATCH_ANY };
                if bitset == 0 {
                    return self.resume_with_x0(tid, neg_errno(EINVAL));
                }
                let cur = match self.read_guest_u32(pid, uaddr) {
                    Ok(v) => v,
                    Err(e) => return self.resume_with_x0(tid, neg_errno(e)),
                };
                if cur != val {
                    return self.resume_with_x0(tid, neg_errno(EAGAIN));
                }
                let deadline_ns = if val2_or_timeout != 0 {
                    let mut raw = [0u8; 16];
                    if let Err(e) = self.read_guest_bytes(pid, val2_or_timeout, &mut raw) {
                        return self.resume_with_x0(tid, neg_errno(e));
                    }
                    let Some(ns) = LinuxTimespec::from_le_bytes(&raw).to_total_ns() else {
                        return self.resume_with_x0(tid, neg_errno(EINVAL));
                    };
                    let deadline = if cmd == FUTEX_WAIT_BITSET {
                        ns
                    } else {
                        let Some(deadline) = self.virtual_ns.checked_add(ns) else {
                            return self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOVERFLOW));
                        };
                        deadline
                    };
                    if deadline <= self.virtual_ns {
                        return self.resume_with_x0(tid, neg_errno(ETIMEDOUT));
                    }
                    Some(deadline)
                } else {
                    None
                };
                if let Some(t) = self.threads.get_mut(&tid) {
                    t.state = ThreadState::FutexWait { uaddr, bitset, deadline_ns };
                }
                self.schedule_next_thread(tid)
            }
            FUTEX_WAKE | FUTEX_WAKE_BITSET => {
                let bitset = if cmd == FUTEX_WAKE_BITSET { val3 } else { FUTEX_BITSET_MATCH_ANY };
                if bitset == 0 {
                    return self.resume_with_x0(tid, neg_errno(EINVAL));
                }
                let woken = self.wake_futex_waiters(pid, uaddr, val, bitset);
                self.resume_with_x0(tid, u64::from(woken))
            }
            FUTEX_REQUEUE | FUTEX_CMP_REQUEUE => {
                if cmd == FUTEX_CMP_REQUEUE {
                    let cur = match self.read_guest_u32(pid, uaddr) {
                        Ok(v) => v,
                        Err(e) => return self.resume_with_x0(tid, neg_errno(e)),
                    };
                    if cur != val3 {
                        return self.resume_with_x0(tid, neg_errno(EAGAIN));
                    }
                }
                let woken = self.wake_futex_waiters(pid, uaddr, val, FUTEX_BITSET_MATCH_ANY);
                let max_requeue = low_u32(val2_or_timeout);
                let mut requeued = 0u32;
                for t in self.threads.values_mut() {
                    if requeued >= max_requeue {
                        break;
                    }
                    if t.pid == pid {
                        if let ThreadState::FutexWait { uaddr: ref mut wa, .. } = t.state {
                            if *wa == uaddr {
                                *wa = uaddr2;
                                requeued = requeued.strict_add(1);
                            }
                        }
                    }
                }
                self.resume_with_x0(tid, u64::from(woken).strict_add(u64::from(requeued)))
            }
            _ => self.resume_with_x0(tid, neg_errno(ENOSYS)),
        }
    }

    fn wake_futex_waiters(&mut self, pid: u32, uaddr: u64, max_wake: u32, bitset: u32) -> u32 {
        let mut woken = 0u32;
        for t in self.threads.values_mut() {
            if woken >= max_wake {
                break;
            }
            if t.pid != pid {
                continue;
            }
            if let ThreadState::FutexWait { uaddr: wa, bitset: wb, .. } = t.state {
                if wa == uaddr && (wb & bitset) != 0 {
                    t.state = ThreadState::Runnable;
                    t.regs.set_x0(0);
                    woken += 1;
                }
            }
        }
        woken
    }

    fn sys_prctl(&mut self, tid: u32, pid: u32, option: u32, arg2: u64) -> u64 {
        match option {
            PR_SET_NAME => {
                let mut name = [0u8; 16];
                for (offset, byte) in (0u64..15).zip(name.iter_mut()) {
                    let Some(addr) = arg2.checked_add(offset) else {
                        return neg_errno(EFAULT);
                    };
                    if let Err(e) = self.read_guest_bytes(pid, addr, core::slice::from_mut(byte)) {
                        return neg_errno(e);
                    }
                    if *byte == 0 {
                        break;
                    }
                }
                let Some(t) = self.threads.get_mut(&tid) else { return neg_errno(ESRCH) };
                t.name = name;
                0
            }
            PR_GET_NAME => {
                let Some(name) = self.threads.get(&tid).map(|t| t.name) else { return neg_errno(ESRCH) };
                match self.write_guest_bytes(pid, arg2, &name) {
                    Ok(()) => 0,
                    Err(e) => neg_errno(e),
                }
            }
            PR_SET_PDEATHSIG => {
                if arg2 > u64::from(u64::BITS) {
                    return neg_errno(EINVAL);
                }
                let Some(t) = self.threads.get_mut(&tid) else { return neg_errno(ESRCH) };
                t.pdeathsig = low_u32(arg2);
                0
            }
            PR_GET_PDEATHSIG => {
                let Some(sig) = self.threads.get(&tid).map(|t| t.pdeathsig) else { return neg_errno(ESRCH) };
                match self.write_guest_u32(pid, arg2, sig) {
                    Ok(()) => 0,
                    Err(e) => neg_errno(e),
                }
            }
            PR_GET_DUMPABLE | PR_GET_NO_NEW_PRIVS => 1,
            PR_SET_DUMPABLE | PR_SET_NO_NEW_PRIVS if arg2 == 1 => 0,
            PR_SET_VMA => neg_errno(crate::linux_abi::EOPNOTSUPP),
            _ => neg_errno(EINVAL),
        }
    }

    fn sys_prlimit64(&mut self, pid: u32, resource: u32, old_limit_va: u64) -> u64 {
        if resource >= 16 {
            return neg_errno(EINVAL);
        }
        if old_limit_va != 0 {
            let (cur, max): (u64, u64) = match resource {
                3 => (8 * 1024 * 1024, 64 * 1024 * 1024), // RLIMIT_STACK
                7 => {
                    let Ok(limit) = u64::try_from(MAX_FDS_PER_PROC) else {
                        return neg_errno(crate::linux_abi::EOVERFLOW);
                    };
                    (limit, limit)
                }
                _ => (u64::MAX, u64::MAX),
            };
            let mut out = [0u8; 16];
            put_field::<0, 16, 8>(&mut out, cur.to_le_bytes());
            put_field::<8, 16, 8>(&mut out, max.to_le_bytes());
            if let Err(e) = self.write_guest_bytes(pid, old_limit_va, &out) {
                return neg_errno(e);
            }
        }
        0
    }

    // -----------------------------------------------------------------------
    // Event Loop (Epoll, Poll, Select, EventFd, TimerFd) & Signals
    // -----------------------------------------------------------------------

    fn sys_epoll_create1(&mut self, pid: u32, flags: u32) -> u64 using alloc: Alloc<'a> {
        if flags & !O_CLOEXEC != 0 {
            return neg_errno(EINVAL);
        }
        if self.next_desc_id == u64::MAX {
            return neg_errno(EMFILE);
        }
        let desc_id = self.alloc_open_file(
            OpenFileKind::Epoll { interests: GuardedVec::new() },
            O_RDWR,
        );
        let cloexec = (flags & O_CLOEXEC) != 0;
        match self.install_fd(pid, desc_id, cloexec) {
            Ok(fd) => i64_to_u64(i64::from(fd)),
            Err(e) => neg_errno(e),
        }
    }

    fn sys_epoll_ctl(
        &mut self,
        pid: u32,
        epfd: i32,
        op: u32,
        target_fd: i32,
        event_va: u64,
    ) -> u64 {
        if epfd == target_fd {
            return neg_errno(EINVAL);
        }
        let Some(ep_desc_id) = self.lookup_desc_id(pid, epfd) else {
            return neg_errno(EBADF);
        };
        let Some(target) = self.lookup_desc_id(pid, target_fd) else {
            return neg_errno(EBADF);
        };
        if target == ep_desc_id {
            return neg_errno(EINVAL);
        }
        let ev = if op == EPOLL_CTL_DEL {
            LinuxEpollEvent::default()
        } else {
            let mut raw = [0u8; 16];
            if let Err(e) = self.read_guest_bytes(pid, event_va, &mut raw) {
                return neg_errno(e);
            }
            LinuxEpollEvent::from_le_bytes(&raw)
        };
        let Some(OpenFileKind::Epoll { interests }) = self.open_files.get(&ep_desc_id).map(|d| &d.kind) else {
            return neg_errno(EINVAL);
        };
        let pos = interests.iter().position(|i| i.fd == target_fd && i.desc_id == target);
        // The last close removes the description. Reclaim its slot lazily
        // instead of walking every epoll instance on each close. A surviving
        // dup keeps the original registration alive even after fd reuse.
        let vacant = if op == EPOLL_CTL_ADD && interests.len() >= MAX_EPOLL_INTERESTS {
            interests.iter().position(|i| !self.open_files.contains_key(&i.desc_id))
        } else {
            None
        };
        let Some(OpenFileKind::Epoll { interests }) = self.open_files.get_mut(&ep_desc_id).map(|d| &mut d.kind) else {
            return neg_errno(EINVAL);
        };
        let entry = EpollInterest {
            fd: target_fd,
            desc_id: target,
            delivered: 0,
            read_epoch: 0,
            write_epoch: 0,
            events: ev.events,
            data: ev.data,
            edge_triggered: (ev.events & EPOLLET) != 0,
            oneshot: (ev.events & EPOLLONESHOT) != 0,
            armed: true,
        };
        match op {
            EPOLL_CTL_ADD => {
                if pos.is_some() {
                    return neg_errno(EEXIST);
                }
                if let Some(idx) = vacant {
                    let Some(slot) = interests.as_mut_slice().get_mut(idx) else {
                        return neg_errno(EINVAL);
                    };
                    *slot = entry;
                } else if interests.len() < MAX_EPOLL_INTERESTS {
                    interests.push(entry);
                } else {
                    return neg_errno(ENOMEM);
                }
                0
            }
            EPOLL_CTL_MOD => {
                let Some(idx) = pos else {
                    return neg_errno(ENOENT);
                };
                let Some(slot) = interests.as_mut_slice().get_mut(idx) else {
                    return neg_errno(EINVAL);
                };
                *slot = entry;
                0
            }
            EPOLL_CTL_DEL => {
                let Some(idx) = pos else {
                    return neg_errno(ENOENT);
                };
                if interests.remove_shift(idx).is_none() {
                    return neg_errno(EINVAL);
                }
                if let Some(cursor) = self.epoll_cursors.get_mut(&ep_desc_id) {
                    if idx < *cursor {
                        *cursor -= 1;
                    }
                    if *cursor >= interests.len() {
                        *cursor = 0;
                    }
                }
                0
            }
            _ => neg_errno(EINVAL),
        }
    }

    fn record_read_drain(&mut self, id: FileDescId) {
        if let Some(desc) = self.open_files.get_mut(&id) {
            desc.read_epoch = desc.read_epoch.wrapping_add(1);
        }
    }

    fn record_write_full(&mut self, id: FileDescId) {
        if let Some(desc) = self.open_files.get_mut(&id) {
            desc.write_epoch = desc.write_epoch.wrapping_add(1);
        }
    }

    fn note_timer(desc: &OpenFileDesc<'a>, earliest: &mut Option<u64>) {
        if let OpenFileKind::TimerFd { next_expiry_ns, expirations: 0, .. } = desc.kind {
            if next_expiry_ns != 0 {
                *earliest = Some(earliest.map_or(next_expiry_ns, |ns| ns.min(next_expiry_ns)));
            }
        }
    }

    // Saved syscall arguments survive parking. Only the selected task consumes
    // edges or one-shot registrations, and only after successful copyout.
    fn scan_poll(
        &mut self,
        tid: u32,
        pid: u32,
        regs: &Aarch64Regs,
        epoll: Option<FileDescId>,
        earliest: &mut Option<u64>,
    ) -> u64 {
        let [a0, a1, a2, ..] = regs.x;
        let Some(ep_desc_id) = epoll else {
            return self.scan_ppoll(tid, pid, a0, a1, earliest);
        };
        if self.lookup_task_desc_id(tid, low_i32(a0)) != Some(ep_desc_id) {
            return neg_errno(EBADF);
        }
        let events_va = a1;
        let Ok(max_ev) = u64::try_from(low_i32(a2)) else {
            return neg_errno(EINVAL);
        };
        if max_ev == 0 || max_ev > 0x7fff_ffff / 16 {
            return neg_errno(EINVAL);
        }
        let Some(OpenFileKind::Epoll { interests }) = self.open_files.get(&ep_desc_id).map(|d| &d.kind)
        else {
            return neg_errno(EINVAL);
        };
        let count = interests.len();
        let start = self.epoll_cursors.get(&ep_desc_id).copied().unwrap_or(0);
        if start > count {
            return neg_errno(EINVAL);
        }
        let mut ready = 0u64;
        for idx in (start..count).chain(0..start) {
            let Some(OpenFileKind::Epoll { interests }) = self.open_files.get(&ep_desc_id).map(|d| &d.kind) else {
                return neg_errno(EINVAL);
            };
            let Some(&item) = interests.get(idx) else { return neg_errno(EINVAL) };
            if !item.armed {
                continue;
            }
            let Some(desc) = self.open_files.get(&item.desc_id) else {
                continue;
            };
            if item.events & EPOLLIN != 0 {
                Self::note_timer(desc, earliest);
            }
            let matched = self.desc_readiness(item.desc_id) & (item.events | EPOLLERR | EPOLLHUP);
            let mut delivered = item.delivered;
            let read_epoch = desc.read_epoch;
            let write_epoch = desc.write_epoch;
            if read_epoch != item.read_epoch {
                delivered &= !EPOLLIN;
            }
            if write_epoch != item.write_epoch {
                delivered &= !EPOLLOUT;
            }
            if matched == 0 || (item.edge_triggered && matched & !delivered == 0) {
                continue;
            }
            let ev = LinuxEpollEvent { events: matched, _pad: 0, data: item.data };
            let Some(dst) = ready.checked_mul(16).and_then(|off| events_va.checked_add(off)) else {
                return if ready == 0 { neg_errno(EFAULT) } else { ready };
            };
            if let Err(e) = self.write_guest_bytes(pid, dst, &ev.to_le_bytes()) {
                return if ready == 0 { neg_errno(e) } else { ready };
            }
            // Consume edges and one-shot arms only after guest copyout,
            // including events produced by a virtual-time advance.
            if item.edge_triggered || item.oneshot {
                let Some(OpenFileKind::Epoll { interests }) = self.open_files.get_mut(&ep_desc_id).map(|d| &mut d.kind) else {
                    return neg_errno(EINVAL);
                };
                let Some(slot) = interests.as_mut_slice().get_mut(idx) else {
                    return neg_errno(EINVAL);
                };
                slot.armed = !item.oneshot;
                slot.delivered = matched;
                slot.read_epoch = read_epoch;
                slot.write_epoch = write_epoch;
            }
            let next = idx.strict_add(1);
            self.epoll_cursors.insert(ep_desc_id, if next == count { 0 } else { next });
            ready = ready.strict_add(1);
            if ready == max_ev {
                break;
            }
        }
        ready
    }

    fn scan_ppoll(
        &mut self,
        tid: u32,
        pid: u32,
        fds_va: u64,
        nfds: u64,
        earliest: &mut Option<u64>,
    ) -> u64 {
        let Ok(cnt) = usize::try_from(nfds) else {
            return neg_errno(EINVAL);
        };
        if cnt > MAX_POLL_FDS {
            return neg_errno(EINVAL);
        }
        let mut ready_count = 0u64;
        for idx in 0..nfds {
            let Some(off) = idx.checked_mul(8).and_then(|n| fds_va.checked_add(n)) else {
                return neg_errno(EFAULT);
            };
            let mut raw = [0u8; 8];
            if let Err(e) = self.read_guest_bytes(pid, off, &mut raw) {
                return neg_errno(e);
            }
            let mut pfd = LinuxPollfd::from_le_bytes(&raw);
            if pfd.fd < 0 {
                pfd.revents = 0;
            } else if let Some(id) = self.lookup_task_desc_id(tid, pfd.fd) {
                if pfd.events & POLLIN != 0 {
                    if let Some(desc) = self.open_files.get(&id) {
                        Self::note_timer(desc, earliest);
                    }
                }
                let mask = self.desc_readiness(id);
                let mut rev = 0i16;
                if (mask & EPOLLIN) != 0 && (pfd.events & POLLIN) != 0 {
                    rev |= POLLIN;
                }
                if (mask & EPOLLOUT) != 0 && (pfd.events & POLLOUT) != 0 {
                    rev |= POLLOUT;
                }
                if (mask & EPOLLRDHUP) != 0 && (pfd.events & POLLRDHUP) != 0 {
                    rev |= POLLRDHUP;
                }
                if (mask & EPOLLHUP) != 0 {
                    rev |= POLLHUP;
                }
                if (mask & EPOLLERR) != 0 {
                    rev |= POLLERR;
                }
                pfd.revents = rev;
                if rev != 0 {
                    ready_count = ready_count.strict_add(1);
                }
            } else {
                pfd.revents = POLLNVAL;
                ready_count = ready_count.strict_add(1);
            }
            if let Err(e) = self.write_guest_bytes(pid, off, &pfd.to_le_bytes()) {
                return neg_errno(e);
            }
        }
        ready_count
    }

    fn sys_pselect6(
        &mut self,
        pid: u32,
        nfds: i32,
        readfds_va: u64,
        writefds_va: u64,
        exceptfds_va: u64,
    ) -> u64 {
        let Ok(n) = usize::try_from(nfds) else { return neg_errno(EINVAL) };
        if n > MAX_FDS_PER_PROC {
            return neg_errno(EINVAL);
        }
        if n == 0 {
            return 0;
        }
        // Linux copies whole 64-bit words on AArch64. Read every set before
        // writing any of them, as guest pointers may alias.
        const fn fd_set_bytes(count: usize) -> usize {
            count.div_ceil(64).strict_mul(8)
        }
        let bytes_len = fd_set_bytes(n);
        let mut sets = [
            (readfds_va, EPOLLIN | EPOLLHUP | EPOLLERR, [0u8; fd_set_bytes(MAX_FDS_PER_PROC)]),
            (writefds_va, EPOLLOUT | EPOLLERR, [0u8; fd_set_bytes(MAX_FDS_PER_PROC)]),
            (exceptfds_va, 0, [0u8; fd_set_bytes(MAX_FDS_PER_PROC)]),
        ];
        let mut total = 0u64;
        for (addr, interest, buf) in &mut sets {
            if *addr == 0 {
                continue;
            }
            let Some(bytes) = buf.get_mut(..bytes_len) else { return neg_errno(EINVAL) };
            if let Err(e) = self.read_guest_bytes(pid, *addr, bytes) {
                return neg_errno(e);
            }
            for (index, byte) in bytes.iter_mut().enumerate() {
                let input = *byte;
                *byte = 0;
                for bit in 0..8 {
                    let fd = index.strict_mul(8).strict_add(bit);
                    if fd >= n || input & (1 << bit) == 0 {
                        continue;
                    }
                    let Ok(fd) = i32::try_from(fd) else { return neg_errno(EINVAL) };
                    let Some(id) = self.lookup_desc_id(pid, fd) else { return neg_errno(EBADF) };
                    if self.desc_readiness(id) & *interest != 0 {
                        *byte |= 1 << bit;
                        total = total.strict_add(1);
                    }
                }
            }
        }
        for (addr, _, buf) in &sets {
            if *addr == 0 {
                continue;
            }
            let Some(bytes) = buf.get(..bytes_len) else { return neg_errno(EINVAL) };
            if let Err(e) = self.write_guest_bytes(pid, *addr, bytes) {
                return neg_errno(e);
            }
        }
        total
    }

    fn desc_readiness(&self, desc_id: FileDescId) -> u32 {
        let Some(desc) = self.open_files.get(&desc_id) else {
            return EPOLLERR;
        };
        match &desc.kind {
            OpenFileKind::Pipe { pipe_id, is_write_end } => {
                let Some(pipe) = self.pipes.get(pipe_id) else {
                    return EPOLLERR;
                };
                if *is_write_end {
                    let mut m = 0u32;
                    if pipe.readers == 0 {
                        m |= EPOLLERR;
                    } else if pipe.buf.len() < MAX_PIPE_BYTES {
                        m |= EPOLLOUT;
                    }
                    m
                } else {
                    let mut m = 0u32;
                    if !pipe.buf.is_empty() {
                        m |= EPOLLIN;
                    }
                    if pipe.writers == 0 {
                        m |= EPOLLHUP;
                    }
                    m
                }
            }
            OpenFileKind::EventFd { counter, .. } => {
                let mut m = 0u32;
                if *counter > 0 {
                    m |= EPOLLIN;
                }
                if *counter < u64::MAX - 1 {
                    m |= EPOLLOUT;
                }
                m
            }
            OpenFileKind::TimerFd { expirations, .. } => {
                if *expirations > 0 { EPOLLIN } else { 0 }
            }
            OpenFileKind::Stdio { kind: StdioKind::Stdin, .. } => {
                if !self.stdin_buf.is_empty() { EPOLLIN } else { 0 }
            }
            OpenFileKind::Stdio { .. } => EPOLLOUT,
            OpenFileKind::Socket(s) => {
                let mut m = 0u32;
                if !s.rx_buf.is_empty() || s.shutdown_rd {
                    m |= EPOLLIN;
                }
                if s.shutdown_rd {
                    m |= EPOLLRDHUP;
                    if s.shutdown_wr {
                        m |= EPOLLHUP;
                    }
                }
                if let Some(peer) = self.local_peers.get(&desc_id) {
                    let Some(OpenFileKind::Socket(other)) = self.open_files.get(peer).map(|d| &d.kind) else {
                        return m | EPOLLIN | EPOLLOUT | EPOLLRDHUP | EPOLLHUP;
                    };
                    // A write to a shut down endpoint completes immediately with EPIPE.
                    if s.shutdown_wr || other.rx_buf.len() < MAX_PIPE_BYTES {
                        m |= EPOLLOUT;
                    }
                } else if s.connected && !s.shutdown_wr {
                    m |= EPOLLOUT;
                }
                m
            }
            OpenFileKind::RegularFile { .. }
            | OpenFileKind::ProcFile { .. }
            | OpenFileKind::DevNull
            | OpenFileKind::DevZero
            | OpenFileKind::DevUrandom
            | OpenFileKind::DevTty { .. }
            | OpenFileKind::MemFd { .. } => EPOLLIN | EPOLLOUT,
            OpenFileKind::Directory { .. }
            | OpenFileKind::ProcFdDir { .. }
            | OpenFileKind::Epoll { .. } => EPOLLIN,
        }
    }

    fn sys_eventfd2(&mut self, pid: u32, initval: u32, flags: u32) -> u64 {
        if flags & !(O_CLOEXEC | O_NONBLOCK | crate::linux_abi::EFD_SEMAPHORE) != 0 {
            return neg_errno(EINVAL);
        }
        if self.next_desc_id == u64::MAX {
            return neg_errno(EMFILE);
        }
        let semaphore = (flags & crate::linux_abi::EFD_SEMAPHORE) != 0;
        let cloexec = (flags & O_CLOEXEC) != 0;
        let desc_id = self.alloc_open_file(
            OpenFileKind::EventFd { counter: u64::from(initval), semaphore },
            O_RDWR | (flags & O_NONBLOCK),
        );
        match self.install_fd(pid, desc_id, cloexec) {
            Ok(fd) => i64_to_u64(i64::from(fd)),
            Err(e) => neg_errno(e),
        }
    }

    fn sys_timerfd_create(&mut self, pid: u32, clock_id: u32, flags: u32) -> u64 {
        if flags & !(O_CLOEXEC | O_NONBLOCK) != 0
            || !matches!(clock_id, crate::linux_abi::CLOCK_REALTIME | crate::linux_abi::CLOCK_MONOTONIC | crate::linux_abi::CLOCK_BOOTTIME)
        {
            return neg_errno(EINVAL);
        }
        if self.next_desc_id == u64::MAX {
            return neg_errno(EMFILE);
        }
        let cloexec = (flags & O_CLOEXEC) != 0;
        let desc_id = self.alloc_open_file(
            OpenFileKind::TimerFd { clock_id, next_expiry_ns: 0, interval_ns: 0, expirations: 0 },
            O_RDWR | (flags & O_NONBLOCK),
        );
        match self.install_fd(pid, desc_id, cloexec) {
            Ok(fd) => i64_to_u64(i64::from(fd)),
            Err(e) => neg_errno(e),
        }
    }

    fn sys_timerfd_settime(
        &mut self,
        pid: u32,
        fd: i32,
        flags: u32,
        new_va: u64,
        old_va: u64,
    ) -> u64 {
        if flags & !TFD_TIMER_ABSTIME != 0 {
            return neg_errno(EINVAL);
        }
        let Some(desc_id) = self.lookup_desc_id(pid, fd) else {
            return neg_errno(EBADF);
        };
        let mut raw = [0u8; 32];
        if let Err(e) = self.read_guest_bytes(pid, new_va, &mut raw) {
            return neg_errno(e);
        }
        let spec = LinuxItimerspec::from_le_bytes(&raw);
        let Some(val_ns) = spec.it_value.to_total_ns() else {
            return neg_errno(EINVAL);
        };
        let Some(int_ns) = spec.it_interval.to_total_ns() else {
            return neg_errno(EINVAL);
        };
        let next_exp = if val_ns == 0 || flags & TFD_TIMER_ABSTIME != 0 {
            val_ns
        } else {
            let Some(next) = self.virtual_ns.checked_add(val_ns) else {
                return neg_errno(crate::linux_abi::EOVERFLOW);
            };
            next
        };

        let Some(OpenFileKind::TimerFd { next_expiry_ns, interval_ns, .. }) =
            self.open_files.get(&desc_id).map(|d| &d.kind)
        else {
            return neg_errno(EINVAL);
        };
        let old_spec = LinuxItimerspec {
            it_interval: LinuxTimespec::from_total_ns(*interval_ns),
            it_value: LinuxTimespec::from_total_ns(next_expiry_ns.saturating_sub(self.virtual_ns)),
        };
        if old_va != 0 {
            if let Err(e) = self.write_guest_bytes(pid, old_va, &old_spec.to_le_bytes()) {
                return neg_errno(e);
            }
        }
        let Some(OpenFileKind::TimerFd { next_expiry_ns, interval_ns, expirations, .. }) =
            self.open_files.get_mut(&desc_id).map(|d| &mut d.kind)
        else {
            return neg_errno(EINVAL);
        };
        *next_expiry_ns = next_exp;
        *interval_ns = int_ns;
        *expirations = 0;
        self.record_read_drain(desc_id);
        0
    }

    fn sys_timerfd_gettime(&mut self, pid: u32, fd: i32, cur_va: u64) -> u64 {
        let Some(desc_id) = self.lookup_desc_id(pid, fd) else {
            return neg_errno(EBADF);
        };
        let Some(OpenFileKind::TimerFd { next_expiry_ns, interval_ns, .. }) =
            self.open_files.get(&desc_id).map(|d| &d.kind)
        else {
            return neg_errno(EINVAL);
        };
        let spec = LinuxItimerspec {
            it_interval: LinuxTimespec::from_total_ns(*interval_ns),
            it_value: LinuxTimespec::from_total_ns(next_expiry_ns.saturating_sub(self.virtual_ns)),
        };
        match self.write_guest_bytes(pid, cur_va, &spec.to_le_bytes()) {
            Ok(()) => 0,
            Err(e) => neg_errno(e),
        }
    }

    fn advance_timers(&mut self) {
        let now = self.virtual_ns;
        for t in self.threads.values_mut() {
            if let ThreadState::FutexWait { deadline_ns: Some(deadline), .. } = t.state {
                if deadline <= now {
                    t.state = ThreadState::Runnable;
                    t.regs.set_x0(neg_errno(ETIMEDOUT));
                }
            }
        }
        for desc in self.open_files.values_mut() {
            if let OpenFileKind::TimerFd { next_expiry_ns, interval_ns, expirations, .. } =
                &mut desc.kind
            {
                if *next_expiry_ns != 0 && now >= *next_expiry_ns {
                    if let Some(interval) = core::num::NonZeroU64::new(*interval_ns) {
                        let elapsed = now.strict_sub(*next_expiry_ns);
                        // The first expiry is nonzero, so elapsed is below u64::MAX.
                        let count = (elapsed / interval).strict_add(1);
                        *expirations = expirations.saturating_add(count);
                        let remaining = interval.get().strict_sub(elapsed % interval);
                        // No representable future tick means the timer is exhausted.
                        *next_expiry_ns = now.checked_add(remaining).unwrap_or(0);
                    } else {
                        *expirations = expirations.saturating_add(1);
                        *next_expiry_ns = 0;
                    }
                }
            }
        }
    }

    fn sys_rt_sigaction(&mut self, pid: u32, sig: u32, act_va: u64, oldact_va: u64) -> u64 {
        let Ok(index) = usize::try_from(sig) else { return neg_errno(EINVAL) };
        let Some(idx) = index.checked_sub(1) else { return neg_errno(EINVAL) };
        let Some(p) = self.processes.get(&pid) else { return neg_errno(ESRCH) };
        let Some(&old) = p.sig_actions.get(idx) else { return neg_errno(EINVAL) };
        let replacement = if act_va != 0 {
            if sig == SIGKILL || sig == SIGSTOP {
                return neg_errno(EINVAL);
            }
            let mut raw = [0u8; 32];
            if let Err(e) = self.read_guest_bytes(pid, act_va, &mut raw) {
                return neg_errno(e);
            }
            let mut act = LinuxSigAction::from_le_bytes(&raw);
            act.sa_mask &= !((1u64 << (SIGKILL - 1)) | (1u64 << (SIGSTOP - 1)));
            Some(act)
        } else {
            None
        };
        if oldact_va != 0 {
            if let Err(e) = self.write_guest_bytes(pid, oldact_va, &old.to_le_bytes()) {
                return neg_errno(e);
            }
        }
        if let Some(act) = replacement {
            let Some(p) = self.processes.get_mut(&pid) else { return neg_errno(ESRCH) };
            let Some(slot) = p.sig_actions.get_mut(idx) else { return neg_errno(EINVAL) };
            *slot = act;
        }
        0
    }

    fn sys_rt_sigprocmask(
        &mut self,
        tid: u32,
        pid: u32,
        how: u32,
        set_va: u64,
        oldset_va: u64,
    ) -> u64 {
        let Some(old) = self.threads.get(&tid).map(|t| t.sig_mask) else { return neg_errno(ESRCH) };
        let updated = if set_va != 0 {
            let new_set = match self.read_guest_u64(pid, set_va) {
                Ok(v) => v,
                Err(e) => return neg_errno(e),
            };
            let unmaskable = (1u64 << (SIGKILL - 1)) | (1u64 << (SIGSTOP - 1));
            match how {
                SIG_BLOCK => (old | new_set) & !unmaskable,
                SIG_UNBLOCK => old & !new_set,
                SIG_SETMASK => new_set & !unmaskable,
                _ => return neg_errno(EINVAL),
            }
        } else {
            old
        };
        if oldset_va != 0 {
            if let Err(e) = self.write_guest_u64(pid, oldset_va, old) {
                return neg_errno(e);
            }
        }
        let Some(t) = self.threads.get_mut(&tid) else { return neg_errno(ESRCH) };
        t.sig_mask = updated;
        0
    }

    fn sys_rt_sigreturn(&mut self, tid: u32) -> SentryEffect<'a> {
        let Some(t) = self.threads.get_mut(&tid) else {
            return SentryEffect::Fault { tid, signal: SIGSEGV, addr: 0, reason: "rt_sigreturn unknown tid" };
        };
        let Some(frame) = t.signal_frames.pop() else {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        };
        t.regs = frame.regs;
        t.sig_mask = frame.sig_mask;
        self.resume_with_pending(tid, frame.regs.x0())
    }

    fn sys_sigaltstack(&mut self, tid: u32, pid: u32, ss_va: u64, oss_va: u64) -> u64 {
        let Some(t) = self.threads.get(&tid) else { return neg_errno(ESRCH) };
        let on_stack = t.alt_stack_flags == 0 && t.regs.sp > t.alt_stack_sp
            && t.regs.sp.strict_sub(t.alt_stack_sp) <= t.alt_stack_size;
        let replacement = if ss_va != 0 {
            if on_stack {
                return neg_errno(EPERM);
            }
            let mut raw = [0u8; 24];
            if let Err(e) = self.read_guest_bytes(pid, ss_va, &mut raw) {
                return neg_errno(e);
            }
            let sp = u64::from_le_bytes(get_field::<0, 24, 8>(&raw));
            let flags = i32::from_le_bytes(get_field::<8, 24, 4>(&raw));
            let size = u64::from_le_bytes(get_field::<16, 24, 8>(&raw));
            match flags {
                2 => Some((0, 2, 0)), // SS_DISABLE
                0 if size < 5120 => return neg_errno(ENOMEM), // AArch64 MINSIGSTKSZ
                0 if sp.checked_add(size).is_none() => return neg_errno(EINVAL),
                0 => Some((sp, flags, size)),
                _ => return neg_errno(EINVAL),
            }
        } else {
            None
        };
        if oss_va != 0 {
            let flags = if on_stack { 1 } else { t.alt_stack_flags };
            let mut out = [0u8; 24];
            put_field::<0, 24, 8>(&mut out, t.alt_stack_sp.to_le_bytes());
            put_field::<8, 24, 4>(&mut out, flags.to_le_bytes());
            put_field::<16, 24, 8>(&mut out, t.alt_stack_size.to_le_bytes());
            if let Err(e) = self.write_guest_bytes(pid, oss_va, &out) {
                return neg_errno(e);
            }
        }
        if let Some((sp, flags, size)) = replacement {
            let Some(t) = self.threads.get_mut(&tid) else { return neg_errno(ESRCH) };
            t.alt_stack_sp = sp;
            t.alt_stack_flags = flags;
            t.alt_stack_size = size;
        }
        0
    }

    fn sys_signal_send(&mut self, caller_tid: u32, target_id: i32, sig: u32) -> SentryEffect<'a> {
        if sig > u64::BITS {
            return self.resume_with_x0(caller_tid, neg_errno(EINVAL));
        }
        let Ok(target_u32) = u32::try_from(target_id) else {
            return self.resume_with_x0(caller_tid, neg_errno(ESRCH));
        };
        if self.threads.get(&target_u32).map_or(true, |t| matches!(t.state, ThreadState::Exited { .. })) {
            return self.resume_with_x0(caller_tid, neg_errno(ESRCH));
        }
        if sig == 0 {
            return self.resume_with_x0(caller_tid, 0);
        }
        self.deliver_signal(caller_tid, target_u32, sig, 0)
    }

    fn signal_action(&self, pid: u32, sig: u32) -> Option<LinuxSigAction> {
        let Ok(index) = usize::try_from(sig) else { return None };
        self.processes.get(&pid)?.sig_actions.get(index.checked_sub(1)?).copied()
    }

    fn signal_ignored(action: LinuxSigAction, sig: u32) -> bool {
        sig == SIGSTOP || (sig != SIGKILL && (action.sa_handler == SIG_IGN
            || (action.sa_handler == SIG_DFL
                && matches!(sig, crate::linux_abi::SIGCHLD | crate::linux_abi::SIGCONT))))
    }

    fn resume_with_pending(&mut self, tid: u32, result: u64) -> SentryEffect<'a> {
        if let Some(sig) = self.take_pending_signal(tid) {
            return self.deliver_signal(tid, tid, sig, result);
        }
        self.resume_with_x0(tid, result)
    }

    fn take_pending_signal(&mut self, tid: u32) -> Option<u32> {
        // Discard ignored signals and enter at most one handler per return.
        // Its sigreturn will reconsider the rest with the restored mask.
        while let Some(t) = self.threads.get(&tid) {
            let pending = t.pending_signals & !t.sig_mask;
            if pending == 0 {
                break;
            }
            let sig = pending.trailing_zeros().strict_add(1);
            let Some(action) = self.signal_action(t.pid, sig) else {
                return Some(sig); // Delivery reports the missing process or invalid signal.
            };
            let ignored = Self::signal_ignored(action, sig);
            if !ignored && action.sa_handler != SIG_DFL && t.signal_frames.len() >= MAX_SIGNALS {
                break; // Preserve the active frame until sigreturn.
            }
            if let Some(target) = self.threads.get_mut(&tid) {
                target.pending_signals &= !(1u64.strict_shl(pending.trailing_zeros()));
            }
            if !ignored {
                return Some(sig);
            }
        }
        None
    }

    fn deliver_signal(&mut self, caller_tid: u32, target_u32: u32, sig: u32, result: u64) -> SentryEffect<'a> {
        let Some(target_pid) = self.threads.get(&target_u32).map(|t| t.pid) else {
            return self.resume_with_x0(caller_tid, neg_errno(ESRCH));
        };
        if sig == 0 || sig > u64::BITS {
            return self.resume_with_x0(caller_tid, neg_errno(EINVAL));
        }
        let Some(action) = self.signal_action(target_pid, sig) else {
            return self.resume_with_x0(caller_tid, neg_errno(ESRCH));
        };
        if Self::signal_ignored(action, sig) {
            return self.resume_with_x0(caller_tid, result);
        }
        let bit = 1u64.strict_shl(sig.strict_sub(1));
        if let Some(target) = self.threads.get_mut(&target_u32) {
            if target.sig_mask & bit != 0 && sig != SIGKILL && sig != SIGSTOP {
                target.pending_signals |= bit;
                return self.resume_with_x0(caller_tid, result);
            }
        }

        if action.sa_handler == SIG_DFL || sig == SIGKILL {
            if let Some(caller) = self.threads.get_mut(&caller_tid) {
                caller.regs.set_x0(result);
            }
            return self.sys_exit(target_u32, target_pid, 128i32.strict_add(low_i32(u64::from(sig))), true, Some(sig));
        }

        if let Some(t) = self.threads.get_mut(&target_u32) {
            let interrupted = matches!(t.state, ThreadState::PollWait { .. } | ThreadState::SocketWait { .. }
                | ThreadState::FutexWait { .. })
                || (matches!(t.state, ThreadState::WaitChild { .. })
                    && !self.processes.values().any(|p| p.vfork_parent_tid == Some(target_u32)));
            if t.signal_frames.len() >= MAX_SIGNALS || (target_u32 != caller_tid && !interrupted) {
                t.pending_signals |= bit;
            } else {
                let mut saved_regs = t.regs;
                saved_regs.set_x0(if interrupted { neg_errno(crate::linux_abi::EINTR) } else { result });
                // The handler runs under the wait mask, but sigreturn ends the wait.
                let sig_mask = if let ThreadState::PollWait { saved_mask, .. } = t.state {
                    saved_mask
                } else {
                    t.sig_mask
                };
                const SA_ONSTACK: u64 = 0x0800_0000;
                const SA_NODEFER: u64 = 0x4000_0000;
                if action.sa_flags & SA_ONSTACK != 0 && t.alt_stack_flags == 0 {
                    let Some(top) = t.alt_stack_sp.checked_add(t.alt_stack_size) else {
                        return SentryEffect::Fault { tid: target_u32, signal: SIGSEGV, addr: t.alt_stack_sp, reason: "signal stack overflow" };
                    };
                    if t.regs.sp <= t.alt_stack_sp || t.regs.sp > top {
                        t.regs.sp = top & !15;
                    }
                }
                t.signal_frames.push(SavedSignalFrame { regs: saved_regs, sig_mask });
                t.sig_mask |= action.sa_mask;
                if action.sa_flags & SA_NODEFER == 0 {
                    t.sig_mask |= bit;
                }
                let [x0, .., lr] = &mut t.regs.x;
                *x0 = u64::from(sig);
                *lr = action.sa_restorer;
                t.regs.pc = action.sa_handler;
                t.state = ThreadState::Runnable;
                if target_u32 == caller_tid {
                    return SentryEffect::Resume { tid: caller_tid, regs: t.regs };
                }
            }
        }
        self.resume_with_x0(caller_tid, result)
    }

    fn sys_nanosleep(&mut self, pid: u32, req_va: u64) -> u64 {
        let mut raw = [0u8; 16];
        if let Err(e) = self.read_guest_bytes(pid, req_va, &mut raw) {
            return neg_errno(e);
        }
        let Some(ns) = LinuxTimespec::from_le_bytes(&raw).to_total_ns() else {
            return neg_errno(EINVAL);
        };
        let Some(next) = self.virtual_ns.checked_add(ns) else {
            return neg_errno(crate::linux_abi::EOVERFLOW);
        };
        self.virtual_ns = next;
        self.advance_timers();
        0
    }

    fn sys_getrandom(&mut self, pid: u32, buf_va: u64, len: u64) -> u64 using alloc: Alloc<'_> {
        let count = len.min(65_536);
        let Ok(capped) = usize::try_from(count) else {
            return neg_errno(crate::linux_abi::EOVERFLOW);
        };
        let Ok(mut out) = GuardedVec::with_capacity(capped) else {
            return neg_errno(ENOMEM);
        };
        let mut ctr = self.prng_counter;
        while out.len() < capped {
            let block = ContentId::keyed_of(&self.step_key.0, LINUX_PRNG_DOMAIN, &ctr.to_le_bytes());
            let Some(next) = ctr.checked_add(1) else {
                return neg_errno(crate::linux_abi::EOVERFLOW);
            };
            ctr = next;
            for byte in block.0.iter().take(capped.strict_sub(out.len())) {
                out.push(*byte);
            }
        }
        match self.write_guest_bytes(pid, buf_va, out.as_slice()) {
            Ok(()) => {
                self.prng_counter = ctr;
                count
            }
            Err(e) => neg_errno(e),
        }
    }

    // -----------------------------------------------------------------------
    // Zero-Trust Virtual Socket Syscalls (`NetOp` -> `SentryEffect::Net`)
    // -----------------------------------------------------------------------

    fn sys_socket(
        &mut self,
        tid: u32,
        pid: u32,
        domain: u32,
        sock_type: u32,
        protocol: u32,
    ) -> SentryEffect<'a> using alloc: Alloc<'a> {
        if self.net_policy == NetPolicy::RefuseAll {
            self.refusal_count = self.refusal_count.saturating_add(1);
            return self.resume_with_x0(tid, neg_errno(EPERM));
        }
        if sock_type & !(SOCK_TYPE_MASK | SOCK_NONBLOCK | SOCK_CLOEXEC) != 0 {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        }
        let Some(next_sock) = self.next_sock_id.checked_add(1) else {
            return self.resume_with_x0(tid, neg_errno(EMFILE));
        };
        if self.proxy.confirmed.len() >= MAX_SOCKETS || self.next_desc_id == u64::MAX {
            return self.resume_with_x0(tid, neg_errno(EMFILE));
        }
        let sock_id = SocketId(self.next_sock_id);
        let cloexec = (sock_type & SOCK_CLOEXEC) != 0;
        let open_flags = O_RDWR | (sock_type & SOCK_NONBLOCK);
        let base_type = sock_type & SOCK_TYPE_MASK;
        let desc_id = self.alloc_open_file(
            OpenFileKind::Socket(VirtualSocketState {
                sock_id,
                domain,
                sock_type: base_type,
                protocol,
                bound: false,
                listening: false,
                connected: false,
                shutdown_rd: false,
                shutdown_wr: false,
                local_addr: GuardedVec::new(),
                peer_addr: GuardedVec::new(),
                rx_buf: ByteQueue::new_in(self.alloc),
            }),
            open_flags,
        );
        let fd = match self.install_fd(pid, desc_id, cloexec) {
            Ok(f) => f,
            Err(e) => return self.resume_with_x0(tid, neg_errno(e)),
        };
        self.next_sock_id = next_sock;
        self.park_net_op(tid, sock_id, fd, 0, 0, 0, 0, PendingNetKind::Socket);
        SentryEffect::Net {
            tid,
            op: NetOp::Socket { sock_id, domain, sock_type: base_type, protocol },
        }
    }

    fn sys_socketpair(&mut self, pid: u32, domain: u32, sock_type: u32, protocol: u32, sv_va: u64) -> u64 {
        if domain != AF_UNIX {
            return neg_errno(EPERM);
        }
        if sock_type & !(SOCK_TYPE_MASK | SOCK_NONBLOCK | SOCK_CLOEXEC) != 0 {
            return neg_errno(EINVAL);
        }
        if protocol != 0 || sock_type & SOCK_TYPE_MASK != crate::linux_abi::SOCK_STREAM {
            return neg_errno(crate::linux_abi::EOPNOTSUPP);
        }
        if self.next_desc_id.checked_add(2).is_none() {
            return neg_errno(EMFILE);
        }
        let flags = O_RDWR | (sock_type & SOCK_NONBLOCK);
        let mut endpoint = || {
            // Local identity is the FileDescId in local_peers. No NetOp is emitted.
            let sock_id = SocketId(0);
            let [lo, hi, _, _] = AF_UNIX.to_le_bytes();
            let unnamed = GuardedVec::from_slice_in(&[lo, hi], self.alloc);
            self.alloc_open_file(OpenFileKind::Socket(VirtualSocketState {
                sock_id,
                domain,
                sock_type: crate::linux_abi::SOCK_STREAM,
                protocol,
                bound: false,
                listening: false,
                connected: true,
                shutdown_rd: false,
                shutdown_wr: false,
                local_addr: unnamed.clone(),
                peer_addr: unnamed,
                rx_buf: ByteQueue::new_in(self.alloc),
            }), flags)
        };
        let left = endpoint();
        let right = endpoint();
        self.local_peers.insert(left, right);
        self.local_peers.insert(right, left);
        self.install_pair(pid, sv_va, left, right, sock_type & SOCK_CLOEXEC != 0)
    }

    fn park_socket_change(
        &mut self,
        tid: u32,
        sock_id: SocketId,
        fd: i32,
        change: SocketChange<'a>,
    ) -> SentryEffect<'a> {
        let Some(thread) = self.threads.get_mut(&tid) else {
            return self.resume_with_x0(tid, neg_errno(ESRCH));
        };
        let op = match &change {
            SocketChange::Bind(addr) => NetOp::Bind { sock_id, addr: addr.clone() },
            SocketChange::Listen(backlog) => NetOp::Listen { sock_id, backlog: *backlog },
            SocketChange::Connect(addr) => NetOp::Connect { sock_id, addr: addr.clone() },
            SocketChange::Shutdown(how) => NetOp::Shutdown { sock_id, how: *how },
        };
        thread.socket_change = Some(change);
        self.park_net_op(tid, sock_id, fd, 0, 0, 0, 0, PendingNetKind::SimpleZero);
        SentryEffect::Net { tid, op }
    }

    fn sys_bind(
        &mut self,
        tid: u32,
        pid: u32,
        fd: i32,
        addr_va: u64,
        addrlen: u32,
    ) -> SentryEffect<'a> using alloc: Alloc<'a> {
        let Some(sock_id) = self.lookup_socket_id(pid, fd) else {
            return self.resume_with_x0(tid, neg_errno(ENOTSOCK));
        };
        let addr = match self.read_sockaddr(pid, addr_va, addrlen) {
            Ok(a) => a,
            Err(e) => return self.resume_with_x0(tid, neg_errno(e)),
        };
        self.park_socket_change(tid, sock_id, fd, SocketChange::Bind(addr))
    }

    fn sys_listen(&mut self, tid: u32, pid: u32, fd: i32, backlog: i32) -> SentryEffect<'a> {
        let Some(sock_id) = self.lookup_socket_id(pid, fd) else {
            return self.resume_with_x0(tid, neg_errno(ENOTSOCK));
        };
        self.park_socket_change(tid, sock_id, fd, SocketChange::Listen(backlog))
    }

    fn sys_accept4(
        &mut self,
        tid: u32,
        pid: u32,
        fd: i32,
        addr_va: u64,
        addrlen_va: u64,
        flags: u32,
    ) -> SentryEffect<'a> {
        let Some(sock_id) = self.lookup_socket_id(pid, fd) else {
            return self.resume_with_x0(tid, neg_errno(ENOTSOCK));
        };
        if flags & !(SOCK_CLOEXEC | SOCK_NONBLOCK) != 0 {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        }
        if self.proxy.confirmed.len() >= MAX_SOCKETS
            || self.next_desc_id == u64::MAX
            || self.next_sock_id == u64::MAX
        {
            return self.resume_with_x0(tid, neg_errno(EMFILE));
        }
        if let Err(e) = self.find_free_fd(pid, 0) {
            return self.resume_with_x0(tid, neg_errno(e));
        }
        if addr_va != 0 {
            let Some(process) = self.processes.get(&pid) else {
                return self.resume_with_x0(tid, neg_errno(ESRCH));
            };
            // Only the length word is guaranteed to be written. The proxy
            // supplies the actual address length, which can be below capacity.
            let mut probe = (*process.addr_space).clone();
            if let Err(e) = write_sockaddr_to_space(&mut probe, addr_va, addrlen_va, &[]) {
                return self.resume_with_x0(tid, neg_errno(e));
            }
        }
        self.park_net_op(tid, sock_id, fd, 0, 0, addr_va, addrlen_va, PendingNetKind::Accept { flags });
        SentryEffect::Net { tid, op: NetOp::Accept { sock_id, flags } }
    }

    fn sys_connect(
        &mut self,
        tid: u32,
        pid: u32,
        fd: i32,
        addr_va: u64,
        addrlen: u32,
    ) -> SentryEffect<'a> using alloc: Alloc<'a> {
        let Some(sock_id) = self.lookup_socket_id(pid, fd) else {
            return self.resume_with_x0(tid, neg_errno(ENOTSOCK));
        };
        let addr = match self.read_sockaddr(pid, addr_va, addrlen) {
            Ok(a) => a,
            Err(e) => return self.resume_with_x0(tid, neg_errno(e)),
        };
        self.park_socket_change(tid, sock_id, fd, SocketChange::Connect(addr))
    }

    // Only a transfer that made no progress may be retried. Keep the original
    // argument registers intact while parked, including send/recv flags.
    fn finish_socket_io(
        &mut self,
        tid: u32,
        pid: u32,
        fd: i32,
        flags: u32,
        writing: bool,
        result: u64,
    ) -> SentryEffect<'a> {
        if result != neg_errno(EAGAIN) && result != neg_errno(EPIPE) {
            return self.resume_with_x0(tid, result);
        }
        let Some((desc_id, _)) = self.local_peer(pid, fd) else {
            return self.resume_with_x0(tid, result);
        };
        if result == neg_errno(EPIPE) {
            if writing && flags & MSG_NOSIGNAL == 0 {
                return self.deliver_signal(tid, tid, crate::linux_abi::SIGPIPE, result);
            }
        } else if flags & MSG_DONTWAIT == 0
            && self.open_files.get(&desc_id).is_some_and(|d| d.flags & O_NONBLOCK == 0)
        {
            if let Some(t) = self.threads.get_mut(&tid) {
                t.state = ThreadState::SocketWait { desc_id, writing };
                return self.schedule_next_thread(tid);
            }
        }
        self.resume_with_x0(tid, result)
    }

    fn sys_sendto(
        &mut self,
        tid: u32,
        pid: u32,
        fd: i32,
        buf_va: u64,
        len: u64,
        flags: u32,
        dest_va: u64,
        addrlen: u32,
    ) -> SentryEffect<'a> using alloc: Alloc<'a> {
        if self.local_peer(pid, fd).is_some() {
            if dest_va != 0 || flags & !(MSG_DONTWAIT | MSG_NOSIGNAL) != 0 {
                return self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOPNOTSUPP));
            }
            let sent = self.sys_write(pid, fd, buf_va, len, None);
            return self.finish_socket_io(tid, pid, fd, flags, true, sent);
        }
        let Some(sock_id) = self.lookup_socket_id(pid, fd) else {
            return self.resume_with_x0(tid, neg_errno(ENOTSOCK));
        };
        let Ok(want) = usize::try_from(len) else {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        };
        if want > MAX_NET_BYTES {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        }
        let Ok(mut data) = GuardedVec::from_elem(0u8, want) else {
            return self.resume_with_x0(tid, neg_errno(ENOMEM));
        };
        if want > 0 {
            if let Err(e) = self.read_guest_bytes(pid, buf_va, data.as_mut_slice()) {
                return self.resume_with_x0(tid, neg_errno(e));
            }
        }
        let dest_addr = if dest_va != 0 && addrlen > 0 {
            match self.read_sockaddr(pid, dest_va, addrlen) {
                Ok(a) => Some(a),
                Err(e) => return self.resume_with_x0(tid, neg_errno(e)),
            }
        } else {
            None
        };
        self.park_net_op(tid, sock_id, fd, 0, want, 0, 0, PendingNetKind::Send);
        SentryEffect::Net { tid, op: NetOp::SendTo { sock_id, data, flags, dest_addr } }
    }

    fn sys_recvfrom(
        &mut self,
        tid: u32,
        pid: u32,
        fd: i32,
        buf_va: u64,
        len: u64,
        flags: u32,
        addr_va: u64,
        addrlen_va: u64,
    ) -> SentryEffect<'a> using alloc: Alloc<'a> {
        if self.local_peer(pid, fd).is_some() {
            if flags & !(MSG_DONTWAIT | MSG_PEEK) != 0 {
                return self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOPNOTSUPP));
            }
            let peek = (flags & MSG_PEEK != 0).then_some(0);
            let received = self.sys_read(pid, fd, buf_va, len, None, peek);
            if addr_va != 0 && u64_to_i64(received) >= 0 {
                if let Err(e) = self.write_guest_u32(pid, addrlen_va, 0) {
                    return self.resume_with_x0(tid, neg_errno(e));
                }
            }
            return self.finish_socket_io(tid, pid, fd, flags, false, received);
        }
        let Some(sock_id) = self.lookup_socket_id(pid, fd) else {
            return self.resume_with_x0(tid, neg_errno(ENOTSOCK));
        };
        let Ok(want) = usize::try_from(len) else {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        };
        let max_len = want.min(MAX_NET_BYTES);
        self.park_net_op(tid, sock_id, fd, buf_va, max_len, addr_va, addrlen_va, PendingNetKind::Recv);
        SentryEffect::Net { tid, op: NetOp::RecvFrom { sock_id, max_len, flags } }
    }

    fn local_message(
        &mut self,
        tid: u32,
        pid: u32,
        fd: i32,
        msg_va: u64,
        flags: u32,
        writing: bool,
    ) -> SentryEffect<'a> using alloc: Alloc<'a> {
        let mut raw = [0u8; 56];
        if let Err(e) = self.read_guest_bytes(pid, msg_va, &mut raw) {
            return self.resume_with_x0(tid, neg_errno(e));
        }
        let hdr = LinuxMsghdr::from_le_bytes(&raw);
        let supported = if writing { MSG_DONTWAIT | MSG_NOSIGNAL } else { MSG_DONTWAIT | MSG_PEEK };
        if hdr.msg_controllen != 0
            || flags & !supported != 0
            || (writing && hdr.msg_name != 0 && hdr.msg_namelen != 0)
        {
            return self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOPNOTSUPP));
        }
        let transferred = if writing {
            self.sys_writev(pid, fd, hdr.msg_iov, hdr.msg_iovlen, None)
        } else {
            self.sys_readv(pid, fd, hdr.msg_iov, hdr.msg_iovlen, None, flags & MSG_PEEK != 0)
        };
        if !writing && u64_to_i64(transferred) >= 0 {
            // The unnamed peer supplies neither an address nor ancillary flags.
            for offset in [8, 48] {
                let Some(field) = msg_va.checked_add(offset) else {
                    return self.resume_with_x0(tid, neg_errno(EFAULT));
                };
                if let Err(e) = self.write_guest_u32(pid, field, 0) {
                    return self.finish_socket_io(tid, pid, fd, flags, writing, neg_errno(e));
                }
            }
        }
        self.finish_socket_io(tid, pid, fd, flags, writing, transferred)
    }

    fn sys_sendmsg(&mut self, tid: u32, pid: u32, fd: i32, msg_va: u64, flags: u32) -> SentryEffect<'a> using alloc: Alloc<'a> {
        if self.local_peer(pid, fd).is_some() {
            return self.local_message(tid, pid, fd, msg_va, flags, true);
        }
        let Some(sock_id) = self.lookup_socket_id(pid, fd) else {
            return self.resume_with_x0(tid, neg_errno(ENOTSOCK));
        };
        let mut raw = [0u8; 56];
        if let Err(e) = self.read_guest_bytes(pid, msg_va, &mut raw) {
            return self.resume_with_x0(tid, neg_errno(e));
        }
        let hdr = LinuxMsghdr::from_le_bytes(&raw);
        if hdr.msg_controllen != 0 {
            return self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOPNOTSUPP));
        }
        let Ok(cnt) = usize::try_from(hdr.msg_iovlen) else {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        };
        if cnt > MAX_IOV_COUNT {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        }
        let mut data = GuardedVec::new();
        let mut iva = hdr.msg_iov;
        for _ in 0..cnt {
            let mut iraw = [0u8; 16];
            if let Err(e) = self.read_guest_bytes(pid, iva, &mut iraw) {
                return self.resume_with_x0(tid, neg_errno(e));
            }
            let Some(next) = iva.checked_add(16) else {
                return self.resume_with_x0(tid, neg_errno(EFAULT));
            };
            iva = next;
            let iov = LinuxIovec::from_le_bytes(&iraw);
            let Ok(n) = usize::try_from(iov.iov_len) else {
                return self.resume_with_x0(tid, neg_errno(EINVAL));
            };
            let old_len = data.len();
            let Some(end) = old_len.checked_add(n).filter(|&end| end <= MAX_NET_BYTES) else {
                return self.resume_with_x0(tid, neg_errno(EINVAL));
            };
            if data.resize(end, 0).is_err() {
                return self.resume_with_x0(tid, neg_errno(ENOMEM));
            }
            let Some(dst) = data.as_mut_slice().get_mut(old_len..) else {
                return self.resume_with_x0(tid, neg_errno(EFAULT));
            };
            if let Err(e) = self.read_guest_bytes(pid, iov.iov_base, dst) {
                return self.resume_with_x0(tid, neg_errno(e));
            }
        }
        let dest_addr = if hdr.msg_name != 0 && hdr.msg_namelen > 0 {
            match self.read_sockaddr(pid, hdr.msg_name, hdr.msg_namelen) {
                Ok(addr) => Some(addr),
                Err(e) => return self.resume_with_x0(tid, neg_errno(e)),
            }
        } else {
            None
        };
        self.park_net_op(tid, sock_id, fd, 0, data.len(), 0, 0, PendingNetKind::Send);
        SentryEffect::Net { tid, op: NetOp::SendTo { sock_id, data, flags, dest_addr } }
    }

    fn sys_recvmsg(&mut self, tid: u32, pid: u32, fd: i32, msg_va: u64, flags: u32) -> SentryEffect<'a> using alloc: Alloc<'a> {
        if self.local_peer(pid, fd).is_some() {
            return self.local_message(tid, pid, fd, msg_va, flags, false);
        }
        let Some(sock_id) = self.lookup_socket_id(pid, fd) else {
            return self.resume_with_x0(tid, neg_errno(ENOTSOCK));
        };
        let mut raw = [0u8; 56];
        if let Err(e) = self.read_guest_bytes(pid, msg_va, &mut raw) {
            return self.resume_with_x0(tid, neg_errno(e));
        }
        let hdr = LinuxMsghdr::from_le_bytes(&raw);
        if hdr.msg_iovlen > 1 || hdr.msg_controllen != 0 || hdr.msg_name != 0 {
            return self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOPNOTSUPP));
        }
        if hdr.msg_iovlen == 0 {
            return self.resume_with_x0(tid, 0);
        }
        let mut iraw = [0u8; 16];
        if let Err(e) = self.read_guest_bytes(pid, hdr.msg_iov, &mut iraw) {
            return self.resume_with_x0(tid, neg_errno(e));
        }
        let iov = LinuxIovec::from_le_bytes(&iraw);
        let Ok(want) = usize::try_from(iov.iov_len) else {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        };
        let max_len = want.min(MAX_NET_BYTES);
        self.park_net_op(tid, sock_id, fd, iov.iov_base, max_len, 0, 0, PendingNetKind::Recv);
        SentryEffect::Net { tid, op: NetOp::RecvFrom { sock_id, max_len, flags } }
    }

    fn sys_getsock_or_peer_name(
        &mut self,
        pid: u32,
        fd: i32,
        addr_va: u64,
        addrlen_va: u64,
        peer: bool,
    ) -> u64 {
        let Some(desc_id) = self.lookup_desc_id(pid, fd) else {
            return neg_errno(EBADF);
        };
        let Some(OpenFileKind::Socket(s)) = self.open_files.get(&desc_id).map(|d| &d.kind) else {
            return neg_errno(ENOTSOCK);
        };
        let bytes = if peer {
            if !s.connected {
                return neg_errno(ENOTCONN);
            }
            s.peer_addr.clone()
        } else {
            s.local_addr.clone()
        };
        let Some(proc_rec) = self.processes.get_mut(&pid) else {
            return neg_errno(EFAULT);
        };
        let space = ARc::make_mut(&mut proc_rec.addr_space);
        match write_sockaddr_to_space(space, addr_va, addrlen_va, bytes.as_slice()) {
            Ok(()) => 0,
            Err(e) => neg_errno(e),
        }
    }

    fn sys_setsockopt(
        &mut self,
        tid: u32,
        pid: u32,
        fd: i32,
        level: i32,
        optname: i32,
        optval_va: u64,
        optlen: u32,
    ) -> SentryEffect<'a> using alloc: Alloc<'a> {
        let Some(sock_id) = self.lookup_socket_id(pid, fd) else {
            return self.resume_with_x0(tid, neg_errno(ENOTSOCK));
        };
        if optlen > 256 {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        }
        let Ok(len) = usize::try_from(optlen) else {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        };
        let Ok(mut optval) = GuardedVec::from_elem(0u8, len) else {
            return self.resume_with_x0(tid, neg_errno(ENOMEM));
        };
        if len > 0 {
            if let Err(e) = self.read_guest_bytes(pid, optval_va, optval.as_mut_slice()) {
                return self.resume_with_x0(tid, neg_errno(e));
            }
        }
        self.park_net_op(tid, sock_id, fd, 0, 0, 0, 0, PendingNetKind::SimpleZero);
        SentryEffect::Net { tid, op: NetOp::SetSockOpt { sock_id, level, optname, optval } }
    }

    fn sys_getsockopt(
        &mut self,
        tid: u32,
        pid: u32,
        fd: i32,
        level: i32,
        optname: i32,
        optval_va: u64,
        optlen_va: u64,
    ) -> SentryEffect<'a> {
        if self.local_peer(pid, fd).is_some() {
            // Linux SOL_SOCKET / SO_TYPE, used when claiming the launcher control stream.
            if level != 1 || optname != 3 {
                return self.resume_with_x0(tid, neg_errno(crate::linux_abi::EOPNOTSUPP));
            }
            let cap = match self.read_guest_u32(pid, optlen_va) {
                Ok(n) => n.min(4),
                Err(e) => return self.resume_with_x0(tid, neg_errno(e)),
            };
            let bytes = crate::linux_abi::SOCK_STREAM.to_le_bytes();
            let Some(value) = usize::try_from(cap).map_or(None, |len| bytes.get(..len)) else {
                return self.resume_with_x0(tid, neg_errno(EINVAL));
            };
            if let Err(e) = self.write_guest_bytes(pid, optval_va, value) {
                return self.resume_with_x0(tid, neg_errno(e));
            }
            let result = self.write_guest_u32(pid, optlen_va, cap);
            return self.resume_with_x0(tid, result.map_or_else(neg_errno, |()| 0));
        }
        let Some(sock_id) = self.lookup_socket_id(pid, fd) else {
            return self.resume_with_x0(tid, neg_errno(ENOTSOCK));
        };
        self.park_net_op(tid, sock_id, fd, optval_va, 256, 0, optlen_va, PendingNetKind::GetSockOpt);
        SentryEffect::Net { tid, op: NetOp::GetSockOpt { sock_id, level, optname } }
    }

    fn sys_shutdown(&mut self, tid: u32, pid: u32, fd: i32, how: u32) -> SentryEffect<'a> {
        if let Some((id, peer)) = self.local_peer(pid, fd) {
            if how > SHUT_RDWR {
                return self.resume_with_x0(tid, neg_errno(EINVAL));
            }
            let rd = how != SHUT_WR;
            let wr = how != SHUT_RD;
            for (endpoint, read, write) in [(id, rd, wr), (peer, wr, rd)] {
                if let Some(OpenFileKind::Socket(s)) = self.open_files.get_mut(&endpoint).map(|d| &mut d.kind) {
                    s.shutdown_rd |= read;
                    s.shutdown_wr |= write;
                }
            }
            return self.resume_with_x0(tid, 0);
        }
        let Some(sock_id) = self.lookup_socket_id(pid, fd) else {
            return self.resume_with_x0(tid, neg_errno(ENOTSOCK));
        };
        if how > SHUT_RDWR {
            return self.resume_with_x0(tid, neg_errno(EINVAL));
        }
        self.park_socket_change(tid, sock_id, fd, SocketChange::Shutdown(how))
    }

    // -----------------------------------------------------------------------
    // Internal Helpers
    // -----------------------------------------------------------------------

    fn install_process_image(
        space: &mut GuestAddressSpace<'a>,
        image: &ProcessImage<'a>,
        exec_path: &str,
    ) -> Result<(), u16> {
        let mut install = |elf: &crate::elf64::LoadedElfImage<'a>, label: &str| -> Result<(), u16> {
            for seg in elf.segments.iter() {
                space.map_region(
                    seg.vaddr_start,
                    seg.map_len,
                    seg.prot,
                    MAP_PRIVATE | MAP_FIXED_NOREPLACE,
                    label,
                )?;
                space.write_bytes(seg.data_vaddr, seg.file_bytes.as_slice(), false)?;
            }
            Ok(())
        };
        install(&image.main, exec_path)?;
        match (&image.interp, &image.main.interp_path) {
            (Some(ld), Some(path)) => install(ld, path.as_str())?,
            (None, None) => {}
            (Some(_), None) | (None, Some(_)) => return Err(ENOEXEC),
        }
        let stack_prot = if image.main.stack_exec {
            PROT_READ | PROT_WRITE | PROT_EXEC
        } else {
            PROT_READ | PROT_WRITE
        };
        space.map_region(
            image.stack_base,
            image.stack_size,
            stack_prot,
            MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE,
            "[stack]",
        )?;
        space.write_bytes(image.start_sp, image.stack_bytes.as_slice(), true)?;
        space.brk_base = image.brk_base;
        space.brk_current = image.brk_base;
        Ok(())
    }

    fn resume_with_x0(&mut self, tid: u32, ret: u64) -> SentryEffect<'a> {
        if let Some(t) = self.threads.get_mut(&tid) {
            t.regs.set_x0(ret);
            let regs = t.regs;
            SentryEffect::Resume { tid, regs }
        } else {
            SentryEffect::Fault { tid, signal: SIGSEGV, addr: 0, reason: "resume_with_x0 missing tid" }
        }
    }

    fn schedule_next_after(&mut self, from_tid: u32, ret_x0: u64) -> SentryEffect<'a> {
        if let Some(t) = self.threads.get_mut(&from_tid) {
            t.regs.set_x0(ret_x0);
        }
        self.schedule_next_thread(from_tid)
    }

    // The scheduler already scans the bounded thread table. Recheck readiness
    // there so a competing reader/writer cannot steal a wakeup, and shutdown
    // or final close needs no separate queue of waiting thread IDs.
    fn runnable(&self, t: &ThreadStateRec<'a>) -> bool {
        if let ThreadState::SocketWait { desc_id, writing } = t.state {
            if self.lookup_task_desc_id(t.tid, low_i32(t.regs.x0())) != Some(desc_id) {
                return true; // Complete with EBADF, never retry against a reused fd.
            }
            let interest = if writing { EPOLLOUT } else { EPOLLIN };
            return self.desc_readiness(desc_id) & (interest | EPOLLERR | EPOLLHUP) != 0;
        }
        t.state == ThreadState::Runnable
    }

    fn schedule_next_thread(&mut self, from_tid: u32) -> SentryEffect<'a> {
        // Keep TID order stable while rescans write to the waiting task's
        // address space. Clone enforces MAX_THREADS before inserting a task.
        let mut tids = [0u32; MAX_THREADS];
        let mut count = 0;
        let mut split = 0;
        for (&tid, _) in self.threads.iter() {
            let Some(slot) = tids.get_mut(count) else {
                return SentryEffect::Fault { tid: from_tid, signal: SIGKILL, addr: 0, reason: "thread limit exceeded" };
            };
            *slot = tid;
            count = count.strict_add(1);
            if tid <= from_tid {
                split = count;
            }
        }
        let next = loop {
            self.advance_timers();
            let mut earliest = None::<u64>;
            let mut selected = None;
            for &tid in tids.iter().take(count).skip(split).chain(tids.iter().take(split)) {
                let Some(t) = self.threads.get(&tid) else {
                    return SentryEffect::Fault { tid, signal: SIGKILL, addr: 0, reason: "missing scheduled thread" };
                };
                if self.runnable(t) {
                    selected = Some((tid, t.regs));
                    break;
                }
                if let ThreadState::FutexWait { deadline_ns: Some(ns), .. } = t.state {
                    earliest = Some(earliest.map_or(ns, |prev| prev.min(ns)));
                }
                if let ThreadState::PollWait { epoll, deadline_ns, saved_mask } = t.state {
                    let mut regs = t.regs;
                    let result = self.scan_poll(tid, t.pid, &regs, epoll, &mut earliest);
                    if result == 0 && deadline_ns.map_or(true, |ns| ns > self.virtual_ns) {
                        if let Some(ns) = deadline_ns {
                            earliest = Some(earliest.map_or(ns, |prev| prev.min(ns)));
                        }
                        continue;
                    }
                    regs.set_x0(result);
                    if let Some(waiter) = self.threads.get_mut(&tid) {
                        waiter.state = ThreadState::Runnable;
                        waiter.sig_mask = saved_mask;
                        waiter.regs = regs;
                    }
                    selected = Some((tid, regs));
                    break;
                }
            }
            if selected.is_some() {
                break selected;
            }
            // An idle guest can jump only to the first relevant timer or
            // absolute deadline. Recheck readiness before reporting timeout.
            let Some(ns) = earliest.filter(|&ns| ns > self.virtual_ns) else {
                break None;
            };
            self.virtual_ns = ns;
        };
        match next {
            Some((to_tid, regs)) => {
                self.active_tid = to_tid;
                if let Some(t) = self.threads.get_mut(&to_tid) {
                    if let ThreadState::SocketWait { desc_id, .. } = t.state {
                        t.state = ThreadState::Runnable;
                        let pid = t.pid;
                        let effect = if self.lookup_task_desc_id(to_tid, low_i32(regs.x0())) == Some(desc_id) {
                            with alloc = self.alloc { self.dispatch_syscall(to_tid, pid, &regs) }
                        } else {
                            self.resume_with_x0(to_tid, neg_errno(EBADF))
                        };
                        if let SentryEffect::Resume { tid, regs } = effect {
                            return SentryEffect::SwitchThread { from_tid, to_tid: tid, regs };
                        }
                        return effect;
                    }
                }
                let effect = self.resume_with_pending(to_tid, regs.x0());
                if to_tid != from_tid {
                    if let SentryEffect::Resume { tid, regs } = effect {
                        return SentryEffect::SwitchThread { from_tid, to_tid: tid, regs };
                    }
                }
                effect
            }
            None => SentryEffect::Fault {
                tid: from_tid,
                signal: SIGKILL,
                addr: 0,
                reason: "no runnable guest thread or timed wakeup",
            },
        }
    }

    // Commit the returned counter only after the complete image installs.
    fn next_random_16(&self) -> Result<([u8; 16], u64), u16> {
        let ctr = self.prng_counter;
        let next = ctr.checked_add(1).ok_or(crate::linux_abi::EOVERFLOW)?;
        let block = ContentId::keyed_of(&self.step_key.0, LINUX_PRNG_DOMAIN, &ctr.to_le_bytes());
        let mut out = [0u8; 16];
        for (dst, src) in out.iter_mut().zip(block.0) {
            *dst = src;
        }
        Ok((out, next))
    }

    fn alloc_pid(&mut self) -> u32 {
        let pid = self.next_pid;
        self.next_pid = self.next_pid.saturating_add(1);
        pid
    }

    fn alloc_open_file(&mut self, kind: OpenFileKind<'a>, flags: u32) -> FileDescId {
        let id = FileDescId(self.next_desc_id);
        self.next_desc_id = self.next_desc_id.saturating_add(1);
        // The descriptor slot owns CLOEXEC. Creation flags never survive open.
        let flags = flags & !(O_CLOEXEC | O_CREAT | O_EXCL | O_TRUNC | crate::linux_abi::O_NOCTTY);
        self.open_files.insert(id, OpenFileDesc {
            kind, flags, refcount: 1, read_epoch: 0, write_epoch: 0,
        });
        id
    }

    fn inc_open_file_ref(&mut self, id: FileDescId) {
        if let Some(d) = self.open_files.get_mut(&id) {
            d.refcount = d.refcount.saturating_add(1);
            if let OpenFileKind::Pipe { pipe_id, is_write_end } = d.kind {
                if let Some(pipe) = self.pipes.get_mut(&pipe_id) {
                    if is_write_end {
                        pipe.writers = pipe.writers.saturating_add(1);
                    } else {
                        pipe.readers = pipe.readers.saturating_add(1);
                    }
                }
            }
        }
    }

    fn dec_open_file_ref(&mut self, id: FileDescId) {
        let mut drop_entry = false;
        let mut pipe_update: Option<(PipeId, bool)> = None;
        if let Some(d) = self.open_files.get_mut(&id) {
            if let OpenFileKind::Pipe { pipe_id, is_write_end } = d.kind {
                pipe_update = Some((pipe_id, is_write_end));
            }
            d.refcount = d.refcount.saturating_sub(1);
            if d.refcount == 0 {
                drop_entry = true;
            }
        }
        if let Some((pipe_id, is_write_end)) = pipe_update {
            let mut drop_pipe = false;
            if let Some(pipe) = self.pipes.get_mut(&pipe_id) {
                if is_write_end {
                    pipe.writers = pipe.writers.saturating_sub(1);
                } else {
                    pipe.readers = pipe.readers.saturating_sub(1);
                }
                if pipe.readers == 0 && pipe.writers == 0 {
                    drop_pipe = true;
                }
            }
            if drop_pipe {
                drop(self.pipes.remove(&pipe_id));
            }
        }
        if drop_entry {
            if let Some(peer) = self.local_peers.remove(&id) {
                if let Some(OpenFileKind::Socket(s)) = self.open_files.get_mut(&peer).map(|d| &mut d.kind) {
                    s.shutdown_rd = true;
                    s.shutdown_wr = true;
                }
            } else if let Some(sock_id) = self.proxy.confirmed.remove(&id) {
                self.proxy.closing.push(sock_id);
            }
            let _cursor = self.epoll_cursors.remove(&id);
            drop(self.open_files.remove(&id));
        }
    }

    fn new_fd_table(&mut self, fds: ABTreeMap<'a, i32, FdSlot>) -> u64 {
        let id = self.next_fd_table;
        self.next_fd_table = self.next_fd_table.saturating_add(1);
        self.fd_tables.insert(id, FdTable { owners: 1, fds });
        id
    }

    fn install_copied_table(&mut self, fds: ABTreeMap<'a, i32, FdSlot>) -> u64 {
        for slot in fds.values() {
            self.inc_open_file_ref(slot.desc_id);
        }
        self.new_fd_table(fds)
    }

    fn release_fd_table(&mut self, id: u64) {
        if let Some(table) = self.fd_tables.get_mut(&id) {
            table.owners = table.owners.saturating_sub(1);
            if table.owners == 0 {
                if let Some(last) = self.fd_tables.remove(&id) {
                    for slot in last.fds.values() {
                        self.dec_open_file_ref(slot.desc_id);
                    }
                }
            }
        }
    }

    fn remove_threads(&mut self, group: Option<u32>) {
        let mut tables = GuardedVec::new_in(self.alloc);
        self.threads.retain(|_, t| {
            if group.is_some_and(|pid| t.pid != pid) {
                return true;
            }
            if let Some(id) = t.fd_table {
                tables.push(id);
            }
            false
        });
        for &id in tables.iter() {
            self.release_fd_table(id);
        }
    }

    fn active_fd_table_id(&self, pid: u32) -> Option<u64> {
        let task = self.threads.get(&self.active_tid)?;
        if task.pid == pid { task.fd_table } else { None }
    }

    fn fd_table(&self, pid: u32) -> Option<&FdTable<'a>> {
        self.fd_tables.get(&self.active_fd_table_id(pid)?)
    }

    fn fd_table_mut(&mut self, pid: u32) -> Option<&mut FdTable<'a>> {
        let id = self.active_fd_table_id(pid)?;
        self.fd_tables.get_mut(&id)
    }

    fn find_free_fd(&self, pid: u32, min_fd: i32) -> Result<i32, u16> {
        let p = self.fd_table(pid).ok_or(EBADF)?;
        let Ok(cap) = i32::try_from(MAX_FDS_PER_PROC) else { return Err(EMFILE) };
        let mut candidate = min_fd.max(0);
        while candidate < cap {
            if !p.fds.contains_key(&candidate) {
                return Ok(candidate);
            }
            candidate += 1;
        }
        Err(EMFILE)
    }

    fn install_fd(&mut self, pid: u32, desc_id: FileDescId, cloexec: bool) -> Result<i32, u16> {
        // The fresh description's initial reference belongs to this installation.
        let fd = match self.find_free_fd(pid, 0) {
            Ok(fd) => fd,
            Err(e) => {
                self.dec_open_file_ref(desc_id);
                return Err(e);
            }
        };
        if let Some(p) = self.fd_table_mut(pid) {
            p.fds.insert(fd, FdSlot { desc_id, cloexec });
            Ok(fd)
        } else {
            self.dec_open_file_ref(desc_id);
            Err(EBADF)
        }
    }

    fn lookup_task_desc_id(&self, tid: u32, fd: i32) -> Option<FileDescId> {
        let id = self.threads.get(&tid)?.fd_table?;
        self.fd_tables.get(&id)?.fds.get(&fd).map(|s| s.desc_id)
    }

    fn lookup_desc_id(&self, pid: u32, fd: i32) -> Option<FileDescId> {
        if self.threads.get(&self.active_tid)?.pid != pid {
            return None;
        }
        self.lookup_task_desc_id(self.active_tid, fd)
    }

    fn local_peer(&self, pid: u32, fd: i32) -> Option<(FileDescId, FileDescId)> {
        let id = self.lookup_desc_id(pid, fd)?;
        Some((id, *self.local_peers.get(&id)?))
    }

    fn lookup_socket_id(&self, pid: u32, fd: i32) -> Option<SocketId> {
        let desc_id = self.lookup_desc_id(pid, fd)?;
        if self.local_peers.contains_key(&desc_id) {
            return None;
        }
        if let OpenFileKind::Socket(ref s) = self.open_files.get(&desc_id)?.kind {
            Some(s.sock_id)
        } else {
            None
        }
    }

    fn find_socket_meta(&self, pid: u32, fd: i32) -> Option<(u32, u32, u32)> {
        let desc_id = self.lookup_desc_id(pid, fd)?;
        if let OpenFileKind::Socket(ref s) = self.open_files.get(&desc_id)?.kind {
            Some((s.domain, s.sock_type, s.protocol))
        } else {
            None
        }
    }

    fn park_net_op(
        &mut self,
        tid: u32,
        sock_id: SocketId,
        fd: i32,
        buf_va: u64,
        max_len: usize,
        addr_va: u64,
        addrlen_va: u64,
        op_kind: PendingNetKind,
    ) {
        if let Some(t) = self.threads.get_mut(&tid) {
            t.state = ThreadState::PendingNet {
                sock_id,
                fd,
                buf_va,
                max_len,
                addr_va,
                addrlen_va,
                op_kind,
            };
        }
    }

    fn dir_for_path(&self, pid: u32, dirfd: i32, raw_path: &str) -> Result<GuardedString<'a>, u16> {
        if raw_path.starts_with('/') {
            Ok(GuardedString::from_str_in("/", self.alloc))
        } else {
            self.dir_for_at(pid, dirfd)
        }
    }

    fn dir_for_at(&self, pid: u32, dirfd: i32) -> Result<GuardedString<'a>, u16> {
        if dirfd == crate::linux_abi::AT_FDCWD {
            return self.processes.get(&pid).map(|p| p.cwd.clone()).ok_or(EBADF);
        }
        let desc_id = self.lookup_desc_id(pid, dirfd).ok_or(EBADF)?;
        match self.open_files.get(&desc_id).map(|d| &d.kind) {
            Some(OpenFileKind::Directory { path, .. }) => Ok(path.clone()),
            Some(_) => Err(ENOTDIR),
            None => Err(EBADF),
        }
    }

    fn read_guest_bytes(&self, pid: u32, va: u64, dst: &mut [u8]) -> Result<(), u16> {
        self.processes.get(&pid).ok_or(EFAULT)?.addr_space.read_bytes(va, dst)
    }

    fn write_guest_bytes(&mut self, pid: u32, va: u64, data: &[u8]) -> Result<(), u16> {
        let proc_rec = self.processes.get_mut(&pid).ok_or(EFAULT)?;
        ARc::make_mut(&mut proc_rec.addr_space).write_bytes(va, data, true)
    }

    fn read_guest_u32(&self, pid: u32, va: u64) -> Result<u32, u16> {
        self.processes.get(&pid).ok_or(EFAULT)?.addr_space.read_u32(va)
    }

    fn write_guest_u32(&mut self, pid: u32, va: u64, value: u32) -> Result<(), u16> {
        let proc_rec = self.processes.get_mut(&pid).ok_or(EFAULT)?;
        ARc::make_mut(&mut proc_rec.addr_space).write_u32(va, value)
    }

    fn read_guest_u64(&self, pid: u32, va: u64) -> Result<u64, u16> {
        self.processes.get(&pid).ok_or(EFAULT)?.addr_space.read_u64(va)
    }

    fn write_guest_u64(&mut self, pid: u32, va: u64, value: u64) -> Result<(), u16> {
        let proc_rec = self.processes.get_mut(&pid).ok_or(EFAULT)?;
        ARc::make_mut(&mut proc_rec.addr_space).write_u64(va, value)
    }

    fn read_guest_u64_pair(&self, pid: u32, va: u64) -> Result<(u64, u64), u16> {
        let a = self.read_guest_u64(pid, va)?;
        let b = self.read_guest_u64(pid, va.checked_add(8).ok_or(EFAULT)?)?;
        Ok((a, b))
    }

    fn read_guest_cstr(&self, pid: u32, va: u64) -> Result<GuardedString<'a>, u16> {
        self.processes.get(&pid).ok_or(EFAULT)?.addr_space.read_cstr(va, MAX_PATH_LEN)
    }

    fn read_cstr_array(&self, pid: u32, arr_va: u64) -> Result<GuardedVec<'a, GuardedString<'a>>, u16> using alloc: Alloc<'a> {
        let mut out = GuardedVec::new();
        if arr_va == 0 {
            return Ok(out);
        }
        let mut ptr_va = arr_va;
        loop {
            let str_va = self.read_guest_u64(pid, ptr_va)?;
            if str_va == 0 {
                return Ok(out);
            }
            if out.len() == MAX_EXEC_ARGS {
                return Err(crate::linux_abi::E2BIG);
            }
            out.push(self.read_guest_cstr(pid, str_va)?);
            ptr_va = ptr_va.checked_add(8).ok_or(EFAULT)?;
        }
    }

    fn read_sockaddr(&self, pid: u32, addr_va: u64, addrlen: u32) -> Result<GuardedVec<'a, u8>, u16> using alloc: Alloc<'a> {
        let Ok(len) = usize::try_from(addrlen) else { return Err(EINVAL) };
        if len > 128 {
            return Err(EINVAL);
        }
        let mut buf = GuardedVec::from_elem(0u8, len).map_err(allocation_errno)?;
        if len > 0 {
            self.read_guest_bytes(pid, addr_va, buf.as_mut_slice())?;
        }
        Ok(buf)
    }
}

fn write_sockaddr_to_space<'a>(
    space: &mut GuestAddressSpace<'a>,
    addr_va: u64,
    addrlen_va: u64,
    bytes: &[u8],
) -> Result<(), u16> {
    if addrlen_va == 0 {
        return Err(EFAULT);
    }
    let Ok(cap) = usize::try_from(space.read_u32(addrlen_va)?) else { return Err(EINVAL) };
    let Ok(full) = u32::try_from(bytes.len()) else { return Err(EINVAL) };
    let output = bytes.get(..bytes.len().min(cap)).ok_or(EINVAL)?;
    if !output.is_empty() {
        space.write_bytes(addr_va, output, true)?;
    }
    space.write_u32(addrlen_va, full)?;
    Ok(())
}

// ---------------------------------------------------------------------------
// Pure Software `SimGuest` Driver Harness (Zero Hypervisor Required!)
// ---------------------------------------------------------------------------

/// Pure software EL0 guest driver for deterministic unit & DST testing of [`LinuxSentry`]
/// without requiring macOS `Hypervisor.framework` entitlements or Linux `/dev/kvm`.
#[derive(Debug)]
pub struct SimGuest<'a> {
    pub sentry: LinuxSentry<'a>,
    pub regs: Aarch64Regs,
}

impl<'a> SimGuest<'a> {
    pub fn new(sentry: LinuxSentry<'a>) -> SimGuest<'a> {
        let regs = sentry.active_regs().unwrap_or_default();
        SimGuest { sentry, regs }
    }

    /// Loads an ELF64 image as the root process and initializes `self.regs`.
    pub fn load_root(
        &mut self,
        exec_path: &str,
        elf_bytes: &[u8],
        argv: &[&str],
        envp: &[&str],
        cwd: &str,
    ) -> Result<Aarch64Regs, LinuxSentryError> {
        let regs = self.sentry.spawn_root_elf(exec_path, elf_bytes, argv, envp, cwd)?;
        self.regs = regs;
        Ok(regs)
    }

    /// Issues one Linux AArch64 `SVC #0` syscall (`x8 = nr`, `x0..=x5 = args`) and updates `self.regs`.
    pub fn syscall(&mut self, nr: u64, args: [u64; 6]) -> SentryEffect<'a> {
        for (slot, arg) in self.regs.x.iter_mut().take(args.len()).zip(args) {
            *slot = arg;
        }
        let [_, _, _, _, _, _, _, _, x8, ..] = &mut self.regs.x;
        *x8 = nr;
        let eff = self.sentry.step(&TrapInput::Syscall { regs: self.regs });
        if let Some(regs) = eff.regs() {
            self.regs = *regs;
        }
        eff
    }

    /// Injects a simulated EL0 Data Abort at `far` (`is_write`) to verify lazy allocation / COW splits.
    pub fn data_abort(&mut self, far: u64, is_write: bool) -> SentryEffect<'a> {
        let eff = self.sentry.step(&TrapInput::DataAbort { regs: self.regs, far, is_write });
        if let Some(regs) = eff.regs() {
            self.regs = *regs;
        }
        eff
    }

    /// Completes a pending [`SentryEffect::Net`] action and updates `self.regs`.
    pub fn complete_net(&mut self, tid: u32, reply: NetReply<'_>) -> SentryEffect<'a> {
        let eff = self.sentry.complete_net_op(tid, reply);
        if let Some(regs) = eff.regs() {
            self.regs = *regs;
        }
        eff
    }

    /// Convenience helper to return `x0` as signed `i64` (positive value or `-errno`).
    pub fn ret_i64(&self) -> i64 {
        u64_to_i64(self.regs.x0())
    }
}
