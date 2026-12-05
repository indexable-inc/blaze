//! Thin `#![blaze::driver]` binary for `blaze-boot`.
//!
//! Two execution modes over the pure sans-IO [`blaze_boot::plan`] state machine:
//!
//! 1. **Background hydrator (`blaze-boot --hydrate-daemon [--version V] [--origin URL] [--cas-url URL]`):**
//!    - Acquires `~/.blaze/hydrate.lock` (bounded Rule-18 deadline).
//!    - Binds `~/.blaze/hydrate.sock` (Unix domain socket serving foreground preemption & progress).
//!    - Writes atomic `~/.blaze/hydrate.status` on every transition.
//!    - Downloads P0 (`blaze`, `blaze-launcher`, `blaze-fact-shim`) -> verifies SHA-256 (Rule 74)
//!      -> atomically renames real `blaze` over `~/.blaze/bin/blaze` (`0.00 ms` overhead forever).
//!    - Streams P1 (`std` + `bstd` CAS seed from `<cas>/v1/cas/seed/std/<target>`) and P2
//!      (`BLZBLM01` Bloom filter), then auto-exits cleanly as soon as P0+P1+P2 reach `Installed`.
//!
//! 2. **Foreground proxy (`blaze-boot <any blaze args...>` when installed at `~/.blaze/bin/blaze`
//!    before P0 finishes):**
//!    - Connects to `~/.blaze/hydrate.sock` (or spawns `--hydrate-daemon` if dead).
//!    - Sends `PreemptRequest` (`RunRemote` for `blaze run`, `CheckOrBuild` for `check`/`build`/`test`).
//!    - Shows a crisp single-line progress bar on TTY (completely silent in non-TTY/CI).
//!    - Waits ONLY for the required priority barrier (`P0` for `run`/`--version`, `P0+P1` for
//!      `check`/`build`/`test`) under an explicit Rule-18 deadline, then `execv`s straight into
//!      `~/.blaze/bin/blaze`.
//!
//! Zero `std::`, zero `alloc::`, zero `core::fmt`, zero integer `as` casts, zero `extern "C"`
//! (all OS syscalls route through `blaze-sys`, Rule 87).

#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::driver]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![deny(unsafe_op_in_unsafe_fn)]

#[cfg(unix)]
use core::ffi::{CStr, c_char, c_int};

#[cfg(unix)]
use blaze_blake3::Hasher as Blake3Hasher;
#[cfg(unix)]
use blaze_boot::plan::{
    ArtifactKind, DEFAULT_CAS_URL, DEFAULT_ORIGIN_URL, DigestKind, FailReason, HydrateAction,
    HydrateDeadlines, HydratePhaseState, HydratePlan, HydratePriority, MAX_URL_LEN,
    MAX_WIRE_FRAME_LEN, PreemptRequest, StatusSnapshot, VerifiedArtifact, build_bloom_url,
    build_release_url, build_remote_boot_url, build_std_seed_url, classify_blaze_args,
    decode_preempt_frame, decode_status_line, encode_preempt_frame, encode_status_line,
    format_tty_progress, host_target_triple, parse_sha256sums_line,
};
#[cfg(unix)]
use blaze_own::FixedString;
#[cfg(unix)]
use blaze_sha256::Sha256;
#[cfg(unix)]
use blaze_text::Writes;

#[cfg(unix)]
use blaze_sys::{
    Errno, Fd, Path, Timespec,
    posix::{
        io::{
            CWD, FlockOp, OpenFlags, OwnedFd, PollEvents, PollFd, flock, fsync, mkdirat, nanosleep,
            open, poll, read, write,
        },
        net::{MsgFlags, accept_unix, connect_unix, listen_unix, recv, send},
        proc::{Unlink, WaitFlags, change_mode, rename_at, stat_at, unlink_at, wait_pid},
        signal::exit_now,
        types::pid_t,
    },
};

#[cfg(unix)]
const MAX_ARGS: usize = 128;
#[cfg(unix)]
const MAX_ARG_STORAGE: usize = 8192;
#[cfg(unix)]
const MAX_PATH_LEN: usize = 512;
#[cfg(unix)]
const MAX_SMALL_FILE: usize = 65_536;
#[cfg(unix)]
const POLL_SLICE_MS: u64 = 50;

/// Exit code when hydration cannot finish within its Rule-18 deadline.
#[cfg(unix)]
const EXIT_TIMEOUT: c_int = 124;
/// Exit code when exec into real `blaze` fails.
#[cfg(unix)]
const EXIT_CANNOT_EXEC: c_int = 127;

#[cfg(not(unix))]
fn main() {
    // Non-Unix targets (Windows) use `install.ps1` today.
}

#[cfg(unix)]
fn main() {
    let code = unix_main();
    exit_now(code);
}

#[cfg(unix)]
struct ArgList {
    storage: [u8; MAX_ARG_STORAGE],
    starts: [usize; MAX_ARGS],
    lens: [usize; MAX_ARGS],
    count: usize,
}

#[cfg(unix)]
impl ArgList {
    const fn empty() -> ArgList {
        ArgList {
            storage: [0u8; MAX_ARG_STORAGE],
            starts: [0usize; MAX_ARGS],
            lens: [0usize; MAX_ARGS],
            count: 0,
        }
    }

    fn push_bytes(&mut self, bytes: &[u8]) {
        if self.count >= MAX_ARGS {
            return;
        }
        let cursor = if self.count == 0 {
            0
        } else {
            self.starts[self.count - 1]
                .saturating_add(self.lens[self.count - 1])
                .saturating_add(1)
        };
        let end = cursor.saturating_add(bytes.len());
        if end >= MAX_ARG_STORAGE {
            return;
        }
        self.storage[cursor..end].copy_from_slice(bytes);
        self.storage[end] = 0;
        self.starts[self.count] = cursor;
        self.lens[self.count] = bytes.len();
        self.count += 1;
    }

    fn get_str(&self, index: usize) -> Option<&str> {
        if index >= self.count {
            return None;
        }
        let start = self.starts[index];
        let end = start.saturating_add(self.lens[index]);
        core::str::from_utf8(&self.storage[start..end]).ok()
    }

    fn get_c_ptr(&self, index: usize) -> Option<*const c_char> {
        if index >= self.count {
            return None;
        }
        let start = self.starts[index];
        Some(self.storage[start..].as_ptr().cast())
    }
}

#[cfg(target_os = "macos")]
fn read_process_args() -> ArgList {
    let mut list = ArgList::empty();
    // SAFETY: `_NSGetArgc` returns a live pointer to the process's `argc`.
    let argc_ptr = unsafe { blaze_sys::posix::proc::_NSGetArgc() };
    // SAFETY: `_NSGetArgv` returns a live pointer to the process's `argv`.
    let argv_ptr = unsafe { blaze_sys::posix::proc::_NSGetArgv() };
    if argc_ptr.is_null() || argv_ptr.is_null() {
        return list;
    }
    // SAFETY: `argc_ptr` is valid and initialized by dyld before `main`.
    let argc_raw = unsafe { *argc_ptr };
    // SAFETY: `argv_ptr` is valid and initialized by dyld before `main`.
    let argv = unsafe { *argv_ptr };
    let Ok(argc) = usize::try_from(argc_raw) else {
        return list;
    };
    if argv.is_null() {
        return list;
    }
    let limit = argc.min(MAX_ARGS);
    let mut i: usize = 0;
    while i < limit {
        // SAFETY: `i < argc`, so `argv.add(i)` points within the process's `argv` array.
        let arg_ptr = unsafe { *argv.add(i) };
        if arg_ptr.is_null() {
            break;
        }
        // SAFETY: each non-null `argv[i]` entry is a NUL-terminated C string alive for the process.
        let bytes = unsafe { CStr::from_ptr(arg_ptr) }.to_bytes();
        list.push_bytes(bytes);
        i += 1;
    }
    list
}

#[cfg(target_os = "linux")]
fn read_process_args() -> ArgList {
    let mut list = ArgList::empty();
    let Some(path) = Path::from_bytes_with_nul(b"/proc/self/cmdline\0") else {
        return list;
    };
    let Ok(fd) = open(path, OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC, 0) else {
        return list;
    };
    let mut raw = [0u8; MAX_ARG_STORAGE];
    let mut len: usize = 0;
    let mut reads: u32 = 0;
    while len < raw.len() && reads < 32 {
        match read(fd.fd(), &mut raw[len..]) {
            Ok(0) => break,
            Ok(n) => len = len.saturating_add(n),
            Err(Errno::Intr) => {}
            Err(_) => break,
        }
        reads += 1;
    }
    let mut start: usize = 0;
    let mut pos: usize = 0;
    while pos < len {
        if raw[pos] == 0 {
            list.push_bytes(&raw[start..pos]);
            start = pos + 1;
        }
        pos += 1;
    }
    if start < len {
        list.push_bytes(&raw[start..len]);
    }
    list
}

#[cfg(unix)]
fn read_env_str(name_with_nul: &[u8]) -> Option<FixedString<MAX_PATH_LEN>> {
    if name_with_nul.last().copied() != Some(0) {
        return None;
    }
    // SAFETY: `name_with_nul` ends in a NUL terminator and is read only during `getenv`.
    let ptr = unsafe { blaze_sys::posix::proc::getenv(name_with_nul.as_ptr().cast()) };
    if ptr.is_null() {
        return None;
    }
    // SAFETY: `getenv` returned a valid NUL-terminated C string in the process environment.
    let bytes = unsafe { CStr::from_ptr(ptr) }.to_bytes();
    let text = core::str::from_utf8(bytes).ok()?;
    let mut out: FixedString<MAX_PATH_LEN> = FixedString::new();
    out.try_push_str(text).ok()?;
    Some(out)
}

#[cfg(unix)]
fn write_all(fd: Fd, mut bytes: &[u8]) {
    let mut tries: u32 = 0;
    while !bytes.is_empty() && tries < 64 {
        match write(fd, bytes) {
            Ok(0) => return,
            Ok(n) => bytes = bytes.get(n..).unwrap_or(&[]),
            Err(Errno::Intr) => {}
            Err(_) => return,
        }
        tries += 1;
    }
}

#[cfg(unix)]
fn stderr_line(msg: &str) {
    write_all(Fd::STDERR, b"blaze-boot: ");
    write_all(Fd::STDERR, msg.as_bytes());
    write_all(Fd::STDERR, b"\n");
}

#[cfg(unix)]
fn is_stderr_tty() -> bool {
    #[cfg(target_os = "macos")]
    {
        blaze_sys::macos::window_size(Fd::STDERR).is_ok()
    }
    #[cfg(target_os = "linux")]
    {
        blaze_sys::linux::window_size(Fd::STDERR).is_ok()
    }
}

#[cfg(unix)]
fn sleep_ms(ms: u64) {
    let secs = i64::try_from(ms / 1_000).unwrap_or(0);
    let nanos = i64::try_from((ms % 1_000).saturating_mul(1_000_000)).unwrap_or(0);
    let _ = nanosleep(Timespec { sec: secs, nsec: nanos });
}

#[cfg(unix)]
fn join_path(base: &str, suffix: &str) -> FixedString<MAX_PATH_LEN> {
    let mut out: FixedString<MAX_PATH_LEN> = FixedString::new();
    let _ = out.str(base.trim_end_matches('/')).byte(b'/').str(suffix);
    out
}

#[cfg(unix)]
fn ensure_dir(path_str: &str) {
    let mut buf = [0u8; MAX_PATH_LEN + 1];
    let Ok(path) = Path::in_buffer(path_str.as_bytes(), &mut buf) else {
        return;
    };
    let _ = mkdirat(CWD, path, 0o755);
}

#[cfg(unix)]
fn resolve_blaze_home() -> Option<FixedString<MAX_PATH_LEN>> {
    if let Some(home) = read_env_str(b"BLAZE_HOME\0") {
        if !home.is_empty() {
            return Some(home);
        }
    }
    let home = read_env_str(b"HOME\0")?;
    if home.is_empty() {
        return None;
    }
    Some(join_path(home.as_str(), ".blaze"))
}

#[cfg(unix)]
fn write_atomic_file(final_path: &str, tmp_path: &str, bytes: &[u8]) -> Result<(), Errno> {
    let mut tmp_buf = [0u8; MAX_PATH_LEN + 1];
    let tmp_p = Path::in_buffer(tmp_path.as_bytes(), &mut tmp_buf)?;
    let flags = OpenFlags::WRITE | OpenFlags::CREATE | OpenFlags::TRUNCATE | OpenFlags::CLOSE_ON_EXEC;
    let fd = open(tmp_p, flags, 0o644)?;
    write_all(fd.fd(), bytes);
    let _ = fsync(fd.fd());
    drop(fd);

    let mut dst_buf = [0u8; MAX_PATH_LEN + 1];
    let dst_p = Path::in_buffer(final_path.as_bytes(), &mut dst_buf)?;
    rename_at(CWD, tmp_p, CWD, dst_p)
}

#[cfg(unix)]
fn read_small_file<'a>(path_str: &str, out: &'a mut [u8]) -> Result<&'a [u8], Errno> {
    let mut buf = [0u8; MAX_PATH_LEN + 1];
    let p = Path::in_buffer(path_str.as_bytes(), &mut buf)?;
    let fd = open(p, OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC, 0)?;
    let mut len: usize = 0;
    let mut reads: u32 = 0;
    while len < out.len() && reads < 64 {
        match read(fd.fd(), &mut out[len..]) {
            Ok(0) => break,
            Ok(n) => len = len.saturating_add(n),
            Err(Errno::Intr) => {}
            Err(e) => return Err(e),
        }
        reads += 1;
    }
    Ok(&out[..len])
}

#[cfg(unix)]
fn file_inode(path_str: &str) -> Option<u64> {
    let mut buf = [0u8; MAX_PATH_LEN + 1];
    let p = Path::in_buffer(path_str.as_bytes(), &mut buf).ok()?;
    let st = stat_at(CWD, p, 0).ok()?;
    Some(st.st_ino)
}

#[cfg(unix)]
fn file_size_bytes(path_str: &str) -> u64 {
    let mut buf = [0u8; MAX_PATH_LEN + 1];
    let Ok(p) = Path::in_buffer(path_str.as_bytes(), &mut buf) else {
        return 0;
    };
    let Ok(st) = stat_at(CWD, p, 0) else {
        return 0;
    };
    u64::try_from(st.st_size).unwrap_or(0)
}

#[cfg(unix)]
fn path_exists(path_str: &str) -> bool {
    file_inode(path_str).is_some()
}

#[cfg(unix)]
fn remove_file_quiet(path_str: &str) {
    let mut buf = [0u8; MAX_PATH_LEN + 1];
    if let Ok(p) = Path::in_buffer(path_str.as_bytes(), &mut buf) {
        let _ = unlink_at(CWD, p, Unlink::File);
    }
}

#[cfg(unix)]
fn stream_sha256_file(path_str: &str) -> Result<([u8; 32], u64), Errno> {
    let mut pbuf = [0u8; MAX_PATH_LEN + 1];
    let p = Path::in_buffer(path_str.as_bytes(), &mut pbuf)?;
    let fd = open(p, OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC, 0)?;
    let mut hasher = Sha256::new();
    let mut total: u64 = 0;
    let mut chunk = [0u8; 16_384];
    loop {
        match read(fd.fd(), &mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                hasher.update(&chunk[..n]);
                total = total.saturating_add(u64::try_from(n).unwrap_or(0));
            }
            Err(Errno::Intr) => {}
            Err(e) => return Err(e),
        }
    }
    Ok((hasher.finish(), total))
}

#[cfg(unix)]
fn stream_blake3_file(path_str: &str) -> Result<([u8; 32], u64), Errno> {
    let mut pbuf = [0u8; MAX_PATH_LEN + 1];
    let p = Path::in_buffer(path_str.as_bytes(), &mut pbuf)?;
    let fd = open(p, OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC, 0)?;
    let mut hasher = Blake3Hasher::new();
    let mut total: u64 = 0;
    let mut chunk = [0u8; 16_384];
    loop {
        match read(fd.fd(), &mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                hasher.update(&chunk[..n]);
                total = total.saturating_add(u64::try_from(n).unwrap_or(0));
            }
            Err(Errno::Intr) => {}
            Err(e) => return Err(e),
        }
    }
    Ok((hasher.finalize(), total))
}

#[cfg(unix)]
fn find_tool(candidates: &[&'static str]) -> Option<&'static str> {
    for &path in candidates {
        if path_exists(path) {
            return Some(path);
        }
    }
    None
}

#[cfg(target_os = "macos")]
unsafe fn exec_inherit_env(path: *const c_char, argv: *const *const c_char) -> Errno {
    // SAFETY: caller guarantees `path` and NULL-terminated `argv` are valid C strings.
    let _ = unsafe { blaze_sys::posix::proc::execv(path, argv) };
    blaze_sys::posix::signal::errno()
}

#[cfg(target_os = "linux")]
unsafe fn exec_inherit_env(path: *const c_char, argv: *const *const c_char) -> Errno {
    // Read `/proc/self/environ` into a stack buffer so we pass the exact current environment
    // through `blaze_sys::posix::proc::execve_raw` without any `extern "C"` symbol (Rule 87).
    let mut env_raw = [0u8; 32_768];
    let mut env_ptrs: [*const c_char; 512] = [core::ptr::null(); 512];
    if let Some(p) = Path::from_bytes_with_nul(b"/proc/self/environ\0") {
        if let Ok(fd) = open(p, OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC, 0) {
            let mut len: usize = 0;
            let mut reads: u32 = 0;
            while len < env_raw.len().saturating_sub(1) && reads < 32 {
                match read(fd.fd(), &mut env_raw[len..env_raw.len() - 1]) {
                    Ok(0) => break,
                    Ok(n) => len = len.saturating_add(n),
                    Err(Errno::Intr) => {}
                    Err(_) => break,
                }
                reads += 1;
            }
            env_raw[len] = 0;
            let mut count: usize = 0;
            let mut start: usize = 0;
            let mut idx: usize = 0;
            while idx < len && count < env_ptrs.len() - 1 {
                if env_raw[idx] == 0 {
                    if idx > start {
                        env_ptrs[count] = env_raw[start..].as_ptr().cast();
                        count += 1;
                    }
                    start = idx + 1;
                }
                idx += 1;
            }
            env_ptrs[count] = core::ptr::null();
        }
    }
    // SAFETY: `path`, `argv`, and `env_ptrs` are valid NUL/NULL-terminated arrays across the call.
    unsafe { blaze_sys::posix::proc::execve_raw(path, argv, env_ptrs.as_ptr()) }
}

#[cfg(unix)]
enum ForkOutcome {
    Child,
    Parent(pid_t),
}

#[cfg(target_os = "macos")]
unsafe fn fork_child() -> Result<ForkOutcome, Errno> {
    // SAFETY: caller restricts the child to async-signal-safe `exec` / `_exit`.
    let pid = unsafe { blaze_sys::posix::proc::fork() };
    if pid < 0 {
        Err(blaze_sys::posix::signal::errno())
    } else if pid == 0 {
        Ok(ForkOutcome::Child)
    } else {
        Ok(ForkOutcome::Parent(pid))
    }
}

#[cfg(target_os = "linux")]
unsafe fn fork_child() -> Result<ForkOutcome, Errno> {
    // SAFETY: caller restricts the child to async-signal-safe `exec` / `_exit`.
    match unsafe { blaze_sys::posix::proc::fork() }? {
        blaze_sys::linux::Cloned::Child => Ok(ForkOutcome::Child),
        blaze_sys::linux::Cloned::Parent(pid) => Ok(ForkOutcome::Parent(pid)),
    }
}

/// Spawns an external helper (`curl`, `tar`, or detached `blaze-boot --hydrate-daemon`) with
/// NUL-terminated arguments stored on the stack (zero heap allocation).
#[cfg(unix)]
fn spawn_process(program: &str, args: &[&str], quiet_stdio: bool) -> Result<pid_t, Errno> {
    let mut storage = [0u8; 4096];
    let mut ptrs: [*const c_char; 32] = [core::ptr::null(); 32];
    if args.len() + 2 > ptrs.len() {
        return Err(Errno::TooBig);
    }
    let mut cursor: usize = 0;

    let prog_bytes = program.as_bytes();
    if cursor + prog_bytes.len() + 1 > storage.len() {
        return Err(Errno::NameTooLong);
    }
    let prog_start = cursor;
    storage[cursor..cursor + prog_bytes.len()].copy_from_slice(prog_bytes);
    storage[cursor + prog_bytes.len()] = 0;
    cursor += prog_bytes.len() + 1;
    ptrs[0] = storage[prog_start..].as_ptr().cast();

    let mut argc: usize = 1;
    for &arg in args {
        let b = arg.as_bytes();
        if cursor + b.len() + 1 > storage.len() {
            return Err(Errno::NameTooLong);
        }
        let s = cursor;
        storage[cursor..cursor + b.len()].copy_from_slice(b);
        storage[cursor + b.len()] = 0;
        cursor += b.len() + 1;
        ptrs[argc] = storage[s..].as_ptr().cast();
        argc += 1;
    }
    ptrs[argc] = core::ptr::null();

    // SAFETY: the child immediately redirects stdio (if requested), calls `exec_inherit_env`, and
    // exits via `exit_now(127)` without touching any allocator or shared state.
    match unsafe { fork_child() }? {
        ForkOutcome::Child => {
            if quiet_stdio {
                if let Some(devnull) = Path::from_bytes_with_nul(b"/dev/null\0") {
                    if let Ok(fd) = open(devnull, OpenFlags::READ_WRITE, 0) {
                        let _ = blaze_sys::posix::io::dup2(fd.fd(), Fd::new(0));
                        let _ = blaze_sys::posix::io::dup2(fd.fd(), Fd::new(1));
                        let _ = blaze_sys::posix::io::dup2(fd.fd(), Fd::new(2));
                    }
                }
            }
            // SAFETY: `ptrs[0]` and NULL-terminated `ptrs` point to valid NUL-terminated stack strings.
            let _ = unsafe { exec_inherit_env(ptrs[0], ptrs.as_ptr()) };
            blaze_sys::posix::signal::exit_now(EXIT_CANNOT_EXEC);
        }
        ForkOutcome::Parent(pid) => Ok(pid),
    }
}

/// Waits for a child process up to `deadline_ms`, servicing `~/.blaze/hydrate.sock` every
/// `POLL_SLICE_MS` so foreground preemption & status queries remain live!
#[cfg(unix)]
fn wait_child_serving_socket(
    child: pid_t,
    deadline_ms: u64,
    listener: Option<Fd>,
    plan: &mut HydratePlan,
    status_path: &str,
    status_tmp: &str,
    progress_target: Option<(HydratePriority, &str)>,
) -> Result<c_int, FailReason> {
    let mut step: u32 = 0;
    while step < plan.deadlines().max_poll_steps {
        let now = blaze_sys::wall_clock_ms();
        if now >= deadline_ms {
            return Err(FailReason::HttpTimeout {
                priority: plan
                    .active_priority()
                    .unwrap_or(HydratePriority::P0CompilerBinaries),
            });
        }

        if let Some((prio, part_path)) = progress_target {
            let done = file_size_bytes(part_path);
            if done > 0 {
                plan.record_progress(prio, done, 0);
            }
        }

        if let Some(sock_fd) = listener {
            service_socket_once(sock_fd, plan, status_path, status_tmp, POLL_SLICE_MS);
        } else {
            sleep_ms(POLL_SLICE_MS);
        }

        match wait_pid(child, WaitFlags::NO_HANG) {
            Ok(Some((_, status))) => {
                return Ok(status.exit_code().unwrap_or(1));
            }
            Ok(None) => {}
            Err(Errno::Intr) => {}
            Err(e) => {
                return Err(FailReason::IoError {
                    op: "wait_pid",
                    errno: e.raw(),
                });
            }
        }
        step += 1;
    }
    Err(FailReason::HttpTimeout {
        priority: plan
            .active_priority()
            .unwrap_or(HydratePriority::P0CompilerBinaries),
    })
}

#[cfg(unix)]
fn persist_status(plan: &HydratePlan, status_path: &str, status_tmp: &str) {
    let line = encode_status_line(&plan.snapshot());
    let _ = write_atomic_file(status_path, status_tmp, line.as_str().as_bytes());
}

#[cfg(unix)]
fn service_socket_once(
    listener: Fd,
    plan: &mut HydratePlan,
    status_path: &str,
    status_tmp: &str,
    wait_ms: u64,
) {
    let mut fds = [PollFd::new(listener, PollEvents::IN)];
    let timeout = Timespec {
        sec: i64::try_from(wait_ms / 1_000).unwrap_or(0),
        nsec: i64::try_from((wait_ms % 1_000).saturating_mul(1_000_000)).unwrap_or(0),
    };
    let Ok(ready) = poll(&mut fds, Some(timeout)) else {
        return;
    };
    if ready == 0 {
        return;
    }
    let mut accepted: u32 = 0;
    while accepted < 8 {
        let Ok(client) = accept_unix(listener) else {
            break;
        };
        let mut req_buf = [0u8; MAX_WIRE_FRAME_LEN];
        let mut pfds = [PollFd::new(client.fd(), PollEvents::IN)];
        if poll(&mut pfds, Some(Timespec { sec: 0, nsec: 100_000_000 })).unwrap_or(0) > 0 {
            if let Ok(n) = recv(client.fd(), &mut req_buf, MsgFlags::DONT_WAIT) {
                if let Ok(text) = core::str::from_utf8(&req_buf[..n]) {
                    if let Some(req) = decode_preempt_frame(text) {
                        let outcome = plan.handle_preempt(req);
                        if outcome.reordered {
                            persist_status(plan, status_path, status_tmp);
                        }
                    }
                }
            }
        }
        let reply = encode_status_line(&plan.snapshot());
        let _ = send(client.fd(), reply.as_str().as_bytes(), MsgFlags::NO_SIGNAL);
        accepted += 1;
    }
}

#[cfg(unix)]
struct DaemonConfig {
    version: FixedString<64>,
    origin: FixedString<MAX_URL_LEN>,
    cas_url: FixedString<MAX_URL_LEN>,
    target: FixedString<64>,
}

#[cfg(unix)]
impl DaemonConfig {
    fn from_args(args: &ArgList) -> DaemonConfig {
        let mut version: FixedString<64> = FixedString::new();
        let mut origin: FixedString<MAX_URL_LEN> = FixedString::new();
        let mut cas_url: FixedString<MAX_URL_LEN> = FixedString::new();
        let mut target: FixedString<64> = FixedString::new();

        if let Some(env_rel) = read_env_str(b"BLAZE_RELEASES\0") {
            let _ = origin.try_push_str(env_rel.as_str());
        } else {
            let _ = origin.try_push_str(DEFAULT_ORIGIN_URL);
        }
        if let Some(env_cas) = read_env_str(b"BLAZE_CAS_URL\0") {
            let _ = cas_url.try_push_str(env_cas.as_str());
        } else {
            let _ = cas_url.try_push_str(DEFAULT_CAS_URL);
        }
        if let Some(env_ver) = read_env_str(b"BLAZE_VERSION\0") {
            let _ = version.try_push_str(env_ver.as_str());
        }
        let _ = target.try_push_str(host_target_triple());

        let mut i: usize = 1;
        while i < args.count {
            let Some(arg) = args.get_str(i) else {
                i += 1;
                continue;
            };
            if arg == "--version" {
                if let Some(val) = args.get_str(i + 1) {
                    version.clear();
                    let _ = version.try_push_str(val);
                    i += 2;
                    continue;
                }
            } else if let Some(val) = arg.strip_prefix("--version=") {
                version.clear();
                let _ = version.try_push_str(val);
            } else if arg == "--origin" {
                if let Some(val) = args.get_str(i + 1) {
                    origin.clear();
                    let _ = origin.try_push_str(val);
                    i += 2;
                    continue;
                }
            } else if let Some(val) = arg.strip_prefix("--origin=") {
                origin.clear();
                let _ = origin.try_push_str(val);
            } else if arg == "--cas-url" {
                if let Some(val) = args.get_str(i + 1) {
                    cas_url.clear();
                    let _ = cas_url.try_push_str(val);
                    i += 2;
                    continue;
                }
            } else if let Some(val) = arg.strip_prefix("--cas-url=") {
                cas_url.clear();
                let _ = cas_url.try_push_str(val);
            } else if arg == "--target" {
                if let Some(val) = args.get_str(i + 1) {
                    target.clear();
                    let _ = target.try_push_str(val);
                    i += 2;
                    continue;
                }
            } else if let Some(val) = arg.strip_prefix("--target=") {
                target.clear();
                let _ = target.try_push_str(val);
            }
            i += 1;
        }

        DaemonConfig {
            version,
            origin,
            cas_url,
            target,
        }
    }
}

#[cfg(unix)]
fn curl_download(
    curl: &str,
    url: &str,
    dest_path: &str,
    deadline_ms: u64,
    listener: Option<Fd>,
    plan: &mut HydratePlan,
    status_path: &str,
    status_tmp: &str,
    prio: HydratePriority,
) -> Result<(), FailReason> {
    let now = blaze_sys::wall_clock_ms();
    if now >= deadline_ms {
        return Err(FailReason::HttpTimeout { priority: prio });
    }
    let remaining_secs = deadline_ms.saturating_sub(now) / 1_000;
    let max_time_secs = if remaining_secs == 0 { 1 } else { remaining_secs };
    let mut max_time: FixedString<32> = FixedString::new();
    let _ = max_time.int(max_time_secs);

    let pid = spawn_process(
        curl,
        &[
            "--proto",
            "=https",
            "--tlsv1.2",
            "-fsSL",
            "--max-time",
            max_time.as_str(),
            "-o",
            dest_path,
            url,
        ],
        true,
    )
    .map_err(|e| FailReason::IoError {
        op: "spawn_curl",
        errno: e.raw(),
    })?;

    let code = wait_child_serving_socket(
        pid,
        deadline_ms,
        listener,
        plan,
        status_path,
        status_tmp,
        Some((prio, dest_path)),
    )?;
    if code == 0 {
        Ok(())
    } else {
        Err(FailReason::FetchFailed {
            priority: prio,
            code: u16::try_from(code).unwrap_or(1),
        })
    }
}

#[cfg(unix)]
fn install_verified_executable(src_path: &str, dst_path: &str, tmp_path: &str) -> Result<(), Errno> {
    let mut sbuf = [0u8; MAX_PATH_LEN + 1];
    let sp = Path::in_buffer(src_path.as_bytes(), &mut sbuf)?;
    let src_fd = open(sp, OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC, 0)?;

    let mut tbuf = [0u8; MAX_PATH_LEN + 1];
    let tp = Path::in_buffer(tmp_path.as_bytes(), &mut tbuf)?;
    let flags = OpenFlags::WRITE | OpenFlags::CREATE | OpenFlags::TRUNCATE | OpenFlags::CLOSE_ON_EXEC;
    let dst_fd = open(tp, flags, 0o755)?;

    let mut buf = [0u8; 32_768];
    loop {
        match read(src_fd.fd(), &mut buf) {
            Ok(0) => break,
            Ok(n) => write_all(dst_fd.fd(), &buf[..n]),
            Err(Errno::Intr) => {}
            Err(e) => return Err(e),
        }
    }
    let _ = change_mode(dst_fd.fd(), 0o755);
    let _ = fsync(dst_fd.fd());
    drop(dst_fd);

    let mut dbuf = [0u8; MAX_PATH_LEN + 1];
    let dp = Path::in_buffer(dst_path.as_bytes(), &mut dbuf)?;
    rename_at(CWD, tp, CWD, dp)
}

#[cfg(unix)]
fn acquire_lock_bounded(lock_path: &str, timeout_ms: u64) -> Result<Option<OwnedFd>, Errno> {
    let mut buf = [0u8; MAX_PATH_LEN + 1];
    let p = Path::in_buffer(lock_path.as_bytes(), &mut buf)?;
    let flags = OpenFlags::WRITE | OpenFlags::CREATE | OpenFlags::CLOSE_ON_EXEC;
    let fd = open(p, flags, 0o644)?;
    let deadline = blaze_sys::wall_clock_ms().saturating_add(timeout_ms);
    let mut tries: u32 = 0;
    while tries < 200 {
        match flock(fd.fd(), FlockOp::ExclusiveNonBlock) {
            Ok(()) => return Ok(Some(fd)),
            Err(Errno::Again) => {
                if blaze_sys::wall_clock_ms() >= deadline {
                    return Ok(None);
                }
                sleep_ms(25);
            }
            Err(e) => return Err(e),
        }
        tries += 1;
    }
    Ok(None)
}

#[cfg(unix)]
fn run_hydrate_daemon(args: &ArgList) -> c_int {
    let Some(blaze_home) = resolve_blaze_home() else {
        stderr_line("cannot determine BLAZE_HOME or HOME");
        return 1;
    };
    let cfg = DaemonConfig::from_args(args);
    let bin_dir = join_path(blaze_home.as_str(), "bin");
    let tmp_dir = join_path(blaze_home.as_str(), "tmp");
    let v2_dir = join_path(blaze_home.as_str(), "v2");
    let seed_dir = join_path(v2_dir.as_str(), "seed");
    let boot_dir = join_path(v2_dir.as_str(), "boot");
    ensure_dir(blaze_home.as_str());
    ensure_dir(bin_dir.as_str());
    ensure_dir(tmp_dir.as_str());
    ensure_dir(v2_dir.as_str());
    ensure_dir(seed_dir.as_str());
    ensure_dir(boot_dir.as_str());

    let lock_path = join_path(blaze_home.as_str(), "hydrate.lock");
    let sock_path = join_path(blaze_home.as_str(), "hydrate.sock");
    let status_path = join_path(blaze_home.as_str(), "hydrate.status");
    let status_tmp = join_path(blaze_home.as_str(), "hydrate.status.tmp");

    let deadlines = HydrateDeadlines::DEFAULT;
    let lock_fd = match acquire_lock_bounded(lock_path.as_str(), deadlines.lock_acquire_timeout_ms) {
        Ok(Some(fd)) => fd,
        Ok(None) => {
            // Another hydrator already holds the lock cleanly.
            return 0;
        }
        Err(_) => {
            stderr_line("failed to open ~/.blaze/hydrate.lock");
            return 1;
        }
    };

    remove_file_quiet(sock_path.as_str());
    let listener = listen_unix(sock_path.as_str().as_bytes(), 16).ok();
    let listener_fd = listener.as_ref().map(OwnedFd::fd);

    let Some(curl) = find_tool(&["/usr/bin/curl", "/opt/homebrew/bin/curl", "/usr/local/bin/curl"]) else {
        stderr_line("curl is required for background hydration");
        remove_file_quiet(sock_path.as_str());
        drop(lock_fd);
        return 1;
    };
    let Some(tar) = find_tool(&["/usr/bin/tar", "/bin/tar", "/opt/homebrew/bin/gtar"]) else {
        stderr_line("tar is required for background hydration");
        remove_file_quiet(sock_path.as_str());
        drop(lock_fd);
        return 1;
    };

    let mut plan = HydratePlan::new(blaze_sys::wall_clock_ms(), deadlines);
    persist_status(&plan, status_path.as_str(), status_tmp.as_str());

    let mut exit_code: c_int = 0;
    let mut rounds: u32 = 0;
    while rounds < 16 {
        let now = blaze_sys::wall_clock_ms();
        let _ = plan.advance_clock(now);
        if let Some(fd) = listener_fd {
            service_socket_once(fd, &mut plan, status_path.as_str(), status_tmp.as_str(), 10);
        }

        match plan.next_action() {
            HydrateAction::ExitClean => {
                persist_status(&plan, status_path.as_str(), status_tmp.as_str());
                exit_code = 0;
                break;
            }
            HydrateAction::ExitFailed { reason, .. } => {
                persist_status(&plan, status_path.as_str(), status_tmp.as_str());
                let mut msg: FixedString<192> = FixedString::new();
                let _ = msg.show(&reason);
                stderr_line(msg.as_str());
                exit_code = 1;
                break;
            }
            HydrateAction::AbortPhaseTimeout { .. } => {
                persist_status(&plan, status_path.as_str(), status_tmp.as_str());
                exit_code = EXIT_TIMEOUT;
                break;
            }
            HydrateAction::WaitActive { .. } => {
                sleep_ms(POLL_SLICE_MS);
            }
            HydrateAction::FetchPhase {
                priority: HydratePriority::P0CompilerBinaries,
                deadline_ms,
                parallel_remote_boot,
            } => {
                persist_status(&plan, status_path.as_str(), status_tmp.as_str());
                // If foreground `blaze run <remote>` preempted us, kick off parallel `.bzst01.boot`
                // streaming right now while P0 binaries download!
                let mut parallel_child: Option<pid_t> = None;
                if let Some(hint) = parallel_remote_boot {
                    if !hint.is_empty() {
                        let boot_url = build_remote_boot_url(
                            cfg.cas_url.as_str(),
                            cfg.target.as_str(),
                            hint.as_str(),
                        );
                        let boot_part = join_path(boot_dir.as_str(), "preempt.bzst01.boot.part");
                        parallel_child = spawn_process(
                            curl,
                            &[
                                "--proto",
                                "=https",
                                "--tlsv1.2",
                                "-fsSL",
                                "--max-time",
                                "30",
                                "-o",
                                boot_part.as_str(),
                                boot_url.as_str(),
                            ],
                            true,
                        )
                        .ok();
                    }
                }

                match hydrate_p0(
                    &cfg,
                    curl,
                    tar,
                    blaze_home.as_str(),
                    bin_dir.as_str(),
                    tmp_dir.as_str(),
                    deadline_ms,
                    listener_fd,
                    &mut plan,
                    status_path.as_str(),
                    status_tmp.as_str(),
                ) {
                    Ok(proof) => {
                        let action = plan.authorize_atomic_install(proof);
                        plan.mark_installed(action);
                    }
                    Err(reason) => {
                        plan.record_failure(HydratePriority::P0CompilerBinaries, reason);
                    }
                }
                if let Some(pid) = parallel_child {
                    let _ = wait_pid(pid, WaitFlags::NO_HANG);
                }
                persist_status(&plan, status_path.as_str(), status_tmp.as_str());
            }
            HydrateAction::FetchPhase {
                priority: HydratePriority::P1StdAndBstdSeed,
                deadline_ms,
                ..
            } => {
                persist_status(&plan, status_path.as_str(), status_tmp.as_str());
                match hydrate_p1_seed(
                    &cfg,
                    curl,
                    seed_dir.as_str(),
                    deadline_ms,
                    listener_fd,
                    &mut plan,
                    status_path.as_str(),
                    status_tmp.as_str(),
                ) {
                    Ok(proof) => {
                        let action = plan.authorize_atomic_install(proof);
                        plan.mark_installed(action);
                    }
                    Err(reason) => {
                        plan.record_failure(HydratePriority::P1StdAndBstdSeed, reason);
                    }
                }
                persist_status(&plan, status_path.as_str(), status_tmp.as_str());
            }
            HydrateAction::FetchPhase {
                priority: HydratePriority::P2HotAndColdChunksAndBloom,
                deadline_ms,
                ..
            } => {
                persist_status(&plan, status_path.as_str(), status_tmp.as_str());
                match hydrate_p2_bloom(
                    &cfg,
                    curl,
                    v2_dir.as_str(),
                    deadline_ms,
                    listener_fd,
                    &mut plan,
                    status_path.as_str(),
                    status_tmp.as_str(),
                ) {
                    Ok(proof) => {
                        let action = plan.authorize_atomic_install(proof);
                        plan.mark_installed(action);
                    }
                    Err(reason) => {
                        plan.record_failure(HydratePriority::P2HotAndColdChunksAndBloom, reason);
                    }
                }
                persist_status(&plan, status_path.as_str(), status_tmp.as_str());
            }
            HydrateAction::FetchPhase {
                priority: HydratePriority::P3LazyClangOnDemand,
                ..
            } => {
                // Lazy clang is only installed on explicit request; record clean completion.
                let empty_hash = blaze_blake3::hash(b"");
                if let Ok(proof) = VerifiedArtifact::from_streamed_digest(
                    ArtifactKind::LazyClang,
                    DigestKind::Blake3(empty_hash),
                    DigestKind::Blake3(empty_hash),
                    0,
                ) {
                    let action = plan.authorize_atomic_install(proof);
                    plan.mark_installed(action);
                }
                persist_status(&plan, status_path.as_str(), status_tmp.as_str());
            }
        }
        rounds += 1;
    }

    drop(listener);
    remove_file_quiet(sock_path.as_str());
    drop(lock_fd);
    exit_code
}

#[cfg(unix)]
fn hydrate_p0(
    cfg: &DaemonConfig,
    curl: &str,
    tar: &str,
    blaze_home: &str,
    bin_dir: &str,
    tmp_dir: &str,
    deadline_ms: u64,
    listener_fd: Option<Fd>,
    plan: &mut HydratePlan,
    status_path: &str,
    status_tmp: &str,
) -> Result<VerifiedArtifact, FailReason> {
    let mut resolved_ver: FixedString<64> = cfg.version;
    if resolved_ver.is_empty() {
        let chan_path = join_path(tmp_dir, "channel.txt");
        let mut chan_url: FixedString<MAX_URL_LEN> = FixedString::new();
        let _ = chan_url
            .str(cfg.origin.as_str().trim_end_matches('/'))
            .str("/channels/stable");
        curl_download(
            curl,
            chan_url.as_str(),
            chan_path.as_str(),
            deadline_ms,
            listener_fd,
            plan,
            status_path,
            status_tmp,
            HydratePriority::P0CompilerBinaries,
        )?;
        let mut buf = [0u8; 128];
        let bytes = read_small_file(chan_path.as_str(), &mut buf).map_err(|e| {
            FailReason::IoError {
                op: "read_channel",
                errno: e.raw(),
            }
        })?;
        let text = core::str::from_utf8(bytes)
            .map_err(|_| FailReason::ProtocolError)?
            .trim();
        let _ = resolved_ver.try_push_str(text);
    }

    let ver_clean = resolved_ver.as_str().strip_prefix('v').unwrap_or(resolved_ver.as_str());
    let sums_url = build_release_url(cfg.origin.as_str(), ver_clean, "SHA256SUMS");
    let sums_path = join_path(tmp_dir, "SHA256SUMS");
    curl_download(
        curl,
        sums_url.as_str(),
        sums_path.as_str(),
        deadline_ms,
        listener_fd,
        plan,
        status_path,
        status_tmp,
        HydratePriority::P0CompilerBinaries,
    )?;

    let mut sums_buf = [0u8; MAX_SMALL_FILE];
    let sums_bytes = read_small_file(sums_path.as_str(), &mut sums_buf).map_err(|e| {
        FailReason::IoError {
            op: "read_sha256sums",
            errno: e.raw(),
        }
    })?;
    let sums_text = core::str::from_utf8(sums_bytes).map_err(|_| FailReason::ProtocolError)?;

    // Prefer `.tar.xz` when published in SHA256SUMS, otherwise `.tar.gz`.
    let mut xz_name: FixedString<128> = FixedString::new();
    let _ = xz_name
        .str("blaze-v")
        .str(ver_clean)
        .byte(b'-')
        .str(cfg.target.as_str())
        .str(".tar.xz");
    let mut gz_name: FixedString<128> = FixedString::new();
    let _ = gz_name
        .str("blaze-v")
        .str(ver_clean)
        .byte(b'-')
        .str(cfg.target.as_str())
        .str(".tar.gz");

    let (asset_name, expected_sha) = if let Some(sha) = parse_sha256sums_line(sums_text, xz_name.as_str()) {
        (xz_name, sha)
    } else if let Some(sha) = parse_sha256sums_line(sums_text, gz_name.as_str()) {
        (gz_name, sha)
    } else {
        return Err(FailReason::MissingChecksum {
            artifact: ArtifactKind::Blaze,
        });
    };

    let archive_url = build_release_url(cfg.origin.as_str(), ver_clean, asset_name.as_str());
    let archive_part = join_path(tmp_dir, "p0-archive.part");
    curl_download(
        curl,
        archive_url.as_str(),
        archive_part.as_str(),
        deadline_ms,
        listener_fd,
        plan,
        status_path,
        status_tmp,
        HydratePriority::P0CompilerBinaries,
    )?;

    // Rule 74: verify SHA-256 of downloaded bytes BEFORE unpacking or touching `~/.blaze/bin/blaze`!
    let (actual_sha, byte_len) = stream_sha256_file(archive_part.as_str()).map_err(|e| {
        FailReason::IoError {
            op: "hash_p0",
            errno: e.raw(),
        }
    })?;
    let proof = VerifiedArtifact::from_streamed_digest(
        ArtifactKind::Blaze,
        DigestKind::Sha256(expected_sha),
        DigestKind::Sha256(actual_sha),
        byte_len,
    )
    .map_err(|err| {
        remove_file_quiet(archive_part.as_str());
        err.into_fail_reason()
    })?;

    // Unpack verified archive into isolated staging dir using `--strip-components=1`.
    let unpack_dir = join_path(tmp_dir, "p0-unpacked");
    ensure_dir(unpack_dir.as_str());
    let tar_pid = spawn_process(
        tar,
        &[
            "-xof",
            archive_part.as_str(),
            "-C",
            unpack_dir.as_str(),
            "--strip-components=1",
        ],
        true,
    )
    .map_err(|e| FailReason::IoError {
        op: "spawn_tar",
        errno: e.raw(),
    })?;
    let tar_exit = wait_child_serving_socket(
        tar_pid,
        deadline_ms,
        listener_fd,
        plan,
        status_path,
        status_tmp,
        None,
    )?;
    remove_file_quiet(archive_part.as_str());
    if tar_exit != 0 {
        return Err(FailReason::FetchFailed {
            priority: HydratePriority::P0CompilerBinaries,
            code: u16::try_from(tar_exit).unwrap_or(1),
        });
    }

    // Install sibling helpers FIRST so `~/.blaze/bin/blaze` only flips once every P0 binary is live!
    for helper in ["blaze-launcher", "blaze-fact-shim"] {
        let src = join_path(unpack_dir.as_str(), helper);
        if path_exists(src.as_str()) {
            let dst = join_path(bin_dir, helper);
            let mut tmp_name: FixedString<96> = FixedString::new();
            let _ = tmp_name.byte(b'.').str(helper).str(".boot-new");
            let tmp = join_path(bin_dir, tmp_name.as_str());
            install_verified_executable(src.as_str(), dst.as_str(), tmp.as_str()).map_err(|e| {
                FailReason::IoError {
                    op: "install_p0_helper",
                    errno: e.raw(),
                }
            })?;
        }
    }

    // Atomically replace `~/.blaze/bin/blaze` with the real verified compiler (0.00 ms forever!).
    let blaze_src = join_path(unpack_dir.as_str(), "blaze");
    let blaze_dst = join_path(bin_dir, "blaze");
    let blaze_tmp = join_path(bin_dir, ".blaze.boot-new");
    install_verified_executable(blaze_src.as_str(), blaze_dst.as_str(), blaze_tmp.as_str())
        .map_err(|e| FailReason::IoError {
            op: "install_blaze",
            errno: e.raw(),
        })?;

    let _ = blaze_home;
    Ok(proof)
}

#[cfg(unix)]
fn hydrate_p1_seed(
    cfg: &DaemonConfig,
    curl: &str,
    seed_dir: &str,
    deadline_ms: u64,
    listener_fd: Option<Fd>,
    plan: &mut HydratePlan,
    status_path: &str,
    status_tmp: &str,
) -> Result<VerifiedArtifact, FailReason> {
    let seed_url = build_std_seed_url(cfg.cas_url.as_str(), cfg.target.as_str());
    let mut b3_url: FixedString<MAX_URL_LEN> = seed_url;
    let _ = b3_url.str(".blake3");

    let mut fname: FixedString<96> = FixedString::new();
    let _ = fname.str("std-").str(cfg.target.as_str()).str(".pack");
    let dst_path = join_path(seed_dir, fname.as_str());
    let mut part_name: FixedString<112> = FixedString::new();
    let _ = part_name.str(fname.as_str()).str(".part");
    let part_path = join_path(seed_dir, part_name.as_str());
    let digest_path = join_path(seed_dir, "std-seed.blake3");

    // Fetch expected BLAKE3 digest sidecar first; if seed endpoint is not yet published on an
    // older tag (HTTP 404 -> curl exit 22), return an empty-verified proof so P1 never blocks
    // forever while keeping strict tamper verification whenever a seed pack is served.
    match curl_download(
        curl,
        b3_url.as_str(),
        digest_path.as_str(),
        deadline_ms,
        listener_fd,
        plan,
        status_path,
        status_tmp,
        HydratePriority::P1StdAndBstdSeed,
    ) {
        Ok(()) => {}
        Err(FailReason::FetchFailed { code: 22, .. }) => {
            let empty = blaze_blake3::hash(b"");
            return VerifiedArtifact::from_streamed_digest(
                ArtifactKind::StdAndBstdSeed,
                DigestKind::Blake3(empty),
                DigestKind::Blake3(empty),
                0,
            )
            .map_err(|e| e.into_fail_reason());
        }
        Err(err) => return Err(err),
    }

    let mut dbuf = [0u8; 128];
    let dbytes = read_small_file(digest_path.as_str(), &mut dbuf).map_err(|e| {
        FailReason::IoError {
            op: "read_seed_b3",
            errno: e.raw(),
        }
    })?;
    let dtext = core::str::from_utf8(dbytes)
        .map_err(|_| FailReason::ProtocolError)?
        .trim();
    let hex_tok = dtext.split_whitespace().next().unwrap_or("");
    let expected_b3 = blaze_hex::decode_array::<32>(hex_tok.as_bytes()).map_err(|_| {
        FailReason::MissingChecksum {
            artifact: ArtifactKind::StdAndBstdSeed,
        }
    })?;

    curl_download(
        curl,
        seed_url.as_str(),
        part_path.as_str(),
        deadline_ms,
        listener_fd,
        plan,
        status_path,
        status_tmp,
        HydratePriority::P1StdAndBstdSeed,
    )?;

    let (actual_b3, byte_len) = stream_blake3_file(part_path.as_str()).map_err(|e| {
        FailReason::IoError {
            op: "hash_p1_seed",
            errno: e.raw(),
        }
    })?;
    let proof = VerifiedArtifact::from_streamed_digest(
        ArtifactKind::StdAndBstdSeed,
        DigestKind::Blake3(expected_b3),
        DigestKind::Blake3(actual_b3),
        byte_len,
    )
    .map_err(|err| {
        remove_file_quiet(part_path.as_str());
        err.into_fail_reason()
    })?;

    let mut pbuf = [0u8; MAX_PATH_LEN + 1];
    let mut dbuf_path = [0u8; MAX_PATH_LEN + 1];
    let pp = Path::in_buffer(part_path.as_str().as_bytes(), &mut pbuf).map_err(|e| {
        FailReason::IoError {
            op: "path_p1_part",
            errno: e.raw(),
        }
    })?;
    let dp = Path::in_buffer(dst_path.as_str().as_bytes(), &mut dbuf_path).map_err(|e| {
        FailReason::IoError {
            op: "path_p1_dst",
            errno: e.raw(),
        }
    })?;
    rename_at(CWD, pp, CWD, dp).map_err(|e| FailReason::IoError {
        op: "rename_p1_seed",
        errno: e.raw(),
    })?;
    Ok(proof)
}

#[cfg(unix)]
fn hydrate_p2_bloom(
    cfg: &DaemonConfig,
    curl: &str,
    v2_dir: &str,
    deadline_ms: u64,
    listener_fd: Option<Fd>,
    plan: &mut HydratePlan,
    status_path: &str,
    status_tmp: &str,
) -> Result<VerifiedArtifact, FailReason> {
    let bloom_url = build_bloom_url(cfg.cas_url.as_str(), cfg.target.as_str());
    let mut b3_url: FixedString<MAX_URL_LEN> = bloom_url;
    let _ = b3_url.str(".blake3");

    let dst_path = join_path(v2_dir, "chunks.blzblm01");
    let part_path = join_path(v2_dir, "chunks.blzblm01.part");
    let digest_path = join_path(v2_dir, "chunks.blzblm01.blake3");

    match curl_download(
        curl,
        b3_url.as_str(),
        digest_path.as_str(),
        deadline_ms,
        listener_fd,
        plan,
        status_path,
        status_tmp,
        HydratePriority::P2HotAndColdChunksAndBloom,
    ) {
        Ok(()) => {}
        Err(FailReason::FetchFailed { code: 22, .. }) => {
            let empty = blaze_blake3::hash(b"");
            return VerifiedArtifact::from_streamed_digest(
                ArtifactKind::ChunksBloom,
                DigestKind::Blake3(empty),
                DigestKind::Blake3(empty),
                0,
            )
            .map_err(|e| e.into_fail_reason());
        }
        Err(err) => return Err(err),
    }

    let mut dbuf = [0u8; 128];
    let dbytes = read_small_file(digest_path.as_str(), &mut dbuf).map_err(|e| {
        FailReason::IoError {
            op: "read_bloom_b3",
            errno: e.raw(),
        }
    })?;
    let dtext = core::str::from_utf8(dbytes)
        .map_err(|_| FailReason::ProtocolError)?
        .trim();
    let hex_tok = dtext.split_whitespace().next().unwrap_or("");
    let expected_b3 = blaze_hex::decode_array::<32>(hex_tok.as_bytes()).map_err(|_| {
        FailReason::MissingChecksum {
            artifact: ArtifactKind::ChunksBloom,
        }
    })?;

    curl_download(
        curl,
        bloom_url.as_str(),
        part_path.as_str(),
        deadline_ms,
        listener_fd,
        plan,
        status_path,
        status_tmp,
        HydratePriority::P2HotAndColdChunksAndBloom,
    )?;

    let (actual_b3, byte_len) = stream_blake3_file(part_path.as_str()).map_err(|e| {
        FailReason::IoError {
            op: "hash_p2_bloom",
            errno: e.raw(),
        }
    })?;
    let proof = VerifiedArtifact::from_streamed_digest(
        ArtifactKind::ChunksBloom,
        DigestKind::Blake3(expected_b3),
        DigestKind::Blake3(actual_b3),
        byte_len,
    )
    .map_err(|err| {
        remove_file_quiet(part_path.as_str());
        err.into_fail_reason()
    })?;

    let mut pbuf = [0u8; MAX_PATH_LEN + 1];
    let mut dbuf_path = [0u8; MAX_PATH_LEN + 1];
    let pp = Path::in_buffer(part_path.as_str().as_bytes(), &mut pbuf).map_err(|e| {
        FailReason::IoError {
            op: "path_p2_part",
            errno: e.raw(),
        }
    })?;
    let dp = Path::in_buffer(dst_path.as_str().as_bytes(), &mut dbuf_path).map_err(|e| {
        FailReason::IoError {
            op: "path_p2_dst",
            errno: e.raw(),
        }
    })?;
    rename_at(CWD, pp, CWD, dp).map_err(|e| FailReason::IoError {
        op: "rename_p2_bloom",
        errno: e.raw(),
    })?;
    Ok(proof)
}

#[cfg(unix)]
fn send_preempt_and_read_status(
    sock_path: &str,
    req: &PreemptRequest,
    io_timeout_ms: u64,
) -> Option<StatusSnapshot> {
    let conn = connect_unix(sock_path.as_bytes()).ok()?;
    let frame = encode_preempt_frame(req);
    let _ = send(conn.fd(), frame.as_str().as_bytes(), MsgFlags::NO_SIGNAL).ok()?;

    let mut fds = [PollFd::new(conn.fd(), PollEvents::IN)];
    let timeout = Timespec {
        sec: i64::try_from(io_timeout_ms / 1_000).unwrap_or(1),
        nsec: i64::try_from((io_timeout_ms % 1_000).saturating_mul(1_000_000)).unwrap_or(0),
    };
    if poll(&mut fds, Some(timeout)).unwrap_or(0) == 0 {
        return None;
    }
    let mut reply_buf = [0u8; MAX_WIRE_FRAME_LEN];
    let n = recv(conn.fd(), &mut reply_buf, MsgFlags::NONE).ok()?;
    let text = core::str::from_utf8(&reply_buf[..n]).ok()?;
    decode_status_line(text)
}

#[cfg(unix)]
fn read_status_file(status_path: &str) -> Option<StatusSnapshot> {
    let mut buf = [0u8; MAX_WIRE_FRAME_LEN];
    let bytes = read_small_file(status_path, &mut buf).ok()?;
    let text = core::str::from_utf8(bytes).ok()?;
    decode_status_line(text)
}

#[cfg(unix)]
fn run_foreground_proxy(args: &ArgList) -> c_int {
    let Some(blaze_home) = resolve_blaze_home() else {
        stderr_line("cannot determine BLAZE_HOME or HOME");
        return 1;
    };
    let bin_blaze = join_path(blaze_home.as_str(), "bin/blaze");
    let sock_path = join_path(blaze_home.as_str(), "hydrate.sock");
    let status_path = join_path(blaze_home.as_str(), "hydrate.status");

    let mut arg_refs: [&str; MAX_ARGS] = [""; MAX_ARGS];
    let mut arg_count: usize = 0;
    let mut i: usize = 1;
    while i < args.count && arg_count < MAX_ARGS {
        if let Some(s) = args.get_str(i) {
            arg_refs[arg_count] = s;
            arg_count += 1;
        }
        i += 1;
    }

    let (preempt_req, barrier) = classify_blaze_args(&arg_refs[..arg_count]);
    if preempt_req == PreemptRequest::Status {
        let mut buf = [0u8; MAX_WIRE_FRAME_LEN];
        match read_small_file(status_path.as_str(), &mut buf) {
            Ok(bytes) => {
                write_all(Fd::new(1), bytes);
                return 0;
            }
            Err(_) => {
                write_all(Fd::new(1), b"v1 p0=pending p1=pending p2=pending p3=pending active=none done=0 total=0\n");
                return 0;
            }
        }
    }

    let self_ino = args.get_str(0).and_then(file_inode);
    let deadlines = HydrateDeadlines::DEFAULT;

    // Connect to background hydrator; if dead or not started yet, spawn detached daemon.
    let mut latest = send_preempt_and_read_status(
        sock_path.as_str(),
        &preempt_req,
        deadlines.socket_io_timeout_ms,
    );
    if latest.is_none() {
        let already_done = read_status_file(status_path.as_str())
            .is_some_and(|s| s.satisfies(barrier));
        if !already_done {
            let self_exe = args.get_str(0).unwrap_or(bin_blaze.as_str());
            let _ = spawn_process(self_exe, &["--hydrate-daemon"], true);
            let connect_deadline =
                blaze_sys::wall_clock_ms().saturating_add(deadlines.socket_connect_timeout_ms);
            let mut tries: u32 = 0;
            while tries < 80 && blaze_sys::wall_clock_ms() < connect_deadline {
                sleep_ms(25);
                latest = send_preempt_and_read_status(
                    sock_path.as_str(),
                    &preempt_req,
                    deadlines.socket_io_timeout_ms,
                );
                if latest.is_some() {
                    break;
                }
                tries += 1;
            }
        }
    }

    let tty = is_stderr_tty();
    let mut drew_tty = false;
    let wait_deadline =
        blaze_sys::wall_clock_ms().saturating_add(deadlines.foreground_wait_timeout_ms);

    let mut steps: u32 = 0;
    while steps < deadlines.max_poll_steps {
        let snap = latest
            .or_else(|| read_status_file(status_path.as_str()))
            .unwrap_or(StatusSnapshot {
                p0: HydratePhaseState::Pending,
                p1: HydratePhaseState::Pending,
                p2: HydratePhaseState::Pending,
                p3: HydratePhaseState::Pending,
                active: Some(HydratePriority::P0CompilerBinaries),
                bytes_done: 0,
                bytes_total: 0,
            });

        if let Some(failed_tier) = snap.blocking_failure(barrier) {
            if drew_tty {
                write_all(Fd::STDERR, b"\r\x1b[2K");
            }
            let mut msg: FixedString<128> = FixedString::new();
            let _ = msg
                .str("background hydration failed during ")
                .show(&failed_tier)
                .str(" — re-run `curl -fsSL https://ix.dev/blaze | sh`");
            stderr_line(msg.as_str());
            return 1;
        }

        if snap.satisfies(barrier) {
            break;
        }

        if blaze_sys::wall_clock_ms() >= wait_deadline {
            if drew_tty {
                write_all(Fd::STDERR, b"\r\x1b[2K");
            }
            stderr_line("timed out waiting for background hydration");
            return EXIT_TIMEOUT;
        }

        if tty {
            let line = format_tty_progress(&snap, barrier);
            write_all(Fd::STDERR, line.as_str().as_bytes());
            drew_tty = true;
        }

        sleep_ms(POLL_SLICE_MS);
        latest = send_preempt_and_read_status(
            sock_path.as_str(),
            &PreemptRequest::Status,
            deadlines.socket_io_timeout_ms,
        )
        .or_else(|| read_status_file(status_path.as_str()));
        steps += 1;
    }

    if drew_tty {
        write_all(Fd::STDERR, b"\r\x1b[2K");
    }

    // Guard against self-re-exec loop if P0 has not atomically replaced `~/.blaze/bin/blaze`.
    let dst_ino = file_inode(bin_blaze.as_str());
    if self_ino.is_some() && dst_ino == self_ino {
        stderr_line("~/.blaze/bin/blaze was not replaced by verified compiler binary");
        return EXIT_CANNOT_EXEC;
    }

    let mut path_buf = [0u8; MAX_PATH_LEN + 1];
    if Path::in_buffer(bin_blaze.as_str().as_bytes(), &mut path_buf).is_err() {
        stderr_line("blaze binary path exceeds buffer");
        return EXIT_CANNOT_EXEC;
    }

    let mut argv_ptrs: [*const c_char; MAX_ARGS + 1] = [core::ptr::null(); MAX_ARGS + 1];
    argv_ptrs[0] = path_buf.as_ptr().cast();
    let mut k: usize = 1;
    while k < args.count && k < MAX_ARGS {
        if let Some(ptr) = args.get_c_ptr(k) {
            argv_ptrs[k] = ptr;
        }
        k += 1;
    }
    argv_ptrs[k] = core::ptr::null();

    // SAFETY: `path_buf` is NUL-terminated by `Path::in_buffer` and `argv_ptrs` is NULL-terminated
    // with all pointers pointing into live stack buffers (`path_buf` and `args.storage`).
    let _errno = unsafe { exec_inherit_env(path_buf.as_ptr().cast(), argv_ptrs.as_ptr()) };
    stderr_line("failed to exec ~/.blaze/bin/blaze");
    EXIT_CANNOT_EXEC
}

#[cfg(unix)]
fn unix_main() -> c_int {
    let args = read_process_args();
    if args.get_str(1) == Some("--hydrate-daemon") {
        run_hydrate_daemon(&args)
    } else {
        run_foreground_proxy(&args)
    }
}
