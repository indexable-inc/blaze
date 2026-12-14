//! blaze: capability grants enforcement and thread-local host hooks.
//!
//! Enforces process-wide capability grants passed via `__BLAZE_GRANTS` (wire grammar in
//! [`super::grants_wire`]) and supports thread-local [`HostHooks`] for deterministic
//! testing and mocking of `std`'s OS boundary.
//!
//! # Fast path
//!
//! Normal (unrestricted) processes have `MODE == UNRESTRICTED`. Every hook site checks
//! `likely(mode() == UNRESTRICTED)` — a single relaxed atomic load and predicted-taken
//! branch — before falling through directly to the standard OS implementation with zero
//! locks and zero allocations.
//!
//! # Security invariants
//!
//! 1. `__BLAZE_GRANTS` is read directly from `*environ()` under `env_read_lock()`, never
//!    via `getenv`, once at runtime startup (`init()`) or on first use.
//! 2. A malformed or unrecognized `__BLAZE_GRANTS` value fails closed to deny-all (`1:`).
//! 3. When `MODE == RESTRICTED`, [`install_thread_hooks`] refuses with `Err(HooksLocked)`
//!    so untrusted code cannot install hooks to bypass capability checks.
//! 4. When `MODE == RESTRICTED`, `__BLAZE_GRANTS`, `__BLAZE_PROVIDER` and `BLAZE_LAUNCH_*` are hidden from
//!    `env_get`/`env_list` and cannot be modified via `env_set`/`env_unset`.
//! 5. [`child_grants_entry`] returns the immutable raw `__BLAZE_GRANTS=...` entry so
//!    `Command::spawn` always propagates it to child processes, preventing escape via
//!    `Command::env_clear()`.
//! 6. Filesystem paths are joined with `cwd` (if relative) and lexically normalized
//!    (collapsing `.` and `..`) before component-boundary prefix comparison so traversal
//!    paths like `/allowed/../etc/passwd` are always rejected.

use core::intrinsics::likely;
use core::marker::PhantomData;
use core::slice::memchr;

use super::grants_wire::{self, GrantToken};
use crate::cell::RefCell;
use crate::ffi::{CStr, CString, OsStr, OsString, c_int};
use crate::fmt;
use crate::io::{self, ErrorKind};
use crate::net::{IpAddr, SocketAddr};
use crate::os::fd::OwnedFd;
use crate::os::unix::ffi::{OsStrExt, OsStringExt};
use crate::path::Path;
use crate::sync::atomic::Ordering::{Acquire, Relaxed, Release};
use crate::sync::atomic::{AtomicU8, AtomicUsize};
use crate::sync::{Arc, Mutex, OnceLock, PoisonError, RwLock};

/// Not yet initialized from `environ`.
const UNREAD: u8 = 0;
/// Unrestricted host access (no `__BLAZE_GRANTS`, or `1:all`) and no active thread hooks.
const UNRESTRICTED: u8 = 1;
/// Capability grants are enforced from [`POLICY`]; [`install_thread_hooks`] is locked out.
const RESTRICTED: u8 = 2;
/// Unrestricted process with at least one thread-local [`HostHooks`] installed.
const MOCKED: u8 = 3;

/// Maximum number of DNS-resolved IP entries cached for hostname-based `net=` grants.
const MAX_RESOLVED_NET_ENTRIES: usize = 256;

static MODE: AtomicU8 = AtomicU8::new(UNREAD);
static POLICY: OnceLock<GrantPolicy> = OnceLock::new();
static RAW_GRANTS: OnceLock<CString> = OnceLock::new();

/// Number of live [`HostHooksGuard`] instances across all threads.
static HOOK_COUNT: AtomicUsize = AtomicUsize::new(0);
/// Serializes `HOOK_COUNT` updates with `UNRESTRICTED <-> MOCKED` transitions in [`MODE`].
static HOOK_LOCK: Mutex<()> = Mutex::new(());

thread_local! {
    static TLS_HOOKS: RefCell<Option<Arc<dyn HostHooks>>> = const { RefCell::new(None) };
}

/// Fast-path mode load: a single relaxed atomic read.
///
/// When `mode() == UNRESTRICTED`, callers immediately fall through to the OS.
/// Slow paths synchronize via `OnceLock::get()` (Acquire) for [`POLICY`] or read
/// thread-local [`TLS_HOOKS`] directly.
#[inline(always)]
fn mode() -> u8 {
    MODE.load(Relaxed)
}

/// Reads `__BLAZE_GRANTS` from `environ` once before `main` (`rt::init`).
pub fn init() {
    if MODE.load(Acquire) == UNREAD {
        read_grants();
    }
}

/// Result of consulting capability checks or thread-local [`HostHooks`].
#[derive(Debug)]
pub enum HookOutcome<T> {
    /// Proceed with the standard OS implementation.
    Passthrough,
    /// Short-circuit the OS call and return this result directly.
    Handled(T),
}

/// Kind of filesystem access being checked.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum FsOp {
    Read,
    Write,
    ReadWrite,
}

impl fmt::Display for FsOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FsOp::Read => f.write_str("read"),
            FsOp::Write => f.write_str("write"),
            FsOp::ReadWrite => f.write_str("read/write"),
        }
    }
}

/// Kind of network operation being checked.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum NetOp {
    Connect,
    Bind,
    SendTo,
    Lookup,
}

impl fmt::Display for NetOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NetOp::Connect => f.write_str("connect"),
            NetOp::Bind => f.write_str("bind"),
            NetOp::SendTo => f.write_str("send_to"),
            NetOp::Lookup => f.write_str("lookup"),
        }
    }
}

/// Returned by [`install_thread_hooks`] when the process is running under capability
/// restrictions (`__BLAZE_GRANTS`), which cannot be bypassed by in-process hooks.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct HooksLocked;

impl fmt::Display for HooksLocked {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("cannot install host hooks: process capability grants are locked")
    }
}

impl crate::error::Error for HooksLocked {}

/// Thread-local hooks for intercepting or mocking `std`'s OS boundary in tests and
/// deterministic simulations.
///
/// Every method defaults to [`HookOutcome::Passthrough`] (or `Ok(())` for check-only
/// hooks) so implementations only override the operations they need.
pub trait HostHooks: Send + Sync {
    // -- Environment --

    fn env_get(&self, _key: &OsStr) -> HookOutcome<Option<OsString>> {
        HookOutcome::Passthrough
    }

    fn env_list(&self) -> HookOutcome<Vec<(OsString, OsString)>> {
        HookOutcome::Passthrough
    }

    fn env_set(&self, _key: &OsStr, _val: &OsStr) -> HookOutcome<io::Result<()>> {
        HookOutcome::Passthrough
    }

    fn env_unset(&self, _key: &OsStr) -> HookOutcome<io::Result<()>> {
        HookOutcome::Passthrough
    }

    // -- Filesystem --

    fn check_fs(&self, _path: &Path, _op: FsOp) -> io::Result<()> {
        Ok(())
    }

    fn fs_open(&self, path: &Path, op: FsOp, _flags: c_int) -> HookOutcome<io::Result<OwnedFd>> {
        match self.check_fs(path, op) {
            Ok(()) => HookOutcome::Passthrough,
            Err(e) => HookOutcome::Handled(Err(e)),
        }
    }

    // -- Network --

    fn net_lookup_host(&self, _host: &str, _port: u16) -> HookOutcome<io::Result<Vec<SocketAddr>>> {
        HookOutcome::Passthrough
    }

    fn net_connect(&self, addr: &SocketAddr) -> HookOutcome<io::Result<OwnedFd>> {
        match self.check_net(addr, NetOp::Connect) {
            Ok(()) => HookOutcome::Passthrough,
            Err(e) => HookOutcome::Handled(Err(e)),
        }
    }

    fn check_net(&self, _addr: &SocketAddr, _op: NetOp) -> io::Result<()> {
        Ok(())
    }

    fn check_net_unix(&self, _path: &Path, _op: NetOp) -> io::Result<()> {
        Ok(())
    }

    // -- Process --

    fn check_proc_spawn(&self, _program: &OsStr) -> io::Result<()> {
        Ok(())
    }

    // -- Time & Randomness --

    fn wall_time(&self) -> HookOutcome<io::Result<(i64, u32)>> {
        HookOutcome::Passthrough
    }

    fn monotonic_time(&self) -> HookOutcome<io::Result<(i64, u32)>> {
        HookOutcome::Passthrough
    }

    fn random_fill(&self, _buf: &mut [u8]) -> HookOutcome<()> {
        HookOutcome::Passthrough
    }

    // -- Standard I/O --

    fn stdout_write(&self, _buf: &[u8]) -> HookOutcome<io::Result<usize>> {
        HookOutcome::Passthrough
    }

    fn stderr_write(&self, _buf: &[u8]) -> HookOutcome<io::Result<usize>> {
        HookOutcome::Passthrough
    }
}

/// RAII guard returned by [`install_thread_hooks`].
///
/// Restores the previous thread-local hook (if any) and decrements the global active hook
/// count on drop, returning `MODE` to `UNRESTRICTED` when the last guard is dropped.
///
/// `!Send` and `!Sync` so it must be dropped on the thread that installed it.
pub struct HostHooksGuard {
    prev: Option<Arc<dyn HostHooks>>,
    _not_send_sync: PhantomData<*const ()>,
}

impl fmt::Debug for HostHooksGuard {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HostHooksGuard").field("has_previous", &self.prev.is_some()).finish()
    }
}

impl Drop for HostHooksGuard {
    fn drop(&mut self) {
        let prev = self.prev.take();
        let _ = TLS_HOOKS.try_with(|cell| {
            *cell.borrow_mut() = prev;
        });
        let _lock = HOOK_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
        let prev_count = HOOK_COUNT.fetch_sub(1, Relaxed);
        debug_assert!(prev_count >= 1);
        if prev_count == 1 && MODE.load(Relaxed) == MOCKED {
            MODE.store(UNRESTRICTED, Release);
        }
    }
}

/// Installs thread-local [`HostHooks`] for the current thread until the returned
/// [`HostHooksGuard`] is dropped.
///
/// Refuses with `Err(HooksLocked)` if the process was started with capability
/// restrictions (`MODE == RESTRICTED`), ensuring untrusted code cannot bypass grants.
pub fn install_thread_hooks(hooks: Arc<dyn HostHooks>) -> Result<HostHooksGuard, HooksLocked> {
    init();
    {
        let _lock = HOOK_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
        if MODE.load(Acquire) == RESTRICTED {
            return Err(HooksLocked);
        }
        let prev_count = HOOK_COUNT.fetch_add(1, Relaxed);
        if prev_count == 0 {
            MODE.store(MOCKED, Release);
        }
    }
    let prev = TLS_HOOKS.with(|cell| cell.borrow_mut().replace(hooks));
    Ok(HostHooksGuard { prev, _not_send_sync: PhantomData })
}

/// Clones the current thread's installed hook without holding the `RefCell` borrow across
/// user hook callbacks. Returns `None` if no hook is installed or during TLS teardown.
#[inline]
fn current_thread_hooks() -> Option<Arc<dyn HostHooks>> {
    TLS_HOOKS.try_with(|cell| cell.borrow().clone()).ok().flatten()
}

// ============================================================================
// Policy parsing & initialization
// ============================================================================

struct NetRule {
    host: String,
    ip: Option<IpAddr>,
    port: Option<u16>,
}

impl NetRule {
    fn new(host: &str, port: Option<u16>) -> Self {
        let lower = host.to_ascii_lowercase();
        let ip = lower.parse::<IpAddr>().ok();
        Self { host: lower, ip, port }
    }

    fn port_matches(&self, port: u16) -> bool {
        match self.port {
            None => true,
            Some(allowed) => allowed == port,
        }
    }

    fn matches_addr(&self, addr: &SocketAddr) -> bool {
        if !self.port_matches(addr.port()) {
            return false;
        }
        if let Some(ip) = self.ip {
            return ip == addr.ip();
        }
        self.host == "localhost" && addr.ip().is_loopback()
    }

    fn matches_host(&self, host: &str, port: u16) -> bool {
        if !self.port_matches(port) {
            return false;
        }
        if self.host.eq_ignore_ascii_case(host) {
            return true;
        }
        if let Ok(ip) = host.parse::<IpAddr>() {
            if self.ip == Some(ip) {
                return true;
            }
            if self.host == "localhost" && ip.is_loopback() {
                return true;
            }
        }
        false
    }
}

struct GrantPolicy {
    env_read_all: bool,
    env_read_keys: Vec<String>,
    env_read_prefixes: Vec<String>,
    env_write: bool,

    fs_read_all: bool,
    fs_write_all: bool,
    /// Lexically-normalized absolute byte paths allowed for reads.
    fs_read_paths: Vec<Vec<u8>>,
    /// Lexically-normalized absolute byte paths allowed for writes.
    fs_write_paths: Vec<Vec<u8>>,

    net_all: bool,
    net_rules: Vec<NetRule>,
    /// Bounded cache of `(ip, port)` pairs resolved via allowed hostname lookups.
    resolved_net: RwLock<Vec<(IpAddr, Option<u16>)>>,

    proc_all: bool,
    /// Bare program names (no `/`) allowed for `Command::spawn`.
    proc_names: Vec<String>,
    /// Lexically-normalized absolute executable paths allowed for `Command::spawn`.
    proc_paths: Vec<Vec<u8>>,

    time_allowed: bool,
    time_fixed: Option<i64>,
}

enum ParsedPolicy {
    Unrestricted,
    Restricted { policy: GrantPolicy, canonical_raw: Option<CString> },
}

impl GrantPolicy {
    fn deny_all() -> Self {
        Self {
            env_read_all: false,
            env_read_keys: Vec::new(),
            env_read_prefixes: Vec::new(),
            env_write: false,
            fs_read_all: false,
            fs_write_all: false,
            fs_read_paths: Vec::new(),
            fs_write_paths: Vec::new(),
            net_all: false,
            net_rules: Vec::new(),
            resolved_net: RwLock::new(Vec::new()),
            proc_all: false,
            proc_names: Vec::new(),
            proc_paths: Vec::new(),
            time_allowed: false,
            time_fixed: None,
        }
    }

    fn parse(value: &[u8]) -> ParsedPolicy {
        let Some(tokens) = grants_wire::decode_tokens(value) else {
            // Fail closed on any malformed or unknown grants header so corruption or a
            // newer version can never escalate privileges.
            return ParsedPolicy::Restricted {
                policy: Self::deny_all(),
                canonical_raw: Some(c"__BLAZE_GRANTS=1:".to_owned()),
            };
        };

        let mut policy = Self::deny_all();
        for token in tokens {
            match token {
                GrantToken::All => return ParsedPolicy::Unrestricted,
                GrantToken::EnvAll => policy.env_read_all = true,
                GrantToken::EnvKey(k) => policy.env_read_keys.push(k.to_owned()),
                GrantToken::EnvPrefix(p) => policy.env_read_prefixes.push(p.to_owned()),
                GrantToken::EnvWrite => policy.env_write = true,
                GrantToken::FsAll => {
                    policy.fs_read_all = true;
                    policy.fs_write_all = true;
                }
                GrantToken::Fs(p) => {
                    if let Some(norm) = normalize_path_bytes(p.as_bytes()) {
                        policy.fs_read_paths.push(norm.clone());
                        policy.fs_write_paths.push(norm);
                    }
                }
                GrantToken::FsReadAll => policy.fs_read_all = true,
                GrantToken::FsRead(p) => {
                    if let Some(norm) = normalize_path_bytes(p.as_bytes()) {
                        policy.fs_read_paths.push(norm);
                    }
                }
                GrantToken::FsWriteAll => policy.fs_write_all = true,
                GrantToken::FsWrite(p) => {
                    if let Some(norm) = normalize_path_bytes(p.as_bytes()) {
                        policy.fs_write_paths.push(norm);
                    }
                }
                GrantToken::NetAll => policy.net_all = true,
                GrantToken::NetHost { host, port } => {
                    policy.net_rules.push(NetRule::new(host, port));
                }
                GrantToken::ProcAll => policy.proc_all = true,
                GrantToken::Proc(prog) => {
                    if prog.as_bytes().contains(&b'/') {
                        if let Some(norm) = normalize_path_bytes(prog.as_bytes()) {
                            policy.proc_paths.push(norm);
                        }
                    } else {
                        policy.proc_names.push(prog.to_owned());
                    }
                }
                GrantToken::TimeAll => {
                    policy.time_allowed = true;
                    policy.time_fixed = None;
                }
                GrantToken::TimeFixed(secs) => {
                    if !policy.time_allowed {
                        policy.time_fixed = Some(secs);
                    }
                }
            }
        }
        ParsedPolicy::Restricted { policy, canonical_raw: None }
    }

    fn allows_env_read(&self, key: &OsStr) -> bool {
        if is_internal_var(key) {
            return false;
        }
        if self.env_read_all {
            return true;
        }
        let bytes = key.as_bytes();
        self.env_read_keys.iter().any(|k| k.as_bytes() == bytes)
            || self.env_read_prefixes.iter().any(|p| bytes.starts_with(p.as_bytes()))
    }

    fn allows_fs_read(&self, normalized_path: &[u8]) -> bool {
        self.fs_read_all
            || self.fs_read_paths.iter().any(|prefix| path_within_prefix(normalized_path, prefix))
    }

    fn allows_fs_write(&self, normalized_path: &[u8]) -> bool {
        self.fs_write_all
            || self.fs_write_paths.iter().any(|prefix| path_within_prefix(normalized_path, prefix))
    }

    fn check_fs_bytes(&self, raw: &[u8], op: FsOp) -> io::Result<()> {
        match op {
            FsOp::Read if self.fs_read_all => return Ok(()),
            FsOp::Write if self.fs_write_all => return Ok(()),
            FsOp::ReadWrite if self.fs_read_all && self.fs_write_all => return Ok(()),
            _ => {}
        }

        let Some(norm) = normalize_path_bytes(raw) else {
            return Err(denied_fs_bytes(raw, op));
        };

        match op {
            FsOp::Read => {
                if self.allows_fs_read(&norm) {
                    Ok(())
                } else {
                    Err(denied_fs_bytes(&norm, FsOp::Read))
                }
            }
            FsOp::Write => {
                if self.allows_fs_write(&norm) {
                    Ok(())
                } else {
                    Err(denied_fs_bytes(&norm, FsOp::Write))
                }
            }
            FsOp::ReadWrite => {
                let can_read = self.allows_fs_read(&norm);
                let can_write = self.allows_fs_write(&norm);
                match (can_read, can_write) {
                    (true, true) => Ok(()),
                    (false, true) => Err(denied_fs_bytes(&norm, FsOp::Read)),
                    (true, false) => Err(denied_fs_bytes(&norm, FsOp::Write)),
                    (false, false) => Err(denied_fs_bytes(&norm, FsOp::ReadWrite)),
                }
            }
        }
    }

    fn allows_net_host(&self, host: &str, port: u16) -> bool {
        self.net_all || self.net_rules.iter().any(|rule| rule.matches_host(host, port))
    }

    fn allows_net_addr(&self, addr: &SocketAddr) -> bool {
        if self.net_all || self.net_rules.iter().any(|rule| rule.matches_addr(addr)) {
            return true;
        }
        let resolved = self.resolved_net.read().unwrap_or_else(PoisonError::into_inner);
        resolved.iter().any(|&(ip, port)| {
            ip == addr.ip() && (port.is_none() || port == Some(addr.port()))
        })
    }

    fn note_resolved(&self, host: &str, port: u16, addr: SocketAddr) {
        if self.net_all {
            return;
        }
        let Some(matched_rule) = self.net_rules.iter().find(|r| r.matches_host(host, port)) else {
            return;
        };
        let entry = (addr.ip(), matched_rule.port);
        let mut resolved = self.resolved_net.write().unwrap_or_else(PoisonError::into_inner);
        if resolved.len() < MAX_RESOLVED_NET_ENTRIES && !resolved.contains(&entry) {
            resolved.push(entry);
        }
    }

    fn allows_proc(&self, program: &OsStr) -> bool {
        if self.proc_all {
            return true;
        }
        let bytes = program.as_bytes();
        if bytes.is_empty() {
            return false;
        }
        if bytes.contains(&b'/') {
            let Some(norm) = normalize_path_bytes(bytes) else {
                return false;
            };
            self.proc_paths.iter().any(|p| p.as_slice() == norm.as_slice())
        } else {
            self.proc_names.iter().any(|name| name.as_bytes() == bytes)
        }
    }
}

/// Scans `*crate::sys::env::environ()` directly under `env_read_lock()` for
/// `grants_wire::VAR_EQ`, never calling `getenv`.
fn scan_environ_for_grants() -> Option<Vec<u8>> {
    let _guard = crate::sys::env::env_read_lock();
    // SAFETY: `environ` is the process's environment, a null-terminated array of pointers
    // to nul-terminated C strings. Holding `env_read_lock()` prevents std's writers from
    // modifying `environ` while we scan and copy the matching entry.
    unsafe {
        let environ = crate::sys::env::environ();
        if environ.is_null() {
            return None;
        }
        let mut entry = *environ;
        while !entry.is_null() && !(*entry).is_null() {
            let bytes = CStr::from_ptr(*entry).to_bytes();
            if bytes.starts_with(grants_wire::VAR_EQ) {
                return Some(bytes.to_vec());
            }
            entry = entry.add(1);
        }
    }
    None
}

#[cold]
#[inline(never)]
fn read_grants() -> u8 {
    let Some(raw_entry) = scan_environ_for_grants() else {
        let _ = MODE.compare_exchange(UNREAD, UNRESTRICTED, Release, Acquire);
        return MODE.load(Acquire);
    };

    let value = &raw_entry[grants_wire::VAR_EQ.len()..];
    match GrantPolicy::parse(value) {
        ParsedPolicy::Unrestricted => {
            let _ = MODE.compare_exchange(UNREAD, UNRESTRICTED, Release, Acquire);
            MODE.load(Acquire)
        }
        ParsedPolicy::Restricted { policy, canonical_raw } => {
            POLICY.get_or_init(|| policy);
            RAW_GRANTS.get_or_init(|| {
                if let Some(c) = canonical_raw {
                    c
                } else {
                    CString::new(raw_entry)
                        .unwrap_or_else(|_| c"__BLAZE_GRANTS=1:".to_owned())
                }
            });
            let _ = MODE.compare_exchange(UNREAD, RESTRICTED, Release, Acquire);
            MODE.load(Acquire)
        }
    }
}

#[inline]
fn resolve_mode(m: u8) -> u8 {
    if m == UNREAD { read_grants() } else { m }
}

// ============================================================================
// Lexical path normalization & component-boundary prefix matching
// ============================================================================

/// Joins relative paths with `cwd` and lexically collapses `.` and `..` components.
///
/// The returned path always starts with `/`, contains no `.` or `..` or repeated slashes,
/// and has no trailing `/` unless it is the root `"/"`.
fn normalize_path_bytes(raw: &[u8]) -> Option<Vec<u8>> {
    if raw.is_empty() {
        return None;
    }
    if raw[0] == b'/' {
        return Some(collapse_absolute(raw));
    }
    let cwd = crate::sys::paths::getcwd().ok()?;
    let cwd_bytes = cwd.as_os_str().as_bytes();
    if cwd_bytes.is_empty() || cwd_bytes[0] != b'/' {
        return None;
    }
    let mut joined = Vec::with_capacity(cwd_bytes.len() + 1 + raw.len());
    joined.extend_from_slice(cwd_bytes);
    joined.push(b'/');
    joined.extend_from_slice(raw);
    Some(collapse_absolute(&joined))
}

fn collapse_absolute(abs: &[u8]) -> Vec<u8> {
    let mut stack: Vec<&[u8]> = Vec::new();
    for comp in abs.split(|&b| b == b'/') {
        match comp {
            b"" | b"." => {}
            b".." => {
                stack.pop();
            }
            other => stack.push(other),
        }
    }
    if stack.is_empty() {
        return vec![b'/'];
    }
    let total_len: usize = stack.iter().map(|c| 1 + c.len()).sum();
    let mut out = Vec::with_capacity(total_len);
    for comp in stack {
        out.push(b'/');
        out.extend_from_slice(comp);
    }
    out
}

/// Component-boundary prefix check on lexically-normalized absolute byte paths:
/// `path == prefix || path.starts_with(prefix + "/")` (with `"/"` matching any absolute path).
fn path_within_prefix(normalized_path: &[u8], normalized_prefix: &[u8]) -> bool {
    if normalized_prefix == b"/" {
        return normalized_path.starts_with(b"/");
    }
    if normalized_path == normalized_prefix {
        return true;
    }
    normalized_path.len() > normalized_prefix.len()
        && normalized_path.starts_with(normalized_prefix)
        && normalized_path[normalized_prefix.len()] == b'/'
}

// ============================================================================
// PermissionDenied error formatting (naming the exact `--grant` flag)
// ============================================================================

fn denied_policy_missing() -> io::Error {
    io::Error::new(
        ErrorKind::PermissionDenied,
        "permission denied: capability policy unavailable",
    )
}

fn denied_env_read(key: &OsStr) -> io::Error {
    let k = key.to_string_lossy();
    io::Error::new(
        ErrorKind::PermissionDenied,
        format!("permission denied: reading env var '{k}' requires --grant env={k} (or --grant env)"),
    )
}

fn denied_env_write(key: &OsStr) -> io::Error {
    let k = key.to_string_lossy();
    io::Error::new(
        ErrorKind::PermissionDenied,
        format!("permission denied: modifying env var '{k}' requires --grant env-write"),
    )
}

fn denied_internal_var(key: &OsStr) -> io::Error {
    let k = key.to_string_lossy();
    io::Error::new(
        ErrorKind::PermissionDenied,
        format!("permission denied: cannot modify internal blaze variable '{k}'"),
    )
}

fn denied_fs_bytes(path: &[u8], op: FsOp) -> io::Error {
    let grant = match op {
        FsOp::Read => "fs-read",
        FsOp::Write => "fs-write",
        FsOp::ReadWrite => "fs",
    };
    let name = OsStr::from_bytes(path);
    let msg = if crate::sys::paths::getcwd().is_ok_and(|cwd| cwd.as_os_str() == name) {
        format!("permission denied: to {op} the current directory, add --grant {grant}=. before -- in blaze run")
    } else if let Some(p) = name.to_str()
        && !p.is_empty() && !p.contains(',') && !p.chars().any(char::is_control)
    {
        // Paths are program input. Quote them as one shell argument, including embedded quotes.
        let quoted = p.replace('\'', "'\\''");
        format!("permission denied: to {op} this path, add --grant {grant}='{quoted}' before -- in blaze run")
    } else {
        // No valid wire token names this path. Never print a malformed or broader grant.
        format!("permission denied: cannot {op} {name:?}. Choose a path that --grant {grant} can name")
    };
    io::Error::new(ErrorKind::PermissionDenied, msg)
}

#[test]
fn filesystem_denial_suggests_only_the_missing_access() {
    let policy = GrantPolicy::deny_all();
    let error = policy.check_fs_bytes(b".", FsOp::Read).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::PermissionDenied);
    assert!(error.to_string().contains("--grant fs-read=. before --"));
    let denied = denied_fs_bytes(b"/tmp/a'b c", FsOp::Write).to_string();
    assert!(denied.contains("--grant fs-write='/tmp/a'\\''b c'"));
    let denied = denied_fs_bytes(b"/tmp/one,all", FsOp::Read).to_string();
    assert!(!denied.contains("fs-read="));
    assert!(policy.check_fs_bytes(b"/home/u/.blaze/store", FsOp::Read).is_err());
    assert!(policy.check_fs_bytes(b"/home/u/.blaze/bin/blaze-launcher.blaze-program", FsOp::Read).is_err());
}

fn denied_net_host(host: &str, port: u16) -> io::Error {
    let msg = if port == 0 {
        format!("permission denied: network lookup of '{host}' requires --grant net={host} (or --grant net)")
    } else if host.contains(':') {
        format!(
            "permission denied: network lookup of '[{host}]:{port}' requires --grant net=[{host}]:{port} (or --grant net={host})"
        )
    } else {
        format!(
            "permission denied: network lookup of '{host}:{port}' requires --grant net={host}:{port} (or --grant net={host})"
        )
    };
    io::Error::new(ErrorKind::PermissionDenied, msg)
}

fn denied_net_addr(addr: &SocketAddr, op: NetOp) -> io::Error {
    io::Error::new(
        ErrorKind::PermissionDenied,
        format!(
            "permission denied: network {op} to '{addr}' requires --grant net={addr} (or --grant net)"
        ),
    )
}

fn denied_net_unix(path: &Path, op: NetOp) -> io::Error {
    io::Error::new(
        ErrorKind::PermissionDenied,
        format!(
            "permission denied: unix socket {op} at '{}' requires --grant net",
            path.display()
        ),
    )
}

fn denied_proc_spawn(program: &OsStr) -> io::Error {
    let prog = program.to_string_lossy();
    io::Error::new(
        ErrorKind::PermissionDenied,
        format!(
            "permission denied: spawning process '{prog}' requires --grant proc={prog} (or --grant proc)"
        ),
    )
}

fn denied_time(kind: &str) -> io::Error {
    io::Error::new(
        ErrorKind::PermissionDenied,
        format!(
            "permission denied: reading {kind} clock requires --grant time (or --grant time=<epoch_secs>)"
        ),
    )
}

// ============================================================================
// Environment helpers (`sys/env/unix.rs`)
// ============================================================================

/// Internal control variables are hidden and immutable when `MODE == RESTRICTED`.
#[inline]
pub fn is_internal_var(key: &OsStr) -> bool {
    let bytes = key.as_bytes();
    bytes == grants_wire::VAR.as_bytes()
        || bytes == super::derive::VAR.as_bytes()
        || bytes.starts_with(grants_wire::LAUNCH_PREFIX)
}

#[test]
fn launch_fields_stay_private_with_environment_grants() {
    let ParsedPolicy::Restricted { policy, .. } = GrantPolicy::parse(b"1:env,env-write") else {
        panic!("environment grants must leave the process restricted");
    };
    for key in ["BLAZE_LAUNCH_FD", "BLAZE_LAUNCH_IMAGE", "BLAZE_LAUNCH_IMAGE_DIGEST"] {
        assert!(is_internal_var(OsStr::new(key)));
        assert!(!policy.allows_env_read(OsStr::new(key)));
    }
    assert!(policy.allows_env_read(OsStr::new("BLAZE_HOME")));
}

/// Checks whether reading `key` is permitted under the active capability policy.
#[inline(always)]
pub fn check_env_read(key: &OsStr) -> io::Result<()> {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return Ok(());
    }
    check_env_read_slow(m, key)
}

#[cold]
#[inline(never)]
fn check_env_read_slow(m: u8, key: &OsStr) -> io::Result<()> {
    match resolve_mode(m) {
        RESTRICTED => {
            if is_internal_var(key) {
                return Err(denied_internal_var(key));
            }
            let Some(policy) = POLICY.get() else {
                return Err(denied_policy_missing());
            };
            if policy.allows_env_read(key) { Ok(()) } else { Err(denied_env_read(key)) }
        }
        _ => Ok(()),
    }
}

/// Capability and hook gate for `sys::env::getenv`.
#[inline(always)]
pub fn env_get(key: &OsStr) -> HookOutcome<Option<OsString>> {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return HookOutcome::Passthrough;
    }
    env_get_slow(m, key)
}

#[cold]
#[inline(never)]
fn env_get_slow(m: u8, key: &OsStr) -> HookOutcome<Option<OsString>> {
    match resolve_mode(m) {
        UNRESTRICTED => HookOutcome::Passthrough,
        RESTRICTED => {
            if is_internal_var(key) {
                return HookOutcome::Handled(None);
            }
            let Some(policy) = POLICY.get() else {
                return HookOutcome::Handled(None);
            };
            if policy.allows_env_read(key) {
                HookOutcome::Passthrough
            } else {
                HookOutcome::Handled(None)
            }
        }
        MOCKED => match current_thread_hooks() {
            Some(hooks) => hooks.env_get(key),
            None => HookOutcome::Passthrough,
        },
        _ => HookOutcome::Passthrough,
    }
}

/// Capability and hook gate for `sys::env::env`.
#[inline(always)]
pub fn env_list() -> HookOutcome<Vec<(OsString, OsString)>> {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return HookOutcome::Passthrough;
    }
    env_list_slow(m)
}

#[cold]
#[inline(never)]
fn env_list_slow(m: u8) -> HookOutcome<Vec<(OsString, OsString)>> {
    match resolve_mode(m) {
        UNRESTRICTED => HookOutcome::Passthrough,
        RESTRICTED => {
            let Some(policy) = POLICY.get() else {
                return HookOutcome::Handled(Vec::new());
            };
            HookOutcome::Handled(env_list_restricted(policy))
        }
        MOCKED => match current_thread_hooks() {
            Some(hooks) => hooks.env_list(),
            None => HookOutcome::Passthrough,
        },
        _ => HookOutcome::Passthrough,
    }
}

fn env_list_restricted(policy: &GrantPolicy) -> Vec<(OsString, OsString)> {
    if !policy.env_read_all
        && policy.env_read_keys.is_empty()
        && policy.env_read_prefixes.is_empty()
    {
        return Vec::new();
    }

    let _guard = crate::sys::env::env_read_lock();
    let mut result = Vec::new();
    // SAFETY: `environ` is a null-terminated array of pointers to nul-terminated strings,
    // and holding `env_read_lock()` prevents std's writers from mutating it while we read.
    unsafe {
        let environ_ptr = crate::sys::env::environ();
        if !environ_ptr.is_null() {
            let mut cursor = *environ_ptr;
            if !cursor.is_null() {
                while !(*cursor).is_null() {
                    let bytes = CStr::from_ptr(*cursor).to_bytes();
                    if !bytes.is_empty()
                        && let Some(pos) = memchr::memchr(b'=', &bytes[1..]).map(|p| p + 1)
                    {
                        let key_bytes = &bytes[..pos];
                        let key_os = OsStr::from_bytes(key_bytes);
                        if !is_internal_var(key_os) && policy.allows_env_read(key_os) {
                            result.push((
                                OsString::from_vec(key_bytes.to_vec()),
                                OsString::from_vec(bytes[pos + 1..].to_vec()),
                            ));
                        }
                    }
                    cursor = cursor.add(1);
                }
            }
        }
    }
    result
}

/// Capability and hook gate for `sys::env::setenv`.
#[inline(always)]
pub fn env_set(key: &OsStr, val: &OsStr) -> HookOutcome<io::Result<()>> {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return HookOutcome::Passthrough;
    }
    env_set_slow(m, key, val)
}

#[cold]
#[inline(never)]
fn env_set_slow(m: u8, key: &OsStr, val: &OsStr) -> HookOutcome<io::Result<()>> {
    match resolve_mode(m) {
        UNRESTRICTED => HookOutcome::Passthrough,
        RESTRICTED => {
            if is_internal_var(key) {
                return HookOutcome::Handled(Err(denied_internal_var(key)));
            }
            let Some(policy) = POLICY.get() else {
                return HookOutcome::Handled(Err(denied_policy_missing()));
            };
            if policy.env_write {
                HookOutcome::Passthrough
            } else {
                HookOutcome::Handled(Err(denied_env_write(key)))
            }
        }
        MOCKED => match current_thread_hooks() {
            Some(hooks) => hooks.env_set(key, val),
            None => HookOutcome::Passthrough,
        },
        _ => HookOutcome::Passthrough,
    }
}

/// Capability and hook gate for `sys::env::unsetenv`.
#[inline(always)]
pub fn env_unset(key: &OsStr) -> HookOutcome<io::Result<()>> {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return HookOutcome::Passthrough;
    }
    env_unset_slow(m, key)
}

#[cold]
#[inline(never)]
fn env_unset_slow(m: u8, key: &OsStr) -> HookOutcome<io::Result<()>> {
    match resolve_mode(m) {
        UNRESTRICTED => HookOutcome::Passthrough,
        RESTRICTED => {
            if is_internal_var(key) {
                return HookOutcome::Handled(Err(denied_internal_var(key)));
            }
            let Some(policy) = POLICY.get() else {
                return HookOutcome::Handled(Err(denied_policy_missing()));
            };
            if policy.env_write {
                HookOutcome::Passthrough
            } else {
                HookOutcome::Handled(Err(denied_env_write(key)))
            }
        }
        MOCKED => match current_thread_hooks() {
            Some(hooks) => hooks.env_unset(key),
            None => HookOutcome::Passthrough,
        },
        _ => HookOutcome::Passthrough,
    }
}

// ============================================================================
// Filesystem helpers (`sys/fs/unix.rs`)
// ============================================================================

/// Capability and hook check for filesystem operations taking `&Path`.
#[inline(always)]
pub fn check_fs(path: &Path, op: FsOp) -> io::Result<()> {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return Ok(());
    }
    check_fs_slow(m, path, op)
}

#[cold]
#[inline(never)]
fn check_fs_slow(m: u8, path: &Path, op: FsOp) -> io::Result<()> {
    match resolve_mode(m) {
        UNRESTRICTED => Ok(()),
        RESTRICTED => {
            let Some(policy) = POLICY.get() else {
                return Err(denied_policy_missing());
            };
            policy.check_fs_bytes(path.as_os_str().as_bytes(), op)
        }
        MOCKED => match current_thread_hooks() {
            Some(hooks) => hooks.check_fs(path, op),
            None => Ok(()),
        },
        _ => Ok(()),
    }
}

/// Capability and hook check for filesystem operations taking `&CStr`.
#[inline(always)]
pub fn check_fs_c(path: &CStr, op: FsOp) -> io::Result<()> {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return Ok(());
    }
    check_fs_c_slow(m, path, op)
}

#[cold]
#[inline(never)]
fn check_fs_c_slow(m: u8, path: &CStr, op: FsOp) -> io::Result<()> {
    let path = Path::new(OsStr::from_bytes(path.to_bytes()));
    check_fs_slow(m, path, op)
}

fn fs_op_from_open_flags(flags: c_int) -> FsOp {
    let acc = flags & libc::O_ACCMODE;
    let modifies = (flags & (libc::O_CREAT | libc::O_TRUNC | libc::O_APPEND)) != 0;
    match acc {
        libc::O_RDONLY if !modifies => FsOp::Read,
        libc::O_WRONLY => FsOp::Write,
        libc::O_RDWR => FsOp::ReadWrite,
        _ => FsOp::ReadWrite,
    }
}

/// Capability and hook gate for `sys::fs::unix::File::open_c`.
#[inline(always)]
pub fn fs_open_c(path: &CStr, flags: c_int) -> HookOutcome<io::Result<OwnedFd>> {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return HookOutcome::Passthrough;
    }
    fs_open_c_slow(m, path, flags)
}

#[cold]
#[inline(never)]
fn fs_open_c_slow(m: u8, path: &CStr, flags: c_int) -> HookOutcome<io::Result<OwnedFd>> {
    let op = fs_op_from_open_flags(flags);
    match resolve_mode(m) {
        UNRESTRICTED => HookOutcome::Passthrough,
        RESTRICTED => {
            let Some(policy) = POLICY.get() else {
                return HookOutcome::Handled(Err(denied_policy_missing()));
            };
            match policy.check_fs_bytes(path.to_bytes(), op) {
                Ok(()) => HookOutcome::Passthrough,
                Err(e) => HookOutcome::Handled(Err(e)),
            }
        }
        MOCKED => match current_thread_hooks() {
            Some(hooks) => hooks.fs_open(Path::new(OsStr::from_bytes(path.to_bytes())), op, flags),
            None => HookOutcome::Passthrough,
        },
        _ => HookOutcome::Passthrough,
    }
}

// ============================================================================
// Network helpers (`sys/net/connection/socket/mod.rs` & Unix sockets)
// ============================================================================

/// Capability and hook gate for `sys::net::lookup_host`.
#[inline(always)]
pub fn net_lookup_host(host: &str, port: u16) -> HookOutcome<io::Result<Vec<SocketAddr>>> {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return HookOutcome::Passthrough;
    }
    net_lookup_host_slow(m, host, port)
}

#[cold]
#[inline(never)]
fn net_lookup_host_slow(m: u8, host: &str, port: u16) -> HookOutcome<io::Result<Vec<SocketAddr>>> {
    match resolve_mode(m) {
        UNRESTRICTED => HookOutcome::Passthrough,
        RESTRICTED => {
            let Some(policy) = POLICY.get() else {
                return HookOutcome::Handled(Err(denied_policy_missing()));
            };
            if policy.allows_net_host(host, port) {
                HookOutcome::Passthrough
            } else {
                HookOutcome::Handled(Err(denied_net_host(host, port)))
            }
        }
        MOCKED => match current_thread_hooks() {
            Some(hooks) => hooks.net_lookup_host(host, port),
            None => HookOutcome::Passthrough,
        },
        _ => HookOutcome::Passthrough,
    }
}

/// Records an IP address returned by an allowed DNS lookup for `host:port` so that a
/// subsequent `TcpStream::connect(&addr)` to that resolved IP is permitted under a
/// hostname-based `--grant net=<host>[:<port>]`.
#[inline(always)]
pub fn note_resolved_addr(host: &str, port: u16, addr: SocketAddr) {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return;
    }
    note_resolved_addr_slow(m, host, port, addr);
}

#[cold]
#[inline(never)]
fn note_resolved_addr_slow(m: u8, host: &str, port: u16, addr: SocketAddr) {
    if resolve_mode(m) == RESTRICTED
        && let Some(policy) = POLICY.get()
    {
        policy.note_resolved(host, port, addr);
    }
}

/// Capability and hook gate for `TcpStream::connect` / `connect_timeout`.
#[inline(always)]
pub fn net_connect(addr: &SocketAddr) -> HookOutcome<io::Result<OwnedFd>> {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return HookOutcome::Passthrough;
    }
    net_connect_slow(m, addr)
}

#[cold]
#[inline(never)]
fn net_connect_slow(m: u8, addr: &SocketAddr) -> HookOutcome<io::Result<OwnedFd>> {
    match resolve_mode(m) {
        UNRESTRICTED => HookOutcome::Passthrough,
        RESTRICTED => {
            let Some(policy) = POLICY.get() else {
                return HookOutcome::Handled(Err(denied_policy_missing()));
            };
            if policy.allows_net_addr(addr) {
                HookOutcome::Passthrough
            } else {
                HookOutcome::Handled(Err(denied_net_addr(addr, NetOp::Connect)))
            }
        }
        MOCKED => match current_thread_hooks() {
            Some(hooks) => hooks.net_connect(addr),
            None => HookOutcome::Passthrough,
        },
        _ => HookOutcome::Passthrough,
    }
}

/// Capability and hook check for IP socket operations (`bind`, `connect`, `send_to`).
#[inline(always)]
pub fn check_net(addr: &SocketAddr, op: NetOp) -> io::Result<()> {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return Ok(());
    }
    check_net_slow(m, addr, op)
}

#[cold]
#[inline(never)]
fn check_net_slow(m: u8, addr: &SocketAddr, op: NetOp) -> io::Result<()> {
    match resolve_mode(m) {
        UNRESTRICTED => Ok(()),
        RESTRICTED => {
            let Some(policy) = POLICY.get() else {
                return Err(denied_policy_missing());
            };
            if policy.allows_net_addr(addr) {
                Ok(())
            } else {
                Err(denied_net_addr(addr, op))
            }
        }
        MOCKED => match current_thread_hooks() {
            Some(hooks) => hooks.check_net(addr, op),
            None => Ok(()),
        },
        _ => Ok(()),
    }
}

/// Capability and hook check for Unix domain socket operations.
#[inline(always)]
pub fn check_net_unix(path: &Path, op: NetOp) -> io::Result<()> {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return Ok(());
    }
    check_net_unix_slow(m, path, op)
}

#[cold]
#[inline(never)]
fn check_net_unix_slow(m: u8, path: &Path, op: NetOp) -> io::Result<()> {
    match resolve_mode(m) {
        UNRESTRICTED => Ok(()),
        RESTRICTED => {
            let Some(policy) = POLICY.get() else {
                return Err(denied_policy_missing());
            };
            if policy.net_all { Ok(()) } else { Err(denied_net_unix(path, op)) }
        }
        MOCKED => match current_thread_hooks() {
            Some(hooks) => hooks.check_net_unix(path, op),
            None => Ok(()),
        },
        _ => Ok(()),
    }
}

// ============================================================================
// Process helpers (`sys/process/unix/unix.rs` & `common.rs`)
// ============================================================================

/// Capability and hook check for `Command::spawn`.
#[inline(always)]
pub fn check_proc_spawn(program: &OsStr) -> io::Result<()> {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return Ok(());
    }
    check_proc_spawn_slow(m, program)
}

#[cold]
#[inline(never)]
fn check_proc_spawn_slow(m: u8, program: &OsStr) -> io::Result<()> {
    match resolve_mode(m) {
        UNRESTRICTED => Ok(()),
        RESTRICTED => {
            let Some(policy) = POLICY.get() else {
                return Err(denied_policy_missing());
            };
            if policy.allows_proc(program) {
                Ok(())
            } else {
                Err(denied_proc_spawn(program))
            }
        }
        MOCKED => match current_thread_hooks() {
            Some(hooks) => hooks.check_proc_spawn(program),
            None => Ok(()),
        },
        _ => Ok(()),
    }
}

/// Returns the immutable `"__BLAZE_GRANTS=..."` C string that `Command::spawn` must
/// inject into every child environment when restricted, preventing privilege escape
/// via `Command::env_clear()` or `Command::env("__BLAZE_GRANTS", "1:all")`.
#[inline(always)]
pub fn child_grants_entry() -> Option<&'static CStr> {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return None;
    }
    child_grants_entry_slow(m)
}

#[cold]
#[inline(never)]
fn child_grants_entry_slow(m: u8) -> Option<&'static CStr> {
    if resolve_mode(m) == RESTRICTED {
        RAW_GRANTS.get().map(CString::as_c_str)
    } else {
        None
    }
}

// ============================================================================
// Time & Randomness helpers (`sys/time/unix.rs`, `sys/random/`)
// ============================================================================

/// Capability and hook gate for `SystemTime::now`.
///
/// - `HookOutcome::Passthrough`: read the OS wall clock.
/// - `HookOutcome::Handled(Ok((secs, nanos)))`: use this wall timestamp.
/// - `HookOutcome::Handled(Err(err))`: wall-clock access denied (`--grant time`).
#[inline(always)]
pub fn wall_time() -> HookOutcome<io::Result<(i64, u32)>> {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return HookOutcome::Passthrough;
    }
    wall_time_slow(m)
}

#[cold]
#[inline(never)]
fn wall_time_slow(m: u8) -> HookOutcome<io::Result<(i64, u32)>> {
    match resolve_mode(m) {
        UNRESTRICTED => HookOutcome::Passthrough,
        RESTRICTED => {
            let Some(policy) = POLICY.get() else {
                return HookOutcome::Handled(Err(denied_policy_missing()));
            };
            if policy.time_allowed {
                HookOutcome::Passthrough
            } else if let Some(secs) = policy.time_fixed {
                HookOutcome::Handled(Ok((secs, 0)))
            } else {
                HookOutcome::Handled(Err(denied_time("wall")))
            }
        }
        MOCKED => match current_thread_hooks() {
            Some(hooks) => hooks.wall_time(),
            None => HookOutcome::Passthrough,
        },
        _ => HookOutcome::Passthrough,
    }
}

/// Capability and hook gate for `Instant::now`.
///
/// - `HookOutcome::Passthrough`: read the OS monotonic clock.
/// - `HookOutcome::Handled(Ok((secs, nanos)))`: use this monotonic timestamp.
/// - `HookOutcome::Handled(Err(err))`: monotonic-clock access denied (`--grant time`).
#[inline(always)]
pub fn monotonic_time() -> HookOutcome<io::Result<(i64, u32)>> {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return HookOutcome::Passthrough;
    }
    monotonic_time_slow(m)
}

#[cold]
#[inline(never)]
fn monotonic_time_slow(m: u8) -> HookOutcome<io::Result<(i64, u32)>> {
    match resolve_mode(m) {
        UNRESTRICTED => HookOutcome::Passthrough,
        RESTRICTED => {
            let Some(policy) = POLICY.get() else {
                return HookOutcome::Handled(Err(denied_policy_missing()));
            };
            if policy.time_allowed {
                HookOutcome::Passthrough
            } else if policy.time_fixed.is_some() {
                HookOutcome::Handled(Ok((0, 0)))
            } else {
                HookOutcome::Handled(Err(denied_time("monotonic")))
            }
        }
        MOCKED => match current_thread_hooks() {
            Some(hooks) => hooks.monotonic_time(),
            None => HookOutcome::Passthrough,
        },
        _ => HookOutcome::Passthrough,
    }
}

/// Hook gate for `sys::random::fill_bytes`.
///
/// Returns `true` if a thread-local [`HostHooks::random_fill`] filled `buf`; returns
/// `false` to fall through to `provider::fill` / OS CSPRNG.
#[inline(always)]
pub fn random_fill(buf: &mut [u8]) -> bool {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return false;
    }
    random_fill_slow(m, buf)
}

#[cold]
#[inline(never)]
fn random_fill_slow(m: u8, buf: &mut [u8]) -> bool {
    if resolve_mode(m) == MOCKED
        && let Some(hooks) = current_thread_hooks()
    {
        return matches!(hooks.random_fill(buf), HookOutcome::Handled(()));
    }
    false
}

// ============================================================================
// Standard I/O helpers (`sys/stdio/unix.rs`)
// ============================================================================

/// Hook gate for `sys::stdio::Stdout::write`.
#[inline(always)]
pub fn stdout_write(buf: &[u8]) -> HookOutcome<io::Result<usize>> {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return HookOutcome::Passthrough;
    }
    stdout_write_slow(m, buf)
}

#[cold]
#[inline(never)]
fn stdout_write_slow(m: u8, buf: &[u8]) -> HookOutcome<io::Result<usize>> {
    if resolve_mode(m) == MOCKED
        && let Some(hooks) = current_thread_hooks()
    {
        return hooks.stdout_write(buf);
    }
    HookOutcome::Passthrough
}

/// Hook gate for `sys::stdio::Stderr::write`.
#[inline(always)]
pub fn stderr_write(buf: &[u8]) -> HookOutcome<io::Result<usize>> {
    let m = mode();
    if likely(m == UNRESTRICTED) {
        return HookOutcome::Passthrough;
    }
    stderr_write_slow(m, buf)
}

#[cold]
#[inline(never)]
fn stderr_write_slow(m: u8, buf: &[u8]) -> HookOutcome<io::Result<usize>> {
    if resolve_mode(m) == MOCKED
        && let Some(hooks) = current_thread_hooks()
    {
        return hooks.stderr_write(buf);
    }
    HookOutcome::Passthrough
}
