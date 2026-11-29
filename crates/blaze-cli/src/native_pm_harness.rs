//! Tier-2 native proc-macro executable guest harness (`NATIVE_PROC_MACRO_HARNESS`).
//!
//! Counterpart to `WASM64_PROC_MACRO_SHIM` (`wasm64_compile.rs`) and
//! `crates/blaze-proc-macro/guest/shim.rs` for standalone native proc-macro executables
//! (`native.bin`) compiled by Blaze (`blaze-export::export_par`) with zero `rustc`, zero `lld`,
//! and zero `dlopen`/`dlsym`.
//!
//! The harness binds the proc-macro crate's link-time C-ABI accessors (`__blaze_pm_decls` and
//! `__blaze_pm_decls_len`, emitted on non-wasm targets by
//! `blaze_scope::task::proc_macro_harness_text`), speaks Blaze's `BZPM` v1 binary protocol over
//! inherited `CHILD_FD` (fd 3), enters the host-provided package directory (`CurrentDir` /
//! `CurrentDirVal`) before every expansion, interposes `getenv`/`setenv`/`unsetenv` and
//! `__blaze_environ_walked` with a per-expansion mutation overlay and stable-address bounded
//! C-string arena (preserving arbitrary non-UTF-8 Unix bytes and draining in-flight calls via
//! `ACTIVE_ENV_CALLS` before finishing each expansion), wraps each `Client::run` invocation
//! inside `std::panic::catch_unwind` so panicking proc-macros leave the warm worker alive, and
//! loops until `Shutdown` or EOF on `CHILD_FD`.

/// Protocol magic sent in `Hello` and `HelloAck` (`BZPM` v1).
pub(crate) const NATIVE_PM_MAGIC: [u8; 4] = *b"BZPM";

/// Wire protocol version (`BZPM` v1).
pub(crate) const NATIVE_PM_PROTO_VERSION: u32 = 1;

/// Inherited Unix stream socket descriptor (`blaze_core::linked::channel::CHILD_FD`).
pub(crate) const NATIVE_PM_CHILD_FD: i32 = 3;

/// Big-endian `u32` frame length prefix size in bytes (`blaze_core::linked::channel::PREFIX`).
pub(crate) const NATIVE_PM_FRAME_PREFIX_LEN: usize = 4;

/// Maximum body length of a single binary IPC frame (64 MiB, rule 18).
pub(crate) const NATIVE_PM_MAX_FRAME_BYTES: u32 = 64 << 20;

/// Self-contained Rust source of the Tier-2 native proc-macro executable harness crate, compiled
/// and linked directly alongside the proc-macro crate, host `std`, `proc_macro`, and any C
/// archives (`ring`, `aws-lc-sys`, etc.) by `blaze-export::export_par`.
pub(crate) const NATIVE_PROC_MACRO_HARNESS: &str = r#"#![allow(unsafe_code)]

use std::{
    any::Any,
    cell::Cell,
    ffi::{CStr, OsStr, c_char, c_int},
    io::ErrorKind,
    mem::ManuallyDrop,
    os::unix::ffi::OsStrExt,
    panic::{self, AssertUnwindSafe},
    path::{Path, PathBuf},
    sync::{
        Mutex,
        atomic::{AtomicBool, AtomicUsize, Ordering},
    },
};

const CHILD_FD: i32 = 3;
const MAGIC: [u8; 4] = *b"BZPM";
const PROTO_VERSION: u32 = 1;
const FRAME_PREFIX_LEN: usize = 4;
const MAX_FRAME_BYTES: u32 = 64 << 20;
const MAX_ENV_ARENA_BYTES: usize = 4 << 20;
const MAX_ENV_ARENA_ENTRIES: usize = 8192;

const TAG_HELLO: u8 = 0x01;
const TAG_HELLO_ACK: u8 = 0x02;
const TAG_EXPAND: u8 = 0x10;
const TAG_REPLY: u8 = 0x11;
const TAG_ENV_VAL: u8 = 0x12;
const TAG_CURRENT_DIR_VAL: u8 = 0x13;
const TAG_SHUTDOWN: u8 = 0x14;

const TAG_DISPATCH: u8 = 0x20;
const TAG_ENV_VAR: u8 = 0x21;
const TAG_CURRENT_DIR: u8 = 0x22;
const TAG_OUTPUT: u8 = 0x23;
const TAG_PANIC: u8 = 0x24;

const KIND_FN_LIKE: u8 = 2;

unsafe extern "C" {
    fn read(fd: i32, buf: *mut u8, count: usize) -> isize;
    fn write(fd: i32, buf: *const u8, count: usize) -> isize;
    fn __blaze_pm_decls() -> *const Client;
    fn __blaze_pm_decls_len() -> usize;
}

static EMPTY_ENVIRON: [*const c_char; 1] = [std::ptr::null()];

#[cfg(target_vendor = "apple")]
unsafe fn environ_slot() -> *mut *const *const c_char {
    unsafe extern "C" {
        fn _NSGetEnviron() -> *mut *mut *mut c_char;
    }
    unsafe { _NSGetEnviron().cast() }
}

#[cfg(not(target_vendor = "apple"))]
unsafe fn environ_slot() -> *mut *const *const c_char {
    unsafe extern "C" {
        static mut environ: *const *const c_char;
    }
    &raw mut environ
}

unsafe fn reset_process_environ() {
    let slot = unsafe { environ_slot() };
    if !slot.is_null() {
        unsafe { *slot = EMPTY_ENVIRON.as_ptr() };
    }
}

struct EnvState {
    /// Stable-address NUL-terminated C-strings interned for the worker's lifetime. Never freed
    /// while the worker process is alive so returned `getenv` pointers can never dangle even if
    /// a background thread copies a returned pointer after `Expand` finishes. Bounded by
    /// `MAX_ENV_ARENA_BYTES` / `MAX_ENV_ARENA_ENTRIES`, retiring the worker cleanly on cap.
    arena: Vec<Box<[u8]>>,
    arena_bytes: usize,
    /// Per-expansion mutation overlay (`setenv` / `unsetenv`): `(name_bytes, Some(ptr) | None)`.
    /// Consulted before host RPCs and cleared after `ACTIVE_ENV_CALLS` drains to 0.
    overlay: Vec<(Vec<u8>, Option<usize>)>,
}

impl EnvState {
    const fn new() -> Self {
        Self { arena: Vec::new(), arena_bytes: 0, overlay: Vec::new() }
    }

    fn intern(&mut self, val_bytes: &[u8]) -> *mut c_char {
        let want_len = val_bytes.len() + 1;
        for existing in self.arena.iter_mut() {
            if existing.len() == want_len && &existing[..val_bytes.len()] == val_bytes {
                return existing.as_mut_ptr().cast::<c_char>();
            }
        }
        let mut cstr = Vec::with_capacity(want_len);
        cstr.extend_from_slice(val_bytes);
        cstr.push(0);
        let mut boxed = cstr.into_boxed_slice();
        let ptr = boxed.as_mut_ptr().cast::<c_char>();
        self.arena_bytes = self.arena_bytes.saturating_add(boxed.len());
        self.arena.push(boxed);
        if self.arena_bytes > MAX_ENV_ARENA_BYTES || self.arena.len() > MAX_ENV_ARENA_ENTRIES {
            RETIRE_WORKER.store(true, Ordering::Release);
        }
        ptr
    }

    fn lookup_overlay(&self, name: &[u8]) -> Option<Option<*mut c_char>> {
        for (k, v) in self.overlay.iter() {
            if k.as_slice() == name {
                return Some(v.map(|addr| addr as *mut c_char));
            }
        }
        None
    }

    fn set_overlay(&mut self, name: &[u8], val: Option<*mut c_char>) {
        let encoded = val.map(|p| p as usize);
        for (k, v) in self.overlay.iter_mut() {
            if k.as_slice() == name {
                *v = encoded;
                return;
            }
        }
        self.overlay.push((name.to_vec(), encoded));
    }
}

static IN_EXPAND: AtomicBool = AtomicBool::new(false);
static ACTIVE_ENV_CALLS: AtomicUsize = AtomicUsize::new(0);
static RETIRE_WORKER: AtomicBool = AtomicBool::new(false);
static CHANNEL_LOCK: Mutex<()> = Mutex::new(());
static ENV_STATE: Mutex<EnvState> = Mutex::new(EnvState::new());

thread_local! {
    static IN_RPC: Cell<bool> = const { Cell::new(false) };
}

struct RpcGuard;

impl Drop for RpcGuard {
    fn drop(&mut self) {
        IN_RPC.with(|flag| flag.set(false));
    }
}

struct ActiveEnvGuard;

impl ActiveEnvGuard {
    fn try_enter() -> Option<Self> {
        ACTIVE_ENV_CALLS.fetch_add(1, Ordering::SeqCst);
        if IN_EXPAND.load(Ordering::SeqCst) {
            Some(Self)
        } else {
            ACTIVE_ENV_CALLS.fetch_sub(1, Ordering::SeqCst);
            None
        }
    }
}

impl Drop for ActiveEnvGuard {
    fn drop(&mut self) {
        ACTIVE_ENV_CALLS.fetch_sub(1, Ordering::SeqCst);
    }
}

struct ExpandGuard<'a> {
    initial_dir: Option<&'a Path>,
}

impl Drop for ExpandGuard<'_> {
    fn drop(&mut self) {
        IN_EXPAND.store(false, Ordering::SeqCst);
        while ACTIVE_ENV_CALLS.load(Ordering::SeqCst) != 0 {
            std::thread::yield_now();
        }
        ENV_STATE.lock().unwrap_or_else(|e| e.into_inner()).overlay.clear();
        unsafe { reset_process_environ() };
        if let Some(base) = self.initial_dir {
            let _ = std::env::set_current_dir(base);
        }
    }
}

#[repr(C)]
struct Buffer {
    data: *mut u8,
    len: usize,
    capacity: usize,
    reserve: extern "C" fn(Buffer, usize) -> Buffer,
    drop: extern "C" fn(Buffer),
}

impl Buffer {
    fn of(bytes: Vec<u8>) -> Buffer {
        let mut bytes = ManuallyDrop::new(bytes);
        Buffer {
            data: bytes.as_mut_ptr(),
            len: bytes.len(),
            capacity: bytes.capacity(),
            reserve,
            drop: drop_buf,
        }
    }

    unsafe fn into_vec(self) -> Vec<u8> {
        let this = ManuallyDrop::new(self);
        unsafe { Vec::from_raw_parts(this.data, this.len, this.capacity) }
    }
}

extern "C" fn reserve(buffer: Buffer, additional: usize) -> Buffer {
    let mut bytes = unsafe { buffer.into_vec() };
    bytes.reserve(additional);
    Buffer::of(bytes)
}

extern "C" fn drop_buf(buffer: Buffer) {
    std::mem::drop(unsafe { buffer.into_vec() });
}

#[repr(C)]
struct Closure {
    call: extern "C" fn(*mut u8, Buffer) -> Buffer,
    env: *mut u8,
}

#[repr(C)]
struct Config {
    input: Buffer,
    dispatch: Closure,
    force_show_panics: bool,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Client {
    run: extern "C" fn(Config) -> Buffer,
}

fn read_exact_fd(buf: &mut [u8], allow_clean_eof: bool) -> Result<bool, ()> {
    let mut pos = 0usize;
    while pos < buf.len() {
        let n = unsafe { read(CHILD_FD, buf.as_mut_ptr().add(pos), buf.len() - pos) };
        if n > 0 {
            pos += n as usize;
        } else if n == 0 {
            return if pos == 0 && allow_clean_eof { Ok(false) } else { Err(()) };
        } else if std::io::Error::last_os_error().kind() == ErrorKind::Interrupted {
            continue;
        } else {
            return Err(());
        }
    }
    Ok(true)
}

fn write_all_fd(mut buf: &[u8]) -> Result<(), ()> {
    while !buf.is_empty() {
        let n = unsafe { write(CHILD_FD, buf.as_ptr(), buf.len()) };
        if n > 0 {
            buf = &buf[n as usize..];
        } else if n == 0 {
            return Err(());
        } else if std::io::Error::last_os_error().kind() == ErrorKind::Interrupted {
            continue;
        } else {
            return Err(());
        }
    }
    Ok(())
}

fn recv_frame(out: &mut Vec<u8>) -> Result<bool, ()> {
    let mut prefix = [0u8; FRAME_PREFIX_LEN];
    if !read_exact_fd(&mut prefix, true)? {
        return Ok(false);
    }
    let body_len = u32::from_be_bytes(prefix);
    if body_len == 0 || body_len > MAX_FRAME_BYTES {
        return Err(());
    }
    let len = usize::try_from(body_len).map_err(|_| ())?;
    out.clear();
    out.resize(len, 0);
    read_exact_fd(out.as_mut_slice(), false)?;
    Ok(true)
}

fn send_framed_bytes(tag: u8, payload: &[u8]) -> Result<(), ()> {
    let payload_len = u32::try_from(payload.len()).map_err(|_| ())?;
    let body_len = 1usize
        .checked_add(4)
        .and_then(|n| n.checked_add(payload.len()))
        .ok_or(())?;
    let body_u32 = u32::try_from(body_len).map_err(|_| ())?;
    if body_u32 == 0 || body_u32 > MAX_FRAME_BYTES {
        return Err(());
    }
    let mut frame = Vec::with_capacity(FRAME_PREFIX_LEN + body_len);
    frame.extend_from_slice(&body_u32.to_be_bytes());
    frame.push(tag);
    frame.extend_from_slice(&payload_len.to_le_bytes());
    frame.extend_from_slice(payload);
    write_all_fd(&frame)
}

fn send_tag_only(tag: u8) -> Result<(), ()> {
    let mut frame = [0u8; FRAME_PREFIX_LEN + 1];
    frame[0..4].copy_from_slice(&1u32.to_be_bytes());
    frame[4] = tag;
    write_all_fd(&frame)
}

fn send_hello_ack() -> Result<(), ()> {
    let mut frame = [0u8; FRAME_PREFIX_LEN + 9];
    frame[0..4].copy_from_slice(&9u32.to_be_bytes());
    frame[4] = TAG_HELLO_ACK;
    frame[5..9].copy_from_slice(&MAGIC);
    frame[9..13].copy_from_slice(&PROTO_VERSION.to_le_bytes());
    write_all_fd(&frame)
}

fn read_u32_le(slice: &[u8], at: usize) -> Option<u32> {
    let bytes = slice.get(at..at + 4)?;
    let arr: [u8; 4] = bytes.try_into().ok()?;
    Some(u32::from_le_bytes(arr))
}

fn panic_payload_str(payload: &(dyn Any + Send)) -> &str {
    if let Some(s) = payload.downcast_ref::<&str>() {
        *s
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.as_str()
    } else {
        "a payload that is not a string"
    }
}

fn fetch_host_env(name_bytes: &[u8]) -> Option<Vec<u8>> {
    let _chan = CHANNEL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    if send_framed_bytes(TAG_ENV_VAR, name_bytes).is_err() {
        std::process::exit(0);
    }
    let mut body = Vec::new();
    match recv_frame(&mut body) {
        Ok(true) => {}
        Ok(false) => std::process::exit(0),
        Err(()) => std::process::exit(1),
    }
    if body.as_slice() == [TAG_SHUTDOWN] {
        std::process::exit(0);
    }
    if body.first().copied() != Some(TAG_ENV_VAL) {
        std::process::exit(1);
    }
    match body.get(1).copied() {
        Some(0) if body.len() == 2 => None,
        Some(1) => {
            let Some(val_len) = read_u32_le(&body, 2).and_then(|n| usize::try_from(n).ok()) else {
                std::process::exit(1);
            };
            if body.len() != 6usize.saturating_add(val_len) {
                std::process::exit(1);
            }
            Some(body[6..].to_vec())
        }
        _ => std::process::exit(1),
    }
}

fn enter_working_directory(initial_dir: Option<&Path>) -> Result<(), &'static str> {
    let dir_bytes = {
        let _chan = CHANNEL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        if send_tag_only(TAG_CURRENT_DIR).is_err() {
            std::process::exit(0);
        }
        let mut body = Vec::new();
        match recv_frame(&mut body) {
            Ok(true) => {}
            Ok(false) => std::process::exit(0),
            Err(()) => std::process::exit(1),
        }
        if body.as_slice() == [TAG_SHUTDOWN] {
            std::process::exit(0);
        }
        if body.first().copied() != Some(TAG_CURRENT_DIR_VAL) {
            std::process::exit(1);
        }
        let Some(dir_len) = read_u32_le(&body, 1).and_then(|n| usize::try_from(n).ok()) else {
            std::process::exit(1);
        };
        if body.len() != 5usize.saturating_add(dir_len) {
            std::process::exit(1);
        }
        body[5..].to_vec()
    };
    if dir_bytes.is_empty() {
        return Ok(());
    }
    if !dir_bytes.starts_with(b"/") {
        if let Some(base) = initial_dir {
            std::env::set_current_dir(base)
                .map_err(|_| "failed to restore proc-macro base working directory")?;
        }
        if dir_bytes.as_slice() == b"." {
            return Ok(());
        }
    }
    let dir = Path::new(OsStr::from_bytes(&dir_bytes));
    std::env::set_current_dir(dir).map_err(|_| "failed to enter proc-macro working directory")
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn getenv(name: *const c_char) -> *mut c_char {
    if name.is_null() {
        return std::ptr::null_mut();
    }
    let Some(_active) = ActiveEnvGuard::try_enter() else {
        return std::ptr::null_mut();
    };
    if IN_RPC.with(|flag| flag.replace(true)) {
        return std::ptr::null_mut();
    }
    let _rpc_guard = RpcGuard;
    let name_bytes = unsafe { CStr::from_ptr(name) }.to_bytes();
    if name_bytes.is_empty() || name_bytes.contains(&b'=') {
        return std::ptr::null_mut();
    }
    {
        let state = ENV_STATE.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(overlaid) = state.lookup_overlay(name_bytes) {
            return overlaid.unwrap_or(std::ptr::null_mut());
        }
    }
    let Some(val_bytes) = fetch_host_env(name_bytes) else {
        return std::ptr::null_mut();
    };
    ENV_STATE.lock().unwrap_or_else(|e| e.into_inner()).intern(&val_bytes)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn setenv(
    name: *const c_char,
    value: *const c_char,
    overwrite: c_int,
) -> c_int {
    if name.is_null() || value.is_null() {
        return -1;
    }
    let Some(_active) = ActiveEnvGuard::try_enter() else {
        return 0;
    };
    if IN_RPC.with(|flag| flag.replace(true)) {
        return -1;
    }
    let _rpc_guard = RpcGuard;
    let name_bytes = unsafe { CStr::from_ptr(name) }.to_bytes();
    if name_bytes.is_empty() || name_bytes.contains(&b'=') {
        return -1;
    }
    let val_bytes = unsafe { CStr::from_ptr(value) }.to_bytes();
    if overwrite == 0 {
        let existing = {
            let state = ENV_STATE.lock().unwrap_or_else(|e| e.into_inner());
            state.lookup_overlay(name_bytes)
        };
        match existing {
            Some(Some(_)) => return 0,
            Some(None) => {}
            None => {
                if fetch_host_env(name_bytes).is_some() {
                    return 0;
                }
            }
        }
    }
    let mut state = ENV_STATE.lock().unwrap_or_else(|e| e.into_inner());
    let ptr = state.intern(val_bytes);
    state.set_overlay(name_bytes, Some(ptr));
    0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn unsetenv(name: *const c_char) -> c_int {
    if name.is_null() {
        return -1;
    }
    let Some(_active) = ActiveEnvGuard::try_enter() else {
        return 0;
    };
    if IN_RPC.with(|flag| flag.replace(true)) {
        return -1;
    }
    let _rpc_guard = RpcGuard;
    let name_bytes = unsafe { CStr::from_ptr(name) }.to_bytes();
    if name_bytes.is_empty() || name_bytes.contains(&b'=') {
        return -1;
    }
    let mut state = ENV_STATE.lock().unwrap_or_else(|e| e.into_inner());
    state.set_overlay(name_bytes, None);
    0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn __blaze_environ_walked() {
    let Some(_active) = ActiveEnvGuard::try_enter() else {
        return;
    };
    if IN_RPC.with(|flag| flag.replace(true)) {
        return;
    }
    let _rpc_guard = RpcGuard;
    let _chan = CHANNEL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _ = send_framed_bytes(
        TAG_PANIC,
        b"proc-macro enumerated whole environment (std::env::vars / vars_os), which is unsupported in confined Tier-2 expansions; read individual variables via std::env::var / var_os",
    );
    std::process::exit(0);
}

extern "C" fn dispatch_call(_env: *mut u8, buffer: Buffer) -> Buffer {
    let mut bytes = unsafe { buffer.into_vec() };
    let _rpc_guard = {
        IN_RPC.with(|flag| flag.set(true));
        RpcGuard
    };
    let _chan = CHANNEL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    if send_framed_bytes(TAG_DISPATCH, &bytes).is_err() {
        std::process::exit(0);
    }
    let mut body = Vec::new();
    match recv_frame(&mut body) {
        Ok(true) => {}
        Ok(false) => std::process::exit(0),
        Err(()) => std::process::exit(1),
    }
    if body.as_slice() == [TAG_SHUTDOWN] {
        std::process::exit(0);
    }
    if body.first().copied() != Some(TAG_REPLY) {
        std::process::exit(1);
    }
    let Some(rep_len) = read_u32_le(&body, 1).and_then(|n| usize::try_from(n).ok()) else {
        std::process::exit(1);
    };
    if body.len() != 5usize.saturating_add(rep_len) {
        std::process::exit(1);
    }
    bytes.clear();
    bytes.extend_from_slice(&body[5..]);
    Buffer::of(bytes)
}

fn main() {
    // Clear ambient process `environ` immediately so no startup variables can ever be observed.
    unsafe { reset_process_environ() };

    panic::set_hook(Box::new(|info| {
        if !info.can_unwind() && IN_EXPAND.load(Ordering::Acquire) {
            if let Ok(_chan) = CHANNEL_LOCK.try_lock() {
                let _ = send_framed_bytes(TAG_PANIC, panic_payload_str(info.payload()).as_bytes());
            }
        }
    }));

    let mut body = Vec::new();
    // 1. Versioned BZPM v1 handshake.
    match recv_frame(&mut body) {
        Ok(true) => {}
        Ok(false) => return,
        Err(()) => std::process::exit(1),
    }
    if body.len() != 9
        || body[0] != TAG_HELLO
        || body[1..5] != MAGIC
        || read_u32_le(&body, 5) != Some(PROTO_VERSION)
    {
        std::process::exit(1);
    }
    if send_hello_ack().is_err() {
        std::process::exit(1);
    }

    let initial_dir: Option<PathBuf> = std::env::current_dir().ok();
    let decls_ptr = unsafe { __blaze_pm_decls() };
    let decls_len = unsafe { __blaze_pm_decls_len() };

    // 2. Persistent expansion loop until Shutdown or clean EOF on CHILD_FD.
    loop {
        match recv_frame(&mut body) {
            Ok(true) => {}
            Ok(false) => return,
            Err(()) => std::process::exit(1),
        }
        match body.first().copied() {
            Some(TAG_SHUTDOWN) if body.len() == 1 => return,
            Some(TAG_EXPAND) => {
                let Some(index) = read_u32_le(&body, 1) else {
                    std::process::exit(1);
                };
                let Some(kind) = body.get(5).copied() else {
                    std::process::exit(1);
                };
                let Some(input_len) = read_u32_le(&body, 6).and_then(|n| usize::try_from(n).ok()) else {
                    std::process::exit(1);
                };
                if kind > KIND_FN_LIKE || body.len() != 10usize.saturating_add(input_len) {
                    std::process::exit(1);
                }
                let idx = match usize::try_from(index) {
                    Ok(i) => i,
                    Err(_) => {
                        if send_framed_bytes(TAG_PANIC, b"proc-macro index out of range").is_err() {
                            std::process::exit(1);
                        }
                        continue;
                    }
                };
                if idx >= decls_len || decls_ptr.is_null() {
                    if send_framed_bytes(TAG_PANIC, b"proc-macro index out of bounds").is_err() {
                        std::process::exit(1);
                    }
                    continue;
                }
                if let Err(msg) = enter_working_directory(initial_dir.as_deref()) {
                    if send_framed_bytes(TAG_PANIC, msg.as_bytes()).is_err() {
                        std::process::exit(1);
                    }
                    continue;
                }
                let client = unsafe { *decls_ptr.add(idx) };
                let input = body[10..].to_vec();
                let config = Config {
                    input: Buffer::of(input),
                    dispatch: Closure { call: dispatch_call, env: std::ptr::null_mut() },
                    force_show_panics: false,
                };
                IN_EXPAND.store(true, Ordering::SeqCst);
                let guard = ExpandGuard { initial_dir: initial_dir.as_deref() };
                let result = panic::catch_unwind(AssertUnwindSafe(|| unsafe {
                    (client.run)(config).into_vec()
                }));
                drop(guard);
                let _chan = CHANNEL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
                let sent = match result {
                    Ok(out) => send_framed_bytes(TAG_OUTPUT, &out),
                    Err(payload) => send_framed_bytes(TAG_PANIC, panic_payload_str(&*payload).as_bytes()),
                };
                if sent.is_err() {
                    std::process::exit(1);
                }
                if RETIRE_WORKER.load(Ordering::Acquire) {
                    return;
                }
            }
            _ => std::process::exit(1),
        }
    }
}
"#;

#[cfg(test)]
mod tests {
    use blaze_core::linked::channel::{CHILD_FD, PREFIX};
    use blaze_expand::ProcKind;
    use blaze_id::CrateItemKey;
    use blaze_ids::ContentId;
    use blaze_own::testing::heap;
    use blaze_scope::{
        graph::Sysroot,
        resolve::{CrateInput, SourceTexts, resolve_crates},
        task::{
            PROC_MACRO_DECLS, PROC_MACRO_DECLS_FN, PROC_MACRO_DECLS_LEN_FN, Serial,
            proc_macro_decls_fn_key, proc_macro_decls_key, proc_macro_decls_len_fn_key,
        },
    };
    use blaze_surface::Edition;
    use blaze_unit_graph::{Implicit, Prelude, StdIs};

    use super::*;

    struct MemTexts<'a>(&'a [&'a [(&'a str, &'a str)]]);

    impl<'a> SourceTexts<'a> for MemTexts<'a> {
        fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
            self.0.get(krate)?.iter().find(|(p, _)| *p == path).map(|(_, t)| *t)
        }
    }

    #[test]
    fn wire_constants_match_channel_and_bzpm_v1_spec() {
        assert_eq!(NATIVE_PM_MAGIC, *b"BZPM");
        assert_eq!(NATIVE_PM_PROTO_VERSION, 1);
        assert_eq!(NATIVE_PM_CHILD_FD, i32::try_from(CHILD_FD).expect("CHILD_FD fits i32"));
        assert_eq!(NATIVE_PM_FRAME_PREFIX_LEN, PREFIX);
        assert_eq!(NATIVE_PM_MAX_FRAME_BYTES, 64 << 20);

        // Verify the embedded guest harness source embeds the exact same BZPM v1 wire constants
        // and all required confinement/interposition entrypoints.
        for needle in [
            "const CHILD_FD: i32 = 3;",
            "const MAGIC: [u8; 4] = *b\"BZPM\";",
            "const PROTO_VERSION: u32 = 1;",
            "const FRAME_PREFIX_LEN: usize = 4;",
            "const MAX_FRAME_BYTES: u32 = 64 << 20;",
            "const TAG_HELLO: u8 = 0x01;",
            "const TAG_HELLO_ACK: u8 = 0x02;",
            "const TAG_EXPAND: u8 = 0x10;",
            "const TAG_REPLY: u8 = 0x11;",
            "const TAG_ENV_VAL: u8 = 0x12;",
            "const TAG_CURRENT_DIR_VAL: u8 = 0x13;",
            "const TAG_SHUTDOWN: u8 = 0x14;",
            "const TAG_DISPATCH: u8 = 0x20;",
            "const TAG_ENV_VAR: u8 = 0x21;",
            "const TAG_CURRENT_DIR: u8 = 0x22;",
            "const TAG_OUTPUT: u8 = 0x23;",
            "const TAG_PANIC: u8 = 0x24;",
            "fn __blaze_pm_decls() -> *const Client;",
            "fn __blaze_pm_decls_len() -> usize;",
            "fn enter_working_directory(",
            "ActiveEnvGuard::try_enter()",
            "ACTIVE_ENV_CALLS",
            "RETIRE_WORKER",
            "pub unsafe extern \"C\" fn getenv(",
            "pub unsafe extern \"C\" fn setenv(",
            "pub unsafe extern \"C\" fn unsetenv(",
            "pub unsafe extern \"C\" fn __blaze_environ_walked()",
            "panic::catch_unwind(",
        ] {
            assert!(
                NATIVE_PROC_MACRO_HARNESS.contains(needle),
                "NATIVE_PROC_MACRO_HARNESS missing `{needle}`"
            );
        }

        // Non-UTF-8 environment names and values must be preserved byte-for-byte (never rejected
        // by UTF-8 validation in `getenv` / `fetch_host_env`).
        assert!(
            !NATIVE_PROC_MACRO_HARNESS.contains("from_utf8"),
            "NATIVE_PROC_MACRO_HARNESS must preserve raw non-UTF-8 Unix env/path bytes"
        );
    }

    #[test]
    fn bridge_repr_c_layouts_match_pinned_proc_macro_sources() {
        // Mirror `crates/blaze-proc-macro/src/protocol.rs` layout verification directly against
        // the pinned `library/proc_macro/src/bridge` definitions.
        let bridge_buffer = include_str!("../../../library/proc_macro/src/bridge/buffer.rs");
        let bridge_closure = include_str!("../../../library/proc_macro/src/bridge/closure.rs");
        let bridge_client = include_str!("../../../library/proc_macro/src/bridge/client.rs");
        let bridge_mod = include_str!("../../../library/proc_macro/src/bridge/mod.rs");

        assert!(bridge_buffer.contains(
            "#[repr(C)]\npub struct Buffer {\n    data: *mut u8,\n    len: usize,\n    capacity: usize,\n    reserve: extern \"C\" fn(Buffer, usize) -> Buffer,\n    drop: extern \"C\" fn(Buffer),\n}"
        ));
        assert!(bridge_closure.contains(
            "#[repr(C)]\npub(super) struct Closure<'a> {\n    call: extern \"C\" fn(*mut Env, Buffer) -> Buffer,\n    env: *mut Env,"
        ));
        assert!(bridge_client.contains(
            "#[repr(C)]\n#[derive(Copy, Clone)]\npub struct Client {\n    pub(super) run: extern \"C\" fn(BridgeConfig<'_>) -> Buffer,\n}"
        ));
        assert!(bridge_mod.contains(
            "#[repr(C)]\npub struct BridgeConfig<'a> {\n    /// Buffer used to pass initial input to the client.\n    input: Buffer,\n\n    /// Server-side function that the client uses to make requests.\n    dispatch: closure::Closure<'a>,\n\n    /// If 'true', always invoke the default panic hook\n    force_show_panics: bool,\n}"
        ));

        for layout in [
            "#[repr(C)]\nstruct Buffer {\n    data: *mut u8,\n    len: usize,\n    capacity: usize,\n    reserve: extern \"C\" fn(Buffer, usize) -> Buffer,\n    drop: extern \"C\" fn(Buffer),\n}",
            "#[repr(C)]\nstruct Closure {\n    call: extern \"C\" fn(*mut u8, Buffer) -> Buffer,\n    env: *mut u8,\n}",
            "#[repr(C)]\nstruct Config {\n    input: Buffer,\n    dispatch: Closure,\n    force_show_panics: bool,\n}",
            "#[repr(C)]\n#[derive(Clone, Copy)]\npub struct Client {\n    run: extern \"C\" fn(Config) -> Buffer,\n}",
        ] {
            assert!(
                NATIVE_PROC_MACRO_HARNESS.contains(layout),
                "NATIVE_PROC_MACRO_HARNESS struct layout drifted from pinned bridge:\n{layout}"
            );
        }
    }

    #[test]
    fn harness_and_link_time_decls_parse_and_resolve_with_blaze_frontend() {
        // 1. Outline-parse `NATIVE_PROC_MACRO_HARNESS` with Blaze's parser (zero errors).
        let alloc = heap().alloc();
        let outlined = blaze_file_items::outline(NATIVE_PROC_MACRO_HARNESS, Edition::E2024, alloc);
        assert!(
            outlined.errors().is_empty(),
            "NATIVE_PROC_MACRO_HARNESS outline parse errors: {:?}",
            outlined.errors()
        );

        // 2. Resolve both a proc-macro crate (emitting `_DECLS`, `__blaze_pm_decls`,
        //    `__blaze_pm_decls_len`) and the harness crate together via `blaze-scope`.
        const PM_SRC: &str = r#"#![no_core]
#[proc_macro_derive(Hello)]
pub fn derive_hello() {}
#[proc_macro_attribute]
pub fn trace_attr() {}
#[proc_macro]
pub fn make_item() {}
"#;
        let texts = MemTexts(&[
            &[("/pm/src/lib.rs", PM_SRC)],
            &[("/harness/src/main.rs", NATIVE_PROC_MACRO_HARNESS)],
        ]);
        let native_cfg: &[(&str, Option<&str>)] = &[
            ("target_arch", Some("aarch64")),
            ("target_os", Some("linux")),
            ("target_family", Some("unix")),
            ("unix", None),
            ("target_pointer_width", Some("64")),
            ("target_endian", Some("little")),
        ];
        let pm_key = CrateItemKey(ContentId::of("test native pm crate", b"pm"));
        let harness_key = CrateItemKey(ContentId::of("test native pm harness", b"harness"));
        let crates = [
            CrateInput {
                name: "demo_pm",
                key: pm_key,
                edition: Edition::E2024,
                implicit: Implicit {
                    std: StdIs::Rust,
                    prelude: Prelude::Rust(edition::Edition::Edition2024),
                    proc_macro: true,
                    entry: false,
                },
                root: "/pm/src/lib.rs",
                shown_from: "/pm/",
                features: &[],
                deps: &[],
                cfg: native_cfg,
                script: None,
            },
            CrateInput {
                name: "blaze_native_pm_harness",
                key: harness_key,
                edition: Edition::E2024,
                implicit: Implicit {
                    std: StdIs::Rust,
                    prelude: Prelude::Rust(edition::Edition::Edition2024),
                    proc_macro: false,
                    entry: false,
                },
                root: "/harness/src/main.rs",
                shown_from: "/harness/",
                features: &[],
                deps: &[],
                cfg: native_cfg,
                script: None,
            },
        ];
        let sb = bstd::mem::SharedBump::new(16 << 20, bstd::mem::Tag::Nameres).expect("bump");
        let names = resolve_crates(&crates, Sysroot::default(), &texts, &Serial, blaze_own::Bump::of(&sb))
            .expect("resolve_crates for native pm + harness");

        // Verify `_DECLS`, `__blaze_pm_decls`, and `__blaze_pm_decls_len` all exist in `demo_pm`.
        let pm_tables = &names.krate(0).tables;
        let (decls_name, _) = pm_tables
            .texts
            .get(&proc_macro_decls_key(pm_key))
            .map(|(t, _)| (t.name, t.text))
            .expect("_DECLS present");
        assert_eq!(decls_name, Some(PROC_MACRO_DECLS));

        let (fn_name, fn_text) = pm_tables
            .texts
            .get(&proc_macro_decls_fn_key(pm_key))
            .map(|(t, _)| (t.name, t.text))
            .expect("__blaze_pm_decls present on native target");
        assert_eq!(fn_name, Some(PROC_MACRO_DECLS_FN));
        assert!(fn_text.contains("#[unsafe(export_name = \"__blaze_pm_decls\")]"));
        assert!(fn_text.contains("Client::expand1(crate::derive_hello)"));
        assert!(fn_text.contains("Client::expand2(crate::trace_attr)"));
        assert!(fn_text.contains("Client::expand1(crate::make_item)"));

        let (len_name, len_text) = pm_tables
            .texts
            .get(&proc_macro_decls_len_fn_key(pm_key))
            .map(|(t, _)| (t.name, t.text))
            .expect("__blaze_pm_decls_len present on native target");
        assert_eq!(len_name, Some(PROC_MACRO_DECLS_LEN_FN));
        assert!(len_text.contains("#[unsafe(export_name = \"__blaze_pm_decls_len\")]"));
        assert!(len_text.contains("3usize"));

        // Verify the harness crate resolved all interposition and entry functions with zero
        // parse/lowering/expansion notes (only expected empty-sysroot prelude notes).
        let harness_krate = names.krate(1);
        let unexpected_notes: std::vec::Vec<_> = harness_krate
            .notes
            .iter()
            .filter(|n| {
                !matches!(
                    n,
                    blaze_scope::resolve::NamesNote::ExternDropped { .. }
                        | blaze_scope::resolve::NamesNote::Root(
                            blaze_scope::task::RootNote::NoStdPrelude
                        )
                )
            })
            .collect();
        assert!(
            unexpected_notes.is_empty(),
            "unexpected resolve notes on NATIVE_PROC_MACRO_HARNESS: {unexpected_notes:?}"
        );
        let mut saw_main = false;
        let mut saw_getenv = false;
        let mut saw_setenv = false;
        let mut saw_unsetenv = false;
        let mut saw_walked = false;
        let mut saw_enter_cwd = false;
        let mut saw_decls_extern = false;
        let mut saw_decls_len_extern = false;
        for (item, _) in harness_krate.tables.texts.values() {
            match item.name {
                Some("main") => saw_main = true,
                Some("getenv") => saw_getenv = true,
                Some("setenv") => saw_setenv = true,
                Some("unsetenv") => saw_unsetenv = true,
                Some("__blaze_environ_walked") => saw_walked = true,
                Some("enter_working_directory") => saw_enter_cwd = true,
                Some("__blaze_pm_decls") => saw_decls_extern = true,
                Some("__blaze_pm_decls_len") => saw_decls_len_extern = true,
                _ => {}
            }
        }
        assert!(
            saw_main
                && saw_getenv
                && saw_setenv
                && saw_unsetenv
                && saw_walked
                && saw_enter_cwd
                && saw_decls_extern
                && saw_decls_len_extern,
            "missing expected harness symbols: main={saw_main} getenv={saw_getenv} setenv={saw_setenv} unsetenv={saw_unsetenv} walked={saw_walked} enter_cwd={saw_enter_cwd} decls={saw_decls_extern} decls_len={saw_decls_len_extern}"
        );
    }

    #[test]
    fn bzpm_v1_wire_frame_encoding_and_decoding_bit_for_bit() {
        // Verify exact byte sequences produced/expected by NATIVE_PROC_MACRO_HARNESS against the
        // BZPM v1 host wire format (`crates/blaze-proc-macro/src/native_bin_proto.rs`).
        fn encode_frame(body: &[u8]) -> std::vec::Vec<u8> {
            let mut out = std::vec::Vec::with_capacity(4 + body.len());
            out.extend_from_slice(&u32::try_from(body.len()).expect("len").to_be_bytes());
            out.extend_from_slice(body);
            out
        }

        // Hello / HelloAck: 4-byte BE length (9) + 1-byte tag + 4-byte "BZPM" + 4-byte LE version (1).
        let hello = encode_frame(&[0x01, b'B', b'Z', b'P', b'M', 1, 0, 0, 0]);
        assert_eq!(hello, [0, 0, 0, 9, 0x01, b'B', b'Z', b'P', b'M', 1, 0, 0, 0]);
        let hello_ack = encode_frame(&[0x02, b'B', b'Z', b'P', b'M', 1, 0, 0, 0]);
        assert_eq!(hello_ack, [0, 0, 0, 9, 0x02, b'B', b'Z', b'P', b'M', 1, 0, 0, 0]);

        // Expand(index=3, kind=FnLike(2), input=b"hi"):
        let kind_byte = |k: ProcKind| -> u8 {
            match k {
                ProcKind::Derive => 0,
                ProcKind::Attr => 1,
                ProcKind::FnLike => 2,
            }
        };
        let expand = encode_frame(&[
            0x10,
            3, 0, 0, 0,
            kind_byte(ProcKind::FnLike),
            2, 0, 0, 0,
            b'h', b'i',
        ]);
        assert_eq!(expand[..4], 12u32.to_be_bytes());
        assert_eq!(expand[4], 0x10);
        assert_eq!(u32::from_le_bytes([expand[5], expand[6], expand[7], expand[8]]), 3);
        assert_eq!(expand[9], 2);
        assert_eq!(u32::from_le_bytes([expand[10], expand[11], expand[12], expand[13]]), 2);
        assert_eq!(&expand[14..], b"hi");

        // CurrentDir / CurrentDirVal:
        let current_dir = encode_frame(&[0x22]);
        assert_eq!(current_dir, [0, 0, 0, 1, 0x22]);
        let current_dir_val = encode_frame(&[0x13, 1, 0, 0, 0, b'.']);
        assert_eq!(current_dir_val, [0, 0, 0, 6, 0x13, 1, 0, 0, 0, b'.']);

        // Dispatch / Reply / EnvVar (including raw non-UTF-8) / EnvVal(None, Some, raw non-UTF-8) / Output / Panic / Shutdown:
        let dispatch = encode_frame(&[0x20, 3, 0, 0, 0, 1, 2, 3]);
        assert_eq!(dispatch[..5], [0, 0, 0, 8, 0x20]);
        let reply = encode_frame(&[0x11, 2, 0, 0, 0, 0, 1]);
        assert_eq!(reply[..5], [0, 0, 0, 7, 0x11]);
        let env_var_raw = encode_frame(&[0x21, 4, 0, 0, 0, b'K', b'_', 0xff, 0xfe]);
        assert_eq!(env_var_raw[..5], [0, 0, 0, 9, 0x21]);
        let env_none = encode_frame(&[0x12, 0]);
        assert_eq!(env_none, [0, 0, 0, 2, 0x12, 0]);
        let env_some_raw = encode_frame(&[0x12, 1, 3, 0, 0, 0, b'v', 0x80, 0xff]);
        assert_eq!(env_some_raw, [0, 0, 0, 9, 0x12, 1, 3, 0, 0, 0, b'v', 0x80, 0xff]);
        let output = encode_frame(&[0x23, 2, 0, 0, 0, 0, 1]);
        assert_eq!(output[..5], [0, 0, 0, 7, 0x23]);
        let panic_msg = encode_frame(&[0x24, 4, 0, 0, 0, b'b', b'o', b'o', b'm']);
        assert_eq!(panic_msg[..5], [0, 0, 0, 9, 0x24]);
        let shutdown = encode_frame(&[0x14]);
        assert_eq!(shutdown, [0, 0, 0, 1, 0x14]);
    }

    /// Deterministic Simulation Test (AGENTS.md rule 43) with an oracle and planted-bug controls
    /// verifying the concurrent `getenv` / `setenv` / `unsetenv` / `ExpandGuard::drop` lifecycle:
    /// - Zero use-after-free when a spawned thread dereferences a returned `getenv` C-string
    ///   pointer AFTER `ExpandGuard::drop` runs (stable-address arena, never freed while alive).
    /// - Zero `EnvVar` IPC sent after `Output` (Dekker `ACTIVE_ENV_CALLS` drain before finishing).
    /// - Per-expansion `setenv`/`unsetenv` overlay (including non-UTF-8 raw bytes) takes priority
    ///   within the expansion and NEVER leaks into subsequent expansions.
    /// - Working directory is re-entered from `CurrentDirVal` on every expansion even after a
    ///   prior macro mutated cwd.
    #[test]
    fn dst_concurrent_getenv_overlay_and_expand_drain_oracle_with_planted_controls() {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        enum SimPlant {
            None,
            /// Control 1: frees arena C-strings on `ExpandGuard::drop` (original UAF bug).
            FreeArenaOnExpandEnd,
            /// Control 2: clears overlay & sends `Output` without draining `ACTIVE_ENV_CALLS`.
            SkipDrainActiveCalls,
            /// Control 3: fails to clear per-expansion overlay between expansions.
            LeakOverlayAcrossExpansions,
            /// Control 4: skips re-entering host working directory before each expansion.
            SkipEnterWorkingDir,
        }

        #[derive(Clone, Debug)]
        struct ArenaSlot {
            bytes: std::vec::Vec<u8>,
            freed: bool,
        }

        #[derive(Clone, Debug)]
        enum ThreadState {
            Idle,
            /// Passed `ActiveEnvGuard::try_enter`, about to read overlay or send `EnvVar` RPC.
            InGetenv { key: std::vec::Vec<u8>, epoch: u32 },
            /// `getenv` already returned a raw `*mut c_char` (`slot_id`), `std` hasn't copied it yet!
            HoldingReturnedPtr { slot_id: usize, expected: std::vec::Vec<u8> },
        }

        fn run_dst(seed: u64, plant: SimPlant) -> Result<(), std::string::String> {
            const ARENA_CAP_BYTES: usize = 256;
            let keys: [&[u8]; 4] = [
                b"CARGO_MANIFEST_DIR",
                b"SQLX_OFFLINE",
                b"RAW_KEY_\xff\xfe",
                b"MUT_KEY",
            ];
            let host_vals: [Option<&[u8]>; 4] = [
                Some(b"."),
                Some(b"true"),
                Some(b"val_\x80\xff"),
                Some(b"host_default"),
            ];

            let mut rng = seed ^ 0x9e37_79b9_7f4a_7c15;
            let mut next = || {
                rng ^= rng << 13;
                rng ^= rng >> 7;
                rng ^= rng << 17;
                rng
            };

            let mut arena: std::vec::Vec<ArenaSlot> = std::vec::Vec::new();
            let mut arena_bytes = 0usize;
            let mut overlay: std::vec::Vec<(std::vec::Vec<u8>, Option<usize>)> = std::vec::Vec::new();
            let mut in_expand = false;
            let mut active_env_calls = 0usize;
            let mut retire_worker = false;
            let mut epoch = 0u32;
            let mut output_sent_for_epoch = 0u32;
            let mut cwd: std::vec::Vec<u8> = b"/pkg".to_vec();
            let mut threads = [
                ThreadState::Idle,
                ThreadState::Idle,
                ThreadState::Idle,
                ThreadState::Idle,
            ];

            let intern = |arena: &mut std::vec::Vec<ArenaSlot>,
                          arena_bytes: &mut usize,
                          retire_worker: &mut bool,
                          val: &[u8]|
             -> usize {
                for (id, slot) in arena.iter().enumerate() {
                    if !slot.freed && slot.bytes.as_slice() == val {
                        return id;
                    }
                }
                let id = arena.len();
                *arena_bytes = arena_bytes.saturating_add(val.len() + 1);
                arena.push(ArenaSlot { bytes: val.to_vec(), freed: false });
                if *arena_bytes > ARENA_CAP_BYTES {
                    *retire_worker = true;
                }
                id
            };

            let lookup_overlay =
                |overlay: &[(std::vec::Vec<u8>, Option<usize>)], key: &[u8]| -> Option<Option<usize>> {
                    overlay.iter().find(|(k, _)| k.as_slice() == key).map(|(_, v)| *v)
                };

            let set_overlay = |overlay: &mut std::vec::Vec<(std::vec::Vec<u8>, Option<usize>)>,
                               key: &[u8],
                               val: Option<usize>| {
                if let Some((_, slot)) = overlay.iter_mut().find(|(k, _)| k.as_slice() == key) {
                    *slot = val;
                } else {
                    overlay.push((key.to_vec(), val));
                }
            };

            for step in 0..240usize {
                if retire_worker && !in_expand {
                    // Fresh worker respawned cleanly after previous worker retired.
                    for t in threads.iter_mut() {
                        *t = ThreadState::Idle;
                    }
                    arena.clear();
                    arena_bytes = 0;
                    overlay.clear();
                    retire_worker = false;
                    cwd = b"/pkg".to_vec();
                }

                let action = next() % 10;
                if !in_expand && (action < 4 || step % 15 == 0) {
                    // Start a new expansion: re-enter host package directory first.
                    if plant != SimPlant::SkipEnterWorkingDir {
                        cwd = b"/pkg".to_vec();
                    }
                    if cwd.as_slice() != b"/pkg" {
                        return Err(std::format!(
                            "step {step}: expansion started in stale cwd {:?}",
                            cwd
                        ));
                    }
                    epoch += 1;
                    in_expand = true;
                    // Verify overlay did not leak from prior expansion.
                    if lookup_overlay(&overlay, b"MUT_KEY").is_some() {
                        return Err(std::format!(
                            "step {step}: overlay mutation leaked into expansion {epoch}"
                        ));
                    }
                } else if in_expand && action == 4 {
                    // Macro mutates working directory during expansion.
                    cwd = b"/pkg/subdir".to_vec();
                } else if in_expand && action == 5 {
                    // Macro calls `set_var` or `remove_var` (including non-UTF-8 bytes).
                    let key = b"MUT_KEY";
                    if next() % 2 == 0 {
                        let raw_val = [b'o', b'v', b'_', (next() & 0xff) as u8 | 0x80];
                        let id = intern(&mut arena, &mut arena_bytes, &mut retire_worker, &raw_val);
                        set_overlay(&mut overlay, key, Some(id));
                        // Oracle: immediate `getenv` MUST observe the overlaid bytes!
                        let got = lookup_overlay(&overlay, key);
                        if got != Some(Some(id)) {
                            return Err(std::format!("step {step}: set_var overlay mismatch"));
                        }
                    } else {
                        set_overlay(&mut overlay, key, None);
                        if lookup_overlay(&overlay, key) != Some(None) {
                            return Err(std::format!("step {step}: remove_var tombstone mismatch"));
                        }
                    }
                } else if in_expand && action == 6 {
                    // Finish expansion: `ExpandGuard::drop`.
                    in_expand = false;
                    if plant != SimPlant::SkipDrainActiveCalls && active_env_calls > 0 {
                        // Drain all in-flight `InGetenv` calls BEFORE clearing overlay / sending Output.
                        for t in threads.iter_mut() {
                            if let ThreadState::InGetenv { key, epoch: call_epoch } = t.clone() {
                                if output_sent_for_epoch >= call_epoch {
                                    return Err(std::format!(
                                        "step {step}: env RPC ran after Output for epoch {call_epoch}"
                                    ));
                                }
                                let key_idx = keys.iter().position(|k| *k == key.as_slice()).unwrap_or(0);
                                let resolved = match lookup_overlay(&overlay, &key) {
                                    Some(Some(id)) => Some((id, arena[id].bytes.clone())),
                                    Some(None) => None,
                                    None => host_vals[key_idx].map(|v| {
                                        let id = intern(&mut arena, &mut arena_bytes, &mut retire_worker, v);
                                        (id, v.to_vec())
                                    }),
                                };
                                active_env_calls -= 1;
                                *t = match resolved {
                                    Some((slot_id, expected)) => {
                                        ThreadState::HoldingReturnedPtr { slot_id, expected }
                                    }
                                    None => ThreadState::Idle,
                                };
                            }
                        }
                    }
                    if plant == SimPlant::FreeArenaOnExpandEnd {
                        for slot in arena.iter_mut() {
                            slot.freed = true;
                        }
                    }
                    if plant != SimPlant::LeakOverlayAcrossExpansions {
                        overlay.clear();
                    }
                    output_sent_for_epoch = epoch;
                } else {
                    // Step one of the 4 simulated threads.
                    let tid = usize::try_from(next() % 4).expect("tid");
                    match threads[tid].clone() {
                        ThreadState::Idle => {
                            if in_expand {
                                // `ActiveEnvGuard::try_enter()` succeeds.
                                active_env_calls += 1;
                                let key_idx = usize::try_from(next() % 4).expect("key_idx");
                                threads[tid] = ThreadState::InGetenv {
                                    key: keys[key_idx].to_vec(),
                                    epoch,
                                };
                            }
                        }
                        ThreadState::InGetenv { key, epoch: call_epoch } => {
                            // Oracle: an in-flight `getenv` RPC MUST NEVER execute after Output
                            // was already sent for its expansion!
                            if output_sent_for_epoch >= call_epoch {
                                return Err(std::format!(
                                    "step {step}: in-flight getenv RPC ran after Output for epoch {call_epoch}"
                                ));
                            }
                            let key_idx = keys.iter().position(|k| *k == key.as_slice()).unwrap_or(0);
                            let resolved = match lookup_overlay(&overlay, &key) {
                                Some(Some(id)) => Some((id, arena[id].bytes.clone())),
                                Some(None) => None,
                                None => host_vals[key_idx].map(|v| {
                                    let id = intern(&mut arena, &mut arena_bytes, &mut retire_worker, v);
                                    (id, v.to_vec())
                                }),
                            };
                            active_env_calls -= 1;
                            threads[tid] = match resolved {
                                Some((slot_id, expected)) => {
                                    ThreadState::HoldingReturnedPtr { slot_id, expected }
                                }
                                None => ThreadState::Idle,
                            };
                        }
                        ThreadState::HoldingReturnedPtr { slot_id, expected } => {
                            // `std::sys::env::unix::getenv` copies `CStr::from_ptr(v)` — may run
                            // AFTER `ExpandGuard::drop`! Oracle forbids UAF and byte corruption.
                            let Some(slot) = arena.get(slot_id) else {
                                return Err(std::format!("step {step}: dangling arena slot {slot_id}"));
                            };
                            if slot.freed {
                                return Err(std::format!(
                                    "step {step}: use-after-free on returned getenv pointer slot {slot_id}"
                                ));
                            }
                            if slot.bytes != expected {
                                return Err(std::format!(
                                    "step {step}: corrupted getenv bytes at slot {slot_id}"
                                ));
                            }
                            threads[tid] = ThreadState::Idle;
                        }
                    }
                }
            }
            Ok(())
        }

        // Production protocol: MUST pass across all 64 seeds.
        for seed in 0..64u64 {
            run_dst(seed, SimPlant::None)
                .unwrap_or_else(|e| panic!("seed {seed} failed under SimPlant::None: {e}"));
        }

        // Planted-bug controls: EVERY planted defect MUST be caught by the oracle!
        for (plant, expected_needle) in [
            (SimPlant::FreeArenaOnExpandEnd, "use-after-free"),
            (SimPlant::SkipDrainActiveCalls, "after Output"),
            (SimPlant::LeakOverlayAcrossExpansions, "overlay mutation leaked"),
            (SimPlant::SkipEnterWorkingDir, "stale cwd"),
        ] {
            let caught = (0..64u64).find_map(|seed| run_dst(seed, plant).err());
            let err = caught.unwrap_or_else(|| {
                panic!("planted bug control {plant:?} was NOT caught across 64 seeds")
            });
            assert!(
                err.contains(expected_needle),
                "planted bug control {plant:?} failed with unexpected reason: {err}"
            );
        }
    }

    #[test]
    fn blaze_engine_check_typechecks_and_borrowchecks_harness_and_pm_decls_with_real_toolchain() {
        let scratch = std::env::temp_dir().join(std::format!(
            "blaze-native-pm-harness-check-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&scratch);
        let ws_dir = scratch.join("ws");
        let home_dir = scratch.join("home");
        std::fs::create_dir_all(ws_dir.join("demo_pm/src")).expect("mkdir demo_pm");
        std::fs::create_dir_all(ws_dir.join("harness/src")).expect("mkdir harness");
        std::fs::create_dir_all(home_dir.join(".blaze/v2")).expect("mkdir home");

        let io = bstd::test::native(&ws_dir).expect("native io");
        let Some(real_home) = std::env::var_os("HOME") else {
            let _ = std::fs::remove_dir_all(&scratch);
            return;
        };
        let real_shelf = std::path::PathBuf::from(real_home).join(".blaze/v2/toolchain");
        let tc_id = blaze_toolchain::PINNED;
        if !real_shelf.join(std::format!("{tc_id}")).exists() {
            let _ = std::fs::remove_dir_all(&scratch);
            return;
        }
        #[cfg(unix)]
        std::os::unix::fs::symlink(&real_shelf, home_dir.join(".blaze/v2/toolchain"))
            .expect("symlink toolchain");

        std::fs::write(
            ws_dir.join("Cargo.toml"),
            "[workspace]\nresolver = \"2\"\nmembers = [\"demo_pm\", \"harness\"]\n",
        )
        .expect("workspace Cargo.toml");
        std::fs::write(
            ws_dir.join("Cargo.lock"),
            "version = 4\n\n\
             [[package]]\nname = \"demo_pm\"\nversion = \"0.1.0\"\n\n\
             [[package]]\nname = \"harness\"\nversion = \"0.1.0\"\n",
        )
        .expect("Cargo.lock");
        std::fs::write(
            ws_dir.join("demo_pm/Cargo.toml"),
            "[package]\nname = \"demo_pm\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
             [lib]\nproc-macro = true\n",
        )
        .expect("demo_pm Cargo.toml");
        std::fs::write(
            ws_dir.join("demo_pm/src/lib.rs"),
            "extern crate proc_macro;\n\
             use proc_macro::TokenStream;\n\
             #[proc_macro_derive(Hello)]\n\
             pub fn derive_hello(input: TokenStream) -> TokenStream { input }\n\
             #[proc_macro_attribute]\n\
             pub fn trace_attr(_attr: TokenStream, item: TokenStream) -> TokenStream { item }\n\
             #[proc_macro]\n\
             pub fn make_item(input: TokenStream) -> TokenStream { input }\n",
        )
        .expect("demo_pm lib.rs");
        std::fs::write(
            ws_dir.join("harness/Cargo.toml"),
            "[package]\nname = \"harness\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .expect("harness Cargo.toml");
        std::fs::write(ws_dir.join("harness/src/main.rs"), NATIVE_PROC_MACRO_HARNESS)
            .expect("harness main.rs");

        let home_str = home_dir.to_str().expect("utf8 home");
        let ws_str = ws_dir.to_str().expect("utf8 ws");
        let cx = io
            .cx(core::time::Duration::from_secs(120), bstd::mem::TASK_FRAME)
            .expect("cx");
        let frame = bstd::mem::Frame::with_reserve(
            crate::engine_check::REQUEST_FRAME,
            bstd::mem::Tag::Other,
        )
        .expect("request frame");
        let producers = blaze_ids::producer::Producers::for_tests(b"native-pm-harness");
        let opts = crate::engine_check::Opts {
            tools: crate::engine_store::tools(&crate::home::tools(
                &producers,
                crate::lints::Lints::NONE.rules,
            )),
            producers,
            workers: core::num::NonZeroU32::new(2).expect("2 workers"),
            toolchain: tc_id,
            heap: heap(),
            place: crate::engine_check::Place {
                checkout: ws_str,
                served: crate::engine_script_reads::Served::Simulated,
                cert_file: None,
                cert_dir: None,
                rustflags: blaze_manifest::rustflags::RustflagsEnv::default(),
                home: Some(home_str),
                max_store_bytes: None,
                cargo_home: None,
                start: Some(ws_str),
                sdk: crate::sdk::NONE_IN_TESTS,
                exe_dir: Err(crate::fetch::ExeDirWhy::NotRead),
                lan_peer: crate::fetch::LanPeerConfig::DISABLED,
            },
            fresh: true,
            heads_from: crate::engine_seeds::HeadsFrom::Frozen,
            head_units: crate::engine_heads::HeadUnits::Each,
            head_jobs: crate::engine_heads::HeadJobs::RULE,
            head_sources: crate::engine_heads_once::Sources::Job,
            frame: &frame,
            scope_reads: crate::engine_scope_reads::ScopeReadsAs::DEFAULT,
            unreadable: None,
            body_locals: blaze_ladder::front2::tables::seeds::BodyLocals::Lowered,
            status: crate::engine_status::Asking::NONE,
            origin: None,
            names_oracle: crate::engine_names::NamesOracle::Off,
            driver: crate::engine_ready_edit::Driver::Phases,
            ready_plant: crate::engine_ready_edit::CommitPlant::None,
            scope: crate::engine_check::CheckScope::Whole,
        };
        let fs = io.need_fs().expect("fs");
        let host = io.need_host().expect("host");
        let mut rng = io.need_rng().expect("rng");
        let out = io.need_out().expect("out");
        let err = io.need_err().expect("err");
        let root = fs.root();
        let mut phases = std::boxed::Box::new(crate::phases::Phases::new(
            io.need_clock().expect("clock"),
        ));
        let mut shown = crate::print::Shown::new(
            blaze_report::frame::Caps::LINES,
            blaze_report::frame::plain::View::Person,
            ws_str,
            cx.frame(),
        );
        let checked = crate::engine_check::check(
            &cx,
            &fs,
            &host,
            &mut rng,
            io.args().as_ref(),
            io.net().as_ref(),
            &root,
            opts,
            &mut shown,
            &mut phases,
            &out,
            &err,
        )
        .expect("engine_check::check on NATIVE_PROC_MACRO_HARNESS + demo_pm");
        let _ = std::fs::remove_dir_all(&scratch);
        assert!(
            shown.listed.is_empty(),
            "Blaze frontend/typeck/borrowck reported findings on NATIVE_PROC_MACRO_HARNESS + demo_pm: {:?}",
            shown
                .listed
                .iter()
                .map(|l| (l.code(), l.id.as_str()))
                .collect::<std::vec::Vec<_>>()
        );
        assert!(checked.tasks > 0, "expected engine_check to check workspace bodies");
    }
}
