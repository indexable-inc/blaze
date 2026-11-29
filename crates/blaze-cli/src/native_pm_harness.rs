//! Tier-2 native proc-macro executable guest harness (`NATIVE_PROC_MACRO_HARNESS`).
//!
//! Counterpart to `WASM64_PROC_MACRO_SHIM` (`wasm64_compile.rs`) and
//! `crates/blaze-proc-macro/guest/shim.rs` for standalone native proc-macro executables
//! (`native.bin`) compiled by Blaze (`blaze-export::export_par`) with zero `rustc`, zero `lld`,
//! and zero `dlopen`/`dlsym`.
//!
//! Architecture (strict one-shot confined process per expansion, matching PR #2891):
//! - Clears ambient process `environ` at priority `0` (`#[unsafe(link_section = ".init_array.00000")]`,
//!   which `blaze-export` sorts ahead of EVERY user Rust initializer on both ELF `DT_INIT_ARRAY`
//!   and Mach-O `__DATA_CONST,__mod_init_func`, and ahead of native archive `Inits`) and fails
//!   closed unconditionally on `__blaze_environ_walked` (`_exit(101)` before `Expand`, `TAG_PANIC`
//!   + `_exit(0)` during `Expand`).
//! - Speaks Blaze's `BZPM` v1 binary protocol over inherited `CHILD_FD` (fd 3): performs `Hello` /
//!   `HelloAck`, handles **at most one `Expand`** (or `Shutdown`/EOF), enters the host-provided
//!   package directory (`CurrentDir` / `CurrentDirVal`), runs `Client::run` inside
//!   `std::panic::catch_unwind`, transitions the single-mutex `EnvCore` irreversibly to
//!   `EnvPhase::PostExpand`, sends `Output` or `Panic`, and exits immediately via `_exit(0)`.
//! - Because each process serves at most one expansion and all `EnvCore` + `CHILD_FD` operations
//!   are serialized under one `Mutex<EnvCore>` (zero custom lock-free atomics), detached threads
//!   can never observe a later expansion, `setenv(..., overwrite = false)` has no TOCTOU race,
//!   returned `getenv` pointers never dangle, and both arena values and overlay keys are bounded
//!   before allocation (setting thread-local `errno` to `EINVAL`/`ENOMEM`/`EPERM` on rejection).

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

/// Self-contained Rust source of the one-shot Tier-2 native proc-macro executable harness crate,
/// compiled and linked directly alongside the proc-macro crate, host `std`, `proc_macro`, and any
/// C archives (`ring`, `aws-lc-sys`, etc.) by `blaze-export::export_par`.
///
/// The `EnvCore` state machine is included verbatim from
/// `crates/blaze-cli/guest/native_pm_env_core.rs.in`, which is also compiled directly into the
/// unit tests below so all cap, lifecycle, overwrite, and errno tests exercise the exact
/// production code.
pub(crate) const NATIVE_PROC_MACRO_HARNESS: &str = concat!(
    r#"#![allow(unsafe_code)]

use std::{
    any::Any,
    cell::Cell,
    ffi::{CStr, OsStr, c_char, c_int},
    io::ErrorKind,
    mem::ManuallyDrop,
    os::unix::ffi::OsStrExt,
    panic::{self, AssertUnwindSafe},
    path::Path,
    sync::Mutex,
};

const CHILD_FD: i32 = 3;
const MAGIC: [u8; 4] = *b"BZPM";
const PROTO_VERSION: u32 = 1;
const FRAME_PREFIX_LEN: usize = 4;
const MAX_FRAME_BYTES: u32 = 64 << 20;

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
    fn _exit(status: c_int) -> !;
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

#[cfg(target_vendor = "apple")]
unsafe fn set_errno(val: c_int) {
    unsafe extern "C" {
        fn __error() -> *mut c_int;
    }
    let ptr = unsafe { __error() };
    if !ptr.is_null() {
        unsafe { *ptr = val };
    }
}

#[cfg(not(target_vendor = "apple"))]
unsafe fn set_errno(val: c_int) {
    unsafe extern "C" {
        fn __errno_location() -> *mut c_int;
    }
    let ptr = unsafe { __errno_location() };
    if !ptr.is_null() {
        unsafe { *ptr = val };
    }
}

unsafe fn reset_process_environ() {
    let slot = unsafe { environ_slot() };
    if !slot.is_null() {
        unsafe { *slot = EMPTY_ENVIRON.as_ptr() };
    }
}

extern "C" fn blaze_pm_early_clear_environ() {
    unsafe { reset_process_environ() };
}

// Priority 0 (`.init_array.00000`): `blaze-ladder` (`parse_init_section`) parses this to
// `Some(Some(0))` and `blaze-export` (`layout.rs`) sorts all Rust initializers by
// `(priority.unwrap_or(u32::MAX), symbol)` for BOTH ELF `DT_INIT_ARRAY` (Linux) AND Mach-O
// `__DATA_CONST,__mod_init_func` (macOS), placing this reset strictly BEFORE every user Rust
// initializer (`__DATA,__mod_init_func` / `.init_array` = `u32::MAX`, `.init_array.101..65535`)
// and BEFORE all native C archive initializers.
#[used]
#[unsafe(link_section = ".init_array.00000")]
static BLAZE_PM_EARLY_ENVIRON_INIT: extern "C" fn() = blaze_pm_early_clear_environ;

"#,
    include_str!("../guest/native_pm_env_core.rs.in"),
    r#"
/// Single lock serializing all `EnvCore` transitions and `CHILD_FD` wire I/O (zero custom
/// lock-free atomics: once `finish_expand` transitions to `EnvPhase::PostExpand` and emits
/// `Output`/`Panic`, no detached thread can emit another frame or touch the host).
static STATE: Mutex<EnvCore> = Mutex::new(EnvCore::new());

thread_local! {
    static IN_RPC: Cell<bool> = const { Cell::new(false) };
}

struct RpcGuard;

impl Drop for RpcGuard {
    fn drop(&mut self) {
        IN_RPC.with(|flag| flag.set(false));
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

/// Caller must hold `STATE` (serializing all `CHILD_FD` RPCs).
fn fetch_host_env_locked(name_bytes: &[u8]) -> Option<Vec<u8>> {
    if send_framed_bytes(TAG_ENV_VAR, name_bytes).is_err() {
        unsafe { _exit(0) };
    }
    let mut body = Vec::new();
    match recv_frame(&mut body) {
        Ok(true) => {}
        Ok(false) => unsafe { _exit(0) },
        Err(()) => unsafe { _exit(1) },
    }
    if body.as_slice() == [TAG_SHUTDOWN] {
        unsafe { _exit(0) };
    }
    if body.first().copied() != Some(TAG_ENV_VAL) {
        unsafe { _exit(1) };
    }
    match body.get(1).copied() {
        Some(0) if body.len() == 2 => None,
        Some(1) => {
            let Some(val_len) = read_u32_le(&body, 2).and_then(|n| usize::try_from(n).ok()) else {
                unsafe { _exit(1) };
            };
            if body.len() != 6usize.saturating_add(val_len) {
                unsafe { _exit(1) };
            }
            Some(body[6..].to_vec())
        }
        _ => unsafe { _exit(1) },
    }
}

fn enter_working_directory() -> Result<(), &'static str> {
    if send_tag_only(TAG_CURRENT_DIR).is_err() {
        unsafe { _exit(0) };
    }
    let mut body = Vec::new();
    match recv_frame(&mut body) {
        Ok(true) => {}
        Ok(false) => unsafe { _exit(0) },
        Err(()) => unsafe { _exit(1) },
    }
    if body.as_slice() == [TAG_SHUTDOWN] {
        unsafe { _exit(0) };
    }
    if body.first().copied() != Some(TAG_CURRENT_DIR_VAL) {
        unsafe { _exit(1) };
    }
    let Some(dir_len) = read_u32_le(&body, 1).and_then(|n| usize::try_from(n).ok()) else {
        unsafe { _exit(1) };
    };
    if body.len() != 5usize.saturating_add(dir_len) {
        unsafe { _exit(1) };
    }
    let dir_bytes = &body[5..];
    if dir_bytes.is_empty() || dir_bytes == b"." {
        return Ok(());
    }
    let dir = Path::new(OsStr::from_bytes(dir_bytes));
    std::env::set_current_dir(dir).map_err(|_| "failed to enter proc-macro working directory")
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn getenv(name: *const c_char) -> *mut c_char {
    if name.is_null() {
        return std::ptr::null_mut();
    }
    if IN_RPC.with(|flag| flag.replace(true)) {
        return std::ptr::null_mut();
    }
    let _rpc_guard = RpcGuard;
    let name_bytes = unsafe { CStr::from_ptr(name) }.to_bytes();
    let mut core = STATE.lock().unwrap_or_else(|e| e.into_inner());
    match core.getenv_capped(
        name_bytes,
        MAX_ENV_ARENA_BYTES,
        MAX_ENV_ARENA_ENTRIES,
        fetch_host_env_locked,
    ) {
        Ok(Some(slot)) => core.slot_ptr(slot),
        Ok(None) => std::ptr::null_mut(),
        Err(EnvError::OutOfMemory) => {
            core.finish_expand();
            let _ = send_framed_bytes(
                TAG_PANIC,
                b"proc-macro environment arena exceeded 4 MiB / 8192 entries cap",
            );
            unsafe { _exit(0) };
        }
        Err(_) => std::ptr::null_mut(),
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn setenv(
    name: *const c_char,
    value: *const c_char,
    overwrite: c_int,
) -> c_int {
    if name.is_null() || value.is_null() {
        unsafe { set_errno(ERRNO_EINVAL) };
        return -1;
    }
    if IN_RPC.with(|flag| flag.replace(true)) {
        unsafe { set_errno(ERRNO_EINVAL) };
        return -1;
    }
    let _rpc_guard = RpcGuard;
    let name_bytes = unsafe { CStr::from_ptr(name) }.to_bytes();
    let val_bytes = unsafe { CStr::from_ptr(value) }.to_bytes();
    let mut core = STATE.lock().unwrap_or_else(|e| e.into_inner());
    match core.setenv_capped(
        name_bytes,
        val_bytes,
        overwrite != 0,
        MAX_ENV_ARENA_BYTES,
        MAX_ENV_ARENA_ENTRIES,
        fetch_host_env_locked,
    ) {
        Ok(()) => 0,
        Err(err) => {
            unsafe { set_errno(err.to_errno()) };
            -1
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn unsetenv(name: *const c_char) -> c_int {
    if name.is_null() {
        unsafe { set_errno(ERRNO_EINVAL) };
        return -1;
    }
    if IN_RPC.with(|flag| flag.replace(true)) {
        unsafe { set_errno(ERRNO_EINVAL) };
        return -1;
    }
    let _rpc_guard = RpcGuard;
    let name_bytes = unsafe { CStr::from_ptr(name) }.to_bytes();
    let mut core = STATE.lock().unwrap_or_else(|e| e.into_inner());
    match core.unsetenv_capped(name_bytes, MAX_ENV_ARENA_BYTES, MAX_ENV_ARENA_ENTRIES) {
        Ok(()) => 0,
        Err(err) => {
            unsafe { set_errno(err.to_errno()) };
            -1
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn __blaze_environ_walked() {
    // Fail closed UNCONDITIONALLY — including when called from static initializers before `main`
    // (`PreExpand`) or from detached threads after `Expand` (`PostExpand`) — so whole-environment
    // enumeration can never silently observe an ambient startup environment.
    unsafe { reset_process_environ() };
    let mut core = STATE.lock().unwrap_or_else(|e| e.into_inner());
    if core.phase == EnvPhase::InExpand {
        core.finish_expand();
        let _ = send_framed_bytes(
            TAG_PANIC,
            b"proc-macro enumerated whole environment (std::env::vars / vars_os), which is unsupported in confined Tier-2 expansions; read individual variables via std::env::var / var_os",
        );
        unsafe { _exit(0) };
    }
    unsafe { _exit(101) };
}

extern "C" fn dispatch_call(_env: *mut u8, buffer: Buffer) -> Buffer {
    let mut bytes = unsafe { buffer.into_vec() };
    let _rpc_guard = {
        IN_RPC.with(|flag| flag.set(true));
        RpcGuard
    };
    let core = STATE.lock().unwrap_or_else(|e| e.into_inner());
    if core.phase != EnvPhase::InExpand {
        unsafe { _exit(0) };
    }
    if send_framed_bytes(TAG_DISPATCH, &bytes).is_err() {
        unsafe { _exit(0) };
    }
    let mut body = Vec::new();
    match recv_frame(&mut body) {
        Ok(true) => {}
        Ok(false) => unsafe { _exit(0) },
        Err(()) => unsafe { _exit(1) },
    }
    if body.as_slice() == [TAG_SHUTDOWN] {
        unsafe { _exit(0) };
    }
    if body.first().copied() != Some(TAG_REPLY) {
        unsafe { _exit(1) };
    }
    let Some(rep_len) = read_u32_le(&body, 1).and_then(|n| usize::try_from(n).ok()) else {
        unsafe { _exit(1) };
    };
    if body.len() != 5usize.saturating_add(rep_len) {
        unsafe { _exit(1) };
    }
    bytes.clear();
    bytes.extend_from_slice(&body[5..]);
    Buffer::of(bytes)
}

fn main() {
    // Re-assert empty process `environ` (already cleared at priority 0 before user initializers
    // by `BLAZE_PM_EARLY_ENVIRON_INIT`).
    unsafe { reset_process_environ() };

    panic::set_hook(Box::new(|info| {
        if !info.can_unwind() {
            if let Ok(mut core) = STATE.try_lock() {
                if core.phase == EnvPhase::InExpand {
                    core.finish_expand();
                    let _ = send_framed_bytes(
                        TAG_PANIC,
                        panic_payload_str(info.payload()).as_bytes(),
                    );
                }
            }
        }
    }));

    let mut body = Vec::new();
    // 1. Versioned BZPM v1 handshake.
    match recv_frame(&mut body) {
        Ok(true) => {}
        Ok(false) => unsafe { _exit(0) },
        Err(()) => unsafe { _exit(1) },
    }
    if body.len() != 9
        || body[0] != TAG_HELLO
        || body[1..5] != MAGIC
        || read_u32_le(&body, 5) != Some(PROTO_VERSION)
    {
        unsafe { _exit(1) };
    }
    if send_hello_ack().is_err() {
        unsafe { _exit(1) };
    }

    let decls_ptr = unsafe { __blaze_pm_decls() };
    let decls_len = unsafe { __blaze_pm_decls_len() };

    // 2. Strict one-shot expansion: handle at most ONE `Expand` (or `Shutdown`/EOF), send
    //    `Output` or `Panic`, and exit immediately via `_exit(0)` so mutable proc-macro static
    //    state or detached threads can never leak across expansions.
    match recv_frame(&mut body) {
        Ok(true) => {}
        Ok(false) => unsafe { _exit(0) },
        Err(()) => unsafe { _exit(1) },
    }
    match body.first().copied() {
        Some(TAG_SHUTDOWN) if body.len() == 1 => unsafe { _exit(0) },
        Some(TAG_EXPAND) => {
            let Some(index) = read_u32_le(&body, 1) else {
                unsafe { _exit(1) };
            };
            let Some(kind) = body.get(5).copied() else {
                unsafe { _exit(1) };
            };
            let Some(input_len) = read_u32_le(&body, 6).and_then(|n| usize::try_from(n).ok()) else {
                unsafe { _exit(1) };
            };
            if kind > KIND_FN_LIKE || body.len() != 10usize.saturating_add(input_len) {
                unsafe { _exit(1) };
            }
            let idx = match usize::try_from(index) {
                Ok(i) => i,
                Err(_) => {
                    let _ = send_framed_bytes(TAG_PANIC, b"proc-macro index out of range");
                    unsafe { _exit(0) };
                }
            };
            if idx >= decls_len || decls_ptr.is_null() {
                let _ = send_framed_bytes(TAG_PANIC, b"proc-macro index out of bounds");
                unsafe { _exit(0) };
            }
            if let Err(msg) = enter_working_directory() {
                let _ = send_framed_bytes(TAG_PANIC, msg.as_bytes());
                unsafe { _exit(0) };
            }
            let client = unsafe { *decls_ptr.add(idx) };
            let input = body[10..].to_vec();
            let config = Config {
                input: Buffer::of(input),
                dispatch: Closure { call: dispatch_call, env: std::ptr::null_mut() },
                force_show_panics: false,
            };
            {
                let mut core = STATE.lock().unwrap_or_else(|e| e.into_inner());
                if core.begin_expand().is_err() {
                    unsafe { _exit(1) };
                }
            }
            let result = panic::catch_unwind(AssertUnwindSafe(|| unsafe {
                (client.run)(config).into_vec()
            }));
            // Acquiring `STATE` waits for any in-flight `getenv`/`setenv`/`unsetenv`/`dispatch_call`,
            // latches `EnvPhase::PostExpand` permanently, and sends `Output`/`Panic` atomically
            // before immediate `_exit(0)`.
            let mut core = STATE.lock().unwrap_or_else(|e| e.into_inner());
            core.finish_expand();
            let sent = match result {
                Ok(out) => send_framed_bytes(TAG_OUTPUT, &out),
                Err(payload) => {
                    send_framed_bytes(TAG_PANIC, panic_payload_str(&*payload).as_bytes())
                }
            };
            if sent.is_err() {
                unsafe { _exit(1) };
            }
            unsafe { _exit(0) };
        }
        _ => unsafe { _exit(1) },
    }
}
"#
);

#[cfg(test)]
mod tests {
    use std::boxed::Box;
    use std::vec::Vec;

    use blaze_code::record::{CodeRecord, CodeView, Space, Symbol as CodeSymbol, Target};
    use blaze_core::linked::channel::{CHILD_FD, PREFIX};
    use blaze_expand::ProcKind;
    use blaze_export::{
        Data, DataPlace, DataWord, Entry, Function, InitStatic, Panic as ExportPanic, Platform,
        ProgramIn, Tier, export as export_native,
    };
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

    include!("../guest/native_pm_env_core.rs.in");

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
            "fn _exit(status: c_int) -> !;",
            "#[unsafe(link_section = \".init_array.00000\")]",
            "static BLAZE_PM_EARLY_ENVIRON_INIT",
            "fn enter_working_directory(",
            "pub unsafe extern \"C\" fn getenv(",
            "pub unsafe extern \"C\" fn setenv(",
            "pub unsafe extern \"C\" fn unsetenv(",
            "pub unsafe extern \"C\" fn __blaze_environ_walked()",
            "unsafe { set_errno(err.to_errno()) };",
            "unsafe { _exit(101) };",
            "unsafe { _exit(0) };",
            "panic::catch_unwind(",
        ] {
            assert!(
                NATIVE_PROC_MACRO_HARNESS.contains(needle),
                "NATIVE_PROC_MACRO_HARNESS missing `{needle}`"
            );
        }

        // Strict one-shot: no expansion loop and no custom lock-free atomics!
        assert!(
            !NATIVE_PROC_MACRO_HARNESS.contains("AtomicBool")
                && !NATIVE_PROC_MACRO_HARNESS.contains("AtomicUsize"),
            "one-shot harness must serialize via single Mutex<EnvCore> with zero custom atomics"
        );
        // Non-UTF-8 environment names and values must be preserved byte-for-byte.
        assert!(
            !NATIVE_PROC_MACRO_HARNESS.contains("from_utf8"),
            "NATIVE_PROC_MACRO_HARNESS must preserve raw non-UTF-8 Unix env/path bytes"
        );
        // Verify POSIX errno constants against std::io::ErrorKind on the host OS.
        assert_eq!(
            std::io::Error::from_raw_os_error(ERRNO_EINVAL).kind(),
            std::io::ErrorKind::InvalidInput
        );
        assert_eq!(
            std::io::Error::from_raw_os_error(ERRNO_ENOMEM).kind(),
            std::io::ErrorKind::OutOfMemory
        );
        assert_eq!(
            std::io::Error::from_raw_os_error(ERRNO_EPERM).kind(),
            std::io::ErrorKind::PermissionDenied
        );
    }

    #[test]
    fn bridge_repr_c_layouts_match_pinned_proc_macro_sources() {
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

    /// Proves that `#[unsafe(link_section = ".init_array.00000")]` (priority `Some(0)`) is
    /// placed strictly BEFORE user initializers (`priority: None` for Mach-O `__mod_init_func`
    /// and `priority: Some(101)` for ELF `.init_array.00101`) on BOTH `Platform::MacosArm64` and
    /// `Platform::LinuxArm64`, even when the early reset static's symbol sorts lexicographically
    /// AFTER the user initializer symbols!
    #[test]
    fn early_environ_init_priority_zero_precedes_user_inits_on_macos_and_linux() {
        let alloc = heap().alloc();
        let ret_insn: u32 = 0xD65F_03C0;
        // Distinct `movz x0, #imm; ret` bodies so ICF never folds the 3 initializer functions.
        let make_fn = |name: &str, imm: u32| {
            let mut r = CodeRecord::new_in(alloc);
            let movz_x0: u32 = 0xD280_0000 | ((imm & 0xffff) << 5);
            r.code.extend_from_slice(&movz_x0.to_le_bytes());
            r.code.extend_from_slice(&ret_insn.to_le_bytes());
            let mut buf = blaze_own::Vec::new_in(alloc);
            r.seal().expect("seal").encode(&mut buf);
            (CodeSymbol::of_name(name), buf)
        };
        let (main_sym, main_buf) = make_fn("main", 0);
        let (early_fn, early_buf) = make_fn("blaze_pm_early_clear_environ", 11);
        let (user_macho_fn, user_macho_buf) = make_fn("aaa_user_macho_init", 22);
        let (user_elf_fn, user_elf_buf) = make_fn("aaa_user_elf_101_init", 33);

        let funcs = [
            Function {
                symbol: main_sym,
                record: CodeView::read(main_buf.as_slice()).expect("main view"),
                tier: Tier::Fast,
            },
            Function {
                symbol: early_fn,
                record: CodeView::read(early_buf.as_slice()).expect("early view"),
                tier: Tier::Fast,
            },
            Function {
                symbol: user_macho_fn,
                record: CodeView::read(user_macho_buf.as_slice()).expect("macho view"),
                tier: Tier::Fast,
            },
            Function {
                symbol: user_elf_fn,
                record: CodeView::read(user_elf_buf.as_slice()).expect("elf view"),
                tier: Tier::Fast,
            },
        ];

        // Deliberately pick a lexicographically LARGER symbol for the priority-0 early init so
        // symbol-only tie-breaking would have put it LAST if priority 0 were ignored!
        let early_static = CodeSymbol([0xff; 32]);
        let user_macho_static = CodeSymbol([0x01; 32]);
        let user_elf_static = CodeSymbol([0x02; 32]);
        let zero8 = [0u8; 8];
        let early_words = [DataWord { at: 0, target: Some(Target { space: Space::Func, symbol: early_fn }), addend: 0 }];
        let macho_words = [DataWord { at: 0, target: Some(Target { space: Space::Func, symbol: user_macho_fn }), addend: 0 }];
        let elf_words = [DataWord { at: 0, target: Some(Target { space: Space::Func, symbol: user_elf_fn }), addend: 0 }];
        let data = [
            Data {
                target: Target { space: Space::Static, symbol: user_macho_static },
                bytes: &zero8,
                align: 8,
                words: &macho_words,
                outside: &[],
                place: DataPlace::ReadOnly,
            },
            Data {
                target: Target { space: Space::Static, symbol: user_elf_static },
                bytes: &zero8,
                align: 8,
                words: &elf_words,
                outside: &[],
                place: DataPlace::ReadOnly,
            },
            Data {
                target: Target { space: Space::Static, symbol: early_static },
                bytes: &zero8,
                align: 8,
                words: &early_words,
                outside: &[],
                place: DataPlace::ReadOnly,
            },
        ];
        let inits = [
            InitStatic { symbol: user_macho_static, priority: None },
            InitStatic { symbol: user_elf_static, priority: Some(101) },
            InitStatic { symbol: early_static, priority: Some(0) },
        ];
        let prog = ProgramIn {
            name: "pm_init_order_test",
            functions: &funcs,
            data: &data,
            entry: Entry::CMain { main: main_sym },
            panic: ExportPanic::Abort,
            personality: None,
            tls: None,
            profile: None,
            natives: None,
            exports: &[],
            inits: &inits,
            symbol_names: &[],
        };

        // Helper: find the R_AARCH64_RELATIVE (1027) addend targeting `want_vaddr` in an ELF PIE.
        let elf_relative_addend_at = |bytes: &[u8], want_vaddr: u64| -> u64 {
            let rd64 = |at: usize| -> u64 {
                u64::from_le_bytes(bytes[at..at + 8].try_into().expect("u64"))
            };
            let rd32 = |at: usize| -> u32 {
                u32::from_le_bytes(bytes[at..at + 4].try_into().expect("u32"))
            };
            let rd16 = |at: usize| -> u16 {
                u16::from_le_bytes(bytes[at..at + 2].try_into().expect("u16"))
            };
            let phoff = usize::try_from(rd64(32)).expect("phoff");
            let phentsize = usize::from(rd16(54));
            let phnum = usize::from(rd16(56));
            let mut dyn_off = None;
            let mut dyn_sz = 0usize;
            for i in 0..phnum {
                let p = phoff + i * phentsize;
                if rd32(p) == 2 {
                    dyn_off = Some(usize::try_from(rd64(p + 8)).expect("dyn_off"));
                    dyn_sz = usize::try_from(rd64(p + 32)).expect("dyn_sz");
                    break;
                }
            }
            let d = dyn_off.expect("PT_DYNAMIC");
            let mut rela_vaddr = 0u64;
            let mut rela_sz = 0usize;
            let mut off = d;
            while off + 16 <= d + dyn_sz {
                let tag = rd64(off);
                let val = rd64(off + 8);
                if tag == 0 {
                    break;
                } else if tag == 7 {
                    rela_vaddr = val;
                } else if tag == 8 {
                    rela_sz = usize::try_from(val).expect("relasz");
                }
                off += 16;
            }
            // Translate `rela_vaddr` via PT_LOAD segments.
            let mut rela_off = None;
            for i in 0..phnum {
                let p = phoff + i * phentsize;
                if rd32(p) == 1 {
                    let seg_off = rd64(p + 8);
                    let seg_vaddr = rd64(p + 16);
                    let seg_filesz = rd64(p + 32);
                    if rela_vaddr >= seg_vaddr && rela_vaddr < seg_vaddr + seg_filesz {
                        rela_off = Some(usize::try_from(seg_off + (rela_vaddr - seg_vaddr)).expect("ro"));
                        break;
                    }
                }
            }
            let r = rela_off.expect("rela file off");
            let mut cur = r;
            while cur + 24 <= r + rela_sz {
                let r_offset = rd64(cur);
                let r_info = rd64(cur + 8);
                let r_addend = rd64(cur + 16);
                if r_offset == want_vaddr && (r_info & 0xffff_ffff) == 1027 {
                    return r_addend;
                }
                cur += 24;
            }
            panic!("no R_AARCH64_RELATIVE relocation found at vaddr 0x{want_vaddr:x}");
        };

        for platform in [Platform::MacosArm64, Platform::LinuxArm64] {
            let mut out = blaze_own::Vec::new_in(alloc);
            export_native(&prog, platform, &mut out, alloc).expect("export");
            match platform {
                Platform::MacosArm64 => {
                    let macho = blaze_export::check::macho(out.as_slice()).expect("valid macho");
                    let (off, size) = macho.mod_init.expect("Mach-O __mod_init_func present");
                    assert_eq!(size, 24, "3 init pointers in Mach-O __mod_init_func");
                    let mut single = blaze_own::Vec::new_in(alloc);
                    let single_inits = [InitStatic { symbol: early_static, priority: Some(0) }];
                    let single_prog = ProgramIn { inits: &single_inits, ..prog };
                    export_native(&single_prog, platform, &mut single, alloc).expect("single");
                    let single_macho = blaze_export::check::macho(single.as_slice()).expect("single macho");
                    let (s_off, s_size) = single_macho.mod_init.expect("single mod_init");
                    assert_eq!(s_size, 8);
                    let word_at = |buf: &[u8], at: u64| -> u64 {
                        let i = usize::try_from(at).expect("off");
                        u64::from_le_bytes(buf[i..i + 8].try_into().expect("u64")) & 0x0000_000f_ffff_ffff
                    };
                    let slot0 = word_at(out.as_slice(), off);
                    let slot1 = word_at(out.as_slice(), off + 8);
                    let slot2 = word_at(out.as_slice(), off + 16);
                    let solo = word_at(single.as_slice(), s_off);
                    assert_eq!(slot0, solo, "priority-0 early reset must occupy slot 0 of Mach-O __mod_init_func");
                    assert_ne!(slot0, slot1, "user inits must be distinct from early reset");
                    assert_ne!(slot0, slot2, "user inits must be distinct from early reset");
                }
                Platform::LinuxArm64 => {
                    let elf = blaze_export::check::elf(out.as_slice()).expect("valid elf");
                    let (init_vaddr, init_sz) = elf.init_array.expect("ELF DT_INIT_ARRAY present");
                    assert_eq!(init_sz, 24, "3 init pointers in ELF DT_INIT_ARRAY");
                    let slot0 = elf_relative_addend_at(out.as_slice(), init_vaddr);
                    let slot1 = elf_relative_addend_at(out.as_slice(), init_vaddr + 8);
                    let slot2 = elf_relative_addend_at(out.as_slice(), init_vaddr + 16);
                    let mut single = blaze_own::Vec::new_in(alloc);
                    let single_inits = [InitStatic { symbol: early_static, priority: Some(0) }];
                    let single_prog = ProgramIn { inits: &single_inits, ..prog };
                    export_native(&single_prog, platform, &mut single, alloc).expect("single");
                    let single_elf = blaze_export::check::elf(single.as_slice()).expect("single elf");
                    let (s_vaddr, _) = single_elf.init_array.expect("single init_array");
                    let solo = elf_relative_addend_at(single.as_slice(), s_vaddr);
                    assert_eq!(slot0, solo, "priority-0 early reset must occupy slot 0 of ELF DT_INIT_ARRAY");
                    assert_ne!(slot0, slot1, "user inits must be distinct from early reset");
                    assert_ne!(slot0, slot2, "user inits must be distinct from early reset");
                }
                Platform::Wasm64 => unreachable!(),
            }
        }
    }

    #[test]
    fn harness_and_link_time_decls_parse_and_resolve_with_blaze_frontend() {
        let alloc = heap().alloc();
        let outlined = blaze_file_items::outline(NATIVE_PROC_MACRO_HARNESS, Edition::E2024, alloc);
        assert!(
            outlined.errors().is_empty(),
            "NATIVE_PROC_MACRO_HARNESS outline parse errors: {:?}",
            outlined.errors()
        );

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

        let harness_krate = names.krate(1);
        let unexpected_notes: Vec<_> = harness_krate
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
        let mut saw_early_init = false;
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
                Some("BLAZE_PM_EARLY_ENVIRON_INIT") => saw_early_init = true,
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
                && saw_early_init
                && saw_enter_cwd
                && saw_decls_extern
                && saw_decls_len_extern,
            "missing expected harness symbols"
        );
    }

    #[test]
    fn bzpm_v1_wire_frame_encoding_and_decoding_bit_for_bit() {
        fn encode_frame(body: &[u8]) -> Vec<u8> {
            let mut out = Vec::with_capacity(4 + body.len());
            out.extend_from_slice(&u32::try_from(body.len()).expect("len").to_be_bytes());
            out.extend_from_slice(body);
            out
        }

        let hello = encode_frame(&[0x01, b'B', b'Z', b'P', b'M', 1, 0, 0, 0]);
        assert_eq!(hello, [0, 0, 0, 9, 0x01, b'B', b'Z', b'P', b'M', 1, 0, 0, 0]);
        let hello_ack = encode_frame(&[0x02, b'B', b'Z', b'P', b'M', 1, 0, 0, 0]);
        assert_eq!(hello_ack, [0, 0, 0, 9, 0x02, b'B', b'Z', b'P', b'M', 1, 0, 0, 0]);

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

        let current_dir = encode_frame(&[0x22]);
        assert_eq!(current_dir, [0, 0, 0, 1, 0x22]);
        let current_dir_val = encode_frame(&[0x13, 1, 0, 0, 0, b'.']);
        assert_eq!(current_dir_val, [0, 0, 0, 6, 0x13, 1, 0, 0, 0, b'.']);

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

    /// Exercises the EXACT production `EnvCore` (included verbatim from
    /// `guest/native_pm_env_core.rs.in`) to verify:
    /// 1. Strict one-shot phase transitions (`PreExpand -> InExpand -> PostExpand`, never re-entered).
    /// 2. Typed `EnvError` -> POSIX `errno` mapping (`EINVAL`, `ENOMEM`, `EPERM`).
    /// 3. Pre-allocation caps enforce BOTH arena values AND overlay keys/entries — covering
    ///    repeated distinct `unsetenv`, repeated distinct `setenv` with ONE deduplicated value,
    ///    and atomic rollback when `setenv` needs both a new arena value and a new overlay key.
    /// 4. Non-UTF-8 raw bytes + `overwrite == false` semantics (including overlay precedence and
    ///    host existence check).
    /// 5. Deterministic state-machine fuzzing across 64 seeds verifying every invariant + planted
    ///    controls!
    #[test]
    fn prod_env_core_one_shot_lifecycle_overlay_caps_errno_and_raw_bytes() {
        // 1. Pre-expand confinement & errno mapping.
        let mut core = EnvCore::new();
        assert_eq!(core.phase, EnvPhase::PreExpand);
        assert_eq!(EnvError::InvalidName.to_errno(), ERRNO_EINVAL);
        assert_eq!(EnvError::OutOfMemory.to_errno(), ERRNO_ENOMEM);
        assert_eq!(EnvError::NotInExpand.to_errno(), ERRNO_EPERM);
        assert_eq!(
            core.getenv_capped(b"CARGO_MANIFEST_DIR", MAX_ENV_ARENA_BYTES, MAX_ENV_ARENA_ENTRIES, |_| {
                panic!("PreExpand must never query host")
            }),
            Ok(None)
        );
        assert_eq!(
            core.setenv_capped(b"K", b"V", true, MAX_ENV_ARENA_BYTES, MAX_ENV_ARENA_ENTRIES, |_| {
                panic!("PreExpand must never query host")
            }),
            Err(EnvError::NotInExpand)
        );
        assert_eq!(
            core.unsetenv_capped(b"K", MAX_ENV_ARENA_BYTES, MAX_ENV_ARENA_ENTRIES),
            Err(EnvError::NotInExpand)
        );

        // Invalid names return InvalidName -> EINVAL.
        core.begin_expand().expect("begin_expand once");
        assert_eq!(core.begin_expand(), Err(EnvError::NotInExpand), "cannot re-enter InExpand");
        assert_eq!(
            core.setenv_capped(b"", b"V", true, 1024, 100, |_| None),
            Err(EnvError::InvalidName)
        );
        assert_eq!(
            core.setenv_capped(b"A=B", b"V", true, 1024, 100, |_| None),
            Err(EnvError::InvalidName)
        );
        assert_eq!(
            core.unsetenv_capped(b"", 1024, 100),
            Err(EnvError::InvalidName)
        );
        assert_eq!(
            core.unsetenv_capped(b"A=B", 1024, 100),
            Err(EnvError::InvalidName)
        );

        // 2. Repeated distinct `unsetenv` MUST hit overlay entry & byte caps BEFORE allocating!
        let mut c_unset = EnvCore::new();
        c_unset.begin_expand().expect("begin");
        for i in 0..4usize {
            let k = std::format!("U{i}");
            assert_eq!(c_unset.unsetenv_capped(k.as_bytes(), 1024, 4), Ok(()));
        }
        assert_eq!(c_unset.total_entries(), 4);
        assert_eq!(
            c_unset.unsetenv_capped(b"U4", 1024, 4),
            Err(EnvError::OutOfMemory),
            "5th distinct unsetenv must fail with ENOMEM before allocating"
        );
        assert_eq!(c_unset.total_entries(), 4);
        // Re-unsetting an existing key allocates 0 entries / 0 bytes and still succeeds!
        assert_eq!(c_unset.unsetenv_capped(b"U0", 1024, 4), Ok(()));
        assert_eq!(c_unset.total_entries(), 4);

        // 3. Repeated distinct `setenv` with ONE deduplicated value MUST hit overlay key cap!
        let mut c_dedup = EnvCore::new();
        c_dedup.begin_expand().expect("begin");
        // Budget = 4 total entries (1 arena value + 3 overlay keys), 20 bytes (2 for "v\0" + 18 keys).
        for i in 0..3usize {
            let k = std::format!("KEY_{i}"); // 5 bytes each -> 15 key bytes + 2 arena = 17 bytes
            assert_eq!(
                c_dedup.setenv_capped(k.as_bytes(), b"v", true, 20, 4, |_| None),
                Ok(())
            );
        }
        assert_eq!(c_dedup.total_entries(), 4);
        assert_eq!(c_dedup.total_bytes(), 17);
        assert_eq!(
            c_dedup.setenv_capped(b"KEY_3", b"v", true, 20, 4, |_| None),
            Err(EnvError::OutOfMemory),
            "4th distinct key mapped to deduplicated value must fail before allocating"
        );
        assert_eq!(c_dedup.total_entries(), 4);
        assert_eq!(c_dedup.total_bytes(), 17);

        // 4. Atomic budget check when `setenv` needs BOTH a new arena value AND a new overlay key:
        //    if the combined allocation exceeds the cap, NEITHER arena NOR overlay is mutated!
        let mut c_atomic = EnvCore::new();
        c_atomic.begin_expand().expect("begin");
        // Cap = 1 entry: a brand-new (key, value) pair needs 2 entries -> rejected atomically!
        assert_eq!(
            c_atomic.setenv_capped(b"NEW_K", b"NEW_V", true, 1024, 1, |_| None),
            Err(EnvError::OutOfMemory)
        );
        assert_eq!(c_atomic.total_entries(), 0, "failed setenv must not leak an orphaned arena slot");
        assert_eq!(c_atomic.total_bytes(), 0);

        // 5. Non-UTF-8 raw bytes + `overwrite == false` semantics + PostExpand permanent latch.
        let mut c_raw = EnvCore::new();
        c_raw.begin_expand().expect("begin");
        let raw_key = b"RAW_\xff\xfe";
        let host_val = b"host_\x80\xff";
        let ov_val = b"ov_\xfe\x81";
        let slot = c_raw
            .getenv_capped(raw_key, MAX_ENV_ARENA_BYTES, MAX_ENV_ARENA_ENTRIES, |k| {
                assert_eq!(k, raw_key);
                Some(host_val.to_vec())
            })
            .expect("raw getenv")
            .expect("slot");
        assert_eq!(c_raw.slot_bytes(slot), Some(&b"host_\x80\xff\0"[..]));
        assert!(!c_raw.slot_ptr(slot).is_null());

        // `overwrite == false` observes host value -> no-op.
        assert_eq!(
            c_raw.setenv_capped(
                raw_key,
                ov_val,
                false,
                MAX_ENV_ARENA_BYTES,
                MAX_ENV_ARENA_ENTRIES,
                |_| Some(host_val.to_vec()),
            ),
            Ok(())
        );
        assert!(c_raw.lookup_overlay(raw_key).is_none());

        // `overwrite == true` installs raw overlay; subsequent `overwrite == false` sees overlay!
        assert_eq!(
            c_raw.setenv_capped(
                raw_key,
                ov_val,
                true,
                MAX_ENV_ARENA_BYTES,
                MAX_ENV_ARENA_ENTRIES,
                |_| panic!("must not call host on overwrite=true"),
            ),
            Ok(())
        );
        assert_eq!(
            c_raw.setenv_capped(
                raw_key,
                b"should_not_overwrite",
                false,
                MAX_ENV_ARENA_BYTES,
                MAX_ENV_ARENA_ENTRIES,
                |_| panic!("must hit overlay, not host"),
            ),
            Ok(())
        );
        let ov_slot = c_raw
            .getenv_capped(raw_key, MAX_ENV_ARENA_BYTES, MAX_ENV_ARENA_ENTRIES, |_| {
                panic!("must hit overlay")
            })
            .expect("overlaid")
            .expect("slot");
        assert_eq!(c_raw.slot_bytes(ov_slot), Some(&b"ov_\xfe\x81\0"[..]));

        // `finish_expand` permanently latches `PostExpand`: no second expand, no further RPCs,
        // and previously returned arena slots remain valid!
        c_raw.finish_expand();
        assert_eq!(c_raw.phase, EnvPhase::PostExpand);
        assert_eq!(c_raw.begin_expand(), Err(EnvError::NotInExpand));
        assert_eq!(
            c_raw.getenv_capped(b"AFTER", MAX_ENV_ARENA_BYTES, MAX_ENV_ARENA_ENTRIES, |_| {
                panic!("PostExpand detached thread must NEVER invoke host RPC")
            }),
            Ok(None)
        );
        assert_eq!(
            c_raw.setenv_capped(b"AFTER", b"X", true, MAX_ENV_ARENA_BYTES, MAX_ENV_ARENA_ENTRIES, |_| {
                panic!("PostExpand must never invoke host")
            }),
            Err(EnvError::NotInExpand)
        );
        assert_eq!(c_raw.slot_bytes(slot), Some(&b"host_\x80\xff\0"[..]));
        assert_eq!(c_raw.slot_bytes(ov_slot), Some(&b"ov_\xfe\x81\0"[..]));
    }

    /// Deterministic Simulation Test (AGENTS.md rule 43) exercising the EXACT production
    /// `EnvCore` across 64 seeded schedules with an oracle and planted-bug controls verifying:
    /// - One-shot phase monotonicity (`PreExpand -> InExpand -> PostExpand`, no re-entry).
    /// - Zero host RPCs in `PreExpand` or `PostExpand`.
    /// - Combined arena + overlay byte & entry caps never exceeded before or after any call.
    /// - Stable arena slots stay live & uncorrupted even after `finish_expand()`.
    /// - `setenv(..., overwrite = false)` strictly preserves any existing overlay/host value.
    #[test]
    fn dst_prod_env_core_deterministic_oracle_and_planted_controls() {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        enum CorePlant {
            None,
            /// Control 1: allows a second expansion on the same worker (`PostExpand -> InExpand`).
            AllowSecondExpand,
            /// Control 2: ignores overlay key bytes/entries in cap checks.
            UncappedOverlay,
            /// Control 3: frees arena slots on `finish_expand` (UAF for detached readers).
            FreeArenaOnFinish,
        }

        fn run_seed(seed: u64, plant: CorePlant) -> Result<(), std::string::String> {
            const MAX_BYTES: usize = 96;
            const MAX_ENTRIES: usize = 12;
            let mut core = EnvCore::new();
            let mut rng = seed ^ 0x9e37_79b9_7f4a_7c15;
            let mut next = || {
                rng ^= rng << 13;
                rng ^= rng >> 7;
                rng ^= rng << 17;
                rng
            };

            let mut held_slots: Vec<(usize, Vec<u8>)> = Vec::new();
            let mut host_rpc_count = 0usize;
            let mut finished = false;
            let host_table: [(&[u8], Option<&[u8]>); 4] = [
                (b"CARGO_MANIFEST_DIR", Some(b".")),
                (b"SQLX_OFFLINE", Some(b"true")),
                (b"RAW_\xff\xfe", Some(b"v_\x80\xff")),
                (b"ABSENT", None),
            ];

            for step in 0..160usize {
                let op = next() % 10;
                if step == 8 {
                    core.begin_expand().map_err(|e| std::format!("step {step}: begin failed: {e:?}"))?;
                } else if step == 100 {
                    core.finish_expand();
                    finished = true;
                    if plant == CorePlant::FreeArenaOnFinish {
                        core.arena.clear();
                    }
                } else if step == 120 {
                    // Attempting a second expansion MUST be refused!
                    let reenter = if plant == CorePlant::AllowSecondExpand {
                        core.phase = EnvPhase::InExpand;
                        Ok(())
                    } else {
                        core.begin_expand()
                    };
                    if reenter.is_ok() {
                        return Err(std::format!("step {step}: second expansion was permitted"));
                    }
                } else if op < 4 {
                    let idx = usize::try_from(next() % 4).expect("idx");
                    let (k, hv) = host_table[idx];
                    let before_rpc = host_rpc_count;
                    let res = core.getenv_capped(k, MAX_BYTES, MAX_ENTRIES, |_| {
                        host_rpc_count += 1;
                        hv.map(|b| b.to_vec())
                    });
                    if (core.phase != EnvPhase::InExpand || finished) && host_rpc_count != before_rpc {
                        return Err(std::format!(
                            "step {step}: host EnvVar RPC occurred outside InExpand"
                        ));
                    }
                    if let Ok(Some(slot)) = res {
                        let bytes = core
                            .slot_bytes(slot)
                            .ok_or_else(|| std::format!("step {step}: missing slot {slot}"))?;
                        held_slots.push((slot, bytes.to_vec()));
                    }
                } else if op < 7 {
                    let k = std::format!("K_{}", next() % 32);
                    let v = [b'x', (next() & 0x7f) as u8 | 0x80];
                    let overwrite = (next() % 2) == 0;
                    if plant == CorePlant::UncappedOverlay {
                        if core.phase == EnvPhase::InExpand {
                            core.overlay_key_bytes += k.len();
                            core.overlay.push((k.into_bytes(), None));
                        }
                    } else {
                        let _ = core.setenv_capped(
                            k.as_bytes(),
                            &v,
                            overwrite,
                            MAX_BYTES,
                            MAX_ENTRIES,
                            |_| None,
                        );
                    }
                } else {
                    let k = std::format!("U_{}", next() % 32);
                    let _ = core.unsetenv_capped(k.as_bytes(), MAX_BYTES, MAX_ENTRIES);
                }

                // Oracle invariant 1: combined arena + overlay NEVER exceeds MAX_ENTRIES or MAX_BYTES!
                if core.total_entries() > MAX_ENTRIES {
                    return Err(std::format!(
                        "step {step}: total_entries {} exceeded cap {MAX_ENTRIES}",
                        core.total_entries()
                    ));
                }
                if core.total_bytes() > MAX_BYTES {
                    return Err(std::format!(
                        "step {step}: total_bytes {} exceeded cap {MAX_BYTES}",
                        core.total_bytes()
                    ));
                }

                // Oracle invariant 2: every previously returned arena slot stays live & exact!
                for (slot, want) in &held_slots {
                    match core.slot_bytes(*slot) {
                        Some(got) if got == want.as_slice() => {}
                        Some(got) => {
                            return Err(std::format!(
                                "step {step}: corrupted arena slot {slot}: {got:?} != {want:?}"
                            ));
                        }
                        None => {
                            return Err(std::format!(
                                "step {step}: use-after-free on arena slot {slot}"
                            ));
                        }
                    }
                }
            }
            Ok(())
        }

        for seed in 0..64u64 {
            run_seed(seed, CorePlant::None)
                .unwrap_or_else(|e| panic!("seed {seed} failed under CorePlant::None: {e}"));
        }

        for (plant, expected_needle) in [
            (CorePlant::AllowSecondExpand, "second expansion"),
            (CorePlant::UncappedOverlay, "exceeded cap"),
            (CorePlant::FreeArenaOnFinish, "use-after-free"),
        ] {
            let caught = (0..64u64).find_map(|seed| run_seed(seed, plant).err());
            let err = caught.unwrap_or_else(|| {
                panic!("planted control {plant:?} was NOT caught across 64 seeds")
            });
            assert!(
                err.contains(expected_needle),
                "planted control {plant:?} failed with unexpected error: {err}"
            );
        }
    }

    #[test]
    #[ignore = "needs installed pinned toolchain under $HOME/.blaze/v2/toolchain"]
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
        let real_home =
            std::env::var_os("HOME").expect("HOME must be set for installed pinned toolchain test");
        let real_shelf = std::path::PathBuf::from(real_home).join(".blaze/v2/toolchain");
        let tc_id = blaze_toolchain::PINNED;
        let tc_entry = real_shelf.join(std::format!("{tc_id}"));
        assert!(
            tc_entry.exists(),
            "pinned toolchain {tc_id} missing at {}",
            tc_entry.display()
        );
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
        let mut phases = Box::new(crate::phases::Phases::new(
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
                .collect::<Vec<_>>()
        );
        assert!(checked.tasks > 0, "expected engine_check to check workspace bodies");
    }
}
