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
//! inherited `CHILD_FD` (fd 3), clears ambient process `environ` before user static initializers
//! (`.init_array.00101` / `__DATA,__mod_init_func`) and fails closed unconditionally on
//! `__blaze_environ_walked`, enters the host-provided package directory (`CurrentDir` /
//! `CurrentDirVal`) before every expansion, interposes `getenv`/`setenv`/`unsetenv` with a
//! per-expansion mutation overlay and pre-allocation-capped stable-address C-string arena
//! (preserving arbitrary non-UTF-8 Unix bytes and draining in-flight calls via
//! `active_env_calls` before finishing each expansion), wraps each `Client::run` invocation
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
///
/// The concurrency & environment state machine is included verbatim from
/// `crates/blaze-cli/guest/native_pm_env_core.rs.in`, which is also compiled directly into the
/// unit tests below so the concurrency DST and cap tests exercise the exact production code.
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
    path::{Path, PathBuf},
    sync::{Mutex, atomic::Ordering},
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

unsafe fn reset_process_environ() {
    let slot = unsafe { environ_slot() };
    if !slot.is_null() {
        unsafe { *slot = EMPTY_ENVIRON.as_ptr() };
    }
}

extern "C" fn blaze_pm_early_clear_environ() {
    unsafe { reset_process_environ() };
}

#[cfg(target_os = "linux")]
#[used]
#[unsafe(link_section = ".init_array.00101")]
static BLAZE_PM_EARLY_ENVIRON_INIT: extern "C" fn() = blaze_pm_early_clear_environ;

#[cfg(target_vendor = "apple")]
#[used]
#[unsafe(link_section = "__DATA,__mod_init_func")]
static BLAZE_PM_EARLY_ENVIRON_INIT: extern "C" fn() = blaze_pm_early_clear_environ;

"#,
    include_str!("../guest/native_pm_env_core.rs.in"),
    r#"
static ENV_RUNTIME: EnvRuntime = EnvRuntime::new();
static CHANNEL_LOCK: Mutex<()> = Mutex::new(());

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
    if IN_RPC.with(|flag| flag.replace(true)) {
        return std::ptr::null_mut();
    }
    let _rpc_guard = RpcGuard;
    let name_bytes = unsafe { CStr::from_ptr(name) }.to_bytes();
    match ENV_RUNTIME.getenv_capped(
        name_bytes,
        MAX_ENV_ARENA_BYTES,
        MAX_ENV_ARENA_ENTRIES,
        fetch_host_env,
    ) {
        Ok(Some(slot)) => ENV_RUNTIME.slot_ptr(slot),
        Ok(None) => std::ptr::null_mut(),
        Err(()) => {
            let _chan = CHANNEL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
            let _ = send_framed_bytes(
                TAG_PANIC,
                b"proc-macro environment arena exceeded 4 MiB / 8192 entries cap",
            );
            std::process::exit(0);
        }
    }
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
    if IN_RPC.with(|flag| flag.replace(true)) {
        return -1;
    }
    let _rpc_guard = RpcGuard;
    let name_bytes = unsafe { CStr::from_ptr(name) }.to_bytes();
    let val_bytes = unsafe { CStr::from_ptr(value) }.to_bytes();
    match ENV_RUNTIME.setenv_capped(
        name_bytes,
        val_bytes,
        overwrite != 0,
        MAX_ENV_ARENA_BYTES,
        MAX_ENV_ARENA_ENTRIES,
        fetch_host_env,
    ) {
        Ok(()) => 0,
        Err(()) => -1,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn unsetenv(name: *const c_char) -> c_int {
    if name.is_null() {
        return -1;
    }
    if IN_RPC.with(|flag| flag.replace(true)) {
        return -1;
    }
    let _rpc_guard = RpcGuard;
    let name_bytes = unsafe { CStr::from_ptr(name) }.to_bytes();
    match ENV_RUNTIME.unsetenv_raw(name_bytes) {
        Ok(()) => 0,
        Err(()) => -1,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn __blaze_environ_walked() {
    // Fail closed UNCONDITIONALLY — including when called from ELF/Mach-O static initializers
    // before `main()` (when `in_expand` is false) — so whole-environment enumeration can never
    // silently read an ambient startup environment without entering the expansion cache key.
    unsafe { reset_process_environ() };
    if let Some(_active) = ENV_RUNTIME.try_enter() {
        if !IN_RPC.with(|flag| flag.replace(true)) {
            let _rpc_guard = RpcGuard;
            let _chan = CHANNEL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
            let _ = send_framed_bytes(
                TAG_PANIC,
                b"proc-macro enumerated whole environment (std::env::vars / vars_os), which is unsupported in confined Tier-2 expansions; read individual variables via std::env::var / var_os",
            );
        }
        std::process::exit(0);
    }
    unsafe { _exit(101) };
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
    // Re-assert empty process `environ` (already cleared before user initializers by
    // `BLAZE_PM_EARLY_ENVIRON_INIT`).
    unsafe { reset_process_environ() };

    panic::set_hook(Box::new(|info| {
        if !info.can_unwind() && ENV_RUNTIME.in_expand.load(Ordering::Acquire) {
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
                let base_dir = initial_dir.as_deref();
                let guard = ENV_RUNTIME.enter_expand(move || {
                    unsafe { reset_process_environ() };
                    if let Some(base) = base_dir {
                        let _ = std::env::set_current_dir(base);
                    }
                });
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
                if ENV_RUNTIME.is_retired() {
                    return;
                }
            }
            _ => std::process::exit(1),
        }
    }
}
"#
);

#[cfg(test)]
mod tests {
    use core::sync::atomic::{AtomicBool, AtomicU32, Ordering};
    use std::boxed::Box;
    use std::sync::{Barrier, Mutex};
    use std::thread;
    use std::vec::Vec;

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
            "#[unsafe(link_section = \".init_array.00101\")]",
            "#[unsafe(link_section = \"__DATA,__mod_init_func\")]",
            "static BLAZE_PM_EARLY_ENVIRON_INIT",
            "fn enter_working_directory(",
            "ENV_RUNTIME.try_enter()",
            "ENV_RUNTIME.enter_expand(",
            "pub unsafe extern \"C\" fn getenv(",
            "pub unsafe extern \"C\" fn setenv(",
            "pub unsafe extern \"C\" fn unsetenv(",
            "pub unsafe extern \"C\" fn __blaze_environ_walked()",
            "unsafe { _exit(101) };",
            "panic::catch_unwind(",
        ] {
            assert!(
                NATIVE_PROC_MACRO_HARNESS.contains(needle),
                "NATIVE_PROC_MACRO_HARNESS missing `{needle}`"
            );
        }

        // Non-UTF-8 environment names and values must be preserved byte-for-byte.
        assert!(
            !NATIVE_PROC_MACRO_HARNESS.contains("from_utf8"),
            "NATIVE_PROC_MACRO_HARNESS must preserve raw non-UTF-8 Unix env/path bytes"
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
            "missing expected harness symbols: main={saw_main} getenv={saw_getenv} setenv={saw_setenv} unsetenv={saw_unsetenv} walked={saw_walked} early_init={saw_early_init} enter_cwd={saw_enter_cwd} decls={saw_decls_extern} decls_len={saw_decls_len_extern}"
        );
    }

    #[test]
    fn bzpm_v1_wire_frame_encoding_and_decoding_bit_for_bit() {
        fn encode_frame(body: &[u8]) -> std::vec::Vec<u8> {
            let mut out = std::vec::Vec::with_capacity(4 + body.len());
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

    /// Exercises the REAL production `EnvRuntime` / `EnvState` (included verbatim from
    /// `guest/native_pm_env_core.rs.in`) to prove:
    /// 1. Outside `enter_expand` (e.g. static initializers before `main`), `getenv_capped`
    ///    returns `Ok(None)` without ever calling `fetch_host`, and `setenv_capped`/`unsetenv_raw`
    ///    do not mutate state or call `fetch_host`.
    /// 2. `intern_capped` enforces BOTH `max_entries` and `max_bytes` BEFORE allocating, so even
    ///    repeated distinct `setenv` calls within a single expansion can never exceed either cap,
    ///    while deduplicating already-interned values still succeeds at the cap.
    /// 3. Arbitrary non-UTF-8 raw byte keys/values round-trip losslessly across `setenv_capped`,
    ///    `getenv_capped`, and `unsetenv_raw` (including `overwrite = false` semantics), and
    ///    overlay mutations are discarded when `ExpandGuard` drops.
    #[test]
    fn prod_env_runtime_enforces_pre_alloc_caps_pre_main_isolation_and_raw_bytes() {
        let rt = EnvRuntime::new();

        // 1. Pre-`main` / outside `Expand`: `getenv` returns None without touching host RPC,
        //    and `setenv`/`unsetenv` are no-ops.
        let host_called = AtomicBool::new(false);
        assert_eq!(
            rt.getenv_capped(b"CARGO_MANIFEST_DIR", MAX_ENV_ARENA_BYTES, MAX_ENV_ARENA_ENTRIES, |_| {
                host_called.store(true, Ordering::SeqCst);
                Some(b".".to_vec())
            }),
            Ok(None)
        );
        assert!(!host_called.load(Ordering::SeqCst));
        assert!(rt.try_enter().is_none(), "try_enter must fail outside Expand");
        assert_eq!(
            rt.setenv_capped(b"K", b"V", true, MAX_ENV_ARENA_BYTES, MAX_ENV_ARENA_ENTRIES, |_| {
                host_called.store(true, Ordering::SeqCst);
                None
            }),
            Ok(())
        );
        assert!(!host_called.load(Ordering::SeqCst));
        assert_eq!(rt.arena_stats(), (0, 0));

        // 2. Entry-count cap enforced BEFORE allocating during a single expansion.
        {
            let _guard = rt.enter_expand(|| {});
            const CAP_ENTRIES: usize = 4;
            for i in 0..CAP_ENTRIES {
                let k = std::format!("KEY_{i}");
                let v = std::format!("VAL_{i}");
                assert_eq!(
                    rt.setenv_capped(k.as_bytes(), v.as_bytes(), true, 1024, CAP_ENTRIES, |_| None),
                    Ok(())
                );
            }
            assert_eq!(rt.arena_stats().0, CAP_ENTRIES);
            assert!(!rt.is_retired());

            // Distinct (CAP_ENTRIES + 1)-th value MUST be rejected BEFORE allocating!
            assert_eq!(
                rt.setenv_capped(b"OVERFLOW_KEY", b"BRAND_NEW", true, 1024, CAP_ENTRIES, |_| None),
                Err(())
            );
            assert_eq!(
                rt.arena_stats().0,
                CAP_ENTRIES,
                "arena entry count must NEVER exceed max_entries"
            );
            assert!(rt.is_retired(), "hitting cap must mark worker for clean retirement");
            // Overlay must NOT contain the rejected key.
            assert_eq!(
                rt.getenv_capped(b"OVERFLOW_KEY", 1024, CAP_ENTRIES, |_| None),
                Ok(None)
            );
            // Deduplicating an already-interned value at cap still succeeds with 0 extra entries!
            assert_eq!(
                rt.setenv_capped(b"DUP_KEY", b"VAL_0", true, 1024, CAP_ENTRIES, |_| None),
                Ok(())
            );
            assert_eq!(rt.arena_stats().0, CAP_ENTRIES);
        }

        // 3. Byte-size cap enforced BEFORE allocating during a single expansion.
        let rt_bytes = EnvRuntime::new();
        {
            let _guard = rt_bytes.enter_expand(|| {});
            const CAP_BYTES: usize = 16; // e.g., two 7-byte values + NUL = 16 bytes exact.
            assert_eq!(
                rt_bytes.setenv_capped(b"A", b"1234567", true, CAP_BYTES, 100, |_| None),
                Ok(())
            );
            assert_eq!(
                rt_bytes.setenv_capped(b"B", b"abcdefg", true, CAP_BYTES, 100, |_| None),
                Ok(())
            );
            assert_eq!(rt_bytes.arena_stats(), (2, 16));
            assert!(!rt_bytes.is_retired());
            // Even a 1-byte new value (+ NUL = 2 bytes -> 18 > 16) MUST be rejected before alloc!
            assert_eq!(
                rt_bytes.setenv_capped(b"C", b"x", true, CAP_BYTES, 100, |_| None),
                Err(())
            );
            assert_eq!(
                rt_bytes.arena_stats(),
                (2, 16),
                "arena bytes must NEVER exceed max_bytes"
            );
            assert!(rt_bytes.is_retired());
            // `getenv` hitting the cap also returns Err(()) without exceeding cap!
            assert_eq!(
                rt_bytes.getenv_capped(b"HOST_NEW", CAP_BYTES, 100, |_| Some(b"z".to_vec())),
                Err(())
            );
            assert_eq!(rt_bytes.arena_stats(), (2, 16));
        }

        // 4. Non-UTF-8 raw byte keys/values + `overwrite = false` + overlay cleared after drop.
        let rt_raw = EnvRuntime::new();
        let raw_key = b"RAW_KEY_\xff\xfe";
        let raw_host_val = b"host_\x80\xff";
        let raw_ov_val = b"over_\xfe\x81";
        {
            let _guard = rt_raw.enter_expand(|| {});
            // Reads raw non-UTF-8 bytes from host without rejecting them.
            let slot = rt_raw
                .getenv_capped(raw_key, MAX_ENV_ARENA_BYTES, MAX_ENV_ARENA_ENTRIES, |k| {
                    assert_eq!(k, raw_key);
                    Some(raw_host_val.to_vec())
                })
                .expect("raw getenv")
                .expect("some slot");
            assert_eq!(rt_raw.slot_bytes(slot).as_deref(), Some(&b"host_\x80\xff\0"[..]));
            assert!(!rt_raw.slot_ptr(slot).is_null());

            // `overwrite = false` sees host value and does NOT overwrite.
            assert_eq!(
                rt_raw.setenv_capped(
                    raw_key,
                    raw_ov_val,
                    false,
                    MAX_ENV_ARENA_BYTES,
                    MAX_ENV_ARENA_ENTRIES,
                    |_| Some(raw_host_val.to_vec()),
                ),
                Ok(())
            );
            let slot_same = rt_raw
                .getenv_capped(raw_key, MAX_ENV_ARENA_BYTES, MAX_ENV_ARENA_ENTRIES, |_| {
                    Some(raw_host_val.to_vec())
                })
                .expect("still host")
                .expect("slot");
            assert_eq!(rt_raw.slot_bytes(slot_same).as_deref(), Some(&b"host_\x80\xff\0"[..]));

            // `overwrite = true` overrides host with raw non-UTF-8 bytes.
            assert_eq!(
                rt_raw.setenv_capped(
                    raw_key,
                    raw_ov_val,
                    true,
                    MAX_ENV_ARENA_BYTES,
                    MAX_ENV_ARENA_ENTRIES,
                    |_| panic!("must not call host on overwrite=true"),
                ),
                Ok(())
            );
            let slot_ov = rt_raw
                .getenv_capped(raw_key, MAX_ENV_ARENA_BYTES, MAX_ENV_ARENA_ENTRIES, |_| {
                    panic!("must hit overlay, not host")
                })
                .expect("overlaid")
                .expect("slot");
            assert_eq!(rt_raw.slot_bytes(slot_ov).as_deref(), Some(&b"over_\xfe\x81\0"[..]));

            // `unsetenv` masks host value within this expansion.
            assert_eq!(rt_raw.unsetenv_raw(raw_key), Ok(()));
            assert_eq!(
                rt_raw.getenv_capped(raw_key, MAX_ENV_ARENA_BYTES, MAX_ENV_ARENA_ENTRIES, |_| {
                    panic!("must hit tombstone, not host")
                }),
                Ok(None)
            );
        }
        // Next expansion: overlay was cleared on `ExpandGuard::drop`, so host value returns!
        {
            let _guard = rt_raw.enter_expand(|| {});
            let slot_next = rt_raw
                .getenv_capped(raw_key, MAX_ENV_ARENA_BYTES, MAX_ENV_ARENA_ENTRIES, |_| {
                    Some(raw_host_val.to_vec())
                })
                .expect("next expand")
                .expect("slot");
            assert_eq!(rt_raw.slot_bytes(slot_next).as_deref(), Some(&b"host_\x80\xff\0"[..]));
        }
    }

    /// Real multi-threaded concurrency interleaving DST exercising the EXACT production
    /// `prod_env_core::EnvRuntime` (`ActiveEnvGuard`, `ExpandGuard`, `EnvState`, and their real
    /// `SeqCst` atomics and drain loop — included verbatim from `guest/native_pm_env_core.rs.in`)!
    ///
    /// Proves across real concurrent OS threads and seeded interleavings that:
    /// 1. `ExpandGuard::drop` drains every in-flight `getenv_capped` call (holding
    ///    `ActiveEnvGuard`) BEFORE `ExpandGuard` completes and BEFORE `Output` is sent — so NO
    ///    host `EnvVar` RPC can EVER execute after `Output`!
    /// 2. Every arena slot returned by `getenv_capped` remains valid with intact NUL-terminated
    ///    bytes EVEN AFTER `ExpandGuard::drop` and `Output` have completed (zero UAF in the
    ///    post-return `CStr::from_ptr` window!).
    /// 3. Per-expansion `setenv_capped`/`unsetenv_raw` overlay mutations NEVER leak into the
    ///    next expansion.
    ///
    /// Also runs planted-bug controls on the REAL `EnvRuntime` proving that skipping the drain
    /// or freeing the arena on expand-end is caught deterministically by the oracle!
    #[test]
    fn dst_prod_env_runtime_concurrent_interleavings_and_planted_controls() {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        enum ProdPlant {
            /// Unmodified production `EnvRuntime::enter_expand` / `ExpandGuard::drop`.
            None,
            /// Control 1: skips draining `active_env_calls` before sending `Output`.
            SkipDrainBeforeOutput,
            /// Control 2: clears `EnvState.arena` on expand end (original UAF bug).
            ClearArenaOnExpandEnd,
            /// Control 3: forgets to clear `EnvState.overlay` between expansions.
            LeakOverlayAcrossExpansions,
        }

        fn run_concurrent_round(seed: u64, plant: ProdPlant) -> Result<(), std::string::String> {
            let rt = EnvRuntime::new();
            let output_sent_epoch = AtomicU32::new(0);
            let violation: Mutex<Option<std::string::String>> = Mutex::new(None);
            let record_err = |msg: std::string::String| {
                let mut g = violation.lock().unwrap_or_else(|e| e.into_inner());
                if g.is_none() {
                    *g = Some(msg);
                }
            };

            const WORKERS: usize = 3;
            const EPOCHS: u32 = 4;

            for epoch in 1..=EPOCHS {
                let start_barrier = Barrier::new(WORKERS + 1);
                let in_rpc_barrier = Barrier::new(WORKERS + 1);
                let done_expand_flag = AtomicBool::new(false);

                // Under `ProdPlant::None`, use the REAL production `ExpandGuard`!
                let mut prod_guard = if plant == ProdPlant::None {
                    Some(rt.enter_expand(|| {}))
                } else {
                    rt.in_expand.store(true, Ordering::SeqCst);
                    None
                };

                // Check no overlay mutation leaked from the previous epoch.
                if let Ok(Some(leaked_slot)) =
                    rt.getenv_capped(b"LEAK_CHECK", MAX_ENV_ARENA_BYTES, MAX_ENV_ARENA_ENTRIES, |_| None)
                {
                    return Err(std::format!(
                        "seed {seed} epoch {epoch}: overlay leaked slot {leaked_slot}"
                    ));
                }

                // Mutate `LEAK_CHECK` inside this epoch to test overlay cleanup.
                let mut_val = std::format!("ep_{epoch}");
                rt.setenv_capped(
                    b"LEAK_CHECK",
                    mut_val.as_bytes(),
                    true,
                    MAX_ENV_ARENA_BYTES,
                    MAX_ENV_ARENA_ENTRIES,
                    |_| None,
                )
                .map_err(|()| std::format!("seed {seed} epoch {epoch}: setenv failed"))?;

                thread::scope(|s| {
                    for tid in 0..WORKERS {
                        let start_b = &start_barrier;
                        let rpc_b = &in_rpc_barrier;
                        let done_f = &done_expand_flag;
                        let rt_ref = &rt;
                        let out_ep = &output_sent_epoch;
                        let rec = &record_err;
                        s.spawn(move || {
                            start_b.wait();
                            let key = std::format!("WORKER_KEY_{tid}_{epoch}");
                            let expected = [b'v', b'_', b'0' + (tid as u8), 0xff, b'0' + (epoch as u8)];
                            let mut signaled_rpc = false;
                            let res = rt_ref.getenv_capped(
                                key.as_bytes(),
                                MAX_ENV_ARENA_BYTES,
                                MAX_ENV_ARENA_ENTRIES,
                                |_| {
                                    // Signal main thread that we are ACTIVELY inside `getenv` RPC
                                    // while holding the real production `ActiveEnvGuard`!
                                    signaled_rpc = true;
                                    rpc_b.wait();
                                    // Seeded delay so main thread ALWAYS races into `ExpandGuard::drop`
                                    // while this thread is still in-flight!
                                    let yields = ((seed ^ (tid as u64) ^ (epoch as u64)) % 6) + 2;
                                    for _ in 0..yields {
                                        thread::yield_now();
                                    }
                                    // Oracle 1: `Output` MUST NOT have been sent while we are
                                    // still executing a host `EnvVar` RPC!
                                    if out_ep.load(Ordering::SeqCst) >= epoch {
                                        rec(std::format!(
                                            "seed {seed} epoch {epoch} tid {tid}: in-flight EnvVar RPC ran after Output!"
                                        ));
                                    }
                                    Some(expected.to_vec())
                                },
                            );
                            if !signaled_rpc {
                                rpc_b.wait();
                            }
                            if let Ok(Some(slot)) = res {
                                // Intentionally wait until AFTER `ExpandGuard::drop` + `Output`
                                // to simulate `std::sys::env::unix::getenv` reading the returned
                                // `*mut c_char` after `getenv()` returned!
                                while !done_f.load(Ordering::Acquire) {
                                    thread::yield_now();
                                }
                                let mut want = expected.to_vec();
                                want.push(0);
                                match rt_ref.slot_bytes(slot) {
                                    Some(got) if got == want => {}
                                    Some(got) => rec(std::format!(
                                        "seed {seed} epoch {epoch} tid {tid}: corrupted slot {slot}: got {got:?}, want {want:?}"
                                    )),
                                    None => rec(std::format!(
                                        "seed {seed} epoch {epoch} tid {tid}: use-after-free on returned getenv slot {slot}"
                                    )),
                                }
                            }
                        });
                    }

                    // Release workers, wait until ALL workers are actively inside `fetch_host`
                    // (holding real `ActiveEnvGuard`s), then drop `ExpandGuard` concurrently!
                    start_barrier.wait();
                    in_rpc_barrier.wait();

                    match plant {
                        ProdPlant::None => {
                            // Executes the REAL production `ExpandGuard::drop` -> `EnvRuntime::end_expand`!
                            drop(prod_guard.take());
                        }
                        ProdPlant::SkipDrainBeforeOutput => {
                            rt.in_expand.store(false, Ordering::SeqCst);
                            // Intentionally skips `while active_env_calls != 0`!
                            rt.state.lock().unwrap_or_else(|e| e.into_inner()).overlay.clear();
                        }
                        ProdPlant::ClearArenaOnExpandEnd => {
                            rt.end_expand();
                            // Planted UAF bug: frees arena entries after expand ends!
                            rt.state.lock().unwrap_or_else(|e| e.into_inner()).arena.clear();
                        }
                        ProdPlant::LeakOverlayAcrossExpansions => {
                            rt.in_expand.store(false, Ordering::SeqCst);
                            while rt.active_env_calls.load(Ordering::SeqCst) != 0 {
                                thread::yield_now();
                            }
                            // Planted leak bug: skips `overlay.clear()`!
                        }
                    }

                    // Mark `Output` sent for this epoch and release workers to dereference slots.
                    output_sent_epoch.store(epoch, Ordering::SeqCst);
                    done_expand_flag.store(true, Ordering::Release);
                });

                if let Some(err) = violation.lock().unwrap_or_else(|e| e.into_inner()).take() {
                    return Err(err);
                }
            }
            Ok(())
        }

        // Production code (`ProdPlant::None`): MUST pass across all 16 seeds with real threads!
        for seed in 0..16u64 {
            run_concurrent_round(seed, ProdPlant::None).unwrap_or_else(|e| {
                panic!("production EnvRuntime failed concurrent DST on seed {seed}: {e}")
            });
        }

        // Planted-bug controls on the REAL `EnvRuntime`: every defect MUST be caught!
        for (plant, expected_needle) in [
            (ProdPlant::SkipDrainBeforeOutput, "after Output"),
            (ProdPlant::ClearArenaOnExpandEnd, "use-after-free"),
            (ProdPlant::LeakOverlayAcrossExpansions, "overlay leaked"),
        ] {
            let caught = (0..16u64).find_map(|seed| run_concurrent_round(seed, plant).err());
            let err = caught.unwrap_or_else(|| {
                panic!("planted control {plant:?} was NOT caught across 16 concurrent seeds")
            });
            assert!(
                err.contains(expected_needle),
                "planted control {plant:?} failed with unexpected error: {err}"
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
