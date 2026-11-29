//! Driver over flecs's OS API: the one crate that links the vendored flecs (hyperion-flecs-c) and routes its hooks
//! (allocation, clock, log, abort, `fopen`) to Rust, once per process, before the first world.
//!
//! Allocation goes to hyperion-flecs-c's allocator, log lines to [`set_log_sink`], an abort panics with the last error
//! flecs logged ([`last_error`], which harness-native-flecs's `checked` reads), and a file a script names may be served
//! from text compiled into the binary ([`embed_files`]).
//!
//! flecs's hooks are plain C function pointers with no context argument, so what they reach is process state: the
//! `static`s below (the log sink, the clock on wasm32, the `fopen` flecs had, the embedded lists, the init guard) and one
//! `#[thread_local]` static (the last error, per thread as flecs logs it). Each is named where it is declared; none is reachable
//! but through these hooks and the setters here.
//!
//! The typed `Store`, `Home` and the dynamic components that were here (copied from den) had no caller in the harness and
//! were deleted on 2026-11-27; git keeps them.
#![allow(unsafe_code)]
#![feature(thread_local)]

use blaze_own::{FixedString, OsStr};
use blaze_text::{Put, Writes};
use core::cell::Cell;
use core::ffi::{CStr, c_char, c_void};
use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use hyperion_ecs::sys;

/// The longest flecs log line kept whole: [`last_error`]'s room, and the room a line is built in before the sink sees it.
pub const LINE_BYTES: usize = 1024;

/// The init guard: flecs's OS API is set once per process, and a second caller waits until the first has set it.
/// `std::sync::Once`: bstd's `Once` waits through a `Cx`, which a host's start-up before any world has none of (listed).
static OS_API: std::sync::Once = std::sync::Once::new();
/// The `fn(i32, &str)` [`set_log_sink`] stored, as an address (0: none).
static LOG_SINK: AtomicUsize = AtomicUsize::new(0);
/// flecs's clock on wasm32, set by [`set_clock_ns`].
static CLOCK_NS: AtomicU64 = AtomicU64::new(0);

/// The last error flecs logged on this thread, inline (flecs's log hook has no context and must not allocate to report).
/// A `#[thread_local]` static (the language's, as bstd's own per-thread state is): const-initialized and `Copy` inside, so
/// it needs no lazy init and no destructor, and nothing of Rust's std.
#[thread_local]
static LAST_ERROR: Cell<FixedString<LINE_BYTES>> = Cell::new(FixedString::new());

/// Where flecs log lines go: `(level, text)` with flecs levels (-4 fatal, -3 error, -2 warning, 0 info, >0 debug). The
/// default drops them (a terminal view must not write to stderr).
pub fn set_log_sink(sink: fn(i32, &str)) {
    LOG_SINK.store(sink as usize, Ordering::Relaxed);
}

/// The last error flecs logged on this thread (what an abort would have panicked with), written into `out`: the source of
/// harness-native-flecs's `FlecsError` message (`set_message_source(last_error)`). A line longer than [`LINE_BYTES`] is
/// written as its length, never cut.
pub fn last_error(out: &mut dyn Put) {
    let last = LAST_ERROR.get();
    match last.text() {
        Ok(text) => out.put_str(text),
        Err(over) => {
            out.str("a flecs log line of ").int(over.needed).str(" bytes (more than ").int(over.capacity).str(" kept)");
        }
    }
}

/// Set flecs's clock (nanoseconds) on targets without one (wasm32). flecs only reads it for its own bookkeeping.
pub fn set_clock_ns(ns: u64) {
    CLOCK_NS.store(ns, Ordering::Relaxed);
}

/// Route flecs's OS API to Rust (allocator, clock, log, abort), once per process. A host that makes worlds calls it before
/// its first one, so every world in the process shares it.
pub fn init_os_api() {
    OS_API.call_once(|| {
        check_layout();
        // SAFETY: done once, before any world exists; we copy the defaults and replace the hooks flecs calls.
        unsafe {
            sys::ecs_os_set_api_defaults();
            let mut api = sys::ecs_os_get_api();
            api.malloc_ = Some(os_malloc);
            api.calloc_ = Some(os_calloc);
            api.realloc_ = Some(os_realloc);
            api.free_ = Some(os_free);
            api.now_ = Some(os_now);
            api.get_time_ = Some(os_get_time);
            api.log_ = Some(os_log);
            api.abort_ = Some(os_abort);
            api.flags_ &= !sys::EcsOsApiLogWithColors;
            #[cfg(not(target_arch = "wasm32"))]
            {
                files::DISK_FOPEN.store(api.fopen_.map_or(0, |f| f as usize), Ordering::Relaxed);
                api.fopen_ = Some(files::os_fopen);
            }
            sys::ecs_os_set_api(&mut api);
        }
    });
}

unsafe extern "C" fn os_malloc(n: sys::ecs_size_t) -> *mut c_void {
    // SAFETY: plain allocation.
    unsafe { hyperion_flecs_c::den_flecs_malloc(n.max(0) as usize) }
}
unsafe extern "C" fn os_calloc(n: sys::ecs_size_t) -> *mut c_void {
    // SAFETY: plain allocation.
    unsafe { hyperion_flecs_c::den_flecs_calloc(1, n.max(0) as usize) }
}
unsafe extern "C" fn os_realloc(p: *mut c_void, n: sys::ecs_size_t) -> *mut c_void {
    // SAFETY: flecs only reallocs blocks it got from os_malloc/os_calloc.
    unsafe { hyperion_flecs_c::den_flecs_realloc(p, n.max(0) as usize) }
}
unsafe extern "C" fn os_free(p: *mut c_void) {
    // SAFETY: flecs only frees blocks it got from these hooks.
    unsafe { hyperion_flecs_c::den_flecs_free(p) }
}

/// flecs's clock: nanoseconds since the first read. An ambient monotonic clock read in place (`std::time::Instant`), because
/// flecs's `now_` hook takes no context to carry bstd's clock (listed as a gap).
fn clock_ns() -> u64 {
    #[cfg(not(target_arch = "wasm32"))]
    {
        static START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
        START.get_or_init(std::time::Instant::now).elapsed().as_nanos() as u64
    }
    #[cfg(target_arch = "wasm32")]
    {
        CLOCK_NS.load(Ordering::Relaxed)
    }
}

unsafe extern "C" fn os_now() -> u64 {
    clock_ns()
}

unsafe extern "C" fn os_get_time(t: *mut sys::ecs_time_t) {
    let ns = clock_ns();
    // SAFETY: flecs passes a valid out pointer.
    unsafe {
        (*t).sec = (ns / 1_000_000_000) as u32;
        (*t).nanosec = (ns % 1_000_000_000) as u32;
    }
}

/// The bytes of a C string flecs passed (empty for null).
///
/// # Safety
/// `p` is null or NUL-terminated and valid for `'a`.
unsafe fn c_bytes<'a>(p: *const c_char) -> &'a [u8] {
    if p.is_null() {
        return &[];
    }
    // SAFETY: the caller's contract.
    unsafe { CStr::from_ptr(p) }.to_bytes()
}

unsafe extern "C" fn os_log(level: i32, file: *const c_char, line: i32, msg: *const c_char) {
    // SAFETY: flecs passes NUL-terminated strings valid for the call.
    let (file, msg) = unsafe { (OsStr::from_bytes(c_bytes(file)), OsStr::from_bytes(c_bytes(msg))) };
    let mut text = FixedString::<LINE_BYTES>::new();
    if !file.is_empty() {
        text.show(file).str(":").int(line).str(": ");
    }
    text.show(msg);
    if level < -2 {
        LAST_ERROR.set(text);
    }
    let sink = LOG_SINK.load(Ordering::Relaxed);
    if sink != 0 {
        // SAFETY: only `set_log_sink` stores here, always a `fn(i32, &str)`.
        let f: fn(i32, &str) = unsafe { core::mem::transmute::<usize, fn(i32, &str)>(sink) };
        // A line past the room goes to the sink as the message alone (its UTF-8 part), never cut mid-way.
        let whole = text.text().ok();
        f(level, whole.unwrap_or_else(|| msg.to_str().unwrap_or("(a flecs log line longer than the room, not UTF-8)")));
    }
}

unsafe extern "C" fn os_abort() {
    let last = LAST_ERROR.get();
    // A panic cannot unwind out of an extern "C" fn: this prints the message and aborts.
    match last.text() {
        Ok(text) => panic!("flecs aborted: {text}"),
        Err(over) => panic!("flecs aborted: its last error line was {} bytes, more than {} kept", over.needed, over.capacity),
    }
}

/// The C and Rust views of the flecs structs Rust touches must agree on every target (the bindings were generated on
/// x86_64 Linux and are reused on wasm32).
fn check_layout() {
    let rust = [
        size_of::<sys::ecs_os_api_t>(),
        size_of::<sys::ecs_type_hooks_t>(),
        size_of::<sys::ecs_type_info_t>(),
        size_of::<sys::ecs_component_desc_t>(),
        size_of::<sys::ecs_entity_desc_t>(),
        size_of::<sys::ecs_entities_t>(),
        size_of::<sys::ecs_iter_t>(),
        size_of::<sys::ecs_time_t>(),
    ];
    for (i, r) in rust.iter().enumerate() {
        // SAFETY: a pure function of its argument.
        let c = unsafe { hyperion_flecs_c::den_flecs_layout(i as i32) };
        assert_eq!(c, *r, "flecs struct {i}: C says {c} bytes, the Rust bindings {r}");
    }
}

/// Files compiled into the binary that flecs reads as if they were on disk: a managed script loaded by `filename` and the
/// scripts it `include`s (flecs resolves an include next to the including script's file name and opens it with the OS
/// API's `fopen`). A path that is not embedded goes to the disk as before.
///
/// The lists are kept as given (`'static` slices), in a fixed table of [`LISTS_MOST`] slots: no allocation, no lock. A
/// slot is claimed by a count, its length written, then its pointer published (release); a reader takes the pointer
/// (acquire) before the length, and skips a slot whose pointer is not yet published.
#[cfg(not(target_arch = "wasm32"))]
mod files {
    use super::{Ordering, c_char, c_void, sys};
    use core::ffi::CStr;
    use core::sync::atomic::{AtomicPtr, AtomicUsize};

    /// The most lists [`embed`] keeps; one more is a panic naming the limit.
    pub const LISTS_MOST: usize = 16;

    type Entry = (&'static str, &'static str);

    static COUNT: AtomicUsize = AtomicUsize::new(0);
    static PTRS: [AtomicPtr<Entry>; LISTS_MOST] = [const { AtomicPtr::new(core::ptr::null_mut()) }; LISTS_MOST];
    static LENS: [AtomicUsize; LISTS_MOST] = [const { AtomicUsize::new(0) }; LISTS_MOST];
    /// The `fopen` flecs had before ours (0: the C library's).
    pub(super) static DISK_FOPEN: AtomicUsize = AtomicUsize::new(0);

    unsafe extern "C" {
        fn fmemopen(buf: *mut c_void, size: usize, mode: *const c_char) -> *mut sys::FILE;
        fn fopen(path: *const c_char, mode: *const c_char) -> *mut sys::FILE;
    }

    pub(super) fn embed(list: &'static [Entry]) {
        let at = COUNT.fetch_add(1, Ordering::AcqRel);
        assert!(at < LISTS_MOST, "embed_files: more than {LISTS_MOST} lists of embedded files (raise LISTS_MOST)");
        LENS[at].store(list.len(), Ordering::Relaxed);
        PTRS[at].store(list.as_ptr().cast_mut(), Ordering::Release);
    }

    /// The text embedded at `path`; a later list wins over an earlier one.
    fn find(path: &str) -> Option<&'static str> {
        let count = COUNT.load(Ordering::Acquire).min(LISTS_MOST);
        for at in (0..count).rev() {
            let ptr = PTRS[at].load(Ordering::Acquire);
            if ptr.is_null() {
                continue;
            }
            let len = LENS[at].load(Ordering::Relaxed);
            // SAFETY: `embed` published `ptr` (release, after `len`) from a `&'static [Entry]` of `len` entries.
            let list: &'static [Entry] = unsafe { core::slice::from_raw_parts(ptr, len) };
            if let Some(&(_, src)) = list.iter().rev().find(|(p, _)| *p == path) {
                return Some(src);
            }
        }
        None
    }

    pub(super) unsafe extern "C" fn os_fopen(path: *const c_char, mode: *const c_char) -> *mut sys::FILE {
        // SAFETY: flecs passes a NUL-terminated path.
        let p = unsafe { CStr::from_ptr(path) }.to_str().unwrap_or("");
        if let Some(src) = find(p) {
            // Read-only: fmemopen with "r" never writes the buffer, and the text is 'static (an empty one opens at size 0).
            let ptr: *const c_char = if src.is_empty() { c" ".as_ptr() } else { src.as_ptr().cast() };
            // SAFETY: a static buffer of `src.len()` bytes, opened for reading only.
            return unsafe { fmemopen(ptr.cast_mut().cast(), src.len(), c"r".as_ptr()) };
        }
        match DISK_FOPEN.load(Ordering::Relaxed) {
            // SAFETY: the C library's fopen with flecs's arguments.
            0 => unsafe { fopen(path, mode) },
            // SAFETY: the hook flecs had installed, of this very type, stored as an address by `init_os_api`.
            f => unsafe { core::mem::transmute::<usize, unsafe extern "C" fn(*const c_char, *const c_char) -> *mut sys::FILE>(f)(path, mode) },
        }
    }
}

/// Serve `list` (`(path, text)`: `scene/widgets/rows.flecs` and its source) to flecs as files: a script made with that
/// `filename`, or `include`d by one, reads the compiled-in text. Later lists add to earlier ones (and win on a path both
/// name). At most `files::LISTS_MOST` lists.
#[cfg(not(target_arch = "wasm32"))]
pub fn embed_files(list: &'static [(&'static str, &'static str)]) {
    files::embed(list);
}
