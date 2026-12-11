//! Pure-Blaze ECS runtime hooks for `harness-native` over `blaze-ecs` (zero external C Flecs).
//!
//! Keeps thread-local diagnostic state (`last_error`) and an optional log sink (`set_log_sink`)
//! plus monotonic clock override (`set_clock_ns`) without any C FFI or unsafe code.
#![no_std]
#![forbid(unsafe_code)]
#![feature(thread_local)]

use blaze_own::FixedString;
use blaze_text::{Put, Writes};
use core::cell::Cell;
use core::sync::atomic::{AtomicU64, Ordering};

/// Maximum diagnostic line bytes kept inline for [`last_error`].
pub const LINE_BYTES: usize = 1024;

static CLOCK_NS: AtomicU64 = AtomicU64::new(0);

#[thread_local]
static LAST_ERROR: Cell<FixedString<LINE_BYTES>> = Cell::new(FixedString::new());

#[thread_local]
static LOG_SINK: Cell<Option<fn(i32, &str)>> = Cell::new(None);

/// Register a thread-local ECS log sink `(level, message)`.
pub fn set_log_sink(sink: fn(i32, &str)) {
    LOG_SINK.set(Some(sink));
}

/// Record a diagnostic line (forwarding to any installed log sink).
pub fn log_line(level: i32, msg: &str) {
    let mut text = FixedString::<LINE_BYTES>::new();
    text.put_str(msg);
    if level < -2 {
        LAST_ERROR.set(text);
    }
    if let Some(sink) = LOG_SINK.get() {
        sink(level, msg);
    }
}

/// Write the last recorded ECS diagnostic on this thread into `out`.
pub fn last_error(out: &mut dyn Put) {
    let last = LAST_ERROR.get();
    match last.text() {
        Ok(text) => out.put_str(text),
        Err(over) => {
            out.str("an ecs log line of ")
                .int(over.needed)
                .str(" bytes (more than ")
                .int(over.capacity)
                .str(" kept)");
        }
    }
}

/// Set the deterministic clock override (nanoseconds) for headless/wasm32 worlds.
pub fn set_clock_ns(ns: u64) {
    CLOCK_NS.store(ns, Ordering::Relaxed);
}

/// Read the deterministic clock override (nanoseconds).
#[must_use]
pub fn clock_ns() -> u64 {
    CLOCK_NS.load(Ordering::Relaxed)
}

/// Initialize the native `blaze-ecs` runtime (idempotent no-op; no C OS API required).
pub fn init_os_api() {}
