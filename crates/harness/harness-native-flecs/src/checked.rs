//! Refused ECS operations captured as typed [`FlecsError`] values instead of aborting.
//!
//! Backed purely by thread-local state over `blaze-ecs` (zero external C Flecs error hooks).
use blaze_own::FixedString;
use blaze_text::{Put, Show, Shown, Writes};
use core::cell::Cell;
use core::sync::atomic::{AtomicUsize, Ordering};

/// Maximum message length stored inline in [`FlecsError`].
pub const MESSAGE_BYTES: usize = 1024;

/// An ECS call that was refused: error code and diagnostic message.
#[derive(Clone, Copy)]
pub struct FlecsError {
    pub code: i32,
    pub message: FixedString<MESSAGE_BYTES>,
}

impl Show for FlecsError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self.message.text() {
            Ok(text) => out.str(text),
            Err(over) => out
                .str("an ecs log line of ")
                .int(over.needed)
                .str(" bytes (more than ")
                .int(over.capacity)
                .str(" kept)"),
        };
        out.str(" (ecs error ").int(self.code).str(")");
    }
}

impl core::fmt::Debug for FlecsError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&Shown(self), f)
    }
}

impl core::fmt::Display for FlecsError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&Shown(self), f)
    }
}

impl core::error::Error for FlecsError {}

static MESSAGE: AtomicUsize = AtomicUsize::new(0);

#[thread_local]
static LAST_CODE: Cell<i32> = Cell::new(0);

#[thread_local]
static LAST_MSG: Cell<FixedString<MESSAGE_BYTES>> = Cell::new(FixedString::new());

/// Install a process-wide fallback diagnostic source for [`FlecsError::message`].
pub fn set_message_source(source: fn(&mut dyn Put)) {
    MESSAGE.store(source as usize, Ordering::Relaxed);
}

pub(crate) fn record_error(code: i32, msg: &str) {
    LAST_CODE.set(code);
    let mut text = FixedString::<MESSAGE_BYTES>::new();
    text.put_str(msg);
    LAST_MSG.set(text);
}

fn message() -> FixedString<MESSAGE_BYTES> {
    let local = LAST_MSG.get();
    if local.text() != Ok("") {
        return local;
    }
    let mut out = FixedString::new();
    let f = MESSAGE.load(Ordering::Relaxed);
    if f == 0 {
        out.put_str("blaze-ecs refused the call");
        return out;
    }
    // SAFETY: only `set_message_source` stores here, always a `fn(&mut dyn Put)`.
    let f: fn(&mut dyn Put) = unsafe { core::mem::transmute::<usize, fn(&mut dyn Put)>(f) };
    f(&mut out);
    out
}

/// Clear any previously recorded ECS error on this thread.
pub fn clear_error() {
    LAST_CODE.set(0);
    LAST_MSG.set(FixedString::new());
}

/// Take and clear the most recently recorded ECS error on this thread.
pub fn take_error() -> Option<FlecsError> {
    let code = LAST_CODE.replace(0);
    if code == 0 {
        LAST_MSG.set(FixedString::new());
        return None;
    }
    let msg = message();
    LAST_MSG.set(FixedString::new());
    Some(FlecsError { code, message: msg })
}

/// Run `f` and return any ECS error recorded while it ran.
pub fn checked<T>(f: impl FnOnce() -> T) -> Result<T, FlecsError> {
    clear_error();
    let v = f();
    take_error().map_or(Ok(v), Err)
}
