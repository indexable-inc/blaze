//! Failures flecs reports instead of aborting. The vendored flecs is built with `FLECS_SOFT_ASSERT`: a refused call (a bad
//! argument, a pair that breaks `OneOf`, a trait added after a query) logs the error and does nothing, and
//! `ecs_log_last_error()` returns its code once. [`checked`] runs a step and returns that error as a value, so a feature
//! whose registration fails is marked degraded and skipped rather than taking the process down. The internal sanity checks
//! (`ecs_assert`) still abort: those are bugs in flecs or in the bindings, not in a feature.
//!
//! Driver over flecs's log: the message source is a process-wide fn pointer because flecs's error state is process-wide C
//! state with no context pointer to carry one (the one `static` here, beside flecs's own).
use blaze_own::FixedString;
use blaze_text::{Put, Show, Shown, Writes};
use core::sync::atomic::{AtomicUsize, Ordering};
use hyperion_ecs::sys;

/// The longest log line a [`FlecsError`] keeps; a longer one is reported by its length (see [`FlecsError::message`]).
pub const MESSAGE_BYTES: usize = 1024;

/// A flecs call that was refused: flecs's error code and the log line that says why.
#[derive(Clone, Copy)]
pub struct FlecsError {
    pub code: i32,
    /// The host's last flecs log line, inline (no allocator: flecs reports from any image and any call).
    pub message: FixedString<MESSAGE_BYTES>,
}

impl Show for FlecsError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self.message.text() {
            Ok(text) => out.str(text),
            Err(over) => out.str("a flecs log line of ").int(over.needed).str(" bytes (more than ").int(over.capacity).str(" kept)"),
        };
        out.str(" (flecs error ").int(self.code).str(")");
    }
}

/// Kept for `{:?}`, `unwrap` and `expect` on a `Result<_, FlecsError>`: the text is `Show`'s.
impl core::fmt::Debug for FlecsError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&Shown(self), f)
    }
}

/// The bridge `core::error::Error` needs: the text is `Show`'s.
impl core::fmt::Display for FlecsError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&Shown(self), f)
    }
}

impl core::error::Error for FlecsError {}

static MESSAGE: AtomicUsize = AtomicUsize::new(0);

/// Where [`FlecsError::message`] comes from: the host's last flecs log line (harness-native-ecs's `last_error`), written into
/// the sink it is handed. Without it the message only names the code, which is all an image without the host's log hook can
/// know.
pub fn set_message_source(source: fn(&mut dyn Put)) {
    MESSAGE.store(source as usize, Ordering::Relaxed);
}

fn message() -> FixedString<MESSAGE_BYTES> {
    let mut out = FixedString::new();
    let f = MESSAGE.load(Ordering::Relaxed);
    if f == 0 {
        out.put_str("flecs refused the call (see the log)");
        return out;
    }
    // SAFETY: only `set_message_source` stores here, always a `fn(&mut dyn Put)`.
    let f: fn(&mut dyn Put) = unsafe { core::mem::transmute::<usize, fn(&mut dyn Put)>(f) };
    f(&mut out);
    out
}

/// Forget any error flecs reported before this point.
pub fn clear_error() {
    // SAFETY: reads and resets flecs's last-error code.
    unsafe { sys::ecs_log_last_error() };
}

/// The error flecs reported since the last [`clear_error`] or `take_error`, once.
pub fn take_error() -> Option<FlecsError> {
    // SAFETY: reads and resets flecs's last-error code.
    let code = unsafe { sys::ecs_log_last_error() };
    (code != 0).then(|| FlecsError { code, message: message() })
}

/// Run `f` and return the first error flecs reported while it ran. What `f` did before the error stays done: a refused call
/// changes nothing, but the calls around it ran.
pub fn checked<T>(f: impl FnOnce() -> T) -> Result<T, FlecsError> {
    clear_error();
    let v = f();
    take_error().map_or(Ok(v), Err)
}
