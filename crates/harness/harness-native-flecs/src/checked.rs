//! Refused ECS operations captured as typed [`FlecsError`] values instead of aborting.
//!
//! Backed purely by thread-local state over `blaze-ecs` (zero external C Flecs error hooks).
use blaze_own::FixedString;
use blaze_text::{Put, Show, Shown, Writes};
use core::cell::Cell;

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

#[thread_local]
static LAST_ERROR: Cell<Option<FlecsError>> = Cell::new(None);

impl FlecsError {
    pub(crate) fn new(code: i32, msg: &str) -> Self {
        let mut message = FixedString::new();
        message.put_str(msg);
        Self { code, message }
    }
}

pub(crate) fn record_error(code: i32, msg: &str) {
    LAST_ERROR.set(Some(FlecsError::new(code, msg)));
}

/// Clear any previously recorded ECS error on this thread.
pub fn clear_error() {
    LAST_ERROR.set(None);
}

/// Take and clear the most recently recorded ECS error on this thread.
pub fn take_error() -> Option<FlecsError> {
    LAST_ERROR.take()
}

/// Isolate errors from `f`, restoring the caller's diagnostic even on unwind.
pub fn checked<T>(f: impl FnOnce() -> T) -> Result<T, FlecsError> {
    struct Restore(Option<FlecsError>);
    impl Drop for Restore {
        fn drop(&mut self) {
            LAST_ERROR.set(self.0);
        }
    }

    let _restore = Restore(take_error());
    let value = f();
    take_error().map_or(Ok(value), Err)
}

#[cfg(test)]
mod tests {
    use super::{checked, record_error};

    #[test]
    fn nested_calls_preserve_the_outer_diagnostic() {
        let outer = checked(|| {
            record_error(-1, "outer");
            let inner = checked(|| record_error(-2, "inner")).unwrap_err();
            assert_eq!(inner.code, -2);
            assert_eq!(inner.message.text().unwrap(), "inner");
            assert!(checked(|| ()).is_ok());
        }).unwrap_err();
        assert_eq!(outer.code, -1);
        assert_eq!(outer.message.text().unwrap(), "outer");
    }

    #[cfg(panic = "unwind")]
    #[test]
    fn unwinding_callback_restores_the_outer_diagnostic() {
        let outer = checked(|| {
            record_error(-1, "outer");
            let result = std::panic::catch_unwind(|| {
                checked::<()>(|| {
                    record_error(-2, "inner");
                    panic!("callback failed");
                })
            });
            assert!(result.is_err());
        }).unwrap_err();
        assert_eq!(outer.message.text().unwrap(), "outer");
    }
}
