//! Crate-local error type and helpers: [`Error`], [`Result`], and [`Context`] for `Result` and `Option`.

use core::fmt;

/// An error message, with any context layers prefixed and separated by `": "`.
#[derive(Clone, PartialEq, Eq)]
pub struct Error(String);

/// Crate-local result alias (defaults to [`Error`], also accepts a second error type parameter).
pub type Result<T, E = Error> = core::result::Result<T, E>;

impl Error {
    /// Take ownership of a formatted message or copy borrowed text.
    pub fn msg(msg: impl Into<String>) -> Self {
        Self(msg.into())
    }

    /// Prefix this error with additional context (`"{msg}: {self}"`).
    #[must_use]
    pub fn context<C: fmt::Display>(self, msg: C) -> Self {
        Self(format!("{msg}: {}", self.0))
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl fmt::Debug for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl<E: core::error::Error> From<E> for Error {
    fn from(e: E) -> Self {
        Self(e.to_string())
    }
}

/// Attach context to a `Result` or turn a `None` `Option` into an [`Error`].
pub trait Context<T> {
    fn context<C: fmt::Display>(self, msg: C) -> Result<T>;
    fn with_context<C: fmt::Display, F: FnOnce() -> C>(self, f: F) -> Result<T>;
}

impl<T, E: fmt::Display> Context<T> for core::result::Result<T, E> {
    fn context<C: fmt::Display>(self, msg: C) -> Result<T> {
        self.map_err(|e| Error(format!("{msg}: {e}")))
    }

    fn with_context<C: fmt::Display, F: FnOnce() -> C>(self, f: F) -> Result<T> {
        self.map_err(|e| Error(format!("{}: {e}", f())))
    }
}

impl<T> Context<T> for Option<T> {
    fn context<C: fmt::Display>(self, msg: C) -> Result<T> {
        self.ok_or_else(|| Error(msg.to_string()))
    }

    fn with_context<C: fmt::Display, F: FnOnce() -> C>(self, f: F) -> Result<T> {
        self.ok_or_else(|| Error(f().to_string()))
    }
}

/// What a panic said.
pub(crate) fn panic_text(p: &(dyn core::any::Any + Send)) -> String {
    p.downcast_ref::<&str>().map(|s| (*s).to_owned()).or_else(|| p.downcast_ref::<String>().cloned()).unwrap_or_else(|| "a panic with no message".to_owned())
}
