//! Loaded code as an owned value, and one policy for replacing it. `docs/plan/design/live-code.md` has the design.
//!
//! [`Code<F>`] is machine code with the type `F`. It stays in memory as long as the value, and a call borrows it. So the
//! borrow checker proves that nobody runs it when it goes. [`Live<F>`] builds the package of a module, loads it, and
//! replaces it when its sources change.
#![feature(core_intrinsics, fn_traits, intrinsics, panic_can_unwind, ptr_alignment_type, tuple_trait, unboxed_closures)]
#![allow(internal_features)]

mod compare;
mod library;
mod live;

pub use compare::Difference;
pub use library::Code;
pub use live::{Live, Refresh};

use std::any::Any;
use std::fmt;

/// Why code was not loaded. The code that ran before goes on.
#[derive(Debug)]
pub enum LoadError {
    /// The package, the compiler or a file is not where it should be.
    Missing(String),
    /// What `blaze build` printed.
    Build(String),
    /// The file is no module, or the loader refused it.
    NoModule(String),
    /// Program and module do not agree about a type that both use.
    Type(Difference),
}

impl fmt::Display for LoadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LoadError::Missing(text) | LoadError::Build(text) => f.write_str(text),
            LoadError::NoModule(text) => write!(f, "this is no module that can be loaded: {text}"),
            LoadError::Type(difference) => difference.fmt(f),
        }
    }
}

impl std::error::Error for LoadError {}

/// A panic of the code that was called.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Panicked {
    pub message: String,
    /// `FILE:LINE:COLUMN`, or nothing where the panic does not say it.
    pub place: String,
}

impl Panicked {
    /// Of a panic in the module, or of one in this program that went through it.
    fn from_payload(payload: Box<dyn Any + Send>) -> Panicked {
        let payload = match payload.downcast::<Panicked>() {
            Ok(own) => return *own,
            Err(other) => other,
        };
        let message = match (payload.downcast_ref::<String>(), payload.downcast_ref::<&str>()) {
            (Some(text), _) => text.clone(),
            (None, Some(text)) => (*text).into(),
            (None, None) => "a panic without a text".into(),
        };
        Panicked { message, place: String::new() }
    }
}

impl fmt::Display for Panicked {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.place.is_empty() { write!(f, "panic: {}", self.message) } else { write!(f, "panic at {}: {}", self.place, self.message) }
    }
}

impl std::error::Error for Panicked {}
