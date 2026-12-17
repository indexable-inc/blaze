//! `bstd::sh`: blaze's own structured shell language core (docs/plan/design/sh.md).
//!
//! - Structured values ([`Value`]: tables, records, lists, sizes, durations, dates, closures)
//!   flow through pipelines instead of raw text bytes.
//! - Persistent copy-on-write state ([`EngineState`], [`PMap`], [`PVec`]): `state.fork()` is O(1).
//! - Sans-IO (`#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`): IO, clock,
//!   external processes, and `rust { ... }` cells come out as [`Request`]s answered by the host.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

use core::fmt;
use core::mem::ManuallyDrop;
use core::ops::{Deref, DerefMut};

use blaze_own::{Alloc, DropWith, take_option};
use blaze_own::cap::{Box, String, Vec};

// Shared ceilings for shell-produced collections, buffers and nested expansions.
pub(crate) const MAX_ITEMS: usize = 65_536;
pub(crate) const MAX_BYTES: usize = 8 * 1024 * 1024;
pub(crate) const MAX_DEPTH: usize = 32;

/// Bind a capability owner to the shell lifetime when it crosses a context-free
/// boundary (Clone, fmt::Write, or the last release of a shared syntax node).
/// Each nested owner has its own guard, so ordinary element destruction also
/// handles partial parses, replacement, truncation and abandoned requests.
pub struct Scoped<'a, T: DropWith<Alloc<'a>>> {
    // Drop discharges the linear obligation here. A teardown fn(T) would make
    // the shell's recursive syntax and value types invariant in their lifetimes.
    value: ManuallyDrop<Option<T>>,
    alloc: Alloc<'a>,
}

impl<'a, T: DropWith<Alloc<'a>>> Scoped<'a, T> {
    /// The allocator must be the one used to construct and grow this value.
    pub fn new(#[blaze::consumes] value: T, alloc: Alloc<'a>) -> Self {
        Self { value: ManuallyDrop::new(Some(value)), alloc }
    }
}

impl<'a, T: DropWith<Alloc<'a>>> Drop for Scoped<'a, T> {
    fn drop(&mut self) {
        take_option(&mut *self.value).drop_with(self.alloc);
    }
}

impl<'a, T: DropWith<Alloc<'a>>> Deref for Scoped<'a, T> {
    type Target = T;

    fn deref(&self) -> &T {
        self.value.as_ref().expect("only Drop takes the shell owner")
    }
}

impl<'a, T: DropWith<Alloc<'a>>> DerefMut for Scoped<'a, T> {
    fn deref_mut(&mut self) -> &mut T {
        self.value.as_mut().expect("only Drop takes the shell owner")
    }
}

impl<T: Clone> Clone for Scoped<'_, Vec<T>> {
    fn clone(&self) -> Self {
        with alloc = self.alloc { Self::new(self.clone_in(), self.alloc) }
    }
}

impl<T: Clone> Clone for Scoped<'_, Box<T>> {
    fn clone(&self) -> Self {
        with alloc = self.alloc { Self::new(Box::new((**self).deref().clone()), self.alloc) }
    }
}

impl Clone for Scoped<'_, String> {
    fn clone(&self) -> Self {
        with alloc = self.alloc { Self::new(String::from_str(self.as_str()), self.alloc) }
    }
}

impl<T: fmt::Debug> fmt::Debug for Scoped<'_, Box<T>> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&***self, f)
    }
}

impl<T: fmt::Debug> fmt::Debug for Scoped<'_, Vec<T>> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), f)
    }
}

impl fmt::Debug for Scoped<'_, String> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl fmt::Display for Scoped<'_, String> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl<'a, T: DropWith<Alloc<'a>> + PartialEq> PartialEq for Scoped<'a, T> {
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

impl<'a, T: DropWith<Alloc<'a>> + Eq> Eq for Scoped<'a, T> {}

impl PartialOrd for Scoped<'_, String> {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Scoped<'_, String> {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.as_str().cmp(other.as_str())
    }
}

impl<'s, T> IntoIterator for &'s Scoped<'_, Vec<T>> {
    type Item = &'s T;
    type IntoIter = core::slice::Iter<'s, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'s, T> IntoIterator for &'s mut Scoped<'_, Vec<T>> {
    type Item = &'s mut T;
    type IntoIter = core::slice::IterMut<'s, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

struct Writer<'s, 'a>(&'s mut String, Alloc<'a>);

impl fmt::Write for Writer<'_, '_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        with alloc = self.1 { self.0.push_str(text); }
        Ok(())
    }
}

impl fmt::Write for Scoped<'_, String> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let alloc = self.alloc;
        Writer(self, alloc).write_str(text)
    }
}

pub mod ast;
pub mod builtins;
pub mod error;
pub mod lex;
pub mod machine;
pub mod parse;
pub mod persist;
pub mod protocol;
pub mod schema;
pub mod span;
pub mod state;
pub mod value;

#[cfg(test)]
mod persist_tests;
#[cfg(test)]
mod tests;

pub use builtins::{BUILTIN_SPECS, find_spec, is_builtin};
pub use error::{ErrorKind, ShellError};
pub use lex::{HighlightKind, HighlightSpan, highlight, is_incomplete};
pub use machine::{DEFAULT_FUEL, Machine};
pub use parse::parse;
pub use persist::{PMap, PVec};
pub use protocol::{
    Answer, BuiltinSpec, DirEntry, EvalOutcome, ExternalMode, ExternalOutcome, ExternalResult, FileKind, FsOp,
    ProcEntry, Request, RustEvalResult, Step, StreamChunk, SysSnapshot,
};
pub use span::{LineCol, Span, line_col};
pub use state::{DefData, EngineState, RustCell, VarSlot};
pub use value::{
    Bytes, ClosureData, ColDisplay, CommandOutput, DateTime, Nanos, OutputChunk, OutputStream,
    PathKind, PathMember, RangeVal, Record, Table, Value, format_date, format_exact_elapsed,
    format_relative_time, format_u64_commas,
};
