//! `bstd::sh`: blaze's own structured shell language core (docs/plan/design/sh.md).
//!
//! - Structured values ([`Value`]: tables, records, lists, sizes, durations, dates, closures)
//!   flow through pipelines instead of raw text bytes.
//! - Persistent copy-on-write state ([`EngineState`], [`PMap`], [`PVec`]): `state.fork()` is O(1).
//! - Sans-IO (`#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`): IO, clock,
//!   external processes, and `rust { ... }` cells come out as [`Request`]s answered by the host.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![feature(fn_traits, unboxed_closures)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate alloc;

use core::fmt;

use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_own::cap::{Box, String, Vec};

// Shared ceilings for shell-produced collections, buffers and nested expansions.
pub(crate) const MAX_ITEMS: usize = 65_536;
pub(crate) const MAX_BYTES: usize = 8 * 1024 * 1024;
pub(crate) const MAX_DEPTH: usize = 32;

// Both halves are exact in binary64. Only the final addition rounds.
fn int_float(n: i64) -> f64 {
    let [a, b, c, d, e, f, g, h] = n.to_le_bytes();
    f64::from(i32::from_le_bytes([e, f, g, h])) * 4_294_967_296.0
        + f64::from(u32::from_le_bytes([a, b, c, d]))
}

fn wide_len(n: usize) -> u128 {
    u128::try_from(n).unwrap_or(u128::MAX)
}

fn len_float(n: usize) -> f64 {
    unsigned_float(wide_len(n))
}

fn wide_float(n: i128) -> f64 {
    let magnitude = unsigned_float(n.unsigned_abs());
    if n < 0 { -magnitude } else { magnitude }
}

fn unsigned_float(n: u128) -> f64 {
    // Keep 64 significant bits and fold any lower bits into the low bit
    // so a value above a rounding midpoint cannot become an exact tie.
    let shift = 64u32.saturating_sub(n.leading_zeros());
    let top = n >> shift;
    let sticky = u128::from((top << shift) != n);
    let high = u32::try_from(top >> 32).unwrap_or(u32::MAX);
    let low = u32::try_from((top | sticky) & u128::from(u32::MAX)).unwrap_or(u32::MAX);
    let scale = f64::from_bits((1023 + u64::from(shift)) << 52);
    (f64::from(high) * 4_294_967_296.0 + f64::from(low)) * scale
}

/// Bind a capability owner to the shell lifetime when it crosses a context-free
/// boundary (Clone, fmt::Write, or the last release of a shared syntax node).
/// Each nested owner has its own guard, so ordinary element destruction also
/// handles partial parses, replacement, truncation and abandoned requests.
pub struct Scoped<'a, T: DropWith<Alloc<'a>>> {
    owner: LinearGuard<(T, Alloc<'a>), Release>,
}

// A single callable type keeps the guard covariant in the syntax and value
// lifetimes. A stored fn(T) would make those lifetimes invariant.
struct Release;

impl<'a, T: DropWith<Alloc<'a>>> FnOnce<((T, Alloc<'a>),)> for Release {
    type Output = ();

    extern "rust-call" fn call_once(self, ((value, alloc),): ((T, Alloc<'a>),)) {
        value.drop_with(alloc);
    }
}

impl<'a, T: DropWith<Alloc<'a>>> Scoped<'a, T> {
    /// The allocator must be the one used to construct and grow this value.
    pub fn new(#[blaze::consumes] value: T, alloc: Alloc<'a>) -> Self {
        Self { owner: LinearGuard::new((value, alloc), Release) }
    }

    pub fn inner(&self) -> &T {
        &self.owner.0
    }

    pub fn inner_mut(&mut self) -> &mut T {
        &mut self.owner.0
    }
}

impl<T> Scoped<'_, Vec<T>> {
    pub fn as_slice(&self) -> &[T] {
        self.inner().as_slice()
    }

    pub fn as_mut_slice(&mut self) -> &mut [T] {
        self.inner_mut().as_mut_slice()
    }
}

impl Scoped<'_, String> {
    pub fn as_str(&self) -> &str {
        self.inner().as_str()
    }
}

impl<T: Clone> Clone for Scoped<'_, Vec<T>> {
    fn clone(&self) -> Self {
        with alloc = self.owner.1 { Self::new(self.inner().clone_in(), self.owner.1) }
    }
}

impl<T: Clone> Clone for Scoped<'_, Box<T>> {
    fn clone(&self) -> Self {
        with alloc = self.owner.1 { Self::new(Box::new((**self.inner()).clone()), self.owner.1) }
    }
}

impl Clone for Scoped<'_, String> {
    fn clone(&self) -> Self {
        with alloc = self.owner.1 { Self::new(String::from_str(self.as_str()), self.owner.1) }
    }
}

impl<T: fmt::Debug> fmt::Debug for Scoped<'_, Box<T>> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self.inner(), f)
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
        self.inner() == other.inner()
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
        self.as_slice().iter()
    }
}

impl<'s, T> IntoIterator for &'s mut Scoped<'_, Vec<T>> {
    type Item = &'s mut T;
    type IntoIter = core::slice::IterMut<'s, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.as_mut_slice().iter_mut()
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
        let alloc = self.owner.1;
        Writer(self.inner_mut(), alloc).write_str(text)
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
