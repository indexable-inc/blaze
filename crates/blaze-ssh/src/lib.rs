//! Sans-IO OpenSSH config / `known_hosts` parser and Blaze Remote Shell (`BSH1`) framing protocol.
//!
//! Zero `std`, zero `alloc` defaults, zero external dependencies, `#![forbid(unsafe_code)]`, and
//! `#![blaze::sans_io]` so any host driver (`bstd`, `blaze-shell`, CLI tools, or tests) can feed
//! `~/.ssh/config`, `Include`d fragments, and `~/.ssh/known_hosts` bytes with explicit bounds
//! (rule `bounded-progress`), and speak the multiplexed low-latency `BSH1` remote-shell wire
//! protocol over any byte stream (SSH exec channel, Unix socket, or deterministic simulation).

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

pub mod config;
pub mod known_hosts;
pub mod proto;

#[cfg(test)]
mod tests;

pub use config::{
    ConfigLimits, ConfigLoader, HostPattern, HostSummary, LoadStep, ResolvedHost, SshConfig,
    glob_match, parse_config,
};
pub use known_hosts::{KnownHost, parse_known_hosts};
pub use proto::{FrameCodec, FrameError, FrameLimits, Message, RemoteCompletion, RemoteGitSummary};

use core::fmt;

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};

/// Maximum line size accepted by the config and known_hosts parsers.
const MAX_LINE_BYTES: usize = 65_536;

/// Owned SSH data. The cleanup callback accepts any grant lifetime so that messages
/// remain covariant in their allocator borrow. Nested entries own their own guards.
pub struct Guarded<'a, T> {
    inner: LinearGuard<(T, Alloc<'a>), for<'b> fn((T, Alloc<'b>))>,
}

impl<'a, T: for<'b> DropWith<Alloc<'b>>> Guarded<'a, T> {
    fn guard(#[blaze::consumes] value: T) -> Self using alloc: Alloc<'a> {
        fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] (value, alloc): (T, Alloc<'_>)) {
            value.drop_with(alloc);
        }
        Self { inner: LinearGuard::new((value, alloc), release::<T>) }
    }

    fn data_mut(&mut self) -> &mut T {
        &mut self.inner.0
    }

    fn alloc(&self) -> Alloc<'a> {
        self.inner.1
    }
}

// Commands, terminal output and proxy arguments may all carry credentials.
impl<T> fmt::Debug for Guarded<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("[redacted]")
    }
}

impl<T: PartialEq> PartialEq for Guarded<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.inner.0 == other.inner.0
    }
}

impl<T: Eq> Eq for Guarded<'_, T> {}

/// UTF-8 owned by an SSH record.
pub type Text<'a> = Guarded<'a, String>;

impl<'a> Guarded<'a, String> {
    pub fn as_str(&self) -> &str {
        self.inner.0.as_str()
    }

    pub fn len(&self) -> usize {
        self.as_str().len()
    }

    pub fn is_empty(&self) -> bool {
        self.as_str().is_empty()
    }

    pub fn try_from_str(value: &str) -> Result<Self, AllocFailure> using alloc: Alloc<'a> {
        Ok(Self::guard(String::try_from_str(value)?))
    }
}

/// A guarded sequence of SSH records or wire bytes.
pub type List<'a, T> = Guarded<'a, Vec<T>>;

impl<'a, T> Guarded<'a, Vec<T>> {
    pub fn as_slice(&self) -> &[T] {
        self.inner.0.as_slice()
    }

    pub fn iter(&self) -> core::slice::Iter<'_, T> {
        self.as_slice().iter()
    }

    pub fn len(&self) -> usize {
        self.as_slice().len()
    }

    pub fn is_empty(&self) -> bool {
        self.as_slice().is_empty()
    }

    pub fn new() -> Self using alloc: Alloc<'a> {
        Self::guard(Vec::<T>::new())
    }

    /// Drops the rejected entry and leaves the list unchanged on allocation failure.
    pub fn try_push(&mut self, #[blaze::consumes] value: T) -> Result<(), AllocFailure> {
        with alloc = self.alloc() { self.data_mut().try_push(value).map_err(|refused| refused.why) }
    }
}
