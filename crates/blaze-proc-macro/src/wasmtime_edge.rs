//! The crate's one boundary to Wasmtime, a third-party crate with a std-shaped API (an
//! `anyhow`-like `wasmtime::Error`, `std::sync::Arc` handles, `Path`-taking constructors). What
//! the proc-macro host (`host.rs`) and the build-script host (`script.rs`) hand Wasmtime is made
//! here, so the rest of the crate builds no std value to call it:
//!
//! - [`Fault`]: every way a guest's run is ended by the host's own check, a typed enum. It goes
//!   into a `wasmtime::Error` by [`fault`] (`wasmtime::Error::new`, never `Error::msg` of a
//!   formatted `String`); the hosts' `stopped_by` reads the run's state, not the error's text.
//! - [`Limiter`]: the one `ResourceLimiter` both hosts install (memory ceiling, table ceiling,
//!   the peak seen), where each host had its own copy.
//!
//! Still outside this module (the next step of the same move): `host.rs`'s and `script.rs`'s
//! `Engine`/`Config`/`Linker` construction and their `func_wrap` import closures, whose
//! `Caller` types are Wasmtime's own, and `wasm64_runtime.rs`, whose `HostAbiError` already goes
//! through `wasmtime::Error::new`.

use wasmtime::ResourceLimiter;

/// The most elements a guest's table may grow to.
pub(crate) const TABLE_MAX: usize = 1 << 20;

/// The memory and table ceilings of one instance, and the most memory it reached.
pub(crate) struct Limiter {
    /// The most bytes of linear memory the guest may have.
    pub(crate) memory: usize,
    /// The most bytes of linear memory it asked for and got.
    pub(crate) peak: usize,
    /// Whether it asked for more than [`Limiter::memory`] (a growth refused by the ceiling).
    pub(crate) over: bool,
}

impl Limiter {
    /// The limiter of an instance allowed `memory` bytes.
    pub(crate) fn new(memory: usize) -> Limiter {
        Limiter { memory, peak: 0, over: false }
    }
}

impl ResourceLimiter for Limiter {
    fn memory_growing(&mut self, _current: usize, desired: usize, _maximum: Option<usize>) -> wasmtime::Result<bool> {
        if desired > self.memory {
            self.over = true;
            return Ok(false);
        }
        self.peak = self.peak.max(desired);
        Ok(true)
    }

    fn table_growing(&mut self, _current: usize, desired: usize, _maximum: Option<usize>) -> wasmtime::Result<bool> {
        Ok(desired <= TABLE_MAX)
    }
}

/// Which host a guest runs under: the words of a [`Fault`] name it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Guest {
    /// A proc macro's module (`host.rs`).
    Expansion,
    /// A build script's module (`script.rs`).
    BuildScript,
}

/// Why the host ended a guest's run itself (not a trap of the guest's own code).
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum Fault {
    /// A host call returned a stop; the stop is kept in the host's state for `stopped_by`.
    HostStopped(Guest),
    /// The guest called the host before its exported memory was found.
    CalledBeforeMemory(Guest),
    /// The module exports no `memory`.
    NoMemory,
    /// The module exports no global named this (the macro list's).
    NoGlobal { name: String },
    /// The named global is not of the memory's width (`bits` 64 or 32).
    GlobalWidth { name: String, bits: u8 },
    /// The call's input is longer than a `bits`-bit memory can hold.
    InputTooLarge { bits: u8 },
    /// The guest's allocator returned an address the host's `usize` does not hold.
    AllocOutsideUsize,
    /// The module has no macro at this index.
    NoMacroAt { index: u32 },
    /// The shim could not enter its package's folder: the WASI errno and its name.
    EnterFolder { errno: u32, name: &'static str },
    /// The module returned a status the shim does not have.
    UnknownStatus { status: u32 },
}

impl core::fmt::Display for Fault {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Fault::HostStopped(Guest::Expansion) => f.write_str("a call of the host stopped the expansion"),
            Fault::HostStopped(Guest::BuildScript) => f.write_str("a call of the host stopped the build script"),
            Fault::CalledBeforeMemory(Guest::Expansion) => f.write_str("the module called the host before its memory was found"),
            Fault::CalledBeforeMemory(Guest::BuildScript) => f.write_str("the script called the host before its memory was found"),
            Fault::NoMemory => f.write_str("the module exports no memory"),
            Fault::NoGlobal { name } => write!(f, "the module exports no `{name}`"),
            Fault::GlobalWidth { name, bits } => write!(f, "`{name}` is not an i{bits}"),
            Fault::InputTooLarge { bits } => write!(f, "its input is more than a {bits}-bit memory holds"),
            Fault::AllocOutsideUsize => f.write_str("the module returned an allocation address outside host usize"),
            Fault::NoMacroAt { index } => write!(f, "the module has no macro at index {index}"),
            Fault::EnterFolder { errno, name } => write!(f, "the shim could not enter its package's folder: {name} (WASI errno {errno})"),
            Fault::UnknownStatus { status } => write!(f, "the module returned status {status}, which the shim has not"),
        }
    }
}

impl core::error::Error for Fault {}

/// `why` as the error Wasmtime carries out of the run.
pub(crate) fn fault(why: Fault) -> wasmtime::Error {
    wasmtime::Error::new(why)
}
