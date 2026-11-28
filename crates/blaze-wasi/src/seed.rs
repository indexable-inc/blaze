//! The `blaze_seed` ABI's names ([`MODULE`], [`VERSION`], [`FUNCTIONS`]): blaze's own calls, not
//! WASI's, that a `wasm64-blaze-wasip1` guest linking `library/wasi_rt` imports past the WASI p1
//! calls (blaze-mem `os.rs` `decommit`, blaze-graph `sched::stack::wasm` fibers, `wasi_rt`'s
//! file-system helpers). Only the names live here, the one home both the guest side's tests and
//! the embedder read; the embedder defines the calls (blaze-proc-macro `host.rs` `refused_seed`:
//! `abi_version` and `decommit` served, every file-system mutation refused, `pread` unserved,
//! the fibers left undefined so a module needing them fails at instantiation).
//!
//! - **Shape.** Every pointer, length, size, offset and time is an `i64`; a descriptor or a flag
//!   an `i32`. A call answers an `i32`: 0, or a WASI `errno` ([`crate::Errno`]).
//! - **Version.** [`VERSION`], which `abi_version()` answers. A change to a call's shape or
//!   meaning bumps it; a new call does not.

/// The module a guest imports these calls from.
pub const MODULE: &str = "blaze_seed";

/// The ABI's version: what `abi_version()` answers.
pub const VERSION: u32 = 1;

/// Every function of the ABI, under [`MODULE`], sorted.
pub const FUNCTIONS: &[&str] = &[
    "abi_version",
    "create_dir",
    "decommit",
    "fd_set_times",
    "fiber_drop",
    "fiber_new",
    "fiber_resume",
    "fiber_suspend",
    "hard_link",
    "pread",
    "pwrite",
    "remove_dir",
    "rename",
    "set_len",
    "set_times",
    "symlink",
    "sync",
    "unlink",
];
