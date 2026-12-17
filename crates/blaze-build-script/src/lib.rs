//! A build script's run as blaze keys and keeps it (docs/plan/design/build-scripts.md), sans-IO.
//!
//! A build script is user code: it runs only in the sandbox (rule 9), as a `wasm32-wasip1`
//! module in crates/blaze-proc-macro's runner, with the environment Cargo documents and nothing
//! else. This crate is the part of that run that does no IO:
//!
//! - [`instr`]: the instruction lines a script prints, read into typed values, every documented
//!   form of the old `cargo:` and the new `cargo::` syntax, the output bounded before it is read;
//! - `env` (feature `runner`): the environment a script is given, computed from its unit;
//! - [`outputs`]: the record of a run (instructions and the files written into `OUT_DIR`),
//!   bounded, read in place, round-tripping byte for byte;
//! - `key` (feature `runner`): the record's base key, over every input known before the run;
//! - `probe` (feature `runner`): the compiler a script spawns, answered by blaze (never rustc: rule 1);
//! - `git` (feature `runner`): the `git` a script spawns, answered from the checkout's `.git`, read-only (D53);
//! - [`cx`]: the outputs laid over a crate's expansion host (`env!("OUT_DIR")`, `include!`).
//!
//! `examples/census.rs` is the census of a workspace's scripts by reading alone.

#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

#[cfg(feature = "runner")]
pub mod c_request;
#[cfg(feature = "runner")]
pub mod c_tasks;
#[cfg(feature = "runner")]
pub mod c_tasks_built;
#[cfg(feature = "runner")]
pub mod c_tasks_probe;
#[cfg(feature = "runner")]
pub mod c_tasks_tree;
pub mod cx;
#[cfg(feature = "runner")]
pub mod dep_paths;
#[cfg(feature = "runner")]
pub mod env;
#[cfg(feature = "runner")]
pub mod fact_pins;
#[cfg(feature = "runner")]
pub mod fact_shim;
#[cfg(feature = "runner")]
pub mod facts;
#[cfg(feature = "runner")]
pub mod git;
#[cfg(feature = "runner")]
mod git_attributes;
#[cfg(feature = "runner")]
mod git_ignore;
#[cfg(feature = "runner")]
mod git_objects;
pub mod guarded;
#[cfg(feature = "runner")]
pub mod host_tools;
pub mod instr;
#[cfg(feature = "runner")]
pub mod key;
#[cfg(feature = "runner")]
pub mod metadata_ask;
#[cfg(feature = "runner")]
pub mod native;
pub mod outputs;
#[cfg(feature = "runner")]
pub mod pinned;
#[cfg(feature = "runner")]
pub mod probe;
#[cfg(feature = "runner")]
pub mod probe_ask;
#[cfg(feature = "runner")]
pub mod probe_check;
#[cfg(feature = "runner")]
pub mod safety;
#[cfg(feature = "runner")]
pub mod served;
#[cfg(all(test, feature = "runner"))]
mod served_ban_tests;
#[cfg(feature = "runner")]
pub mod shelf_pins;
#[cfg(feature = "runner")]
pub mod toolchain;

#[cfg(all(test, feature = "runner"))]
mod c_request_tests;
#[cfg(all(test, feature = "runner"))]
mod c_tasks_probe_tests;
#[cfg(all(test, feature = "runner"))]
mod c_tasks_tests;
#[cfg(all(test, feature = "runner"))]
mod c_tasks_tree_tests;
#[cfg(all(test, feature = "runner"))]
mod nm_row_tests;
#[cfg(all(test, feature = "runner"))]
mod shelf_pins_tests;
#[cfg(all(test, feature = "runner"))]
mod fact_pins_tests;
#[cfg(all(test, feature = "runner"))]
mod facts_tests;
#[cfg(all(test, feature = "runner"))]
mod git_attributes_tests;
#[cfg(all(test, feature = "runner"))]
mod git_link_tests;
#[cfg(all(test, feature = "runner"))]
mod git_tests;
#[cfg(all(test, feature = "runner"))]
mod metadata_ask_tests;
#[cfg(all(test, feature = "runner"))]
mod probe_ask_tests;
#[cfg(all(test, feature = "runner"))]
mod probe_check_tests;
#[cfg(all(test, feature = "runner"))]
mod tests;

#[cfg(feature = "runner")]
pub use env::{Env, Given, Jobs, RunEnv, env};
pub use instr::{Instr, Line, parse};
#[cfg(feature = "runner")]
pub use key::{CMode, KeyInputs, base};
pub use outputs::{Outputs, OutputsRef};

/// Wire lengths and key counts are always 64 bits, even on 32-bit hosts.
#[inline]
fn wire_len(n: usize) -> u64 {
    blaze_own::blaze_int::Cast::<usize, u64>::widen(n)
}
