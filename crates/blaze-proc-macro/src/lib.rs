//! Direct in-process native ARM64/host proc macros and confined native/micro-VM build scripts
//! (docs/plan/design/bottom.md, section 7). `blaze-expand` hands a call over
//! ([`blaze_expand::ProcCall`]); this crate runs the compiled native shared library directly
//! in-process via `dlopen` + `dlsym` over [`host::BlazePmHostCallbacks`] and returns tokens with
//! their origins, the outside reads the run made, and the macro's diagnostics
//! ([`blaze_expand::Produced`]), or a typed error naming what stopped it.
//!
//! - [`module`]: the native proc-macro module record, found by the macro crate's identity,
//!   and the macros it lists.
//! - [`server`]: blaze's server of the pinned bridge ([`protocol`], [`wire`]), a sans-IO state
//!   machine over `blaze-expand`'s tokens. Spans are item-relative.
//! - [`host`]: the direct in-process native driver: `dlopen`/`dlsym` once per module key,
//!   [`host::BlazePmHostCallbacks`] trampolines with `catch_unwind` at every FFI boundary, and
//!   the sandbox (`sandbox.rs`) serving environment variables and recording every read.
//! - [`script`] & [`native_script`]: confined native build-script execution under
//!   `bstd::procs::hermetic` (macOS Seatbelt / Linux Landlock + seccomp).
//! - [`record`]: the expansion record keyed by the module's digest, the macro, the kind and
//!   the input, with the reads as its read-list.

#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]

#[doc(hidden)]
pub use bstd;

#[cfg(test)]
trait TestValue {
    type Value;

    #[track_caller]
    fn required(self, message: &str) -> Self::Value;
}

#[cfg(test)]
impl<T> TestValue for Option<T> {
    type Value = T;

    fn required(self, message: &str) -> T {
        match self {
            Some(value) => value,
            None => panic!("{message}"),
        }
    }
}

#[cfg(test)]
impl<T, E: core::fmt::Debug> TestValue for Result<T, E> {
    type Value = T;

    fn required(self, message: &str) -> T {
        match self {
            Ok(value) => value,
            Err(error) => panic!("{message}: {error:?}"),
        }
    }
}

/// A wire offset that cannot fit the host lies beyond every valid slice.
pub(crate) fn wide(value: u32) -> usize {
    usize::try_from(value).unwrap_or(usize::MAX)
}

/// Host lengths saturate above every supported record limit.
pub(crate) fn wire_len(value: usize) -> u64 {
    u64::try_from(value).unwrap_or(u64::MAX)
}

// Without `runtime`: a module's identity and key, the module store's lookup, the expansion
// record's key and lookup.
pub mod comptime_patch;
pub mod include_reads;
pub mod machine;
pub mod module;
pub mod package_env;
pub mod parts;
pub mod patches;
pub mod record;
pub mod sandbox;
pub mod vfs;

/// O(1) refcount share of a `std::sync::Arc` handle.
#[cfg(feature = "runtime")]
pub(crate) trait ShareArc {
    fn share_arc(&self) -> Self;
}
#[cfg(feature = "runtime")]
impl<T: ?Sized> ShareArc for std::sync::Arc<T> { #[inline] fn share_arc(&self) -> Self { std::sync::Arc::clone(self) } }

// With `runtime`: running a module (the bridge, the host, the hook, build scripts).
#[cfg(feature = "runtime")]
pub mod clang_shelf;
#[cfg(feature = "runtime")]
pub mod comptime_script;
#[cfg(feature = "runtime")]
pub mod confined_worker;
#[cfg(feature = "runtime")]
pub mod fact_pins;
#[cfg(feature = "runtime")]
pub mod hook;
#[cfg(feature = "runtime")]
pub mod host;
#[cfg(feature = "runtime")]
pub mod jobserver;
#[cfg(feature = "runtime")]
pub mod native_c;
#[cfg(feature = "runtime")]
pub mod native_c_tasks;
#[cfg(feature = "runtime")]
pub mod native_facts;
#[cfg(feature = "runtime")]
pub mod native_script;
#[cfg(feature = "runtime")]
pub mod native_setting;
#[cfg(feature = "runtime")]
pub mod native_unit;
#[cfg(feature = "runtime")]
pub mod probe_clang;
#[cfg(feature = "runtime")]
pub mod protocol;
#[cfg(feature = "runtime")]
pub mod script;
#[cfg(feature = "runtime")]
pub mod script_probes;
#[cfg(feature = "runtime")]
pub mod script_sandbox;
#[cfg(feature = "runtime")]
pub mod script_unit;
#[cfg(feature = "runtime")]
pub mod server;
#[cfg(feature = "runtime")]
pub mod spawn_records;
#[cfg(feature = "runtime")]
pub mod spawn_route;
#[cfg(feature = "runtime")]
pub mod wire;

mod guarded;

#[cfg(all(test, feature = "runtime"))]
mod clang_shelf_tests;
#[cfg(all(test, feature = "runtime"))]
mod comptime_script_tests;
#[cfg(all(test, feature = "runtime"))]
mod fact_pins_tests;
#[cfg(all(test, feature = "runtime"))]
mod native_setting_tests;
#[cfg(all(test, feature = "runtime"))]
mod native_setting_nm_tests;
#[cfg(all(test, feature = "runtime"))]
mod script_probes_tests;
#[cfg(all(test, feature = "runtime"))]
mod script_tests;
#[cfg(all(test, feature = "runtime"))]
mod spawn_route_tests;
#[cfg(all(test, feature = "runtime"))]
mod tests;
