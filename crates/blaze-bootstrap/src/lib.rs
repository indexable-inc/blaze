//! Minimal Stage-1 offline bootstrap compiler core (`#![no_std]`, zero third-party deps, zero
//! CAS/network/daemon/sockets/bstd). Executable memory lives in the host binary only.
//!
//! Pipeline:
//! 1. [`cli`]: explicit offline CLI arguments (`build`, `run`, `--manifest-path`, `-p`, `--bin`,
//!    `--target`, `--out`, `--out-dir`, `--sysroot`, `--print-closure`).
//! 2. [`target`]: target triple -> `TargetDesc` + `blaze_tier::Machine` + `blaze_export::Platform`.
//! 3. [`graph`]: sans-IO `blaze-manifest` + `blaze-unit-graph` + deterministic Kahn topological
//!    order and `--print-closure` formatting.
//! 4. [`scope`]: offline `blaze-scope::resolve::resolve_crates` with parallel file outlining + scope verification.
//! 5. [`lower`], [`buckets`], [`consteval`], [`front`]: offline `BootstrapWorld` over `Names`
//!    with full trait impl buckets (`blaze-impls`), trait definitions, inherent impls, generic
//!    bounds & associated-type normalization (`blaze-solve`/`blaze-typeck`), compile-time
//!    constant evaluation (`blaze-consteval`), effect rows and call purity (`blaze-typeck` and AIR), closures,
//!    and monomorphization reachability lowering (`blaze-zir` -> `blaze-typeck` -> `blaze-build`).
//! 6. [`codegen`]: `blaze-emit` -> `blaze-tier` `bzcode10` sealing -> `blaze-export` standalone
//!    Mach-O/ELF linking (functions + static data) + `blaze-export::check` structural verification.
//!    For `run`, [`front::with_lazy_front`] keeps the instance directory live while
//!    [`codegen::emit_one_record`] seals each demanded body independently.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]
#![deny(blaze::std_use)]

pub(crate) use blaze_own::blaze_int::idx as index;

#[cfg(test)]
#[track_caller]
pub(crate) fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>, msg: &str) -> T {
    match result {
        Ok(value) => value,
        Err(err) => panic!("{msg}: {err:?}"),
    }
}

#[cfg(test)]
#[track_caller]
pub(crate) fn must_some<T>(value: Option<T>, msg: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{msg}: expected Some"),
    }
}

/// Keep counts in hashes and records independent of the host pointer width.
#[inline]
pub const fn len64(value: usize) -> u64 {
    blaze_own::blaze_int::Cast::<usize, u64>::widen(value)
}

pub mod buckets;
pub mod cache;
pub mod cli;
pub mod codegen;
pub mod consteval;
mod effects;
pub mod error;
pub mod front;
pub mod graph;
pub mod guarded;
pub mod lower;
pub mod scope;
pub mod target;
