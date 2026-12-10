//! Minimal Stage-1 offline bootstrap compiler core (`#![no_std]`, zero third-party deps, zero
//! CAS/network/JIT/daemon/sockets/bstd).
//!
//! Pipeline:
//! 1. [`cli`]: explicit offline CLI arguments (`build`, `--manifest-path`, `-p`, `--bin`,
//!    `--target`, `--out`, `--out-dir`, `--sysroot`, `--print-closure`).
//! 2. [`target`]: target triple -> `TargetDesc` + `blaze_tier::Machine` + `blaze_export::Platform`.
//! 3. [`graph`]: sans-IO `blaze-manifest` + `blaze-unit-graph` + deterministic Kahn topological
//!    order and `--print-closure` formatting.
//! 4. [`scope`]: offline `blaze-scope::resolve::resolve_crates` (`Serial`) + scope verification.
//! 5. [`front`]: offline `BootstrapWorld` over `Names` -> `blaze-zir` -> `blaze-typeck` ->
//!    `blaze-build` reachability compilation from the binary root `main`.
//! 6. [`codegen`]: `blaze-emit` -> `blaze-tier` `bzcode10` sealing -> `blaze-export` standalone
//!    Mach-O/ELF linking + `blaze-export::check` structural verification.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]
#![deny(blaze::std_use)]

pub mod cli;
pub mod codegen;
pub mod error;
pub mod front;
pub mod graph;
pub mod scope;
pub mod target;
