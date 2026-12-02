//! blaze's strictly one-way LLVM optimizing tier:
//! `Verified<'_>` LIR -> textual LLVM IR (`.ll`) -> confined `blaze-opt` child process
//! (pinned LLVM 23.1.4) -> Mach-O/ELF native object -> `blaze_native::object::read` ->
//! `Emitted<'a>` -> `blaze_tier::record::seal` (`bzcode10`).
//!
//! No Rust crate links `libLLVM` directly: following `crates/blaze-cc` / `blaze-cfront` (D174),
//! LLVM runs inside the confined, reusable, single-threaded child helper `blaze-opt`
//! (`helper/`), communicating over descriptor 3 with a 4-byte length-prefixed big-endian binary
//! protocol ([`wire`] <-> `helper/wire.h`). Each compile job creates and destroys a fresh
//! `llvm::LLVMContext` so compiling alone or in a batch produces byte-identical records.
//!
//! This crate is a DRIVER crate: every core module is `#![blaze::sans_io]`, and [`driver`] and
//! [`tier`] alone touch the child process seam.
//! - [`wire`]: framed big-endian binary protocol (`magic = b"BZOP01\0\0"`).
//! - [`lower`]: full 148-op `Verified<'_>` LIR -> textual LLVM IR (`.ll`) lowering.
//! - [`job`]: reusable worker sans-IO state machine (limits, deadlines, confinement check).
//! - [`remarks`]: strict YAML optimization remark parser -> exact inlined callee read list.
//! - [`ingest`]: Mach-O / ELF object ingestion via `blaze_native::object::read` -> `Emitted<'a>`.
//! - [`driver`]: thin driver over `bstd::procs::RunChild` / `Spawner` + [`Worker`] seam.
//! - [`tier`]: [`LlvmTier`] implementing `blaze_tier::Tier` + offer-set compile API.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

pub mod driver;
pub mod ingest;
pub mod job;
pub mod lower;
mod plant;
pub mod remarks;
pub mod tier;
pub mod wire;

#[cfg(test)]
mod tests;

pub use driver::{DriverError, Session, Worker, run_native_once};
pub use ingest::{CompileOutput, IngestError, ingest_and_seal, ingest_object};
pub use job::{JobLimits, Phase, SessionError, SessionState};
pub use lower::{CalleeFacts, CompileInput, LowerError, LowerMap, OfferedBody, lower_to_ir};
pub use plant::OptPlant;
pub use remarks::{RemarksError, parse_inlined_remarks};
pub use tier::{LlvmTier, OptConfig};
pub use wire::{Confinement, DoneStatus, MAGIC, OptLevel, OutKind, VERSION, WireFault};

/// The named custom LLVM pass pipeline for `blaze-opt` (explicit `AlwaysInliner` +
/// `ModuleInlinerWrapper` over `-O2` function simplification + `GlobalDCE`, zero
/// interprocedural fact inference).
pub const PIPELINE_V1: &str = "blaze-opt-v1";

/// The named GPU optimization pipeline for `blaze-opt` targeting NVPTX (`.ptx` assembly) and
/// AMDGPU (`amdgcn-amd-amdhsa`).
pub const PIPELINE_GPU_V1: &str = "blaze-gpu-opt-v1";

/// Expected pinned LLVM major/minor/patch version spoken by `blaze-opt`.
pub const PINNED_LLVM_VERSION: (u16, u16, u16) = (23, 1, 4);
