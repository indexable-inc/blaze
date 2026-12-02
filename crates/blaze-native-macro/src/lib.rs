//! Pure `#![no_std]`, zero-unsafe, sans-IO 2-tier native proc-macro and `build.rs` ABI,
//! execution classifier, exact read-tracing session, and O(log N) module dispatch table.
//!
//! Blaze compiles pure-Rust proc macros and pure-Rust `build.rs` scripts through its own
//! `blaze-lir -> blaze-emit` native ARM64 JIT/SOTA pipeline and executes them via direct
//! in-process native function calls ([`ExecTier::InProcessNative`]) — zero Wasm, zero Wasmtime,
//! zero Cranelift, zero LFI, and zero child-process IPC overhead. Only `build.rs` scripts that
//! spawn host commands (`cc`/`clang`/`cmake`) or link native C route to [`ExecTier::MicroVm`].
//!
//! - [`tier`]: 2-tier execution classifier ([`ExecTier`], [`ScriptFeatures`],
//!   [`MacroCrateFacts`], [`classify_execution_tier`]) and deterministic content-addressed
//!   [`NativeModuleKey`].
//! - [`abi`]: In-process direct native host ABI (`BZNM01`), [`HostCallSlot`], [`HostOpKind`],
//!   [`NativeExportDesc`], [`NativeReloc`], verify-once zero-copy [`NativeModuleImage`], and
//!   allocator-free [`encode_native_module_image`].
//! - [`session`]: Allocator-free [`NativeMacroSession`] with canonical exact read-tracing into
//!   [`ExpansionSeal`], planted-bug seam [`SessionPlant`] for `blaze-sim` DST controls, and
//!   O(log N) [`NativeModuleTable`] for zero-relink repeated macro dispatch.
//!
//! Every owning type stores **zero allocators** (`Brand<'id>` + `UnmanagedVec<'id, T>`) and
//! implements [`blaze_own::DropWith`] over `&blaze_own::BrandedAlloc<'id, A>`.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core, blaze::std_use, blaze::implicit_allocator, blaze::process_static)]

mod unmanaged;

pub mod abi;
pub mod session;
pub mod tier;

#[cfg(test)]
mod tests;

pub use abi::{
    AbiError, EXPORT_WIRE_LEN, ExportsIter, HOST_ABI_VERSION, HOST_CALL_TABLE, HOST_OP_COUNT,
    HostCallSlot, HostOpKind, MAX_CODE_BYTES, MAX_EXPORTS, MAX_RELOCS, MAX_RODATA_BYTES,
    MODULE_HEADER_LEN, MODULE_MAGIC, NativeExportDesc, NativeExportKind, NativeModuleImage,
    NativeModuleInput, NativeReloc, NativeRelocKind, RELOC_WIRE_LEN, RelocsIter,
    encode_native_module_image, hash_export_symbol,
};
pub use session::{
    CargoDirective, DiagRecord, DiagSeverity, ExpansionSeal, LoadedSlot, NativeMacroSession,
    NativeModuleTable, OutDirWrite, SessionError, SessionLimits, SessionPlant, SessionState,
    StatAnswer, TableError, TracedRead, TracedReadKind, digest_env_answer, digest_file_answer,
    digest_stat_answer, digest_tokens,
};
pub use tier::{
    ExecTier, MacroCrateFacts, NATIVE_MODULE_KEY_DOMAIN, NativeModuleKey, ScriptFeatures,
    TargetIsa, TargetOs, TargetTriple, classify_execution_tier,
};
