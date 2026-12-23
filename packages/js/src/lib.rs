//! `blaze-js`: Blaze's idiomatic ES2024 JavaScript & TypeScript `.d.ts` backend with first-class
//! Cloudflare Edge Worker (`using` -> `env`, `.do` -> `await`, `R2Bucket`, `EdgeCache`) lowering.
//!
//! - **`#![no_std]`**, **`#![forbid(unsafe_code)]`**, **`#![blaze::sans_io]`**, zero `core::fmt`,
//!   zero `as` casts, zero ambient state.
//! - Reuses Blaze's own `parser` crate (Rule 30) with all Blaze syntax extensions enabled
//!   (`#![blaze::records]`, `#![blaze::error_unions]`, `#![blaze::uniq]`, `.do`, `using`).
//! - Fail-closed safety gate (`safety::verify_safe_for_js`, Rules 3, 73, 74): loudly refuses any
//!   `unsafe` block/item, raw pointer type/cast (`*const`/`*mut`), inline `asm!`, untagged `union`,
//!   or `extern` block before any JS is emitted.
//! - Deterministic output (Rule 25): zero host paths, timestamps, or hash-map iteration ordering,
//!   sealed with a BLAKE3 [`JsDigest`].

#![no_std]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![deny(clippy::as_conversions)]

mod analysis;
mod cst;
mod emit_dts;
mod emit_js;
mod safety;
mod types;

#[cfg(test)]
mod tests;

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, replace_linear};
use blaze_text::{Put, Show, Writes};
use parser::SyntaxKind;

/// Keep scratch buffers and partial results alive until the pass exits, including on error.
fn scoped<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] value: T,
) -> LinearGuard<T, impl FnOnce(T)> using alloc: Alloc<'a> {
    LinearGuard::new(value, move |value| value.drop_with(alloc))
}

/// A refused insertion returns ownership of the nested buffers to the caller.
fn push_owned<'a, T: DropWith<Alloc<'a>>>(
    dst: &mut Vec<T>,
    #[blaze::consumes] value: T,
) -> Result<(), JsEmitError> using alloc: Alloc<'a> {
    if let Err(refused) = dst.try_push(value) {
        refused.value.drop_with(alloc);
        return Err(JsEmitError::Allocation(refused.why));
    }
    Ok(())
}

/// `Put` cannot return errors. Stop at the first failed write and report it at the boundary.
struct TextSink<'s, 'a> {
    text: &'s mut String,
    alloc: Alloc<'a>,
    status: Result<(), AllocFailure>,
}

impl<'s, 'a> TextSink<'s, 'a> {
    fn new(text: &'s mut String, alloc: Alloc<'a>) -> Self {
        Self { text, alloc, status: Ok(()) }
    }

    fn write(
        text: &'s mut String,
        alloc: Alloc<'a>,
        emit: impl FnOnce(&mut Self),
    ) -> Result<(), AllocFailure> {
        let mut sink = Self::new(text, alloc);
        emit(&mut sink);
        sink.status
    }
}

impl Put for TextSink<'_, '_> {
    fn put_str(&mut self, text: &str) {
        if self.status.is_ok() {
            self.status = with alloc = self.alloc { self.text.try_push_str(text) };
        }
    }
}

/// BLAKE3 content digest of a compiled `(js, dts)` emission artifact (Rule 21, Rule 25).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(transparent)]
pub struct JsDigest(pub [u8; 32]);

impl JsDigest {
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl Show for JsDigest {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        for &byte in &self.0 {
            let _ = out.hex_fixed(byte, 2);
        }
    }
}

/// Classification of a `using (...)` capability binding for Cloudflare Edge Workers.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum EdgeBindingKind {
    R2Bucket,
    EdgeCache,
    EdgeSecret,
    KvNamespace,
    D1Database,
    DurableObjectNamespace,
    Fetcher,
    Queue,
    Custom,
}

/// One Cloudflare Worker `Env` capability binding lowered from a `using (...)` clause.
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub struct EnvBinding {
    pub name: String,
    pub rust_type: String,
    pub ts_type: String,
    pub kind: EdgeBindingKind,
}

impl<'a> DropWith<Alloc<'a>> for EnvBinding {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { name, rust_type, ts_type, .. } = self;
        name.drop_with(alloc);
        rust_type.drop_with(alloc);
        ts_type.drop_with(alloc);
    }
}

/// Resource bounds enforced on every compilation pass (Rule 18: bounded-progress).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct JsCompileLimits {
    pub max_source_bytes: usize,
    pub max_nodes: usize,
    /// Recursive lowering also enforces the default depth as a hard stack bound.
    pub max_depth: u32,
    pub max_output_bytes: usize,
}

impl JsCompileLimits {
    /// Default bounds suitable for edge workers and library modules.
    pub const DEFAULT: JsCompileLimits = JsCompileLimits {
        max_source_bytes: 4 * 1024 * 1024,
        max_nodes: 250_000,
        max_depth: 128,
        max_output_bytes: 8 * 1024 * 1024,
    };
}

/// Target runtime profile for JS emission.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum JsTarget {
    /// Standard ES2024 module with first-class Cloudflare Edge Worker `fetch` lowering.
    CloudflareWorker,
    /// Pure ES2024 module (same clean Web Standards lowering).
    Es2024Module,
}

/// Options struct for [`compile_source_to_js`] (Rule 83).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct JsCompileOpts {
    pub target: JsTarget,
    pub limits: JsCompileLimits,
}

impl JsCompileOpts {
    pub const CLOUDFLARE_WORKER: JsCompileOpts = JsCompileOpts {
        target: JsTarget::CloudflareWorker,
        limits: JsCompileLimits::DEFAULT,
    };

    pub const ES2024_MODULE: JsCompileOpts = JsCompileOpts {
        target: JsTarget::Es2024Module,
        limits: JsCompileLimits::DEFAULT,
    };
}

/// Deterministic output of compiling Blaze Rust source into ES2024 JS + TypeScript `.d.ts`.
#[blaze::linear]
pub struct JsEmitOutput {
    pub js: String,
    pub dts: String,
    pub exported_env_bindings: Vec<EnvBinding>,
    pub is_async_worker: bool,
    pub digest: JsDigest,
}

impl<'a> DropWith<Alloc<'a>> for JsEmitOutput {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { js, dts, exported_env_bindings, .. } = self;
        js.drop_with(alloc);
        dts.drop_with(alloc);
        exported_env_bindings.drop_with_alloc_elems(alloc);
    }
}

/// Fail-closed typed error returned by [`compile_source_to_js`] (Rule 3, Rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum JsEmitError {
    Allocation(AllocFailure),
    SourceTooLarge { len: usize, limit: usize },
    NodeLimitExceeded { nodes: usize, limit: usize },
    DepthExceeded { depth: u32, limit: u32 },
    OutputLimitExceeded { limit: usize },
    ParseError { byte_offset: u32 },
    InvalidChar { byte_offset: u32, cause: parser::unescape::EscapeError },
    IntegerOverflow { byte_offset: u32, radix: u32 },
    UnsupportedUnsafe { byte_offset: u32 },
    RawPointerNotAllowedInJs { byte_offset: u32 },
    InlineAsmNotAllowedInJs { byte_offset: u32 },
    UntaggedUnionNotAllowedInJs { byte_offset: u32 },
    ExternBlockNotAllowedInJs { byte_offset: u32 },
    UnsupportedSyntax { kind: SyntaxKind, byte_offset: u32 },
}

impl From<AllocFailure> for JsEmitError {
    fn from(why: AllocFailure) -> Self {
        Self::Allocation(why)
    }
}

impl Show for JsEmitError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            JsEmitError::Allocation(why) => {
                let _ = out.str("blaze-js: allocation failed for ").str(why.what());
            }
            JsEmitError::SourceTooLarge { len, limit } => {
                let _ = out
                    .str("blaze-js: source length ")
                    .int(len)
                    .str(" exceeds limit ")
                    .int(limit);
            }
            JsEmitError::NodeLimitExceeded { nodes, limit } => {
                let _ = out
                    .str("blaze-js: CST node count ")
                    .int(nodes)
                    .str(" exceeds limit ")
                    .int(limit);
            }
            JsEmitError::DepthExceeded { depth, limit } => {
                let _ = out
                    .str("blaze-js: nesting depth ")
                    .int(depth)
                    .str(" exceeds limit ")
                    .int(limit);
            }
            JsEmitError::OutputLimitExceeded { limit } => {
                let _ = out
                    .str("blaze-js: emitted output exceeds byte limit ")
                    .int(limit);
            }
            JsEmitError::ParseError { byte_offset } => {
                let _ = out
                    .str("blaze-js: syntax error at byte offset ")
                    .int(byte_offset);
            }
            JsEmitError::InvalidChar { byte_offset, cause } => {
                let _ = out.str("blaze-js: invalid character at byte offset ")
                    .int(byte_offset).str(": ").debug(&cause);
            }
            JsEmitError::IntegerOverflow { byte_offset, radix } => {
                let _ = out.str("blaze-js: base ").int(radix)
                    .str(" integer exceeds u128 at byte offset ").int(byte_offset);
            }
            JsEmitError::UnsupportedUnsafe { byte_offset } => {
                let _ = out
                    .str("blaze-js: `unsafe` is not allowed in idiomatic JS target at byte offset ")
                    .int(byte_offset);
            }
            JsEmitError::RawPointerNotAllowedInJs { byte_offset } => {
                let _ = out
                    .str("blaze-js: raw pointer type/cast (`*const`/`*mut`) is not allowed in JS target at byte offset ")
                    .int(byte_offset);
            }
            JsEmitError::InlineAsmNotAllowedInJs { byte_offset } => {
                let _ = out
                    .str("blaze-js: inline assembly (`asm!`) is not allowed in JS target at byte offset ")
                    .int(byte_offset);
            }
            JsEmitError::UntaggedUnionNotAllowedInJs { byte_offset } => {
                let _ = out
                    .str("blaze-js: untagged `union` is not allowed in JS target at byte offset ")
                    .int(byte_offset);
            }
            JsEmitError::ExternBlockNotAllowedInJs { byte_offset } => {
                let _ = out
                    .str("blaze-js: `extern` FFI block is not allowed in JS target at byte offset ")
                    .int(byte_offset);
            }
            JsEmitError::UnsupportedSyntax { kind, byte_offset } => {
                let _ = out
                    .str("blaze-js: unsupported syntax node ")
                    .debug(&kind)
                    .str(" at byte offset ")
                    .int(byte_offset);
            }
        }
    }
}

/// Compiles Blaze Rust source code into clean, deterministic ES2024 JavaScript + TypeScript
/// `.d.ts` declarations using Blaze's own parser. Consume the returned output with
/// `output.drop_with(alloc)` using the same allocator that compiled it.
pub fn compile_source_to_js(
    source: &str,
    opts: JsCompileOpts,
) -> Result<JsEmitOutput, JsEmitError> using alloc: Alloc<'_> {
    // The parser can build long chains iteratively, but lowering uses the native stack.
    let mut limits = opts.limits;
    limits.max_depth = limits.max_depth.min(JsCompileLimits::DEFAULT.max_depth);
    let cst = scoped(cst::Cst::parse(source, limits)?);
    let safe = safety::verify_safe_for_js(&cst)?;
    let mut module = scoped(analysis::ModuleInfo::analyze(&safe, limits)?);

    let js = scoped(emit_js::emit_js(&cst, &module, limits)?);
    let dts = scoped(emit_dts::emit_dts(&cst, &module, limits)?);
    cst.check_reads()?;

    let digest = compute_output_digest(js.as_str(), dts.as_str());

    Ok(JsEmitOutput {
        js: LinearGuard::dismiss(js),
        dts: LinearGuard::dismiss(dts),
        exported_env_bindings: replace_linear(&mut module.env_bindings, Vec::new()),
        is_async_worker: module.is_async_worker,
        digest,
    })
}

fn compute_output_digest(js: &str, dts: &str) -> JsDigest {
    let mut hasher = blaze_blake3::Hasher::new_derive_key("blaze-js-es2024-v1");
    let js_len = u64::try_from(js.len()).unwrap_or(u64::MAX);
    let dts_len = u64::try_from(dts.len()).unwrap_or(u64::MAX);
    hasher.update(&js_len.to_le_bytes());
    hasher.update(js.as_bytes());
    hasher.update(&dts_len.to_le_bytes());
    hasher.update(dts.as_bytes());
    JsDigest(hasher.finalize())
}
