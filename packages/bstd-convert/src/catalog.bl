//! Catalog of `std` and third-party crate mappings onto `blaze-*`, and `core`,
//! plus classification of IO / effectful operations for the sans-IO state-machine compiler.

use syntax::{Edition, LexedStr, SyntaxKind};

pub(crate) const MACRO_RULES_GUIDANCE: &str =
    "For type-generating `macro_rules!`, use `comptime fn(...) -> type`. Iterate reflected fields with `#[blaze::reflect]` and `inline for`.";
pub(crate) const DERIVE_GUIDANCE: &str =
    "Review `#[derive(...)]` implementations for `#[blaze::reflect]` and `inline for`. Preserve trait bounds and wire formats when generating types with `comptime fn(...) -> type`.";
pub(crate) const VECTOR_GUIDANCE: &str =
    "Use `blaze_own::cap::Vec<T>` with `using alloc: Alloc<'_>` for growth and `free()` or `DropWith` for teardown. For a scoped brand use `blaze_own::cap::BrandedVec<'id, T>`.";
pub(crate) const WRITE_GUIDANCE: &str =
    "For atomic publication replace `std::fs::write` with `blaze_runtime::fs::write_atomic(cx, dir, path, data)` using `&Cx`, `&Dir<ReadWrite>`, `&Path` and `&[u8]`. Handle `FsError` and review replacement semantics.";
pub(crate) const JOIN_GUIDANCE: &str =
    "Validate the relative component with `blaze_runtime::path::RelPath::parse(name)?.join_under(root)` using a trusted `&blaze_runtime::path::Path`. Check symlink traversal separately.";

/// How a third-party crate can be handled when moving a workspace onto Blaze packages.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DepDisposition {
    /// Clean, direct replacement in `runtime` or a zero-dep `blaze-*` workspace crate (or inline `core`).
    DirectPackage,
    /// Multiple valid strategies exist (replace, wrap behind a sans-IO capability trait, or keep).
    /// Always surfaced as a structured `Question` to the user.
    NeedsDecision,
    /// Specialized domain, legacy crypto, or C-FFI crate with no drop-in `runtime` replacement yet.
    /// Defaults to keeping external (or isolating behind a sans-IO boundary if the user asks).
    KeepExternal,
    /// Crate not yet in the built-in catalog: surfaced as a `Question` so the user decides.
    Unknown,
}

/// One catalog entry for a third-party crate.
#[derive(Debug, Clone, Copy)]
pub struct CrateMapping {
    /// Cargo package name (hyphenated, e.g. `"serde_json"` or `"rustc-hash"`).
    pub package: &'static str,
    /// Rust crate identifier (underscored, e.g. `"serde_json"` or `"rustc_hash"`).
    pub rust_ident: &'static str,
    /// Disposition tier.
    pub disposition: DepDisposition,
    /// Primary `blaze-*` target path/crate.
    pub target: &'static str,
    /// Short rationale shown in reports and decision prompts.
    pub summary: &'static str,
    /// Automatic `(old_path_prefix, new_path_prefix)` edits. List only compatible
    /// items. An empty list keeps referenced dependencies for manual migration.
    pub path_rewrites: &'static [(&'static str, &'static str)],
}

/// Complete catalog of common third-party crates, grounded in real workspaces like `hyperion`.
pub const CRATE_CATALOG: &[CrateMapping] = &[
    // --- Direct runtime / blaze-* / zero-dep replacements ---
    CrateMapping {
        package: "bytes",
        rust_ident: "bytes",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_bytes::Bytes",
        summary: "Zero-copy reference-counted byte slices live in `blaze_bytes::Bytes` (`blaze-bytes`).",
        // BytesMut and copy_from_slice have no direct equivalent.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "rustc-hash",
        rust_ident: "rustc_hash",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_hash::Map<K, V, blaze_hash::FixedState, A>",
        summary: "Fast non-cryptographic maps live in `blaze_hash::Map` with `blaze_hash::FixedState`.",
        // FixedHasher changes the hash algorithm. Map and set aliases need allocators.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "foldhash",
        rust_ident: "foldhash",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_hash::FixedState",
        summary: "`blaze_hash` already ships foldhash as `FixedState` / `FixedHasher`.",
        // The blaze_hash unit struct lacks foldhash's seeded state constructors.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "hashbrown",
        rust_ident: "hashbrown",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_hash::Map",
        summary: "`blaze_hash::Map` / `blaze_hash::Set` wrap `blaze-swiss` directly.",
        // The third HashMap parameter is a hasher here and an allocator in blaze_hash.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "equivalent",
        rust_ident: "equivalent",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_hash::Equivalent",
        summary: "Re-exported directly by `blaze_hash::Equivalent`.",
        path_rewrites: &[("equivalent::Equivalent", "blaze_hash::Equivalent")],
    },
    CrateMapping {
        package: "indexmap",
        rust_ident: "indexmap",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_hash::OrderMap",
        summary: "Insertion-ordered hash maps/sets live in `blaze_hash::OrderMap` / `blaze_hash::OrderSet`.",
        // OrderMap and OrderSet require an explicit hasher and allocator.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "smallvec",
        rust_ident: "smallvec",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_kit::InlineVec",
        summary: "Inline-first vectors with explicit allocator live in `blaze_kit::InlineVec`.",
        // SmallVec<[T; N]> needs its type arguments rebuilt, not just a rename.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "arrayvec",
        rust_ident: "arrayvec",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_fixed::FixedVec",
        summary: "Fixed-capacity inline vectors/strings live in `blaze_fixed::FixedVec` / `blaze_own::FixedString`.",
        // FixedVec::push returns a Result and FixedString has no push method.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "blake3",
        rust_ident: "blake3",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_blake3::Hasher",
        summary: "BLAKE3 hashing is built into `blaze_blake3::Hasher` and `blaze_ids::b3::hash`.",
        // hash returns a different type. Only lower direct byte extraction.
        path_rewrites: &[("blake3::OUT_LEN", "blaze_blake3::OUT_LEN")],
    },
    CrateMapping {
        package: "sha2",
        rust_ident: "sha2",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_sha256::Sha256",
        summary: "SHA-256 is built into `blaze_sha256::{Sha256, digest}`.",
        // Sha256 does not implement the external Digest trait.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "rand",
        rust_ident: "rand",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_runtime::rng::Rng",
        summary: "Explicit seeded RNG lives in `blaze_runtime::rng::Rng` (no ambient `thread_rng`).",
        // The runtime Rng is a capability, not a trait or ambient random source.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "fastrand",
        rust_ident: "fastrand",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_runtime::rng::Rng",
        summary: "Explicit seeded RNG lives in `blaze_runtime::rng::Rng`.",
        // Obtaining a runtime Rng requires a capability.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "rayon",
        rust_ident: "rayon",
        disposition: DepDisposition::DirectPackage,
        target: "bstd::par",
        summary: "Deterministic chunked data parallelism lives in `bstd::par::{for_each, map_into, reduce}`.",
        // bstd::par has no parallel-iterator prelude.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "tracing",
        rust_ident: "tracing",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_runtime::trace",
        summary: "Spans and events go through `cx: &blaze_runtime::Cx` and `blaze_runtime::trace` (no ambient global subscriber).",
        // Events require a context, not ambient logging macros.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "log",
        rust_ident: "log",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_runtime::trace",
        summary: "Structured events go through `blaze_runtime::trace` via `Cx`.",
        // Events require a context, not ambient logging macros.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "parking_lot",
        rust_ident: "parking_lot",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_runtime::sync::{Lock, RwLock}",
        summary: "Named, ranked locks live in `blaze_runtime::sync::{Lock, RwLock}`.",
        // Lock construction needs a name and acquisition needs a context.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "crossbeam-channel",
        rust_ident: "crossbeam_channel",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_runtime::sync::Chan",
        summary: "Bounded channels live in `blaze_runtime::sync::Chan`.",
        // A named Chan is not a (Sender, Receiver) pair.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "serde_json",
        rust_ident: "serde_json",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_json",
        summary: "Strict RFC 8259 zero-dep JSON reader/writer over `blaze_data::Value` (`blaze-json`).",
        // Typed JSON calls require a second allocator generic and FromValue/ToValue.
        // Renaming alone breaks even from_slice::<T>(bytes).
        path_rewrites: &[],
    },
    CrateMapping {
        package: "serde",
        rust_ident: "serde",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze_data::{FromValue, ToValue} / blaze_reflect::comptime",
        summary: "Replace `Serialize`/`Deserialize` derives with `blaze_data::{FromValue, ToValue}` or `blaze_format` / comptime reflection, or keep `serde` for external wire types.",
        // Allocator-parametric value traits cannot stand in for serde traits or derives.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "serde_ignored",
        rust_ident: "serde_ignored",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_data::Cursor::fields",
        summary: "`blaze_data::Cursor::fields` rejects unknown keys strictly by default (no extra crate needed).",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "toml",
        rust_ident: "toml",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_toml",
        summary: "Strict zero-dep TOML 1.0 parser and lossless editor (`blaze-toml`).",
        // Document::parse_in requires explicit limits and allocation.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "toml_edit",
        rust_ident: "toml_edit",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_toml::Edit",
        summary: "Use `blaze_toml::Document` for parsing. Enable the `data` feature for `blaze_toml::Edit`.",
        // Document parsing needs explicit limits and allocation.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "base64",
        rust_ident: "base64",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_base64",
        summary: "Zero-dep base64 encode/decode lives in `blaze-base64`.",
        // The encoding and decoding methods require an output buffer or allocator.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "ureq",
        rust_ident: "ureq",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_runtime::requests::Http",
        summary: "Replace blocking `ureq` HTTP calls with sans-IO `blaze_runtime::requests::Http` / `blaze_http::Client`.",
        // Http requests require explicit capabilities.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "reqwest",
        rust_ident: "reqwest",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_runtime::requests::Http",
        summary: "Replace `reqwest` with sans-IO `blaze_runtime::requests::Http` / `blaze_http::Client`.",
        // Http requests require explicit capabilities.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "url",
        rust_ident: "url",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_url::Url",
        summary: "Checked URLs and origins live in `blaze_url::{Url, Origin}`.",
        // scheme() and origin() return different types and join() is absent.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "anyhow",
        rust_ident: "anyhow",
        disposition: DepDisposition::DirectPackage,
        target: "typed Error enum (`core::error::Error`)",
        summary: "Replace stringly `anyhow::Error` with typed error enums implementing `core::error::Error` (0 deps).",
        // The default error type on anyhow::Result has no core equivalent.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "thiserror",
        rust_ident: "thiserror",
        disposition: DepDisposition::DirectPackage,
        target: "core::error::Error + core::fmt::Display",
        summary: "Zero-dep hand-written `Display` + `core::error::Error` (or blaze built-in comptime patch).",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "pico-args",
        rust_ident: "pico_args",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_runtime::args::Args",
        summary: "CLI arguments are a capability (`blaze_runtime::args::Args`) parsed without external crates.",
        // Args is a capability, not an argument parser.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "clap",
        rust_ident: "clap",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_runtime::args::Args",
        summary: "CLI arguments come through `blaze_runtime::args::Args` (or typed JSON input).",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "flate2",
        rust_ident: "flate2",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_deflate",
        summary: "Zero-dep inflate/deflate/zlib lives in `blaze-deflate`.",
        // The codecs use buffers instead of std::io readers and writers.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "miniz_oxide",
        rust_ident: "miniz_oxide",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_deflate",
        summary: "Zero-dep inflate/deflate lives in `blaze-deflate`.",
        // The inflate and deflate functions require allocators.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "libdeflater",
        rust_ident: "libdeflater",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze_deflate",
        summary: "Replace C `libdeflater` with pure-Rust `blaze-deflate` (0 deps), or keep if peak C throughput is benchmark-critical.",
        // The compressor and decompressor APIs differ.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "zlib-rs",
        rust_ident: "zlib_rs",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_deflate",
        summary: "Replace with `blaze-deflate`.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "tar",
        rust_ident: "tar",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_tar",
        summary: "Zero-dep ustar archive reader/writer lives in `blaze-tar`.",
        // Reader and Writer are not Archive and Builder.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "bitflags",
        rust_ident: "bitflags",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_bitflags",
        summary: "Zero-dep bitflags macro lives in `blaze-bitflags`.",
        path_rewrites: &[("bitflags::bitflags", "blaze_bitflags::bitflags")],
    },
    CrateMapping {
        package: "memchr",
        rust_ident: "memchr",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_memchr",
        summary: "Zero-dep SIMD/SWAR byte search lives in `blaze-memchr`.",
        // Memchr lacks new(). Keep finder and iterator types together with
        // their constructors so annotated results retain their original types.
        path_rewrites: &[
            ("memchr::memchr", "blaze_memchr::memchr"),
            ("memchr::memchr2", "blaze_memchr::memchr2"),
            ("memchr::memchr3", "blaze_memchr::memchr3"),
            ("memchr::memrchr", "blaze_memchr::memrchr"),
            ("memchr::memrchr2", "blaze_memchr::memrchr2"),
            ("memchr::memrchr3", "blaze_memchr::memrchr3"),
            ("memchr::memmem::find", "blaze_memchr::memmem::find"),
        ],
    },
    CrateMapping {
        package: "semver",
        rust_ident: "semver",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_semver",
        summary: "Zero-dep SemVer parser lives in `blaze-semver`.",
        // Version and VersionReq require allocator type parameters.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "glob",
        rust_ident: "glob",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_glob",
        summary: "Zero-dep glob matcher lives in `blaze-glob`.",
        // Pattern requires a lifetime and an allocator.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "bytemuck",
        rust_ident: "bytemuck",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_own::pod",
        summary: "Safe POD casts (`Pod`, `Zeroable`, `CheckedBitPattern`) live in `blaze_own::pod`.",
        // Derived Pod proofs do not transfer, and blaze_own cast_slice returns Result.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "zerocopy",
        rust_ident: "zerocopy",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_own::pod",
        summary: "Safe POD casts live in `blaze_own::pod` (`blaze-cast`).",
        // The validity traits and derives differ from blaze_own::pod.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "hex",
        rust_ident: "hex",
        disposition: DepDisposition::DirectPackage,
        target: "inline core hex encoder/decoder (0 deps)",
        summary: "Tiny pure-`core` hex encode/decode helper eliminates the `hex` dependency completely.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "crc32fast",
        rust_ident: "crc32fast",
        disposition: DepDisposition::DirectPackage,
        target: "inline core IEEE CRC32 (0 deps)",
        summary: "Pure-`core` table-driven CRC32 eliminates `crc32fast`.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "rkyv",
        rust_ident: "rkyv",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze_format",
        summary: "Zero-copy on-disk/wire records live in `blaze_format` (`blaze-format`), or keep `rkyv` if binary format compatibility is frozen.",
        // The archive traits and derive macros differ from blaze_format.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "hegeltest",
        rust_ident: "hegeltest",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_sim",
        summary: "`blaze_runtime::test` (`blaze-sim`) replaces `hegeltest` with deterministic tape-shrinking simulation tests.",
        // Simulation requires a tape and a test harness.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "proptest",
        rust_ident: "proptest",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_sim",
        summary: "`blaze_runtime::test` (`blaze-sim`) replaces `proptest`.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "tokio",
        rust_ident: "tokio",
        disposition: DepDisposition::NeedsDecision,
        target: "sans-IO state machine + blaze_runtime::{Cx, Scope, net::Net, Clock}",
        summary: "Lift `async fn` / `tokio::*` IO into explicit sans-IO state machines driven by `blaze_runtime::net::Net`/`blaze_runtime::task::Scope`, or keep `tokio` in the binary driver shell.",
        // Conn is obtained from Net, not TcpStream::connect.
        path_rewrites: &[],
    },
    CrateMapping {
        package: "mio",
        rust_ident: "mio",
        disposition: DepDisposition::NeedsDecision,
        target: "sans-IO core + blaze_runtime::net::Net",
        summary: "Split `mio::Poll` / `mio::net::TcpStream` loops into a sans-IO protocol core + thin `blaze_runtime::net` driver.",
        // Conn is obtained from Net, not TcpStream::connect.
        path_rewrites: &[],
    },

    // --- Architectural decisions needed ---
    CrateMapping {
        package: "heed",
        rust_ident: "heed",
        disposition: DepDisposition::NeedsDecision,
        target: "bstd::kv::Kv (or sans-IO Store trait)",
        summary: "LMDB wrapper: replace with `bstd::kv::Kv` / `blaze_format` (0 deps, crash-simulatable), isolate behind a sans-IO `KvStore` trait, or keep `heed`.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "rusqlite",
        rust_ident: "rusqlite",
        disposition: DepDisposition::NeedsDecision,
        target: "bstd::kv::Kv / blaze_sql (or sans-IO Store trait)",
        summary: "SQLite wrapper: replace with `bstd::kv::Kv` + `blaze-sql`, isolate behind a sans-IO trait, or keep `rusqlite`.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "libc",
        rust_ident: "libc",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze_sys / runtime",
        summary: "Replace OS syscalls with `runtime` / `blaze-sys`, or keep `libc` for C FFI types.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "zstd",
        rust_ident: "zstd",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze_squeeze / keep zstd",
        summary: "Keep `zstd` for compatibility with existing compressed chunks, or replace with `blaze-deflate` / `blaze-squeeze`.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "rustls",
        rust_ident: "rustls",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze_runtime::net",
        summary: "Route TLS through `blaze_runtime::net` / `blaze_runtime::roots::Roots` or keep direct `rustls::Connection` (already sans-IO).",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "webpki-roots",
        rust_ident: "webpki_roots",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_runtime::roots::Roots",
        summary: "Trust anchors are injected as `blaze_runtime::roots::Roots` capability.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "libmimalloc-sys",
        rust_ident: "libmimalloc_sys",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze_own::{Frame, Heap} (delete global allocator override)",
        summary: "runtime passes explicit `Frame`/`Heap` allocators; remove `libmimalloc-sys` or keep as host global allocator.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "syn",
        rust_ident: "syn",
        disposition: DepDisposition::NeedsDecision,
        target: "syntax / blaze_reflect::comptime",
        summary: "Replace `syn` with `blaze_reflect::comptime` reflection (for derives) or blaze's zero-dep `syntax` crate, or keep in standalone proc-macro crates.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "quote",
        rust_ident: "quote",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze_reflect::comptime / direct TokenStream writer",
        summary: "Replace proc-macro codegen with `blaze_reflect::comptime` reflection or keep in proc-macro crates.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "proc-macro2",
        rust_ident: "proc_macro2",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze_reflect::comptime / core proc_macro",
        summary: "Replace proc-macro helpers with `blaze_reflect::comptime` or keep in proc-macro crates.",
        path_rewrites: &[],
    },
    // --- C / C++ interop & build-script FFI tools -> blaze::c::import! / blaze::cpp::import! ---
    CrateMapping {
        package: "bindgen",
        rust_ident: "bindgen",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze::c::import! / blaze::cpp::import! (no build.rs or host libclang)",
        summary: "Replace `bindgen` in `build.rs` with hermetic `blaze::c::import!` / `blaze::cpp::import!` (record-cached declarations keyed by headers read).",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "cc",
        rust_ident: "cc",
        disposition: DepDisposition::NeedsDecision,
        target: "[package.metadata.blaze.c] declarative C/C++ units (no build.rs)",
        summary: "Replace `cc::Build` in `build.rs` with `[package.metadata.blaze.c]` (compiled per file, lazily on demand, using blaze's pinned clang).",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "cmake",
        rust_ident: "cmake",
        disposition: DepDisposition::NeedsDecision,
        target: "[package.metadata.blaze.c] + blaze::c::import! / blaze::cpp::import!",
        summary: "Replace host `cmake` build scripts with declarative `[package.metadata.blaze.c]` source units + `blaze::c::import!` / `blaze::cpp::import!`.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "cxx",
        rust_ident: "cxx",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze::cpp::import! + [package.metadata.blaze.c] (std = \"c++20\")",
        summary: "Replace `#[cxx::bridge]` with direct `blaze::cpp::import!` (no bridge file, no build script, on-demand C++ thunks as code records).",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "cxx-build",
        rust_ident: "cxx_build",
        disposition: DepDisposition::NeedsDecision,
        target: "[package.metadata.blaze.c] + blaze::cpp::import!",
        summary: "Replace `cxx-build` in `build.rs` with `[package.metadata.blaze.c]` (`std = \"c++20\"`) and `blaze::cpp::import!`.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "autocxx",
        rust_ident: "autocxx",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze::cpp::import! + [package.metadata.blaze.c]",
        summary: "Replace `autocxx` with `blaze::cpp::import!` (pinned clang declarations + on-demand C++ template/inline compilation).",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "autocxx-build",
        rust_ident: "autocxx_build",
        disposition: DepDisposition::NeedsDecision,
        target: "[package.metadata.blaze.c] + blaze::cpp::import!",
        summary: "Replace `autocxx-build` in `build.rs` with `[package.metadata.blaze.c]` and `blaze::cpp::import!`.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "pkg-config",
        rust_ident: "pkg_config",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze::c::import! + [package.metadata.blaze.c] (hermetic vendored headers)",
        summary: "Replace host `pkg-config` probing with hermetic `blaze::c::import!` and declarative `[package.metadata.blaze.c]` units.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "clang-sys",
        rust_ident: "clang_sys",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze::c::import! / blaze::cpp::import! (blaze's pinned clang)",
        summary: "Remove host `clang-sys` dependency by using blaze's built-in `blaze::c::import!` / `blaze::cpp::import!`.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "schemars",
        rust_ident: "schemars",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze_data schema / blaze_reflect::comptime",
        summary: "Derive JSON Schema via `blaze_reflect::comptime` reflection over `blaze-data`, or keep `schemars`.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "hdrhistogram",
        rust_ident: "hdrhistogram",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze_runtime::telemetry",
        summary: "Replace latency histograms with `blaze_runtime::telemetry` distributions, or keep `hdrhistogram`.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "prometheus-client",
        rust_ident: "prometheus_client",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze_runtime::telemetry + blaze_report",
        summary: "Emit metrics via `blaze_runtime::telemetry` / `blaze_report`, or keep Prometheus exporter in the host binary.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "pprof",
        rust_ident: "pprof",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze_runtime::telemetry",
        summary: "Replace sampling profiler crate with `blaze_runtime::telemetry`, or keep in perf tooling.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "backtrace",
        rust_ident: "backtrace",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_runtime::telemetry / blaze_report",
        summary: "Structured error provenance replaces ambient `backtrace` captures.",
        path_rewrites: &[],
    },

    // --- Specialized domain / legacy crypto / FFI crates (keep external or isolate behind sans-IO trait) ---
    CrateMapping {
        package: "rsa",
        rust_ident: "rsa",
        disposition: DepDisposition::KeepExternal,
        target: "keep external (protocol crypto: PKCS#1 / Minecraft auth)",
        summary: "RSA public-key crypto has no `runtime` equivalent; keep isolated in a pure crypto leaf crate.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "aes",
        rust_ident: "aes",
        disposition: DepDisposition::KeepExternal,
        target: "keep external (protocol crypto: AES-128)",
        summary: "AES block cipher is pure no_std math; keep isolated in the framing/crypto crate.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "cfb8",
        rust_ident: "cfb8",
        disposition: DepDisposition::KeepExternal,
        target: "keep external (protocol crypto: CFB8 mode)",
        summary: "CFB8 stream cipher mode is pure no_std math; keep isolated in the framing/crypto crate.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "sha1",
        rust_ident: "sha1",
        disposition: DepDisposition::KeepExternal,
        target: "keep external (legacy SHA-1 required by protocol)",
        summary: "SHA-1 is legacy protocol crypto (not shipped in `blaze_digest`); keep or inline ~80 lines of pure `core`.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "md-5",
        rust_ident: "md5",
        disposition: DepDisposition::KeepExternal,
        target: "keep external (legacy MD5 for UUID v3)",
        summary: "MD5 is legacy protocol crypto; keep or inline ~70 lines of pure `core`.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "hmac",
        rust_ident: "hmac",
        disposition: DepDisposition::KeepExternal,
        target: "keep external (or 20-line pure `core` HMAC over `blaze_sha256::Sha256`)",
        summary: "HMAC over SHA-256 is 20 lines in pure `core` or keep `hmac`.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "libloading",
        rust_ident: "libloading",
        disposition: DepDisposition::NeedsDecision,
        target: "blaze_runtime::code::Code (or keep `libloading` in host shell)",
        summary: "Dynamic module loading: migrate to `blaze_runtime::code::Code` capability or keep `libloading` in the host binary.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "libz-ng-sys",
        rust_ident: "libz_ng_sys",
        disposition: DepDisposition::KeepExternal,
        target: "keep external (benchmark comparison dep)",
        summary: "C zlib-ng FFI binding (only in benchmark crates).",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "regex",
        rust_ident: "regex",
        disposition: DepDisposition::NeedsDecision,
        target: "plain string matcher / small Pike VM (0 deps)",
        summary: "Replace literal/simple regexes with `core::str` matching or a small zero-dep Pike VM, or keep `regex`.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "tempfile",
        rust_ident: "tempfile",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_core::sim::Sim (in-memory simulated FS, zero disk temp dirs)",
        summary: "Tests using `tempfile` run cleanly in-memory under `blaze_core::sim::Sim` without touching disk.",
        path_rewrites: &[],
    },
    CrateMapping {
        package: "trybuild",
        rust_ident: "trybuild",
        disposition: DepDisposition::DirectPackage,
        target: "blaze_runtime::test compile_fail / blaze refusals",
        summary: "Compile-fail tests run through blaze's refusal harness instead of spawning cargo via `trybuild`.",
        path_rewrites: &[],
    },
];

/// Look up a third-party crate by Cargo package name or Rust crate ident.
pub fn lookup_crate(name: &str) -> Option<&'static CrateMapping> {
    CRATE_CATALOG.iter().find(|m| m.package == name || m.rust_ident == name)
}

/// `std::` modules that move mechanically to `core::` with zero semantic change.
pub const STD_TO_CORE_MODULES: &[&str] = &[
    "any",
    "arch",
    "array",
    "ascii",
    "cell",
    "char",
    "clone",
    "cmp",
    "convert",
    "default",
    "f32",
    "f64",
    "future",
    "hint",
    "i8",
    "i16",
    "i32",
    "i64",
    "i128",
    "isize",
    "iter",
    "marker",
    "mem",
    "num",
    "ops",
    "option",
    "pin",
    "primitive",
    "ptr",
    "range",
    "result",
    "simd",
    "str",
    "u8",
    "u16",
    "u32",
    "u64",
    "u128",
    "usize",
];

/// Return true if `std::<module>` is pure `core::<module>`.
pub fn is_std_core_module(module: &str) -> bool {
    STD_TO_CORE_MODULES.contains(&module)
}

pub(crate) fn is_std_core_leaf(module: &str, rest: &str) -> bool {
    // Mixed modules also export std/alloc items. Keep module imports and
    // globs intact since their downstream uses are unknown.
    let item = rest.split("::").nth(1);
    match module {
        "borrow" => matches!(item, Some("Borrow" | "BorrowMut")),
        "error" => matches!(item, Some("Error" | "Request" | "request_ref" | "request_value")),
        "slice" => matches!(item, Some(
            "from_ref" | "from_mut" | "from_raw_parts" | "from_raw_parts_mut" | "Iter" | "IterMut"
            | "Chunks" | "ChunksMut" | "ChunksExact" | "ChunksExactMut" | "Windows" | "Split"
            | "SplitMut" | "SplitN" | "SplitNMut" | "SliceIndex" | "TryFromSliceError"
        )),
        "hash" => matches!(item, Some("Hash" | "Hasher" | "BuildHasher" | "BuildHasherDefault")),
        "ffi" => matches!(item, Some(
            "CStr" | "FromBytesWithNulError" | "FromBytesUntilNulError" | "VaList" | "VaListImpl"
            | "c_char" | "c_schar" | "c_uchar" | "c_short" | "c_ushort" | "c_int" | "c_uint"
            | "c_long" | "c_ulong" | "c_longlong" | "c_ulonglong" | "c_float" | "c_double" | "c_void"
        )),
        "fmt" => matches!(item, Some(
            "Arguments" | "Binary" | "Debug" | "DebugList" | "DebugMap" | "DebugSet"
            | "DebugStruct" | "DebugTuple" | "Display" | "Error" | "Formatter" | "LowerExp"
            | "LowerHex" | "Octal" | "Pointer" | "Result" | "UpperExp" | "UpperHex" | "Write"
            | "Alignment" | "write"
        )),
        "task" => matches!(item, Some("Context" | "Poll" | "RawWaker" | "RawWakerVTable" | "Waker" | "ready")),
        _ => is_std_core_module(module),
    }
}

/// Classification of an IO / ambient effect operation detected in Rust source code.
/// Every `EffectKind` corresponds to a suspension point in the sans-IO state-machine compiler
/// AND a concrete `runtime` capability in the thin driver!
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EffectKind {
    ReadFileString,
    ReadFileBytes,
    WriteFile,
    CreateDir,
    RemoveFile,
    RenameFile,
    ReadDir,
    StatFile,
    ReadEnv,
    ReadArgs,
    ReadClock,
    ReadWallClock,
    Sleep,
    NetConnect,
    NetListen,
    NetRead,
    NetWrite,
    HttpGet,
    HttpPost,
    RunProcess,
    SpawnThread,
    WriteOut,
    WriteErr,
    Random,
    AwaitFuture,
}

impl EffectKind {
    /// PascalCase variant stem used in generated `Effect` / `Event` / `State` enums.
    pub const fn variant_stem(self) -> &'static str {
        match self {
            Self::ReadFileString => "ReadFileString",
            Self::ReadFileBytes => "ReadFileBytes",
            Self::WriteFile => "WriteFile",
            Self::CreateDir => "CreateDir",
            Self::RemoveFile => "RemoveFile",
            Self::RenameFile => "RenameFile",
            Self::ReadDir => "ReadDir",
            Self::StatFile => "StatFile",
            Self::ReadEnv => "ReadEnv",
            Self::ReadArgs => "ReadArgs",
            Self::ReadClock => "ReadClock",
            Self::ReadWallClock => "ReadWallClock",
            Self::Sleep => "Sleep",
            Self::NetConnect => "NetConnect",
            Self::NetListen => "NetListen",
            Self::NetRead => "NetRead",
            Self::NetWrite => "NetWrite",
            Self::HttpGet => "HttpGet",
            Self::HttpPost => "HttpPost",
            Self::RunProcess => "RunProcess",
            Self::SpawnThread => "SpawnThread",
            Self::WriteOut => "WriteOut",
            Self::WriteErr => "WriteErr",
            Self::Random => "Random",
            Self::AwaitFuture => "Await",
        }
    }

    /// The `runtime` capability required by a thin driver that executes this effect.
    pub const fn runtime_capability(self) -> &'static str {
        match self {
            Self::ReadFileString | Self::ReadFileBytes | Self::ReadDir | Self::StatFile => {
                "fs: &blaze_runtime::fs::Dir<blaze_runtime::fs::ReadOnly>"
            }
            Self::WriteFile | Self::CreateDir | Self::RemoveFile | Self::RenameFile => {
                "fs: &blaze_runtime::fs::Dir<blaze_runtime::fs::ReadWrite>"
            }
            Self::ReadEnv => "env: &blaze_runtime::env::Env",
            Self::ReadArgs => "args: &blaze_runtime::args::Args",
            Self::ReadClock | Self::ReadWallClock | Self::Sleep => "clock: &blaze_runtime::clock::Clock",
            Self::NetConnect | Self::NetListen | Self::NetRead | Self::NetWrite => "net: &blaze_runtime::net::Net",
            Self::HttpGet | Self::HttpPost => "http: &blaze_runtime::requests::Http",
            Self::RunProcess => "procs: &blaze_runtime::procs::Procs",
            Self::SpawnThread => "scope: &mut blaze_runtime::task::Scope",
            Self::WriteOut => "out: &mut blaze_runtime::out::Out",
            Self::WriteErr => "err: &mut blaze_runtime::out::Out",
            Self::Random => "rng: &mut blaze_runtime::rng::Rng",
            Self::AwaitFuture => "cx: &blaze_runtime::Cx",
        }
    }

    /// Short capability tag name (used for deduplicating driver parameters and reporting).
    pub const fn capability_key(self) -> &'static str {
        match self {
            Self::ReadFileString | Self::ReadFileBytes | Self::ReadDir | Self::StatFile => "fs_ro",
            Self::WriteFile | Self::CreateDir | Self::RemoveFile | Self::RenameFile => "fs_rw",
            Self::ReadEnv => "env",
            Self::ReadArgs => "args",
            Self::ReadClock | Self::ReadWallClock | Self::Sleep => "clock",
            Self::NetConnect | Self::NetListen | Self::NetRead | Self::NetWrite => "net",
            Self::HttpGet | Self::HttpPost => "http",
            Self::RunProcess => "procs",
            Self::SpawnThread => "task",
            Self::WriteOut => "out",
            Self::WriteErr => "err",
            Self::Random => "rng",
            Self::AwaitFuture => "async",
        }
    }

    /// Return type carried back by the corresponding `Event` variant.
    pub const fn event_payload_type(self) -> &'static str {
        match self {
            Self::ReadFileString => "Result<String, String>",
            Self::ReadFileBytes => "Result<Vec<u8>, String>",
            Self::WriteFile | Self::CreateDir | Self::RemoveFile | Self::RenameFile => {
                "Result<(), String>"
            }
            Self::ReadDir => "Result<Vec<String>, String>",
            Self::StatFile => "Result<u64, String>",
            Self::ReadEnv => "Result<String, String>",
            Self::ReadArgs => "Vec<String>",
            Self::ReadClock => "u64",
            Self::ReadWallClock => "u64",
            Self::Sleep => "()",
            Self::NetConnect => "Result<u32, String>",
            Self::NetListen => "Result<u32, String>",
            Self::NetRead => "Result<Vec<u8>, String>",
            Self::NetWrite => "Result<usize, String>",
            Self::HttpGet | Self::HttpPost => "Result<String, String>",
            Self::RunProcess => "Result<(i32, Vec<u8>), String>",
            Self::SpawnThread => "()",
            Self::WriteOut | Self::WriteErr => "()",
            Self::Random => "u64",
            Self::AwaitFuture => "()",
        }
    }

    /// Unwrapped success type (when the call is followed by `?`, `.unwrap()`, or `.expect()`).
    pub const fn ok_payload_type(self) -> &'static str {
        match self {
            Self::ReadFileString | Self::ReadEnv | Self::HttpGet | Self::HttpPost => "String",
            Self::ReadFileBytes | Self::NetRead => "Vec<u8>",
            Self::ReadDir | Self::ReadArgs => "Vec<String>",
            Self::StatFile | Self::ReadClock | Self::ReadWallClock | Self::Random => "u64",
            Self::NetConnect | Self::NetListen => "u32",
            Self::NetWrite => "usize",
            Self::RunProcess => "(i32, Vec<u8>)",
            Self::WriteFile
            | Self::CreateDir
            | Self::RemoveFile
            | Self::RenameFile
            | Self::Sleep
            | Self::SpawnThread
            | Self::WriteOut
            | Self::WriteErr
            | Self::AwaitFuture => "()",
        }
    }
}

/// Match a call path (e.g. `std::fs::read_to_string`, `fs::write`, `Instant::now`, `ureq::post`)
/// to its `EffectKind`, if it performs ambient IO or system authority.
pub fn classify_call_effect(path: &str) -> Option<EffectKind> {
    let p = path.trim();
    // ::fs is an external crate, unlike the common local alias fs.
    let tail = p.strip_prefix("::std::").or_else(|| p.strip_prefix("std::")).unwrap_or(p);
    match tail {
        "fs::read_to_string" => Some(EffectKind::ReadFileString),
        "fs::read" | "fs::File::open" | "File::open" => Some(EffectKind::ReadFileBytes),
        "fs::write" | "fs::File::create" | "File::create" | "fs::copy" => Some(EffectKind::WriteFile),
        "fs::create_dir" | "fs::create_dir_all" => Some(EffectKind::CreateDir),
        "fs::remove_file" | "fs::remove_dir" | "fs::remove_dir_all" => Some(EffectKind::RemoveFile),
        "fs::rename" => Some(EffectKind::RenameFile),
        "fs::read_dir" => Some(EffectKind::ReadDir),
        "fs::metadata" | "fs::symlink_metadata" => Some(EffectKind::StatFile),
        "env::var" | "env::var_os" | "env::vars" | "env::current_dir" => Some(EffectKind::ReadEnv),
        "env::args" | "env::args_os" => Some(EffectKind::ReadArgs),
        "time::Instant::now" | "Instant::now" => Some(EffectKind::ReadClock),
        "time::SystemTime::now" | "SystemTime::now" => Some(EffectKind::ReadWallClock),
        "thread::sleep" | "tokio::time::sleep" => Some(EffectKind::Sleep),
        "net::TcpStream::connect"
        | "TcpStream::connect"
        | "mio::net::TcpStream::connect"
        | "tokio::net::TcpStream::connect" => Some(EffectKind::NetConnect),
        "net::TcpListener::bind"
        | "TcpListener::bind"
        | "mio::net::TcpListener::bind"
        | "tokio::net::TcpListener::bind" => Some(EffectKind::NetListen),
        "ureq::get" | "reqwest::get" => Some(EffectKind::HttpGet),
        "ureq::post" | "ureq::put" | "ureq::delete" => Some(EffectKind::HttpPost),
        "process::Command::new" | "Command::new" => Some(EffectKind::RunProcess),
        "thread::spawn" | "thread::scope" | "tokio::spawn" => Some(EffectKind::SpawnThread),
        "rand::random" | "rand::thread_rng" | "rand::rng" => Some(EffectKind::Random),
        _ => None,
    }
}

/// Match a macro name (e.g. `"println"`, `"eprintln"`) to an `EffectKind`.
pub fn classify_macro_effect(name: &str) -> Option<EffectKind> {
    match name {
        "println" | "print" => Some(EffectKind::WriteOut),
        "eprintln" | "eprint" => Some(EffectKind::WriteErr),
        _ => None,
    }
}

/// Types whose presence as a struct field indicates the struct holds live IO/runtime handles
/// and is a candidate for splitting into a pure sans-IO core + thin runtime driver.
pub fn is_io_handle_type(ty_text: &str) -> bool {
    if !crate::source_fits(ty_text) {
        return false;
    }
    let lex = LexedStr::new(Edition::CURRENT, ty_text);
    (0..lex.len()).any(|index| {
        lex.kind(index) == SyntaxKind::IDENT && matches!(
            lex.text(index),
            "TcpStream" | "TcpListener" | "UdpSocket" | "UnixStream" | "UnixListener"
            | "File" | "BufReader" | "BufWriter" | "Instant" | "SystemTime" | "Poll"
            | "Child" | "JoinHandle" | "Sender" | "Receiver"
        )
    })
}

/// True if `pkg` is a C/C++ binding generator or build-script C/C++ compiler driver that blaze
/// replaces with `blaze::c::import!` / `blaze::cpp::import!` and `[package.metadata.blaze.c]`.
pub fn is_c_interop_crate(pkg: &str) -> bool {
    matches!(
        pkg,
        "bindgen"
            | "cc"
            | "cmake"
            | "cxx"
            | "cxx-build"
            | "autocxx"
            | "autocxx-build"
            | "pkg-config"
            | "clang-sys"
            | "autotools"
            | "meson"
    )
}

/// True if `pkg` is specifically a C++ bridge/binding crate (`cxx`, `autocxx`).
pub fn is_cpp_interop_crate(pkg: &str) -> bool {
    matches!(pkg, "cxx" | "cxx-build" | "autocxx" | "autocxx-build")
}
