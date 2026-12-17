//! Single declarative `#![no_std]` registry mapping third-party crates.io crates to Blaze's
//! audited first-party `bstd::*` batteries (and their underlying standalone `#![no_std]` leaf
//! crates).
//!
//! Used by `blaze::prefer_bstd_battery` (`crates/blaze-lint`) and LLM-first tooling (`blaze-tab`)
//! so humans and agents see one canonical table with zero runtime allocation and O(1)-bucketed
//! O(log N) lookup.
//!
//! Every `bstd_path` and `leaf_crate` listed here is verified against `crates/blaze-std/src/lib.rs`
//! and `crates/blaze-std/Cargo.toml`.

use core::fmt;

/// Domain grouping for an audited `bstd` battery replacement.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BatteryCategory {
    Format,
    Compression,
    Encoding,
    Crypto,
    Search,
    Protocol,
    Concurrency,
    Cli,
    Data,
    Vcs,
}

impl BatteryCategory {
    /// Canonical lowercase category tag for tabular / LLM-facing output (`blaze-tab`).
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            BatteryCategory::Format => "format",
            BatteryCategory::Compression => "compression",
            BatteryCategory::Encoding => "encoding",
            BatteryCategory::Crypto => "crypto",
            BatteryCategory::Search => "search",
            BatteryCategory::Protocol => "protocol",
            BatteryCategory::Concurrency => "concurrency",
            BatteryCategory::Cli => "cli",
            BatteryCategory::Data => "data",
            BatteryCategory::Vcs => "vcs",
        }
    }
}

impl fmt::Display for BatteryCategory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// One mapping from an external crates.io crate identifier to its audited first-party `bstd`
/// battery replacement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BatteryReplacement {
    /// External crates.io Rust identifier (`snake_case` as written in `use foo::` / `extern crate foo`).
    pub external_crate: &'static str,
    /// Audited first-party `bstd` module path (e.g. `"bstd::json"`).
    pub bstd_path: &'static str,
    /// Underlying `#![no_std]` leaf crate when standalone (e.g. `"blaze_json"`, or `"bstd"` if in-crate).
    pub leaf_crate: &'static str,
    pub category: BatteryCategory,
    /// True when usable directly from an existing `std` crate (zero capability threading).
    pub std_drop_in: bool,
    /// Concise security/perf rationale + idiomatic replacement hint for humans & LLMs.
    pub note: &'static str,
}

impl BatteryReplacement {
    /// Writes one compact tab-separated row (`external_crate\tbstd_path\tleaf_crate\tcategory\tstd_drop_in\tnote`)
    /// with zero allocation for `blaze-tab` and LLM-facing registry dumps.
    pub fn format_tab_row(&self, out: &mut impl fmt::Write) -> fmt::Result {
        write!(
            out,
            "{}\t{}\t{}\t{}\t{}\t{}",
            self.external_crate,
            self.bstd_path,
            self.leaf_crate,
            self.category.as_str(),
            if self.std_drop_in { "true" } else { "false" },
            self.note,
        )
    }

    /// Zero-allocation `Display` adapter rendering [`Self::format_tab_row`].
    #[inline]
    pub const fn tab_row(&self) -> TabRow<'_> {
        TabRow(self)
    }
}

/// Header line matching [`BatteryReplacement::format_tab_row`].
pub const TAB_HEADER: &str = "external_crate\tbstd_path\tleaf_crate\tcategory\tstd_drop_in\tnote";

/// Zero-allocation `fmt::Display` wrapper for one [`BatteryReplacement`] tabular row.
#[derive(Clone, Copy, Debug)]
pub struct TabRow<'a>(&'a BatteryReplacement);

impl fmt::Display for TabRow<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.format_tab_row(f)
    }
}

/// Formats one [`BatteryReplacement`] row into any `fmt::Write` sink (convenience free function
/// for `blaze-tab` / CLI dumps).
pub fn format_tab_row(entry: &BatteryReplacement, out: &mut impl fmt::Write) -> fmt::Result {
    entry.format_tab_row(out)
}

/// Canonical registry of third-party crates.io crates covered by audited first-party `bstd::*`
/// batteries, sorted strictly lexicographically by [`BatteryReplacement::external_crate`].
///
/// Kept at `<= 128` entries so `blaze-lint` tracks per-file/per-unit deduplication in one
/// stack-allocated `u128` bitset with zero heap allocation.
pub const BATTERY_REPLACEMENTS: &[BatteryReplacement] = &[
    BatteryReplacement {
        external_crate: "ahash",
        bstd_path: "bstd::hash",
        leaf_crate: "blaze_hash",
        category: BatteryCategory::Data,
        std_drop_in: true,
        note: "use `bstd::hash::FixedState` for deterministic hashing or a caller-seeded `bstd::hash::SipKey` for untrusted keys",
    },
    BatteryReplacement {
        external_crate: "aho_corasick",
        bstd_path: "bstd::automaton",
        leaf_crate: "bstd",
        category: BatteryCategory::Search,
        std_drop_in: true,
        note: "use `bstd::automaton::compile_token_dfa` / `ByteDfa` for zero-alloc L1-resident multi-pattern automata",
    },
    BatteryReplacement {
        external_crate: "arrow_ipc",
        bstd_path: "bstd::arrow",
        leaf_crate: "blaze_arrow_ipc",
        category: BatteryCategory::Data,
        std_drop_in: true,
        note: "use `bstd::arrow` for zero-dependency `#![no_std]` Apache Arrow IPC stream and file reading/writing",
    },
    BatteryReplacement {
        external_crate: "base32",
        bstd_path: "bstd::base32",
        leaf_crate: "bstd",
        category: BatteryCategory::Encoding,
        std_drop_in: true,
        note: "use `bstd::base32` for strict RFC 4648 and Crockford Base32 encoding/decoding with zero unsafe",
    },
    BatteryReplacement {
        external_crate: "base64",
        bstd_path: "bstd::base64",
        leaf_crate: "blaze_base64",
        category: BatteryCategory::Encoding,
        std_drop_in: true,
        note: "use `bstd::base64` (`STANDARD`, `URL_SAFE`) for canonical RFC 4648 Base64 with explicit padding",
    },
    BatteryReplacement {
        external_crate: "bitflags",
        bstd_path: "bstd::bitflags",
        leaf_crate: "blaze_bitflags",
        category: BatteryCategory::Data,
        std_drop_in: true,
        note: "use `bstd::bitflags` for zero-dependency `#![no_std]` typed bitflag sets and the `Flags` trait",
    },
    BatteryReplacement {
        external_crate: "blake3",
        bstd_path: "bstd::digest",
        leaf_crate: "blaze_ids",
        category: BatteryCategory::Crypto,
        std_drop_in: true,
        note: "use `bstd::digest::{blake3, Blake3, BLAKE3_LEN}` for audited `#![no_std]` BLAKE3 hashing",
    },
    BatteryReplacement {
        external_crate: "bytemuck",
        bstd_path: "bstd::pod",
        leaf_crate: "blaze_own",
        category: BatteryCategory::Data,
        std_drop_in: true,
        note: "use `bstd::pod` (`Pod`, `Zeroable`, `CheckedBitPattern`, `from_bytes`, `cast_slice`) for checked zero-copy byte casts",
    },
    BatteryReplacement {
        external_crate: "bzip2",
        bstd_path: "bstd::bzip2",
        leaf_crate: "blaze_bzip2",
        category: BatteryCategory::Compression,
        std_drop_in: true,
        note: "use `bstd::bzip2` for bounded, pure-Rust sans-IO bzip2 decompression (decode-only, zero C FFI)",
    },
    BatteryReplacement {
        external_crate: "chacha20poly1305",
        bstd_path: "bstd::crypto",
        leaf_crate: "bstd",
        category: BatteryCategory::Crypto,
        std_drop_in: true,
        note: "use `bstd::crypto::{ChaCha20Poly1305, XChaCha20Poly1305}` for audited RFC 8439 AEAD encryption",
    },
    BatteryReplacement {
        external_crate: "ciborium",
        bstd_path: "bstd::cbor",
        leaf_crate: "blaze_cbor",
        category: BatteryCategory::Format,
        std_drop_in: true,
        note: "use `bstd::cbor` for deterministic RFC 8949 §4.2.1 CBOR with bounded streaming encode/decode",
    },
    BatteryReplacement {
        external_crate: "clap",
        bstd_path: "bstd::cli",
        leaf_crate: "bstd",
        category: BatteryCategory::Cli,
        std_drop_in: true,
        note: "use `bstd::cli` (`CommandSpec`) for `#![no_std]` declarative CLI parsing with zero proc-macro build cost",
    },
    BatteryReplacement {
        external_crate: "cookie",
        bstd_path: "bstd::cookie",
        leaf_crate: "bstd",
        category: BatteryCategory::Protocol,
        std_drop_in: true,
        note: "use `bstd::cookie` for strict RFC 6265 `Cookie` and `Set-Cookie` parsing, validation, and formatting",
    },
    BatteryReplacement {
        external_crate: "crc32c",
        bstd_path: "bstd::digest",
        leaf_crate: "blaze_ids",
        category: BatteryCategory::Data,
        std_drop_in: true,
        note: "use `bstd::digest::{crc32c, crc32c_extend}` for hardware-accelerated Castagnoli CRC-32C",
    },
    BatteryReplacement {
        external_crate: "crc32fast",
        bstd_path: "bstd::digest",
        leaf_crate: "blaze_deflate",
        category: BatteryCategory::Data,
        std_drop_in: true,
        note: "use `bstd::digest::Crc32` (and `Adler32`) for audited zero-alloc IEEE CRC-32 checksums",
    },
    BatteryReplacement {
        external_crate: "cron",
        bstd_path: "bstd::cron",
        leaf_crate: "bstd",
        category: BatteryCategory::Data,
        std_drop_in: true,
        note: "use `bstd::cron::Schedule` for bounded 5-field cron schedule parsing and next-occurrence iteration",
    },
    BatteryReplacement {
        external_crate: "csv",
        bstd_path: "bstd::csv",
        leaf_crate: "bstd",
        category: BatteryCategory::Format,
        std_drop_in: true,
        note: "use `bstd::csv` for strict, bounded RFC 4180 CSV/TSV parsing and writing with explicit limits",
    },
    BatteryReplacement {
        external_crate: "data_encoding",
        bstd_path: "bstd::base64",
        leaf_crate: "bstd",
        category: BatteryCategory::Encoding,
        std_drop_in: true,
        note: "use `bstd::base64`, `bstd::base32`, and `bstd::hex` for canonical RFC 4648 codecs with zero unsafe",
    },
    BatteryReplacement {
        external_crate: "dissimilar",
        bstd_path: "bstd::diff",
        leaf_crate: "bstd",
        category: BatteryCategory::Data,
        std_drop_in: true,
        note: "use `bstd::diff` for Myers O(ND) linear-space and Patience diffing, unified patches, and similarity",
    },
    BatteryReplacement {
        external_crate: "dotenv",
        bstd_path: "bstd::dotenv",
        leaf_crate: "bstd",
        category: BatteryCategory::Format,
        std_drop_in: true,
        note: "use `bstd::dotenv` for strict, bounded, sans-IO `.env` parsing without ambient process mutation",
    },
    BatteryReplacement {
        external_crate: "dotenvy",
        bstd_path: "bstd::dotenv",
        leaf_crate: "bstd",
        category: BatteryCategory::Format,
        std_drop_in: true,
        note: "use `bstd::dotenv` for strict, bounded, sans-IO `.env` parsing without ambient process mutation",
    },
    BatteryReplacement {
        external_crate: "ed25519_dalek",
        bstd_path: "bstd::crypto::ed25519",
        leaf_crate: "blaze_ed25519",
        category: BatteryCategory::Crypto,
        std_drop_in: true,
        note: "use `bstd::crypto::ed25519` for strict RFC 8032 Ed25519 signing and verification with zero third-party deps",
    },
    BatteryReplacement {
        external_crate: "flate2",
        bstd_path: "bstd::compress",
        leaf_crate: "blaze_deflate",
        category: BatteryCategory::Compression,
        std_drop_in: true,
        note: "use `bstd::compress` for pure-Rust bounded DEFLATE (RFC 1951), zlib (RFC 1950), and gzip (RFC 1952)",
    },
    BatteryReplacement {
        external_crate: "form_urlencoded",
        bstd_path: "bstd::query",
        leaf_crate: "bstd",
        category: BatteryCategory::Encoding,
        std_drop_in: true,
        note: "use `bstd::query` for WHATWG `application/x-www-form-urlencoded` and multipart form codecs",
    },
    BatteryReplacement {
        external_crate: "fxhash",
        bstd_path: "bstd::hash",
        leaf_crate: "blaze_hash",
        category: BatteryCategory::Data,
        std_drop_in: true,
        note: "use `bstd::hash::FixedState` (foldhash) for fast deterministic non-cryptographic hashing",
    },
    BatteryReplacement {
        external_crate: "git2",
        bstd_path: "bstd::git",
        leaf_crate: "blaze_git",
        category: BatteryCategory::Vcs,
        std_drop_in: false,
        note: "use `bstd::git` (feature `git`) or sans-IO `blaze_git` for pure-Rust Git status/index inspection with zero libgit2 C FFI",
    },
    BatteryReplacement {
        external_crate: "gix",
        bstd_path: "bstd::git",
        leaf_crate: "blaze_git",
        category: BatteryCategory::Vcs,
        std_drop_in: false,
        note: "use `bstd::git` (feature `git`) or sans-IO `blaze_git` for bounded pure-Rust Git status/index traversal",
    },
    BatteryReplacement {
        external_crate: "glob",
        bstd_path: "bstd::glob",
        leaf_crate: "blaze_glob",
        category: BatteryCategory::Search,
        std_drop_in: true,
        note: "use `bstd::glob::Pattern` for bounded `#![no_std]` shell glob matching with zero ReDoS",
    },
    BatteryReplacement {
        external_crate: "globset",
        bstd_path: "bstd::glob",
        leaf_crate: "bstd",
        category: BatteryCategory::Search,
        std_drop_in: true,
        note: "use `bstd::glob::GlobSet` for bounded multi-pattern glob matching with zero regex bloat",
    },
    BatteryReplacement {
        external_crate: "h2",
        bstd_path: "bstd::h2",
        leaf_crate: "blaze_h2",
        category: BatteryCategory::Protocol,
        std_drop_in: true,
        note: "use `bstd::h2` for sans-IO RFC 9113 HTTP/2 framing and RFC 7541 HPACK header compression",
    },
    BatteryReplacement {
        external_crate: "hex",
        bstd_path: "bstd::hex",
        leaf_crate: "blaze_hex",
        category: BatteryCategory::Encoding,
        std_drop_in: true,
        note: "use `bstd::hex` for strict RFC 4648 §8 hex encoding and decoding with zero unsafe",
    },
    BatteryReplacement {
        external_crate: "hkdf",
        bstd_path: "bstd::crypto",
        leaf_crate: "bstd",
        category: BatteryCategory::Crypto,
        std_drop_in: true,
        note: "use `bstd::crypto::{HkdfSha256, hkdf_sha256}` for audited RFC 5869 HKDF-SHA256 key derivation",
    },
    BatteryReplacement {
        external_crate: "hmac",
        bstd_path: "bstd::digest",
        leaf_crate: "bstd",
        category: BatteryCategory::Crypto,
        std_drop_in: true,
        note: "use `bstd::digest::{HmacSha256, hmac_sha256, ct_eq}` for zero-alloc RFC 2104 HMAC-SHA256",
    },
    BatteryReplacement {
        external_crate: "html5ever",
        bstd_path: "bstd::html",
        leaf_crate: "bstd",
        category: BatteryCategory::Format,
        std_drop_in: true,
        note: "use `bstd::html` for bounded streaming HTML tokenization, entity codecs, tag stripping, and allowlist XSS sanitization",
    },
    BatteryReplacement {
        external_crate: "httparse",
        bstd_path: "bstd::http::h1",
        leaf_crate: "blaze_h1",
        category: BatteryCategory::Protocol,
        std_drop_in: true,
        note: "use `bstd::http::h1` (feature `net`) or leaf `blaze_h1` for strict bounded sans-IO HTTP/1.1 parsing",
    },
    BatteryReplacement {
        external_crate: "indexmap",
        bstd_path: "bstd::cap",
        leaf_crate: "blaze_hash",
        category: BatteryCategory::Data,
        std_drop_in: false,
        note: "use `bstd::cap::{OrderMap, OrderSet}` with `using alloc: Alloc<'_>` for insertion-ordered maps and sets",
    },
    BatteryReplacement {
        external_crate: "ipnet",
        bstd_path: "bstd::cidr",
        leaf_crate: "bstd",
        category: BatteryCategory::Protocol,
        std_drop_in: true,
        note: "use `bstd::cidr` (`IpNet`, `Ipv4Net`, `Ipv6Net`, `PrefixMap`, SSRF routability checks) for `#![no_std]` CIDR arithmetic",
    },
    BatteryReplacement {
        external_crate: "jsonwebtoken",
        bstd_path: "bstd::jwt",
        leaf_crate: "bstd",
        category: BatteryCategory::Crypto,
        std_drop_in: true,
        note: "use `bstd::jwt` for RFC 7519/7515 JWT/JWS (`HS256`, `EdDSA`) with explicit clock and strict algorithm enforcement",
    },
    BatteryReplacement {
        external_crate: "lz4",
        bstd_path: "bstd::lz4",
        leaf_crate: "bstd",
        category: BatteryCategory::Compression,
        std_drop_in: true,
        note: "use `bstd::lz4` for pure-Rust bounded LZ4 block and Frame v1.6.4 compression with zero C FFI",
    },
    BatteryReplacement {
        external_crate: "lz4_flex",
        bstd_path: "bstd::lz4",
        leaf_crate: "bstd",
        category: BatteryCategory::Compression,
        std_drop_in: true,
        note: "use `bstd::lz4` for bounded `#![no_std]` LZ4 raw block and Frame v1.6.4 compression with XXH32 checksums",
    },
    BatteryReplacement {
        external_crate: "matchit",
        bstd_path: "bstd::router",
        leaf_crate: "bstd",
        category: BatteryCategory::Protocol,
        std_drop_in: true,
        note: "use `bstd::router` for fast sans-IO HTTP URL routing with static/param/wildcard priority and 404/405 handling",
    },
    BatteryReplacement {
        external_crate: "memchr",
        bstd_path: "bstd::search",
        leaf_crate: "blaze_memchr",
        category: BatteryCategory::Search,
        std_drop_in: true,
        note: "use `bstd::search` (`memchr`, `memchr2`, `memchr3`, `memrchr`, `memmem::Finder`) for SIMD/SWAR byte search",
    },
    BatteryReplacement {
        external_crate: "miniz_oxide",
        bstd_path: "bstd::compress",
        leaf_crate: "blaze_deflate",
        category: BatteryCategory::Compression,
        std_drop_in: true,
        note: "use `bstd::compress` for bounded streaming DEFLATE, zlib, and gzip with explicit output limits",
    },
    BatteryReplacement {
        external_crate: "parking_lot",
        bstd_path: "bstd::sync",
        leaf_crate: "bstd",
        category: BatteryCategory::Concurrency,
        std_drop_in: false,
        note: "use `bstd::sync::{Lock, RwLock, RankedLock, Swap, Flight}` for named, ranked, deadline-bounded synchronization",
    },
    BatteryReplacement {
        external_crate: "pbkdf2",
        bstd_path: "bstd::crypto",
        leaf_crate: "bstd",
        category: BatteryCategory::Crypto,
        std_drop_in: true,
        note: "use `bstd::crypto::pbkdf2_hmac_sha256` for audited RFC 2898 PBKDF2-HMAC-SHA256 key derivation",
    },
    BatteryReplacement {
        external_crate: "pem",
        bstd_path: "bstd::pem",
        leaf_crate: "bstd",
        category: BatteryCategory::Encoding,
        std_drop_in: true,
        note: "use `bstd::pem` for strict RFC 7468 PEM armor parsing and encoding with zero unsafe",
    },
    BatteryReplacement {
        external_crate: "percent_encoding",
        bstd_path: "bstd::query",
        leaf_crate: "bstd",
        category: BatteryCategory::Encoding,
        std_drop_in: true,
        note: "use `bstd::query` for strict RFC 3986 percent-encoding and decoding",
    },
    BatteryReplacement {
        external_crate: "pulldown_cmark",
        bstd_path: "bstd::markdown",
        leaf_crate: "bstd",
        category: BatteryCategory::Format,
        std_drop_in: true,
        note: "use `bstd::markdown` for bounded, non-recursive CommonMark + GFM parsing with HTML and ANSI renderers",
    },
    BatteryReplacement {
        external_crate: "quick_xml",
        bstd_path: "bstd::xml",
        leaf_crate: "bstd",
        category: BatteryCategory::Format,
        std_drop_in: true,
        note: "use `bstd::xml` for bounded, iterative, XXE-proof XML 1.0 pull parsing and canonical writing",
    },
    BatteryReplacement {
        external_crate: "rayon",
        bstd_path: "bstd::par",
        leaf_crate: "bstd",
        category: BatteryCategory::Concurrency,
        std_drop_in: false,
        note: "use `bstd::par::{for_each, map_into, reduce}` for deterministic chunked data parallelism over `Cx`/`Scope`",
    },
    BatteryReplacement {
        external_crate: "regex",
        bstd_path: "bstd::regex",
        leaf_crate: "blaze_regex",
        category: BatteryCategory::Search,
        std_drop_in: true,
        note: "use `bstd::regex` for linear-time Thompson NFA/PikeVM regex matching with bounded step budgets",
    },
    BatteryReplacement {
        external_crate: "roxmltree",
        bstd_path: "bstd::xml",
        leaf_crate: "bstd",
        category: BatteryCategory::Format,
        std_drop_in: true,
        note: "use `bstd::xml` for bounded, iterative, XXE-proof XML 1.0 pull parsing",
    },
    BatteryReplacement {
        external_crate: "rustc_hash",
        bstd_path: "bstd::hash",
        leaf_crate: "blaze_hash",
        category: BatteryCategory::Data,
        std_drop_in: true,
        note: "use `bstd::hash::FixedState` (foldhash) for higher-quality fast deterministic hashing",
    },
    BatteryReplacement {
        external_crate: "semver",
        bstd_path: "bstd::semver",
        leaf_crate: "blaze_semver",
        category: BatteryCategory::Data,
        std_drop_in: true,
        note: "use `bstd::semver` for `#![no_std]` SemVer 2.0.0 version parsing and Cargo requirement matching",
    },
    BatteryReplacement {
        external_crate: "serde_cbor",
        bstd_path: "bstd::cbor",
        leaf_crate: "blaze_cbor",
        category: BatteryCategory::Format,
        std_drop_in: true,
        note: "use `bstd::cbor` to replace unmaintained `serde_cbor` with deterministic RFC 8949 §4.2.1 CBOR",
    },
    BatteryReplacement {
        external_crate: "serde_json",
        bstd_path: "bstd::json",
        leaf_crate: "blaze_json",
        category: BatteryCategory::Format,
        std_drop_in: true,
        note: "use `bstd::json` for strict RFC 8259 streaming JSON pull reader/writer and `bstd::data::Value` codec",
    },
    BatteryReplacement {
        external_crate: "serde_yaml",
        bstd_path: "bstd::yaml",
        leaf_crate: "bstd",
        category: BatteryCategory::Format,
        std_drop_in: true,
        note: "use `bstd::yaml` to replace deprecated `serde_yaml` with bounded, non-recursive YAML 1.2 Core Schema",
    },
    BatteryReplacement {
        external_crate: "serde_yml",
        bstd_path: "bstd::yaml",
        leaf_crate: "bstd",
        category: BatteryCategory::Format,
        std_drop_in: true,
        note: "use `bstd::yaml` for strict, bounded, non-recursive YAML 1.2 Core Schema parsing and emission",
    },
    BatteryReplacement {
        external_crate: "sha2",
        bstd_path: "bstd::digest",
        leaf_crate: "blaze_sha256",
        category: BatteryCategory::Crypto,
        std_drop_in: true,
        note: "use `bstd::digest::{Sha256, sha256, sha512}` for audited `#![no_std]` SHA-256 and SHA-512",
    },
    BatteryReplacement {
        external_crate: "sha3",
        bstd_path: "bstd::digest",
        leaf_crate: "blaze_pqc",
        category: BatteryCategory::Crypto,
        std_drop_in: true,
        note: "use `bstd::digest::{Sha3_256, Sha3_512, Shake128, Shake256}` for FIPS 202 SHA-3 and SHAKE XOFs",
    },
    BatteryReplacement {
        external_crate: "simd_json",
        bstd_path: "bstd::json",
        leaf_crate: "blaze_json",
        category: BatteryCategory::Format,
        std_drop_in: true,
        note: "use `bstd::json` for strict zero-unsafe RFC 8259 JSON parsing without SIMD UB surface",
    },
    BatteryReplacement {
        external_crate: "similar",
        bstd_path: "bstd::diff",
        leaf_crate: "bstd",
        category: BatteryCategory::Data,
        std_drop_in: true,
        note: "use `bstd::diff` for Myers O(ND) linear-space and Patience diffing, unified patches, and ANSI highlighting",
    },
    BatteryReplacement {
        external_crate: "smallvec",
        bstd_path: "bstd::vec",
        leaf_crate: "blaze_kit",
        category: BatteryCategory::Data,
        std_drop_in: true,
        note: "use `bstd::vec::FixedVec` for a fixed inline bound or `bstd::vec::InlineVec` to spill into a caller-provided allocator",
    },
    BatteryReplacement {
        external_crate: "snap",
        bstd_path: "bstd::snappy",
        leaf_crate: "bstd",
        category: BatteryCategory::Compression,
        std_drop_in: true,
        note: "use `bstd::snappy` for bounded Google Snappy raw block and framing format compression",
    },
    BatteryReplacement {
        external_crate: "tar",
        bstd_path: "bstd::tar",
        leaf_crate: "blaze_tar",
        category: BatteryCategory::Compression,
        std_drop_in: true,
        note: "use `bstd::tar` for deterministic ustar writing and traversal-safe sans-IO tar reading",
    },
    BatteryReplacement {
        external_crate: "toml",
        bstd_path: "bstd::toml",
        leaf_crate: "blaze_toml",
        category: BatteryCategory::Format,
        std_drop_in: true,
        note: "use `bstd::toml` for strict TOML 1.0 parsing, writing, and lossless format-preserving editing",
    },
    BatteryReplacement {
        external_crate: "totp_lite",
        bstd_path: "bstd::otp",
        leaf_crate: "bstd",
        category: BatteryCategory::Crypto,
        std_drop_in: true,
        note: "use `bstd::otp::{hotp, totp, verify_totp}` for RFC 4226/6238 HOTP/TOTP with explicit timestamps",
    },
    BatteryReplacement {
        external_crate: "totp_rs",
        bstd_path: "bstd::otp",
        leaf_crate: "bstd",
        category: BatteryCategory::Crypto,
        std_drop_in: true,
        note: "use `bstd::otp::{hotp, totp, verify_totp, format_otpauth_uri_in}` for audited RFC 4226/6238 OTP",
    },
    BatteryReplacement {
        external_crate: "tungstenite",
        bstd_path: "bstd::ws",
        leaf_crate: "bstd",
        category: BatteryCategory::Protocol,
        std_drop_in: true,
        note: "use `bstd::ws` for sans-IO RFC 6455 WebSocket handshake (`accept_key`) and bounded framing",
    },
    BatteryReplacement {
        external_crate: "twox_hash",
        bstd_path: "bstd::digest",
        leaf_crate: "blaze_zstd",
        category: BatteryCategory::Data,
        std_drop_in: true,
        note: "use `bstd::digest::{Xxh32, xxh32, Xxh64, xxh64}` for `#![no_std]` XXH32 and XXH64 hashing",
    },
    BatteryReplacement {
        external_crate: "unicode_segmentation",
        bstd_path: "bstd::unicode",
        leaf_crate: "blaze_unicode",
        category: BatteryCategory::Encoding,
        std_drop_in: true,
        note: "use `bstd::unicode::graphemes` for UCD Unicode grapheme cluster segmentation with zero third-party deps",
    },
    BatteryReplacement {
        external_crate: "unicode_width",
        bstd_path: "bstd::unicode",
        leaf_crate: "blaze_unicode",
        category: BatteryCategory::Encoding,
        std_drop_in: true,
        note: "use `bstd::unicode::{char_width, str_width}` for official UCD East Asian display widths",
    },
    BatteryReplacement {
        external_crate: "url",
        bstd_path: "bstd::url",
        leaf_crate: "blaze_url",
        category: BatteryCategory::Protocol,
        std_drop_in: true,
        note: "use `bstd::url::{Url, Origin, Scheme}` for strict `#![no_std]` URL parsing and origin typing",
    },
    BatteryReplacement {
        external_crate: "uuid",
        bstd_path: "bstd::uuid",
        leaf_crate: "bstd",
        category: BatteryCategory::Data,
        std_drop_in: true,
        note: "use `bstd::uuid` for RFC 9562 UUIDs (v4/v7/v8) with explicit RNG and clock (zero ambient state)",
    },
    BatteryReplacement {
        external_crate: "x25519_dalek",
        bstd_path: "bstd::crypto",
        leaf_crate: "blaze_pqc",
        category: BatteryCategory::Crypto,
        std_drop_in: true,
        note: "use `bstd::crypto` X25519 key agreement (`blaze_pqc::x25519`) with zero third-party crypto deps",
    },
    BatteryReplacement {
        external_crate: "xxhash_rust",
        bstd_path: "bstd::digest",
        leaf_crate: "blaze_zstd",
        category: BatteryCategory::Data,
        std_drop_in: true,
        note: "use `bstd::digest::{Xxh32, xxh32, Xxh64, xxh64}` for audited `#![no_std]` XXH32/XXH64 hashing",
    },
    BatteryReplacement {
        external_crate: "zip",
        bstd_path: "bstd::zip",
        leaf_crate: "bstd",
        category: BatteryCategory::Compression,
        std_drop_in: true,
        note: "use `bstd::zip` for bounded, traversal-safe Store/Deflate ZIP archive reading and writing",
    },
    BatteryReplacement {
        external_crate: "zstd",
        bstd_path: "bstd::zstd",
        leaf_crate: "blaze_zstd",
        category: BatteryCategory::Compression,
        std_drop_in: true,
        note: "use `bstd::zstd` for pure-Rust `#![no_std]` RFC 8878 Zstandard compression with zero C FFI",
    },
];

/// Compile-time byte-slice lexicographical `<` comparison (for `const` sortedness checks).
const fn bytes_lt(a: &[u8], b: &[u8]) -> bool {
    let min = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i = 0;
    while i < min {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        i += 1;
    }
    a.len() < b.len()
}

/// Compile-time prefix check for `"bstd::"`.
const fn starts_with_bstd(s: &str) -> bool {
    let b = s.as_bytes();
    b.len() > 6
        && b[0] == b'b'
        && b[1] == b's'
        && b[2] == b't'
        && b[3] == b'd'
        && b[4] == b':'
        && b[5] == b':'
}

/// Number of entries in [`BATTERY_REPLACEMENTS`].
const LEN: usize = BATTERY_REPLACEMENTS.len();

// Compile-time invariants enforced on every build.
const _: () = {
    assert!(LEN > 0, "BATTERY_REPLACEMENTS must not be empty");
    assert!(
        LEN <= 128,
        "BATTERY_REPLACEMENTS must fit in a u128 per-unit dedup mask"
    );
    let mut i = 0;
    while i < LEN {
        let entry = &BATTERY_REPLACEMENTS[i];
        let ext = entry.external_crate.as_bytes();
        assert!(!ext.is_empty(), "external_crate must not be empty");
        assert!(ext[0] >= b'a' && ext[0] <= b'z', "external_crate must start with ASCII lowercase");
        assert!(starts_with_bstd(entry.bstd_path), "bstd_path must start with `bstd::`");
        assert!(!entry.leaf_crate.is_empty(), "leaf_crate must not be empty");
        assert!(!entry.note.is_empty(), "note must not be empty");
        if i > 0 {
            assert!(
                bytes_lt(BATTERY_REPLACEMENTS[i - 1].external_crate.as_bytes(), ext),
                "BATTERY_REPLACEMENTS must be strictly sorted and deduplicated by external_crate"
            );
        }
        i += 1;
    }
};

/// Minimum byte length of any `external_crate` in [`BATTERY_REPLACEMENTS`].
const MIN_CRATE_LEN: usize = {
    let mut min = usize::MAX;
    let mut i = 0;
    while i < LEN {
        let len = BATTERY_REPLACEMENTS[i].external_crate.len();
        if len < min {
            min = len;
        }
        i += 1;
    }
    min
};

/// Maximum byte length of any `external_crate` in [`BATTERY_REPLACEMENTS`].
const MAX_CRATE_LEN: usize = {
    let mut max = 0;
    let mut i = 0;
    while i < LEN {
        let len = BATTERY_REPLACEMENTS[i].external_crate.len();
        if len > max {
            max = len;
        }
        i += 1;
    }
    max
};

/// Per-first-letter `[start, end)` ranges into [`BATTERY_REPLACEMENTS`] for O(1) rejection of
/// empty buckets and tiny ~2-5 element binary searches on the hot lex/lint path.
const FIRST_LETTER_RANGES: [(u8, u8); 26] = {
    let mut ranges = [(0u8, 0u8); 26];
    let mut i = 0usize;
    while i < LEN {
        let b = BATTERY_REPLACEMENTS[i].external_crate.as_bytes()[0];
        let bucket = super::index_from_le_bytes([b - b'a']);
        if ranges[bucket].0 == ranges[bucket].1 {
            ranges[bucket] = (i.to_le_bytes()[0], (i + 1).to_le_bytes()[0]);
        } else {
            ranges[bucket].1 = (i + 1).to_le_bytes()[0];
        }
        i += 1;
    }
    ranges
};

/// Looks up `external_crate` in [`BATTERY_REPLACEMENTS`], returning its dense index (`0..len`).
///
/// Zero allocation: rejects out-of-range lengths and non-lowercase identifiers in 2 branches,
/// then binary-searches only the first-letter slice of [`BATTERY_REPLACEMENTS`].
#[inline]
pub fn lookup_external_crate_index(external_crate: &str) -> Option<usize> {
    let bytes = external_crate.as_bytes();
    let len = bytes.len();
    if len < MIN_CRATE_LEN || len > MAX_CRATE_LEN {
        return None;
    }
    let &first = bytes.first()?;
    if !first.is_ascii_lowercase() {
        return None;
    }
    let &(start, end) = FIRST_LETTER_RANGES.get(usize::from(first - b'a'))?;
    if start == end {
        return None;
    }
    let start = usize::from(start);
    let end = usize::from(end);
    let bucket = BATTERY_REPLACEMENTS.get(start..end)?;
    match bucket.binary_search_by_key(&external_crate, |entry| entry.external_crate) {
        Ok(offset) => Some(start + offset),
        Err(_) => None,
    }
}

/// Looks up `external_crate` in [`BATTERY_REPLACEMENTS`] in O(log N) with zero runtime allocation.
#[inline]
pub fn lookup_external_crate(external_crate: &str) -> Option<&'static BatteryReplacement> {
    BATTERY_REPLACEMENTS.get(lookup_external_crate_index(external_crate)?)
}

#[cfg(test)]
mod tests {
    use alloc::string::String;
    use core::fmt::Write;

    use super::{
        BATTERY_REPLACEMENTS, BatteryCategory, format_tab_row, lookup_external_crate,
        lookup_external_crate_index,
    };

    #[test]
    fn registry_is_strictly_sorted_unique_and_well_formed() {
        assert!(!BATTERY_REPLACEMENTS.is_empty());
        assert!(BATTERY_REPLACEMENTS.len() <= 128);
        for pair in BATTERY_REPLACEMENTS.windows(2) {
            assert!(
                pair[0].external_crate < pair[1].external_crate,
                "registry out of order or duplicate: `{}` >= `{}`",
                pair[0].external_crate,
                pair[1].external_crate
            );
        }
        for (idx, entry) in BATTERY_REPLACEMENTS.iter().enumerate() {
            assert!(
                entry
                    .external_crate
                    .bytes()
                    .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_'),
                "non-snake_case external_crate: `{}`",
                entry.external_crate
            );
            assert!(entry.bstd_path.starts_with("bstd::"), "bad bstd_path: {}", entry.bstd_path);
            assert!(!entry.leaf_crate.is_empty());
            assert!(!entry.note.is_empty());
            assert_eq!(lookup_external_crate_index(entry.external_crate), Some(idx));
            assert_eq!(lookup_external_crate(entry.external_crate), Some(entry));
        }
    }

    #[test]
    fn ordered_collections_require_allocator_capability() -> Result<(), &'static str> {
        let ordered = lookup_external_crate("indexmap").ok_or("indexmap missing")?;
        assert_eq!(ordered.bstd_path, "bstd::cap");
        assert_eq!(ordered.leaf_crate, "blaze_hash");
        assert!(!ordered.std_drop_in);
        assert!(ordered.note.contains("using alloc"));
        Ok(())
    }

    #[test]
    fn non_battery_names_return_none() {
        for miss in [
            "",
            "a",
            "std",
            "core",
            "alloc",
            "bstd",
            "crate",
            "self",
            "super",
            "tokio",
            "serde",
            "anyhow",
            "thiserror",
            "SERDE_JSON",
            "Serde_json",
            "blaze_json",
            "serde-json",
            "zzzz_nonexistent_crate_name",
        ] {
            assert_eq!(lookup_external_crate(miss), None, "unexpected hit for `{miss}`");
            assert_eq!(lookup_external_crate_index(miss), None, "unexpected index hit for `{miss}`");
        }
    }

    #[test]
    fn category_as_str_and_tab_row_formatting() -> Result<(), &'static str> {
        assert_eq!(BatteryCategory::Format.as_str(), "format");
        assert_eq!(BatteryCategory::Compression.as_str(), "compression");
        assert_eq!(BatteryCategory::Encoding.as_str(), "encoding");
        assert_eq!(BatteryCategory::Crypto.as_str(), "crypto");
        assert_eq!(BatteryCategory::Search.as_str(), "search");
        assert_eq!(BatteryCategory::Protocol.as_str(), "protocol");
        assert_eq!(BatteryCategory::Concurrency.as_str(), "concurrency");
        assert_eq!(BatteryCategory::Cli.as_str(), "cli");
        assert_eq!(BatteryCategory::Data.as_str(), "data");
        assert_eq!(BatteryCategory::Vcs.as_str(), "vcs");

        let json = lookup_external_crate("serde_json").ok_or("serde_json missing")?;
        assert_eq!(json.bstd_path, "bstd::json");
        assert_eq!(json.leaf_crate, "blaze_json");
        assert!(json.std_drop_in);

        let mut row = String::new();
        assert_eq!(format_tab_row(json, &mut row), Ok(()));
        let mut cols = row.split('\t');
        for expected in ["serde_json", "bstd::json", "blaze_json", "format", "true"] {
            assert_eq!(cols.next(), Some(expected));
        }
        assert!(cols.next().is_some_and(|note| note.contains("bstd::json")));
        assert_eq!(cols.next(), None);

        let mut via_display = String::new();
        assert_eq!(write!(&mut via_display, "{}", json.tab_row()), Ok(()));
        assert_eq!(via_display, row);
        Ok(())
    }
}
