---
status: plan
summary: "One core, dual front door (the Bun arc for Rust): one #![no_std] zero-third-party-dep battery core shared by ordinary Rust editions (std) and edition blaze-2026.11 (bstd), thin bstd::bridge adapters (StdHeap), a single declarative battery registry driving blaze::prefer_bstd_battery and LLM-first diagnostics, and a 4-stage progressive migration ladder."
date: 2026-12-03
phase: partial
built: [crates/blaze-std, crates/blaze-unit-graph/src/implicit.rs, crates/edition/src/lib.rs, crates/blaze-lint, crates/blaze-lint-defs/src/ready.rs, crates/blaze-lint-defs/src/batteries.rs, crates/blaze-lint/src/rules/prefer_bstd_battery.rs, tools/std-map.json, crates/blaze-bstd-convert, crates/blaze-codemod]
unbuilt: [crates/blaze-std/src/bridge]
---
# std and bstd: one core, dual front door

## Problem and north star: the Bun arc for Rust

Production Rust workspaces live on `edition = "2021"` or `"2024"` over Rust's `std`. Because `std`
ships almost no formats, codecs, cryptography, compression, search, or protocol primitives, an
ordinary service or CLI pulls 50–400 crates.io packages (`serde_json`, `flate2`, `zstd`, `tar`,
`base64`, `hex`, `blake3`, `sha2`, `ed25519-dalek`, `glob`, `memchr`, `semver`, `url`, `toml`,
`csv`, `jsonwebtoken`, `bitflags`, `clap`, `httparse`, `h2`, `git2`, and their transitive trees).
Every one of those packages is a supply-chain attack surface (compromised maintainer account,
malicious patch release, ambient `build.rs` or proc macro) and a cold-build tax.

Teams cannot afford a big-bang rewrite off `std` just to delete third-party crates. At the same
time:

- Greenfield and LLM-authored projects should target `edition = "blaze-2026.11"` + `bstd` directly
  ([std.md](std.md), [edition.md](edition.md)).
- Blaze will never maintain two implementations of any primitive (`one-concept-one-home`, rule 30)
  and will never carry backward-compatibility shims.

**Prior art: the Bun arc.** Bun kept existing Node.js packages running untouched while shipping
fast, audited, zero-dependency built-ins (`Bun.*`) usable side-by-side inside any existing project,
backed by the exact same core runtime. Teams deleted dozens of npm dependencies on day one without
rewriting their entry point, and new code targeted the native runtime directly.

Blaze applies that exact architecture to Rust: **one `#![no_std]` battery core, two front doors**:

1. **Ordinary Rust editions (`2015`..`2024`)**: `std` compiles untouched (`superset-of-rust`, rule
   4), AND Blaze exposes the compiler-bundled, audited `bstd` side-by-side as a built-in crate.
2. **Blaze edition (`edition = "blaze-2026.11"`)**: `bstd` IS the standard library (`std` names
   `bstd`), with no Rust `std`, no ambient authority, and no global allocator.

Both front doors execute the exact same audited `#![no_std]` code.

## Today

- **Built:**
  - The `#![no_std]` battery core and `bstd` facade (`crates/blaze-std`), covering formats,
    compression, archives, encodings, classical & post-quantum crypto, search, protocols, core data
    structures, CLI, Git status, and simulation testing (inventory in Pillar 1).
  - Edition dispatch (`crates/edition/src/lib.rs`, `PackageEdition::std_crate()`) and toolchain
    sysroot modeling (`crates/blaze-unit-graph/src/implicit.rs`, `Sysroot.bstd` and
    `StdIs::Bstd`).
  - The lex-time lint engine (`crates/blaze-lint`), readiness switches
    (`crates/blaze-lint-defs/src/ready.rs`), `blaze::std_use`, and modernization lints
    (`indexed_slice_loop`, `zip_truncating`, `shared_lock`, `pointer_chasing_collection`,
    `alloc_in_loop`, `compile_in_loop`, `collect_then_iter`, `fmt_idiom`, `string_dispatch`).
  - The `std` → `bstd` mapping table (`tools/std-map.json`, schema in `tools/std-map.schema.md`)
    and automated converter/codemod crates (`crates/blaze-bstd-convert`, `crates/blaze-codemod`).
- **Not built:**
  - Compiler-bundled `bstd` injection into ordinary Rust editions' extern prelude (extending
    `crates/blaze-unit-graph/src/implicit.rs` and toolchain shipping S5d).
  - The thin `std` bridge module (`crates/blaze-std/src/bridge`, providing `StdHeap` behind an
    opt-in `std-bridge` feature and subsystem boundary helpers).
  - The single declarative battery registry (`crates/blaze-lint-defs/src/batteries.rs`) and
    lex-time battery lint (`crates/blaze-lint/src/rules/prefer_bstd_battery.rs`).
  - `blaze codemod std-to-bstd` driver unifying `tools/std-map.json`, `astlog`, and structured LLM
    migration output.

## Pillar 1: single-source `#![no_std]` battery core (zero duplication)

Every pure algorithm, format parser, codec, cryptographic primitive, search engine, protocol state
machine, and data structure is written **once**:

- Lives in a `#![no_std]`, zero-third-party-dependency leaf crate (`blaze-*`) or a pure module
  inside `crates/blaze-std`.
- Allocates only through caller-supplied buffers or `core::alloc::Allocator` (`*_in(alloc, ...)`),
  never through a hidden global heap or ambient OS handle.
- Re-exported once under its canonical `bstd::*` path (`crates/blaze-std/src/lib.rs`).
- **Mega-stdlib dogfood rule:** any reusable primitive written for Blaze itself or its tools
  graduates directly into `bstd` (never duplicated into a `std`-only crate).

### Verified battery coverage matrix

Every row below is built in `crates/blaze-std` (`crates/blaze-std/Cargo.toml`,
`crates/blaze-std/src/lib.rs`) on `#![no_std]` with zero third-party runtime dependencies (feature
gates noted where heavy optional stacks apply):

| Domain | Third-party crates.io crates replaced | Audited `bstd::*` path | Leaf crate / home |
| --- | --- | --- | --- |
| **Formats & data** | `serde_json`, `jsonptr` | `bstd::json`, `bstd::data`, `bstd::pointer` | `blaze-json`, `blaze-data` |
| | `toml`, `toml_edit` | `bstd::toml` | `blaze-toml` |
| | `ciborium`, `serde_cbor` | `bstd::cbor` | `blaze-cbor` |
| | `serde_yaml` | `bstd::yaml` | `crates/blaze-std/src/yaml.rs` |
| | `csv` | `bstd::csv` | `crates/blaze-std/src/csv.rs` |
| | `quick-xml`, `roxmltree` | `bstd::xml` | `crates/blaze-std/src/xml.rs` |
| | `dotenvy` | `bstd::dotenv` | `crates/blaze-std/src/dotenv.rs` |
| | `pulldown-cmark` | `bstd::markdown` | `crates/blaze-std/src/markdown` |
| | `handlebars`, `tera`, `mustache` | `bstd::template` | `crates/blaze-std/src/template.rs` |
| | `rkyv`, `capnp` | `bstd::record` | `blaze-format` |
| | `arrow-ipc` | `bstd::arrow`, `bstd::columns` | `blaze-arrow-ipc`, `blaze-columns` |
| | structured LLM tables | `bstd::tab` | `blaze-tab` |
| **Compression & archives** | `flate2`, `miniz_oxide` | `bstd::compress` | `blaze-deflate` |
| | `zstd`, `ruzstd` | `bstd::zstd` | `blaze-zstd` |
| | `bzip2` | `bstd::bzip2` | `blaze-bzip2` |
| | `lz4_flex`, `lz4` | `bstd::lz4` | `crates/blaze-std/src/lz4.rs` |
| | `snap` | `bstd::snappy` | `crates/blaze-std/src/snappy.rs`, `blaze-leb128` |
| | `tar` | `bstd::tar` | `blaze-tar` |
| | `zip` | `bstd::zip` | `crates/blaze-std/src/zip.rs` |
| **Encoding & identifiers** | `base64` | `bstd::base64` | `blaze-base64` |
| | `hex` | `bstd::hex` | `blaze-hex` |
| | `data-encoding` (Base32), `pem`, `totp-rs` | `bstd::otp`, `bstd::base32`, `bstd::pem` | `crates/blaze-std/src/otp.rs`, `blaze-sha1` |
| | `uuid` | `bstd::uuid` | `crates/blaze-std/src/uuid.rs` |
| | `semver` | `bstd::semver` | `blaze-semver` |
| | `chrono`, `time` (civil / RFC 3339) | `bstd::time` | `crates/blaze-std/src/time.rs` |
| | `cron` | `bstd::cron` | `crates/blaze-std/src/cron.rs` |
| **Crypto & hashing** | `blake3` | `bstd::digest::{Blake3, blake3}` | `blaze-ids` |
| | `sha2`, `hmac`, `subtle` | `bstd::digest::{Sha256, sha256, sha512, HmacSha256, ct_eq}` | `blaze-sha256`, `blaze-ed25519` |
| | `sha3` | `bstd::digest::{Sha3_256, Sha3_512, Shake128, Shake256}` | `blaze-pqc` |
| | `crc32fast`, `crc32c`, `xxhash-rust` | `bstd::digest::{Crc32, Adler32, crc32c, Xxh32, Xxh64}` | `blaze-deflate`, `blaze-ids` |
| | `ed25519-dalek` | `bstd::crypto::ed25519` | `blaze-ed25519` |
| | `chacha20poly1305`, `aes-gcm`, `x25519-dalek`, `hkdf`, `pbkdf2` | `bstd::crypto::{ChaCha20Poly1305, XChaCha20Poly1305, aes_gcm, x25519, HkdfSha256, pbkdf2_hmac_sha256}` | `crates/blaze-std/src/crypto.rs`, `blaze-pqc` |
| | `ml-kem`, `slh-dsa` (PQC & hybrid) | `bstd::crypto::{recommended, pqc, ml_kem, slh_dsa, hybrid, ct}` | `blaze-pqc` |
| | `jsonwebtoken` | `bstd::jwt` | `crates/blaze-std/src/jwt.rs` |
| | `rand` (seeded PRNG) | `bstd::rng` | `blaze-rng` |
| **Search & text** | `memchr` | `bstd::search` | `blaze-memchr` |
| | `regex`, `aho-corasick` | `bstd::regex`, `bstd::automaton` | `crates/blaze-std/src/regex`, `crates/blaze-std/src/automaton.rs` |
| | `glob`, `globset` | `bstd::glob` | `blaze-glob`, `crates/blaze-std/src/glob.rs` |
| | `similar`, `diffy` | `bstd::diff` | `crates/blaze-std/src/diff` |
| | `unicode-width`, `unicode-segmentation`, `unicode-ident` | `bstd::unicode` | `blaze-unicode` |
| | `ammonia`, `html-escape` | `bstd::html` | `crates/blaze-std/src/html.rs` |
| | `strip-ansi-escapes`, `owo-colors`, `textwrap`, `comfy-table`, `heck` | `bstd::ansi`, `bstd::table`, `bstd::strx` | `crates/blaze-std/src/ansi.rs`, `crates/blaze-std/src/table.rs`, `crates/blaze-std/src/strx.rs` |
| **Protocols & web** | `url`, `percent-encoding`, `form_urlencoded`, `multer` | `bstd::url`, `bstd::query` | `blaze-url`, `crates/blaze-std/src/query.rs` |
| | `httparse`, `http` | `bstd::http::h1`, `bstd::requests` (feature `requests` / `net`) | `blaze-h1` |
| | `h2` | `bstd::h2` | `blaze-h2` |
| | `quinn-proto`, HTTP/3, WebTransport | `bstd::quic`, `bstd::http` (feature `net`) | `blaze-http` |
| | `tungstenite` | `bstd::ws` | `crates/blaze-std/src/ws.rs`, `blaze-sha1` |
| | `cookie` | `bstd::cookie` | `crates/blaze-std/src/cookie.rs` |
| | `matchit` | `bstd::router` | `crates/blaze-std/src/router.rs` |
| | `eventsource-stream` | `bstd::sse` | `crates/blaze-std/src/sse.rs` |
| | `hickory-proto` (DNS wire) | `bstd::dns` | `crates/blaze-std/src/dns.rs` |
| | `ipnet`, `ipnetwork` | `bstd::cidr` | `crates/blaze-std/src/cidr.rs` |
| | `governor`, `backoff` | `bstd::rate` | `crates/blaze-std/src/rate.rs` |
| **Core data & parallelism** | `bitflags` | `bstd::bitflags`, `bstd::view` | `blaze-bitflags` |
| | `bytemuck` | `bstd::pod` | `blaze-own` |
| | `hashbrown`, `indexmap`, `ahash` | `bstd::map`, `bstd::set`, `bstd::hash` | `blaze-hash`, `blaze-own` |
| | `smallvec`, `bumpalo`, `bytes` | `bstd::vec`, `bstd::arena`, `bstd::mem`, `bstd::bytes` | `blaze-own`, `blaze-kit`, `blaze-mem`, `blaze-bytes` |
| | `phf` | `bstd::phf` | `blaze-phf` |
| | `radsort`, `voracious_radix_sort` | `bstd::sort` | `blaze-radix`, `blaze-sort` |
| | `rayon` (chunked deterministic data-par) | `bstd::par` | `crates/blaze-std/src/par.rs` |
| | `hecs`, `bevy_ecs`, `flecs` | `bstd::ecs` | `blaze-ecs` |
| | `glam`, `libm` | `bstd::math`, `bstd::units`, `bstd::int` | `blaze-math`, `blaze-units`, `blaze-int` |
| **CLI, VCS & testing** | `clap` | `bstd::cli` | `crates/blaze-std/src/cli` |
| | `git2`, `gix` (prompt & status core) | `bstd::git` (feature `git`) | `blaze-git` |
| | `proptest`, `loom` | `bstd::test` | `blaze-core`, `blaze-sim`, `blaze-check`, `blaze-alloc-count` |

## Pillar 2: built-in `bstd` in both editions (zero-duplication bridge)

The compiler's sysroot (`crates/blaze-unit-graph/src/implicit.rs`, `Sysroot`) already carries `bstd`
alongside `core`, `alloc`, `std`, and `proc_macro`. How each edition sees it:

| Edition | `std` names | `bstd` extern prelude | Global heap / ambient IO |
| --- | --- | --- | --- |
| `edition = "blaze-2026.11"` | `bstd` (`PackageEdition::std_crate() == "bstd"` in `crates/edition/src/lib.rs`) | none (one name, `std`; `bstd::..` is a lint error) | unreachable; capabilities & allocators explicit |
| `edition = "2015"`..`"2024"` | Rust's `std` (untouched) | compiler-bundled `bstd` (no crates.io fetch, no `Cargo.lock` supply-chain entry) | Rust `std` keeps working as before |

### Thin adapter, never duplicated APIs

Blaze refuses to maintain a parallel `std`-flavored wrapper for every battery function. Instead:

1. **Zero-alloc slice and value APIs need zero adapter.** Primitives that operate on borrowed
   slices, fixed arrays, or caller-owned buffers (`bstd::digest`, `bstd::hex`, `bstd::base64`,
   `bstd::semver`, `bstd::url`, `bstd::iter::zip_exact`, `bstd::search`, `bstd::cidr`,
   `bstd::cookie`, `bstd::uuid`, `bstd::crypto` fixed-buffer forms) are called directly from any
   `std` crate with zero glue.
2. **One zero-sized `StdHeap` adapter for `*_in(alloc, ...)` APIs.** Every allocating battery takes
   `A: core::alloc::Allocator`. Under the opt-in `std-bridge` feature (exposed only to ordinary
   Rust-edition crates and **unreachable** in `edition = "blaze-2026.11"` or `#![no_std]` crates),
   `crates/blaze-std/src/bridge` provides a single zero-sized type:
   - `bstd::bridge::StdHeap`: implements `core::alloc::Allocator` by delegating to `std`'s global
     allocator. Any `*_in(alloc, ...)` battery (`bstd::json::parse_in`, `bstd::toml::parse_in`,
     `bstd::zstd::decode_in`, `bstd::glob::GlobSet::new_in`, etc.) immediately works in `std` code
     via `StdHeap` with **zero** wrapper functions per battery.
   - `bstd::bridge` stays strictly opt-in and non-default so `crates/blaze-std` preserves its
     `#![no_std]` invariant and zero ambient global heap in `edition = "blaze-2026.11"`.
3. **Subsystem boundary bridges.** `crates/blaze-std/src/bridge` also provides the narrow seam that
   lets a `std` application carve out pure `#![no_std]` sans-IO `bstd` modules (deterministic and
   DST-testable under `bstd::test::Sim` / `blaze-sim`) one subsystem at a time:
   - Construct a scoped `bstd::Cx` + `bstd::mem::Frame` (or narrowed `bstd::fs::Dir` / `bstd::net::Net`
     capability) at the edge of an existing `std` function without rewriting `main()`.
   - When the whole crate is ready to flip to `edition = "blaze-2026.11"`, deleting the
     `bstd::bridge` edge leaves the pure subsystem code completely untouched.

## Pillar 3: declarative registry, security lints & LLM-first guidance

Adoption fails if developers and coding agents have to memorize which 60 crates.io packages have
audited `bstd` replacements. Blaze makes replacement automatic, discoverable, and verifiable from
one source of truth.

### Single declarative registry (`crates/blaze-lint-defs/src/batteries.rs`)

Beside `tools/std-map.json` (which maps Rust `std`/`alloc` items to `bstd`), a single `#![no_std]`
const table in `crates/blaze-lint-defs/src/batteries.rs` declares every replaceable third-party
crate and deprecated `std` pattern:

- `crate_name`: crates.io package name (canonicalized `-`/`_`, e.g. `serde_json`, `flate2`,
  `ed25519_dalek`, `jsonwebtoken`).
- `bstd_path`: exact `bstd::*` module or item path (verified against `crates/blaze-std/src/lib.rs`
  by a unit test so the registry can never drift).
- `leaf_crate`: backing `#![no_std]` crate (`blaze-json`, `blaze-deflate`, etc.).
- `migration_class`: `drop-in-zero-alloc` | `pass-alloc` (`StdHeap` or `cx.frame()`) | `sans-io-core`
  | `capability-narrow`.
- `security_win`: concrete attack surface eliminated (e.g., eliminates transitive crates / `unsafe` /
  ambient IO / `build.rs` / proc macro; enforces bounded parsing or constant-time crypto).
- `hint`: minimal idiomatic replacement snippet.

### Lints (`crates/blaze-lint`)

1. **`blaze::prefer_bstd_battery`** (`crates/blaze-lint/src/rules/prefer_bstd_battery.rs`):
   lex-time lint running in the single-pass lint stage over `use <crate>::...`, `extern crate
   <crate>`, qualified `<crate>::...` paths, and `Cargo.toml` dependency declarations. Whenever a
   crate matches the registry in `crates/blaze-lint-defs/src/batteries.rs`, Blaze emits a diagnostic
   pointing straight to the audited `bstd::*` replacement and the security win.
2. **Modernization and anti-pattern lints (already built in `crates/blaze-lint`):**
   - `blaze::indexed_slice_loop` and `blaze::zip_truncating` → guide slice loops to iterators and
     `bstd::iter::zip_exact` (eliminates bounds checks and silent truncation).
   - `blaze::shared_lock` → flags `Mutex`/`RwLock` where single-owner actors (`bstd::actors`),
     per-core state, or lock-free rings belong.
   - `blaze::pointer_chasing_collection` → flags `LinkedList` / `Vec<Box<dyn ...>>` where flat
     columns or `bstd::soa` belong.
   - `blaze::alloc_in_loop`, `blaze::compile_in_loop`, `blaze::collect_then_iter` → hoist
     allocations and regex/glob/automaton compilation out of loops.
   - `blaze::fmt_idiom` and `blaze::string_dispatch` → guide hand-rolled hex/escape/unit formatting
     and string match tables to `bstd::hex`, `blaze-text`, and `bstd::reflect`.
   - `blaze::std_use` → progressive `std` → `bstd` readiness lint gated by
     `crates/blaze-lint-defs/src/ready.rs` (`BSTD_IN_TREE`).
3. **Interplay with `[workspace.metadata.blaze.trust]` ([trust.md](trust.md)):**
   Third-party dependencies are deny-by-default for `unsafe`, FFI, build scripts, proc macros, and
   ambient capabilities. Built-in `bstd` is a toolchain crate (`trust.md`: `std, core, alloc, bstd,
   proc_macro and test are the toolchain's`). Replacing a crates.io dependency with `bstd::*`
   deletes its `[workspace.metadata.blaze.trust]` entry and its entire transitive dependency graph,
   making the trust audit shorter and strictly tighter on every swap.

### LLM-first machine-readable diagnostics

Every `blaze::prefer_bstd_battery` and `blaze::std_use` finding emits a structured record
(`bstd::tab` / JSON via `bstd::report`) with stable fields:

```text
{ crate, bstd_path, leaf_crate, migration_class, security_win, hint, file, line }
```

Because every site is grouped with its exact target path, allocation class, and minimal call shape,
an LLM agent (or human engineer) can strip 10–30 third-party crates from an existing `std`
workspace in a single deterministic pass, verifying each swap with `blaze test`.

## Pillar 4: the 4-stage progressive migration ladder & automated rewriter

Every workspace moves at its own pace with zero flag-day rewrites:

| Stage | Name | Edition | What changes | Payoff |
| --- | --- | --- | --- | --- |
| **0** | **Drop-in compile** | `2015`..`2024` | Compile existing `std` workspace with `blaze` unchanged. | Fast incremental builds, lints, trust visibility, zero code edits. |
| **1** | **Bun mode (supply-chain strip)** | `2015`..`2024` | Follow `blaze::prefer_bstd_battery` to swap crates.io deps for built-in `bstd::*` one crate at a time (zero-alloc direct calls, or `StdHeap` for `*_in`). | Deletes 50–80% of direct third-party crates, trust grants, proc macros, and C build scripts immediately while keeping `std` and `main()`. |
| **2** | **Sans-IO islands** | `2015`..`2024` | Extract critical business logic, storage, and protocol modules into `#![no_std]` `bstd` (`Cx`, `Dir`, `Net`, `bstd::machine`) tested under `bstd::test::Sim` / `blaze-sim`, wired at the `std` boundary via `bstd::bridge`. | Full deterministic simulation testing (DST), explicit memory frames, and capability confinement for core subsystems without rewriting the whole binary. |
| **3** | **Full Blaze edition** | `blaze-2026.11` | Greenfield default (`blaze new`); existing crates flip their manifest to `edition = "blaze-2026.11"`, remove `bstd::bridge`, and move `main` to explicit grants. | Zero ambient authority, zero global heap, compile-time effect and linearity verification, single-name `std` (`bstd`). |

### Automated rewriter (`blaze codemod std-to-bstd`)

Transitioning a crate from Stage 2 to Stage 3 uses the single mapping table in `tools/std-map.json`
(documented in `tools/std-map.schema.md`), driven by `crates/blaze-bstd-convert` and
`crates/blaze-codemod` with `astlog` syntax rewrites grouped by the table's exact classes:

- **`rename` & `add-arg`**: mechanical syntax rewrite (`std::mem::swap` → `core::mem::swap`,
  `Vec::new()` → `Vec::new_in(alloc)`, `format!` → `format_in!(alloc, ..)`).
- **`thread`**: compiler-guided loop threading `Cx`, `Alloc`, and capabilities (`Dir`, `Net`,
  `Clock`, `Env`, `Rng`) from `main` down through call signatures.
- **`no-form`**: emitted as a structured `bstd::tab` / JSON LLM checklist (`{ site, path, note }`)
  for patterns intentionally absent in `bstd` (ambient `thread_local!`, interior-mutable `static`,
  `Default` on heap collections, `ToString`).

## Implementation status & order

| Order | Piece | Status | Location / home |
| --- | --- | --- | --- |
| 1 | `#![no_std]` battery core (`bstd::*` across formats, compression, crypto, search, protocols, data, CLI, Git, sim) | **Built** (continuously grown via dogfooding) | `crates/blaze-std` and `blaze-*` leaf crates |
| 2 | Edition dispatch (`std_crate() == "bstd"`) & toolchain `Sysroot.bstd` model | **Built** | `crates/edition/src/lib.rs`, `crates/blaze-unit-graph/src/implicit.rs` |
| 3 | Modernization lints & `blaze::std_use` readiness switches | **Built** | `crates/blaze-lint`, `crates/blaze-lint-defs/src/ready.rs` |
| 4 | `std` → `bstd` item map & native converter | **Built** | `tools/std-map.json`, `crates/blaze-bstd-convert`, `crates/blaze-codemod` |
| 5 | Declarative battery registry + `blaze::prefer_bstd_battery` lex-time lint + structured `tab`/JSON output | **Next** | `crates/blaze-lint-defs/src/batteries.rs`, `crates/blaze-lint/src/rules/prefer_bstd_battery.rs` |
| 6 | Thin `bstd::bridge` (`StdHeap` behind opt-in `std-bridge` feature + subsystem boundary helpers) | **Next** | `crates/blaze-std/src/bridge` |
| 7 | Compiler-bundled `bstd` exposed in ordinary Rust editions' extern prelude + toolchain shipping (S5d) | **Next** | `crates/blaze-unit-graph/src/implicit.rs`, `crates/blaze-toolchain` |
| 8 | `blaze codemod std-to-bstd` CLI subcommand over `tools/std-map.json` + `astlog` | **Planned** | unifies `crates/blaze-bstd-convert` into `blaze codemod` |
