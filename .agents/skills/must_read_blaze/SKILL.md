---
name: must_read_blaze
description: "Mandatory orientation guide for blaze. Load BEFORE doing anything wrt Rust or Cargo in this repo: what blaze is, bstd (crates/blaze-std) and its batteries, persistence/evolving schemas & VT snapshots, Instead of Standard Rust -> Use Blaze (edition = \"blaze-2026.11\") language & bstd cheatsheet with 1-line demos, pattern types, LIR/Optimizer non-LLVM optimizer and slot-based execution, the Rust GPU/UI/PBR/CAD stack, simulation/linting/C-import/blaze-ctx tooling, and logging missing features or strictness wins in agents/feature-requests.md."
---

# Must-Read Orientation: `blaze`

Read this before touching Rust, Cargo, or tooling in this repo. For work on the Zig compiler, start with [`compiler/README.md`](../../../compiler/README.md): the pipeline, and which directory owns which symptom. Also check [`agents/kb/`](../../../agents/kb/) for your area (rule 63).

> **Live Reality ledger:** Read [`agents/LIVE_REALITY.md`](../../../agents/LIVE_REALITY.md) for live generated ground truth on tiers, CLI commands, pins, and workspace counts; regenerate with `blaze run -q -p scripts --bin reality -- '{"command": "write"}'`.

> **Feature requests & strictness rule:** If anything in blaze (language, strictness/lints, `bstd`, compiler diagnostics, tooling) would have prevented a bug, confusion, or workaround — especially where stricter checking would have caught your mistake — append a concise entry to [`agents/feature-requests.md`](../../../agents/feature-requests.md).

## 1. What `blaze` is

- Vertically integrated Rust stack owning every layer: language, `bstd`, MIR/LIR, ABI, JIT/PGO/AOT, exporter, linter, runtime, and bare-metal/unikernel VMs (kernel too). Design in full: [`docs/plan/design/bottom.md`](../../../docs/plan/design/bottom.md).
- **Workflow:** `blaze` builds, checks, tests, and smokes everything (`blaze-cli`, `blaze-launcher`, `scripts`, `bstd`, user crates) with zero `cargo`/`rustc` in normal dev (JIT-first with persisted `CodeRecord`s + PGO; `--bundle` for portable binaries; `--aot-experimental` opt-in only; full live CLI list in [`agents/LIVE_REALITY.md`](../../../agents/LIVE_REALITY.md)).
- **Storage & incrementality**: Item-grain records keyed from text before work (rule 65), written once, read in place via kernel page cache only; no in-memory dependency graph; restarts re-index nothing. A new checkout is served by the machine's own content-deduplicated store; fetching published records (`--origin`, `blaze store publish`) is built, off unless chosen.

## 2. `bstd` (`crates/blaze-std`) & Batteries

Blaze's `#![no_std]` sans-IO, explicit-allocator, capability-based standard library replacing `std`, `alloc`, and third-party crates ([`docs/plan/design/std.md`](../../../docs/plan/design/std.md), [`crates/blaze-std/src/lib.rs`](../../../crates/blaze-std/src/lib.rs)):

- **Core primitives**:
  - **[Capability containers](../../../docs/plan/design/using-alloc-unification.md).** Today, use `bstd::cap::{Vec, Box, Soa}`, re-exported from `blaze_own::cap::{Vec, Box, Soa}`. A vector stores a pointer, length and capacity, with **0 bytes for the allocator**. Supply `using alloc: Alloc<'_>` for growth and keep the provider alive through `DropWith`.
  - When helpers could mix allocators, use `bstd::brand::BrandedAlloc::scope` to bind growth and teardown to the same branded capability.
  - Break public APIs freely across `bstd`, compiler, runtime and tools. Port all callers in one change and delete duplicate containers, compatibility shims and deprecated wrappers.
  - Task context: `bstd::cx::Cx` (monotonic deadline, cancellation, span, frame); capabilities narrowed from `bstd::io::Io` (`Fs`/`Dir`, `Net`, `Clock`, `Rng`, `Env`, `Args`, `Out`, ...).
  - Track linear handles (`Scope`, `Task`, `Pending`, writable `File`, `Conn`) with `#[blaze::linear]` and `#[blaze::consumes]`.
- **Re-exported batteries (`bstd::*`)**:
  - Collections & concurrency: `vec`, `boxed`, `rows`, `soa` (`blaze-own`/`blaze-kit`), `map`/`set`/`hash` (`blaze-hash`/`blaze-hashcons`), `id`, `bits`, `paths`, `sync` (named `RankedLock`, `Swap`, `Flight`, `Chan`), `par`, `sort` (`blaze-radix`/`blaze-sort`), `phf`.
  - Data & formats: `bstd::data` ([`crates/blaze-data`](../../../crates/blaze-data)), `bstd::cbor` ([`crates/blaze-cbor`](../../../crates/blaze-cbor)), `bstd::json` ([`crates/blaze-json`](../../../crates/blaze-json)), `bstd::toml` ([`crates/blaze-toml`](../../../crates/blaze-toml)), `bstd::tab` ([`crates/blaze-tab`](../../../crates/blaze-tab)), `bstd::record` ([`crates/blaze-format`](../../../crates/blaze-format)), `bstd::columns` / `bstd::arrow`.
  - Domain & type-level batteries: `bstd::cli` ([`crates/blaze-std/src/cli/mod.rs`](../../../crates/blaze-std/src/cli/mod.rs) — in-house `#![no_std]` `clap` replacement: const `CommandSpec` with `default_field_values`, nested subcommands, aliases, hidden flags/cmds, `default_missing_value`, typo hints, ANSI `--help`/`--version`; **always use for CLI binaries — never hand-roll `env::args` loops or add `clap`**; pair with `blaze-cli-spec` for `blaze-shell` completion specs), `bstd::ecs` ([`crates/blaze-ecs`](../../../crates/blaze-ecs)), `bstd::git` ([`crates/blaze-git`](../../../crates/blaze-git), feature `git`), `bstd::algebra` ([`crates/blaze-algebra`](../../../crates/blaze-algebra)), `bstd::pat_ty` ([`crates/blaze-std/src/pat_ty.rs`](../../../crates/blaze-std/src/pat_ty.rs)), `bstd::record_ty`, `bstd::union_ty`, `bstd::view`, `bstd::type_set`, `bstd::comptime`, `bstd::reflect`, `bstd::test` (`blaze-core::sim::Sim`, `blaze-check`, `blaze-alloc-count`, plus [`crates/blaze-sim`](../../../crates/blaze-sim) under `sim-draws`).
- **Companion crates.** [`blaze-vt`](../../../crates/blaze-vt) provides the [terminal core](../../../docs/plan/design/vt.md), [`blaze-ui`](../../../crates/blaze-ui) the ECS UI and renderer, and [`blaze-sh` / `blaze-shell`](../../../docs/plan/design/sh.md) the shell.

### Safety Packs 1–4

Use [`bstd::safety`](../../../crates/blaze-std/src/safety.rs) for the following APIs unless qualified.

- Validate layout with `Align` and numeric keys with `FiniteF32` or `FiniteF64`. Build an item-relative `RelSpan` from `FileOffset` endpoints before hashing.
- Bound recursion with `Depth<MAX>`, reservations with `WireSlice::checked_reserve_count` and LEB128 decoding with `CheckedLeb128`. Group adjacent equal keys with `KeyRuns`.
- Parse extraction names with `RelPath`, site links with `Url` and environment variable names with `bstd::EnvVar`. The borrowed site link type is `bstd::safety::Url<'a>`. The crate root exports the owned `bstd::Url`. Reserve `Raw*` for untrusted variants. Use `Secret<N>` for fixed-size secret bytes.
- Use `ScopeGuard` for cleanup, `eintr_retry` for retryable interruptions (never `close`) and `bstd::fs::write_atomic` for file replacement. Directory sync can fail after publication.

### Persistence, Evolving Schemas & Portable VT Snapshots

- **Choose the right persistence tier**:
  - **`blaze-format`** ([`crates/blaze-format`](../../../crates/blaze-format)): `Persist` + `SchemaHash` for **immutable, zero-copy, rebuildable compiler caches** — schema bump = clean rebuild, no migrations.
  - **`blaze-data` + `blaze-cbor`** ([`crates/blaze-data`](../../../crates/blaze-data), [`crates/blaze-cbor`](../../../crates/blaze-cbor)): self-describing `Value` / RFC 8949 CBOR for **evolvable user/app state** (configs, sessions, indexes).
- **Explicit strict vs. lossy decoding (`bstd::data`, [`crates/blaze-data/src/lossy.rs`](../../../crates/blaze-data/src/lossy.rs))**:
  - `decode_strict` (default): refuses unknown or missing keys with exact dotted path + typo hints (`ShapeError`).
  - `decode_lossy` → `Decoded<T, A> { value, unknown, defaulted }`: never silent; preserves unconsumed keys and defaulted paths explicitly so `merge_unknown_into` retains newer-schema fields across downgrades without overwriting current fields.
  - `decode_versioned_str` validates a finite allowed version-tag list (with typo hints); `decode_list_isolated` decodes collections per item into `ItemOutcome::Ok(T)` | `ItemOutcome::Degraded { index, error, raw }` so one corrupt entry never drops healthy siblings.
- **Canonical portable VT snapshots ([`crates/blaze-vt/src/snapshot.rs`](../../../crates/blaze-vt/src/snapshot.rs))**: `Terminal::snapshot_vt` / `Terminal::restore_vt_snapshot` (`VtSnapshot`) emit minimal canonical VT restore byte streams (`primary_vt`, optional `alt_vt`) plus compact soft-wrap & alt-screen metadata instead of internal `PageList`/`StyleSet`/`ExtTable` structs — keeping terminal persistence decoupled from internal layout changes.

## 3. Instead of Standard Rust → Use Blaze (`edition = "blaze-2026.11"`)

[Blaze editions](../../../docs/plan/design/edition.md#safe-by-default) are safe by default from `blaze-2026.11` onward. Default to `#![forbid(unsafe_code)]`. Deny production panics, `unwrap`, `expect`, unchecked indexing and narrowing casts.

### Edition defaults

Enforce these 11 defaults in [`crates/edition/src/lib.rs`](../../../crates/edition/src/lib.rs) per the [edition plan](../../../docs/edition-force-good-way.md).

| Edition rule | Default |
| --- | --- |
| `forces_cap_prelude` | Prelude containers use `using alloc` with zero bytes of allocator storage. |
| `forces_auto_drop_with` | The compiler inserts `DropWith<Alloc<'_>>` for linear values at scope exit. |
| `forces_native_entry_and_test` | Lower `fn main() using ...` and `#[blaze::test]` directly. |
| `forces_comptime_type_position` | Evaluate `comptime fn(...) -> type` directly in type position. |
| `forces_safe_defaults` | Check conversions, match finite enums exhaustively and ban `.unwrap()` and `.expect()` even in tests. |
| `forces_explicit_effects` | Omit both `using` and `/` for pure functions (`/ {}`, zero external capabilities). |
| `forces_single_canonical_syntax` | Use one spelling per concept and one container family, as specified below. |
| `forces_checked_arith` | In debug and release, integer `+`, `-` and `*` require a `T is lo..=hi` proof or a runtime overflow check that traps. Request wrapping or saturation explicitly with `.wrapping_*` or `.saturating_*`. |
| `forces_named_ambiguous_args` | Name arguments when two or more adjacent parameters share a type. |
| `denies_glob_imports` | Never use glob imports (`use foo::*`) outside the edition prelude. |
| `forces_witness_diagnostics` | Include a typed witness and a machine-applicable fix in diagnostics by default. |

### One canonical way per concept (`blaze-2026.11`+)

- **Patterns.** Replace `if let`, `while let` and `matches!` with `expr is Pat` in conditions and boolean expressions. Widen integers only when pattern bounds and `TargetLayout` prove the conversion lossless.
- **Signatures.** Replace `#[blaze::args]` and `TOpts` with direct defaults (`fn f(x: T = expr)`). Use `fn(A) -> B / e` for all callables with effect row `e`.
- **Inference.** Public (`pub fn`) and private functions infer unambiguous field borrows (`FieldView`), lifetimes and error unions (`-> Result<T, _>`). Annotate only to clarify a contract or resolve ambiguity.
- **Parameters.** Replace `const N: T` with `comptime N: T`. Declare variance with `out T`, `in T` or `inv T`.
- **Scoped hazards.** Name only the hazards used in `unsafe(bounds | ptr | ffi | transmute | uninit | union_field | inline_asm | sync)`. Only `unsafe(bounds)` can be discharged by `blaze-verify` when `requires(...)` implies `0 <= idx && idx < len` for every access. The driver does not yet lower these blocks end to end.
- **Three verification primitives (`blaze-2026.11`+).** State contracts with `requires(...)` and `ensures(...)`. Use erased `proof fn` for lemmas and trait/quotient laws. Replace `law ...: ...;` with `proof fn assoc(...) ensures(...);` in the trait and `proof name(...) {}` with `proof fn assoc(...) {}` in the impl. Migrate `spec fn` to pure `fn` or erased `ghost fn`. Keep erased values and computations in `ghost let` and `ghost { ... }`.
- **Syntax.** Do not use inferred `.Variant`, Elvis `?:` or interpolated `f"..."` strings. Write `Enum::Variant`, use `Option`/`Result` combinators or `match`, and format with the single macro-free `bstd::fmt::format`/`println` API. Keep `|>` and postfix `.match`.
- **Effects.** Once `/` and pure-by-default functions are wired, remove and never introduce `#[blaze::pure]`, `#[blaze::noalloc]`, `#[blaze::nopanic]`, `#[blaze::nonblocking]`, `#[blaze::expect(..)]` or `! {..}`.
- **Errors (Long-Term Blaze Error PL).**
  - **Types.** Return flat normalized unions of plain error structs (`Result<T, A | B>`). Use transparent aliases (`type StoreErr = A | B`) and reserve `ErasedError` for open `dyn Trait` boundaries. No wrapper enums, `From`, `thiserror` or `anyhow`.
  - **Propagation.** Pure `?` auto-widens via `TryWidenPlan`. Use `bstd::error::with_scope` for shared context. On failure, `.with_trail_lazy(trail, op, || [])` starts a trail on a raw result and `.note(trail, op, || [])` appends to a traced result. Translate across domains with `into_domain(...)`, preserving root cause and trail. In `const`, `?` turns `Err(e)` into a compile error. Deny Pack 3’s `blaze::lossy_map_err`.
  - **Recovery.** Flow-sensitive `match` narrows the remaining union. Accumulate independent DAG failures with `bstd::error::collect_all`.
  - **ABI.** `Conv::BlazeResult` keeps trails off the hot path. A 4-byte `TrailId` indexes a `#![no_std]` bump arena. Recovery rewinds in one instruction. The optimizer elides discarded trails.
  - **Diagnostics.** Use `bstd::error::{ErrorMeta, Fault, Retry, ErrorFix}` and `#[blaze::reflect]` for LLM and human rendering with automatic `Secret<T>` redaction. `blaze-sim` automatically injects faults for each union variant. Unrecoverable bugs belong only in `/ {panic}`.
- **General PL primitives.** Never add duplicate `const_*` constructors (`const_parse`, `const_new`), `::lit()` special cases or `Safe*` prefixes. Reserve `Raw*` for untrusted types. Discharge `requires(...)` at consteval. The `.unwrap()` ban includes `const`.
- **Compile-time evaluation.** In `blaze-2026.11`+, pure functions (`using () / {}` or `using alloc / {}`) are compile-time evaluable without `const fn`, `const trait` or `~const` coloring. Reserve `const` for values and blocks (`const P: RelPath = "...".parse()?;`).
- **Concurrency.** In `blaze-2026.11`+, deny `async fn`, `async { ... }`, `async move` and `.await`. Use `/ {suspend}` (or `/ e`) + `.do` + `machine`/`Cx::scope`/passive `wait_any`. No `Pin`/`Future` or destructive `select!`.
- **Containers.** Track 2 will expose today’s `bstd::cap::{Vec, Box, Soa}` as `bstd::{Vec, Box, Soa}` and as `Vec`, `Box` and `Soa` in the edition prelude. Port all callers and delete `ABox`, `CapVec` and `blaze_own::Vec<T, A>`. Track 1B then removes `LinearGuard`.

### Language cheatsheet

- **Seven orthogonal primitives (`blaze-2026.11`+).** Capabilities use `using`/`with`, intrinsic effects and suspension use `/` + `.do`, and resource obligations use `linear` + automatic `DropWith`. Refine and validate with `T is PAT`, `requires`/`ensures` and `?` in `const`. Generate types with `comptime fn(...) -> type` + `reflect`. Verify with `requires`/`ensures`, `proof fn` and `ghost`. Combine errors or values with `A | B`.
- **No Rust macros.** `BlazeEdition::denies_macros()` bans `macro_rules!`, `macro` and user procedural macros. Pack 3 ships `blaze::no_macros_in_blaze_edition`. When `ExpandCx` supplies a Blaze edition, `blaze-proc-macro` forwards it and `blaze-expand` rejects user macros before dispatch. Compiler built-ins remain available.
- **Typed generation.** Use `#[blaze::reflect]` and `inline for` over fields or variants. `BlazeEdition::enables_comptime_type_fns()` sets policy for `comptime fn(...) -> type`. See [type synthesis](../../../docs/plan/design/comptime.md) for parser and evaluator support.
- **Preserve results.** Handle failures and consume returned values (Pack 3’s `blaze::ignored_fallible_result` and `blaze::unused_non_unit_return`).
- **[Pipes and postfix match](../../../docs/plan/design/edition.md#pipes-and-postfix-match)** ship in the parser and ZIR. The formatter still rejects pipe tokens.

- `x |> f(a)` calls `f(x, a)`.
- `x |> f(a, _)` calls `f(a, x)`. Use one direct placeholder.
- `x |> match { ... }` lowers to `match x { ... }`.
- `x.match { ... }` lowers to `match x { ... }`.
- Take `using alloc: Alloc<'_>` and bind `with alloc = frame.provide() { ... }` at the caller.
- Refine a single value with `usize is 1..`. Express relations with `requires(idx < len)` and `ensures`.

- **Capabilities and effects.** Use `using (...)` only for runtime capabilities (`alloc`, `fs`, `net`, `clock`, `out`, `env`, `rand`, `cx`, trait witnesses). Use `/ { ... }` only for intrinsic compile-time effect rows (`panic`, `block`, `diverge`, `state`, `suspend`, `device`, `convergent`). Keep the sets disjoint and exclude `ALLOC`/`FS`/`NET` bits from [`EffectSet`](../../../crates/blaze-ty/src/effect_ty.rs).
- **Verification.** Use `#![blaze::sans_io]`, linear handles (`#[blaze::linear]`, `#[blaze::consumes]`) and Lean theorems (`#[blaze::theorem]`) as extra evidence alongside a DST (rule 43).

### Pattern & Refinement Types (`T is PAT`)

Unified single-value refinement surface in [`crates/blaze-ty/src/pat_ty.rs`](../../../crates/blaze-ty/src/pat_ty.rs) and [`crates/blaze-typeck`](../../../crates/blaze-typeck), with a portable zero-cost `#![no_std]` library counterpart in `bstd::pat_ty` ([`crates/blaze-std/src/pat_ty.rs`](../../../crates/blaze-std/src/pat_ty.rs)):

- **`IntPatTy`** (`u32 is 0..=100`, `usize is 1..`): zero-cost same-layout canonical sorted disjoint intervals, free widening (`T is 1..=10 <: T is 1.. <: T`), niche optimization (`Option<u8 is 0..=100>` = 1 byte), exact bridge to packed `u1..u128`.
- **`VariantPatTy`** (`Conn is Conn::Open { .. } | Conn::Draining { .. }`): bitset enum narrowing (`<= 64` variants), direct single-variant field access (`sole_variant`), flow-sensitive `match` exclusion, and `&uniq` whole-write guard preventing escapes from `PAT`.
- **`ConstSetPatTy`** (`SemVer is in VERSIONS`, `&str is in ["1.1.1", "1.2.2"]`): canonical sorted/deduped finite sets of `StructuralPartialEq` compile-time constants; free subset subtyping (`OLD <: ALL <: T`), flow-sensitive `match` exhaustiveness (`narrow_exclude` + `missing_members` witnesses), and strict `&uniq` field + whole write guards.
- **Portable `bstd::pat_ty`** provides `ValueSet<T>`, `FinitePat` and transparent `InSet<T, S>`. Refine once with `InSet::refine`, borrow through `Deref` and recover the value with `widen()`.

## 4. Codegen Tiers, LIR & Execution

- **LIR ([`crates/blaze-lir`](../../../crates/blaze-lir))**: Columnar SSA LIR (`Func`/`View`), bottom-up Tarjan SCC ThinLTO (`lto.rs`), coroutine splitting (`coroutine.rs`), decayed cross-run PGO `BPG1` (`pgo.rs`, rule 86), and simplify/e-graph/loop/SLP passes (`crates/blaze-lir/src/simplify/`). **Pass invariant**: earlier passes reorder blocks out of dominator order, so any pass copying blocks in index order must defer forward operands with `dce::ValFixup` (`copy_remapped_with_fixups`), never assume `val_map[v]` is populated. Iterate on Optimizer (`opt`) passes in seconds via `blaze test -p blaze-lir -- sound_tests`.
- **Tiers & backends ([`crates/blaze-emit`](../../../crates/blaze-emit), [`crates/blaze-tier`](../../../crates/blaze-tier), [`docs/plan/design/backend-next.md`](../../../docs/plan/design/backend-next.md))**: See [`agents/LIVE_REALITY.md`](../../../agents/LIVE_REALITY.md) for the live `TierName` × `impl Tier` × CLI-Wired table. Optimizer (`opt`, [`crates/blaze-emit/src/opt/`](../../../crates/blaze-emit/src/opt/), [`opt-a64-architecture.md`](../../../docs/plan/design/opt-a64-architecture.md)) is blaze's custom non-LLVM optimizer (`aegraph`, `mach_egraph`, `if_convert`, `slp`, ISLE DAG ISEL, Chordal-SSA regalloc for AArch64 & x86-64); any future LLVM tier is strictly one-way `LIR → LLVM IR → sealed CodeRecord` (never lifted back to LIR).
- **Slot-based execution ([`crates/blaze-run`](../../../crates/blaze-run), [`crates/blaze-launch`](../../../crates/blaze-launch))**: Position-independent code records placed into slot words in the program's own process, compiled on first call, epoch-retired on edit or background tier-up — no link step ([`docs/plan/design/run.md`](../../../docs/plan/design/run.md), [`docs/plan/design/launcher.md`](../../../docs/plan/design/launcher.md)).

## 5. GPU, UI, PBR & CAD Stack

- **Rust GPU shaders ([`crates/gpu`](../../../crates/gpu), [`crates/gpu-macros`](../../../crates/gpu-macros), [`docs/future/gpu/shaders.md`](../../../docs/future/gpu/shaders.md))**: `#![no_std]` Rust shaders (`#[gpu::vertex]`, `#[gpu::fragment]`, `#[gpu::kernel]`) emitting MSL 2.4 & WGSL via `gpu::emit`; `Pod`/`ShaderStruct`/`Varyings`; phased workgroup `SharedMem` (`SharedWrite` → `.barrier()` → `SharedRead`); inline `RayQuery`/`Tlas`; deterministic CPU compute & software triangle rasterizer oracle (`gpu::cpu`).
- **UI ([`crates/blaze-ui`](../../../crates/blaze-ui))**: `#![no_std]` sans-IO relational ECS UI + Rust-authored SDF & Slug glyph GPU renderer (Metal & WebGPU).
- **PBR & CAD**: [`crates/blaze-pbr`](../../../crates/blaze-pbr) (GGX BRDF, AgX/ACES tonemap, procedural IBL/smart materials) and `crates/blaze-cad*` ([`blaze-cad`](../../../crates/blaze-cad), `blaze-cad-field`, `blaze-cad-mesh`, `blaze-cad-out`, `blaze-cad-picture`, `blaze-cad-cloth`) for SDF/CSG CAD, meshing, glTF/STL/SVG export, and ECS/Flecs scenes.

## 6. Other Essential Systems

- **Deterministic simulation ([`crates/blaze-sim`](../../../crates/blaze-sim), [`docs/plan/design/sim.md`](../../../docs/plan/design/sim.md))**: Shrinking choice-tape engine + `blaze_core::sim::Sim` + planted-bug controls. Mandatory proof (`dst-not-review`, rule 43) for concurrent, durable, crash-recovering, billing, or deleting code.
- **Linting & structural rewrites**: [`crates/blaze-lint`](../../../crates/blaze-lint) (single-pass item-grain token lints, `Finding` records, `Fix` edits) + Profile-Guided Linting ([`crates/blaze-lint/src/pgo.rs`](../../../crates/blaze-lint/src/pgo.rs)) + [`tools/astlog`](../../../tools/astlog) Datalog AST queries/rewrites (rule 13).
- **LLM-first data & fast repo context**: [`crates/blaze-tab`](../../../crates/blaze-tab) (compact tabular format over `blaze-data::Value`, 40–60% fewer tokens than JSON, sparse `_` sentinels) and **`blaze-ctx`** ([`crates/blaze-ctx`](../../../crates/blaze-ctx), [`docs/plan/design/ctx.md`](../../../docs/plan/design/ctx.md)): incremental BLAKE3/CBOR hierarchical context & hybrid search (`index`, `map`, `query "..." --budget 2000`, `area <crate>`, `outline <doc>`) emitting compact `blaze-tab` tables with exact `#Lstart-Lend` slice pointers.
- **Hermetic C import ([`crates/blaze-c`](../../../crates/blaze-c), [`docs/plan/design/c.md`](../../../docs/plan/design/c.md))**: Sans-IO `blaze::c::import!` header import without build scripts.
- **macOS hypervisor sandbox (`hvbox`)**: [`docs/plan/design/hvbox.md`](../../../docs/plan/design/hvbox.md) — experimental kernel-less Hypervisor.framework sandbox for build-script spawns (**DO NOT run**; gated after the 2026-11-16 macOS SPTM kernel panic).
