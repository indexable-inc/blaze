---
name: must_read_blaze
description: "Mandatory orientation guide for blaze. Load BEFORE doing anything wrt Rust or Cargo in this repo: what blaze is, bstd (crates/blaze-std) and its batteries, persistence/evolving schemas & VT snapshots, Instead of Standard Rust -> Use Blaze (edition = \"blaze-2026.11\") language & bstd cheatsheet with 1-line demos, pattern types, LIR/Optimizer non-LLVM optimizer and slot-based execution, the Rust GPU/UI/PBR/CAD stack, simulation/linting/C-import/blaze-ctx tooling, and logging missing features or strictness wins in agents/feature-requests.md."
---

# Must-Read Orientation: `blaze`

Read this before touching Rust, Cargo, or tooling in this repo. Also check [`agents/howto/`](../../../agents/howto/) and [`agents/kb/`](../../../agents/kb/) for your area (rule 63).

> **Live Reality ledger:** Read [`agents/LIVE_REALITY.md`](../../../agents/LIVE_REALITY.md) for live generated ground truth on tiers, CLI commands, pins, and workspace counts; regenerate with `blaze run -q -p scripts --bin reality -- '{"command": "write"}'`.

> **Feature requests & strictness rule:** If anything in blaze (language, strictness/lints, `bstd`, compiler diagnostics, tooling) would have prevented a bug, confusion, or workaround — especially where stricter checking would have caught your mistake — append a concise entry to [`agents/feature-requests.md`](../../../agents/feature-requests.md).

## 1. What `blaze` is

- Vertically integrated Rust stack owning every layer: language, `bstd`, MIR/LIR, ABI, JIT/PGO/AOT, exporter, linter, runtime, and bare-metal/unikernel VMs (kernel too). Design in full: [`docs/plan/design/bottom.md`](../../../docs/plan/design/bottom.md).
- **Workflow:** `blaze` builds, checks, tests, and smokes everything (`blaze-cli`, `blaze-launcher`, `scripts`, `bstd`, user crates) with zero `cargo`/`rustc` in normal dev (JIT-first with persisted `CodeRecord`s + PGO; `--bundle` for portable binaries; `--aot-experimental` opt-in only; full live CLI list in [`agents/LIVE_REALITY.md`](../../../agents/LIVE_REALITY.md)).
- **Storage & incrementality**: Item-grain records keyed from text before work (rule 65), written once, read in place via kernel page cache only; no in-memory dependency graph; restarts re-index nothing. A new checkout is served by the machine's own content-deduplicated store; fetching published records (`--origin`, `blaze store publish`) is built, off unless chosen.

## 2. `bstd` (`crates/blaze-std`) & Batteries

Blaze's `#![no_std]` sans-IO, explicit-allocator, capability-based standard library replacing `std`, `alloc`, and third-party crates ([`docs/plan/design/std.md`](../../../docs/plan/design/std.md), [`crates/blaze-std/src/lib.rs`](../../../crates/blaze-std/src/lib.rs)):

- **Core primitives**:
  - **Unified 0-byte-stored-allocator containers (`using alloc: Alloc<'_>` — rule 11, [`docs/plan/design/using-alloc-unification.md`](../../../docs/plan/design/using-alloc-unification.md)):**
    - One canonical container per family (`Vec<T>`, `String`, `Soa<C>`, `Map<K, V>`, `Set<K>`, `OrderMap`, `OrderSet`, `Buckets`, `Lists`, `BitCol`/`SmallTagCol`, `Box<T>`, `VecDeque`/`FlatMap`/`BTreeMap`) taking `using alloc: Alloc<'_>` (via `Provide<Alloc<'_>>`) on growing methods, paired with lexical `region tmp = Arena::new();` / `T in r` and automatic `DropWith<Alloc<'_>>` (**0-instruction drop elision** for `BumpAlloc` when `!needs_drop::<T>()`).
    - **NEVER introduce new `Unmanaged*`, `Frame*`, `A*`/`B*`, or `<..., A: Allocator>` container duplicates** (`Vec<T, A>`, `String<A>`, `AVec`, `AString`, `ABox`, `BVec`, `FrameVec`, `UnmanagedVec`, `Alloc<'a>` ADT fields) — migrate existing ones toward the unified `using alloc` types and delete duplicates (rules 11, 24, 30; enforced by `stored_alloc_adts` in `scripts/src/bin/ambient/sansio.rs`).
  - Explicit allocator handles & grants (for function args/entries, never stored in sans-IO ADTs): `bstd::mem::{Alloc, Frame, Heap, format_in}` — never implicit `Vec::new()`/`format!()` (rule 11).
  - Task context: `bstd::cx::Cx` (monotonic deadline, cancellation, span, frame); capabilities narrowed from `bstd::io::Io` (`Fs`/`Dir`, `Net`, `Clock`, `Rng`, `Env`, `Args`, `Out`, ...).
  - Linear handles (`#[blaze::linear]` / `#[blaze::consumes]`: `Scope`, `Task`, `Pending`, writable `File`, `Conn`) and `#[blaze::args]` options structs (`T::new(TOpts { .. })` with `default_field_values`, rule 83).
- **Re-exported batteries (`bstd::*`)**:
  - Collections & concurrency: `vec`, `boxed`, `rows`, `soa` (`blaze-own`/`blaze-kit`), `map`/`set`/`hash` (`blaze-hash`/`blaze-hashcons`), `id`, `bits`, `paths`, `sync` (named `RankedLock`, `Swap`, `Flight`, `Chan`), `par`, `sort` (`blaze-radix`/`blaze-sort`), `phf`.
  - Data & formats: `bstd::data` ([`crates/blaze-data`](../../../crates/blaze-data)), `bstd::cbor` ([`crates/blaze-cbor`](../../../crates/blaze-cbor)), `bstd::json` ([`crates/blaze-json`](../../../crates/blaze-json)), `bstd::toml` ([`crates/blaze-toml`](../../../crates/blaze-toml)), `bstd::tab` ([`crates/blaze-tab`](../../../crates/blaze-tab)), `bstd::record` ([`crates/blaze-format`](../../../crates/blaze-format)), `bstd::columns` / `bstd::arrow`.
  - Domain & type-level batteries: `bstd::cli` ([`crates/blaze-std/src/cli/mod.rs`](../../../crates/blaze-std/src/cli/mod.rs) — in-house `#![no_std]` `clap` replacement: const `CommandSpec` with `default_field_values`, nested subcommands, aliases, hidden flags/cmds, `default_missing_value`, typo hints, ANSI `--help`/`--version`; **always use for CLI binaries — never hand-roll `env::args` loops or add `clap`**; pair with `blaze-cli-spec` for `blaze-shell` completion specs), `bstd::ecs` ([`crates/blaze-ecs`](../../../crates/blaze-ecs)), `bstd::git` ([`crates/blaze-git`](../../../crates/blaze-git), feature `git`), `bstd::algebra` ([`crates/blaze-algebra`](../../../crates/blaze-algebra)), `bstd::pat_ty` ([`crates/blaze-std/src/pat_ty.rs`](../../../crates/blaze-std/src/pat_ty.rs)), `bstd::record_ty`, `bstd::union_ty`, `bstd::view`, `bstd::type_set`, `bstd::comptime`, `bstd::reflect`, `bstd::test` (`blaze-core::sim::Sim`, `blaze-check`, `blaze-alloc-count`, plus [`crates/blaze-sim`](../../../crates/blaze-sim) under `sim-draws`).
- **Companion crates beside `bstd`**: [`crates/blaze-vt`](../../../crates/blaze-vt) (sans-IO Ghostty-grade terminal core; [`docs/plan/design/vt.md`](../../../docs/plan/design/vt.md)), [`crates/blaze-ui`](../../../crates/blaze-ui) (ECS UI + SDF/glyph renderer), [`crates/blaze-ty/src/pat_ty.rs`](../../../crates/blaze-ty/src/pat_ty.rs) (pattern-type algebra), and planned `blaze-sh` / `blaze-shell` ([`docs/plan/design/sh.md`](../../../docs/plan/design/sh.md)).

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

> **Rollout status (check your binary before assuming syntax):**
> - **`main` (live):** `bstd` explicit-alloc containers, `Cx`/grants, `bstd::{actors,ecs,cli,data,wire,regex,pat_ty,record_ty,union_ty,view,comptime,reflect,test}`, `crates/{blaze-sim,blaze-verify}`, `edition = "blaze-2026.11"` prelude, `where const { COND }`, `A | B` error unions, `#[blaze::{linear,must_handle,drop_with,sans_io,pure,trust}]`, `#[repr(wire)]`/`#[repr(soa)]`, `requires`/`ensures` parsing, `blaze-lint` (`as_cast`).
> - **`Wave 3` (landing on `edition = "blaze-2026.11"`):** `using`/`with` DI, `region`/`'self`/`'module`/`'program`/`Owned`, union smartcasts & literal unions, structural record spread/omission/defaults, `.Variant`/`u1..u127`/`bstd::enum_int`/denied `as`, comptime `Type` synthesis + item-level `comptime for` + `PureIr`/`bstd::autodiff`, `by`/`?:`/`|>`/`errdefer`/`f""`/`become`/view borrows, `unsafe fn ... requires` + `#[blaze::proof]`/`blaze::unproven_unsafe`/`blaze prove --tcb-audit`, `law`/`proof`, `PatternDomain<T>`, `re"..."`, `.do`/`machine`/`Cx::scope`/`supervisor_scope`/`with_timeout`/`CancelToken`/`race`/`actors::scope`, `TimeTravelVolume<D>`, `crates/blaze-db`, `bstd::{vfs,program,alloc_stacks,frame,graphql}`.
> - Item-layer & refinement ledgers: [`docs/plan/design/extensions.md`](../../../docs/plan/design/extensions.md), [`docs/plan/design/refined-values.md`](../../../docs/plan/design/refined-values.md).

| Instead of Standard Rust | Use Blaze (`edition = "blaze-2026.11"`) | Status |
|---|---|---|
| Globals, thread-locals, `Arc<Mutex>`, extra `<A>`/`<C>` generic params | **Capabilities & Scoped DI (`using` / `with`)**: `using alloc: Alloc<'_>`, `using clock: Clock`, `using ord: Ord<T>` + `with ord = ReverseOrd` | `Wave 3` (`Cx`/grants on `main`) |
| `ouroboros`, `Pin` self-refs, fake `'static` on dylibs/JIT | **Unified Regions & Lifetimes**: `region tmp = Arena::new()`, `T in r`, `'self`, `'module`, `'program`, `Owned`, `with_loaded_module` | `Wave 3` |
| Wrapper error enums, lossy `map_err`, nested `match` pyramids, string flags | **Structural Unions, Smartcasts & Literal Unions**: `A \| B`, `if x is Err { return x; }`, `"GET" \| "POST"` (1-byte `u8` tag + `Option` niche) | `A \| B` `main`; smartcast/lit `Wave 3` |
| Builder boilerplate, duplicate DTO structs | **Structural Records, Multi-Spread, Omission & Defaults**: `{ ..A, ..B, -b }`, `.{ ..a, ..b, port: 443 }`, `port: u16 = 443` | `Wave 3` (`bstd::record_ty` `main`) |
| `MyLongEnum::Variant`, `as` casts (denied on `blaze-2026.11`), `num_enum`/`strum` | **Inferred Enums & Zero-`as` Ints/Enums**: `.Variant`, `u1..u127`, `bstd::enum_int::{to_int, from_int}` | `Wave 3` (`as_cast` lint `main`) |
| `macro_rules!` / proc-macros, `rkyv`, manual `Partial`/DTO/AD codegen | **Comptime Type Synthesis & Item-Level `comptime for`**: `comptime fn(T: Type) -> Type`, `Type::struct_from`/`enum_from`, `Partial<T>`/`Pick<T, ...>`/`Omit<T, ...>`/`Required<T>`, `KeyOf<T>` + `T[K]` (`bstd::keyof`), `Borrowed<'a, T>`/`BorrowedExcept`, `Archived<T>` (`bstd::archive` verify-once), `comptime for`, `PureIr` (`bstd::autodiff`) | `Wave 3` (`bstd::{comptime,reflect}` `main`) |
| Manual forwarding impls, `.unwrap_or_else`, nested calls, RAII rollback guards, `format!`, recursion/loop hacks, split-struct borrows | **Ergonomic Sugar (100% Rust-superset)**: `impl T for W by self.inner`, `try { a?.b?.c } ?: def` (keeps `?.`/`??` untouched), `\|>` pipe, `errdefer`, `f"..."`, `become` tail calls, views `&mut self.{a, b}` / `&self.{.. - cache}` | `Wave 3` (`bstd::view` `main`) |
| Unaudited `unsafe`, doc-only trait laws, runtime regex compilation | **Safety, Contracts & Patterns**: `unsafe fn ... requires(idx < len)` + `#[blaze::proof(...)]` / `#[blaze::trust(unsafe, reason = "...")]` (`blaze::unproven_unsafe` warns; `blaze prove --tcb-audit`), `law`/`proof` Lawful Traits, `PatternDomain<T>`, compile-time DFA `re"..."` | `Wave 3` (`trust`/`requires` parse `main`) |
| `tokio`/`select!`, `libsqlite3`, ad-hoc fs/pipes/heaps, hand-rolled framing/ECS/GraphQL | **Direct-Style Concurrency & Composable `bstd`**: `.do` + `machine` + `#[blaze::linear]` + `Cx::{scope,supervisor_scope}`/`with_timeout`/`CancelToken`/`race` + `bstd::actors` (`Inbox` + passive `wait_any` + `actors::scope`); `TimeTravelVolume<D>` + `crates/blaze-db` (pure SQL, 0 `libsqlite3`) + `bstd::vfs` (`BlockFs`/`MountTable`/`WorldFork`); `bstd::program` (`TypedProgram`/`.pipe()`/`run_edge`); `bstd::alloc_stacks` (`SizeClassAlloc`/`DualStackAlloc`/`VirtualStackAlloc`); `#[repr(wire)]`/`#[repr(soa)]` + `bstd::{frame,ecs,graphql}` | `actors`/`ecs`/`linear`/`repr` `main`; rest `Wave 3` |

```rust
// Capabilities & Scoped DI (zero globals / Arc<Mutex> / allocator generics)
fn sort_now<T>(xs: &mut [T]) using (alloc: Alloc<'_>, clock: Clock, ord: Ord<T>) { /* ... */ }
with ord = ReverseOrd { sort_now(&mut items); }

// Unified Regions & Lifetimes (zero ouroboros / Pin / fake 'static)
region tmp = Arena::new();
let scratch: Vec<u8> in tmp = Vec::new();
struct Parsed { buf: Box<[u8]>, toks: Vec<&'self str> }
with_loaded_module(so, |m: &'module Mod| -> Owned<Summary> { m.run() });

// Structural Unions, Smartcasts & Literal Unions (1-byte u8 tag + Option niche)
type Method = "GET" | "POST";
fn load(p: &Path) -> Data | IoErr | ParseErr { let r = read(p); if r is IoErr { return r; } parse(r) }

// Structural Records, Multi-Spread, Omission & Defaults
type Endpoint = { ..BaseCfg, ..TlsCfg, -legacy_flag, port: u16 = 443 };
let ep: Endpoint = .{ ..base, ..tls, port: 443 };

// Inferred Enums & Zero-`as` Ints/Enums (`as` denied on blaze-2026.11)
let mode: Mode = .Fast; let bits: u7 = u7::try_from(n)?;
let tag: u8 = bstd::enum_int::to_int(mode); let back = bstd::enum_int::from_int::<Mode>(tag)?;

// Comptime Type Synthesis, Item-Level `comptime for` & PureIr (zero macro_rules! / proc-macros)
comptime fn Patch(T: Type) -> Type { Type::struct_from(Partial::<Omit<T, "id">>::fields()) }
type UserView<'a> = BorrowedExcept<'a, Pick<User, "id" | "name">, "id">;
type WireUser = bstd::archive::Archived<Required<User>>; // verify-once zero-copy rkyv
fn field<K: bstd::keyof::KeyOf<User>>(u: &User) -> &User[K] { &u[K] }
comptime for T in PRIM_TYPES { impl Marker for T {} }
const DF: PureIr = bstd::autodiff::grad(loss_ir);

// Ergonomic Sugar (100% Rust-superset; Elvis `?:` leaves `?.` and `??` untouched)
impl Read for BufWrap by self.inner { fn flush(&mut self) -> Result<()> { self.inner.flush() } }
let host = try { cfg?.net?.host } ?: "127.0.0.1";
let out = raw |> parse |> filter(|r| r.ok);
errdefer { txn.rollback(); }
let msg = f"user {u.name}: {xs.len()}";
fn step(s: State) -> Out { become next_step(s) }
fn sync(&mut self.{a, b}, ro: &Self.{.. - cache}) { /* disjoint field borrows */ }

// Safety, Contracts, Lawful Traits & Compile-Time Patterns
unsafe fn get_at(p: *const u8, len: usize, idx: usize) -> u8 requires(idx < len) { *p.add(idx) }
#[blaze::proof(idx < buf.len())] let b = unsafe { get_at(buf.as_ptr(), buf.len(), idx) };
#[blaze::trust(unsafe, reason = "FFI ABI invariant")] extern "C" { fn ffi_tick(); } // `blaze prove --tcb-audit`
trait Monoid { fn id() -> Self; fn op(self, r: Self) -> Self; law assoc(a, b, c) { op(op(a,b),c) == op(a,op(b,c)) } }
impl Monoid for u64 { fn id() -> u64 { 0 } fn op(self, r: u64) -> u64 { self + r } proof assoc(a, b, c) {} }
const EMAIL: PatternDomain<&str> = re"^[a-z0-9._+-]+@[a-z0-9.-]+$";

// Direct-Style Concurrency & Composable bstd Storage / Allocators / Pipelines
let res = Cx::scope(|s| race(with_timeout(ms(50), fetch.do), fallback.do)); // machine, CancelToken, supervisor_scope, actors::scope
let vol = TimeTravelVolume::new(disk); let fs = BlockFs::mount(vol); // + MountTable, WorldFork, crates/blaze-db
let pipe = TypedProgram::new(parse).pipe(eval).run_edge(input); // + bstd::alloc_stacks, #[repr(wire/soa)], bstd::{frame,ecs,graphql}
```

- **Effects & verification summary**: `#![blaze::sans_io]`, `#![blaze::pure]`, effect rows `expect(panic, alloc, block, diverge)` ([`crates/blaze-ty/src/effect_ty.rs`](../../../crates/blaze-ty/src/effect_ty.rs)), linear handles (`#[blaze::linear]`, `#[blaze::consumes]`), and Lean theorems (`#[blaze::theorem]`) as extra evidence alongside a DST (rule 43).

### Pattern & Refinement Types (`T is PAT`)

Unified single-value refinement surface in [`crates/blaze-ty/src/pat_ty.rs`](../../../crates/blaze-ty/src/pat_ty.rs) and [`crates/blaze-typeck`](../../../crates/blaze-typeck), with a portable zero-cost `#![no_std]` library counterpart in `bstd::pat_ty` ([`crates/blaze-std/src/pat_ty.rs`](../../../crates/blaze-std/src/pat_ty.rs)):

- **`IntPatTy`** (`u32 is 0..=100`, `usize is 1..`): zero-cost same-layout canonical sorted disjoint intervals, free widening (`T is 1..=10 <: T is 1.. <: T`), niche optimization (`Option<u8 is 0..=100>` = 1 byte), exact bridge to packed `u1..u128`.
- **`VariantPatTy`** (`Conn is Conn::Open { .. } | Conn::Draining { .. }`): bitset enum narrowing (`<= 64` variants), direct single-variant field access (`sole_variant`), flow-sensitive `match` exclusion, and `&uniq` whole-write guard preventing escapes from `PAT`.
- **`ConstSetPatTy`** (`SemVer is in VERSIONS`, `&str is in ["1.1.1", "1.2.2"]`): canonical sorted/deduped finite sets of `StructuralPartialEq` compile-time constants; free subset subtyping (`OLD <: ALL <: T`), flow-sensitive `match` exhaustiveness (`narrow_exclude` + `missing_members` witnesses), and strict `&uniq` field + whole write guards.
- **Portable `bstd::pat_ty` today (`#![no_std]`, zero `unsafe`)**: `ValueSet<T>`, `FinitePat`, `#[repr(transparent)] InSet<T, S>` (exposes `Deref<Target = T>`, never `DerefMut`), and `bstd::define_value_set!`:
  ```rust
  const VERSIONS: [SemVer; 3] = [SemVer(1, 1, 1), SemVer(1, 2, 2), SemVer(3, 4, 5)];
  bstd::define_value_set! { pub struct KnownVersions: SemVer = &VERSIONS; }
  let v = bstd::pat_ty::InSet::<SemVer, KnownVersions>::refine(VERSIONS[1]).unwrap();
  // `v` derefs to `&SemVer` with zero wrapper overhead; `v.widen()` returns `SemVer`.
  ```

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
- **macOS hypervisor sandbox (`hvbox`)**: [`docs/plan/design/hvbox.md`](../../../docs/plan/design/hvbox.md) & [`crates/blaze-proc-macro/src/spawn_hvbox.rs`](../../../crates/blaze-proc-macro/src/spawn_hvbox.rs) — experimental kernel-less Hypervisor.framework sandbox for build-script spawns (**DO NOT run**; gated after the 2026-11-16 macOS SPTM kernel panic).
