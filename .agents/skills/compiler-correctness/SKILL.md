---
name: compiler-correctness
description: "Load before changing the front end, optimizer, LIR, codegen, linker, cache keys, diagnostics, proc macros, build scripts or sandbox. Default to Blaze type proofs for bounds, verified inputs (`#[blaze::verified_by(fn)]`), linear transitions, region roles, capabilities and lossless errors. Pair native `requires`/`ensures`/`invariant` contracts checked by `blaze-prove` (`blaze check --verify`: `blaze-verify::solver` + `blaze_cert::bv_lrat`) with runtime tests under 5 seconds and `blaze-sim` differential oracles. Covers Rust semantics, deterministic item keys, optimizer responsibilities and native confinement. See memory-and-data for stored records and function-result caching."
---

# Compiler correctness

## prevent-by-construction-invariants

1. **Reflected Keys & Split Transient/Semantic Caching.** Derive cache and record keys by
   reflecting typed input structs (rule 21). Never hand-assemble `h.part(...)` lists. With
   `Result<Result<V, SemanticFail>, InfraMiss>`, only the inner result is cacheable. A missing
   record is a transient `InfraMiss`, never a terminal semantic failure. Construct persisted
   summaries only via `VerifiedSummary::compute(bytes)` from verified raw bytes, never from
   independent `(summary, bytes)` fields.
2. **No Ambient `Default` or `Option<T>` Ambiguity on Authority/Edition/Layout.** Require
   `using target: TargetLayout` for `Prim::Ptr` layout. Expose no parameterless target defaults
   or `Default` for authority or edition types (`FnAuthority`, distinct `CallerEdition` and
   `CalleeEdition`).
   Where absent metadata must fail closed, replace `Option<T>` with an explicit enum
   `Known(T) | Unmarked | MissingMetadata` and reject `MissingMetadata`.
3. **Single Source of Truth, Exhaustive Shared Enums & Linear Gate Tokens.** Share one exhaustive
   qualifier/IR enum across parser → ZIR → front end. Deny `wildcard-enum-match` on finite enums
   workspace-wide in every edition. Use typed structural accessors, never flat token
   scans across attribute trees. Keep edition `HardError` distinct from advisory `LintRule`.
   Require every path, including bodyless and specialized paths, to consume a linear
   `EditionChecked` token. Generate stage and workspace graphs from metadata, never mirrored
   tables. Deny `blaze::test_only` so every production pass, driver and handler has a live
   non-test caller reachable from its real production entry point (rule 102).
4. **Lossless Union Errors & Cold Trails.** Propagate structured causes as `ErrA | ErrB` via
   `?`. Attach context with `expr? with (k: v)` on the cold `TrailId` carried by
   `Conv::BlazeResult`, leaving the static error type unchanged. Never discard a payload with
   `map_err` or swallow a failed check with `.ok()` or `continue`.

## no-rustc (rule 1)

blaze never runs rustc: no function, crate, std, build script, proc macro, test or link step goes to
rustc, rustdoc or a cargo that runs them. Each place that still does is a bug with a `no-rustc`
issue, to be removed, never extended.

See [docs/no-rustc.md](../../../docs/no-rustc.md).

## superset-of-rust (rule 4)

Own every layer from source to running code, never by narrowing what blaze accepts: every program
the pinned nightly builds must build under blaze, with the real std, C dependencies, build scripts
and proc macros, and run correctly. Correct means what the Rust language and the pinned standard
library define (the reference, the library's documented behavior, the program's own tests), not
whatever rustc and LLVM happen to produce: there is no rule that blaze behaves as rustc does. Where
rustc or LLVM is wrong, unreliable or unspecified (a miscompile, a float type a target gets wrong,
an order nothing promises), blaze does the correct or the better thing and says so in the design;
where real code depends on a behavior, blaze keeps it because the code depends on it, not because
rustc does it (`useful-not-parity`). The other differences are sandboxing and soundness: where rustc
accepts a program because of an objective bug in rustc (a soundness hole that lets safe code cause
undefined behavior, such as rust-lang/rust#25860, or another clear safety defect), blaze refuses it
with a hard error naming the hole, never by default copying the bug; a mere disagreement with
rustc's design is not such a bug. Superset means blaze may also accept more than Rust: an extension
(new syntax, attributes, semantics) only has to work under blaze, never under rustc, as long as it
is opt-in and changes nothing for a program that doesn't use it.

Read manifest policy from `PackageEdition` in `crates/edition`. Syntax-only `Edition`
loses the Blaze choice. For `edition = "blaze-2026.11"` and later, enforce the ban on
`macro_rules!` and procedural macros (`denies_macros()`). Use `#[blaze::reflect]` and
`inline for` to synthesize structs and enums in `comptime fn(...) -> type`
(`enables_comptime_type_fns()`). Both queries are false for Rust 2015–2024.
Verify enforcement independently of the policy flags.

- Deny production `unwrap`, `expect`, `todo!`, `unimplemented!`, `unreachable!`, `panic!`,
  unchecked indexing and narrowing `as` casts (`denies_prod_panics`).
- Default to `#![forbid(unsafe_code)]` (`forbids_unsafe_by_default`). Use semantic
  `Published*` atomics and `#[blaze::linear]` FDs.
- Bound wire allocations with `WireSlice::checked_reserve_count` and recursion with
  `Depth<MAX>` (`enforces_bounded_wire_alloc`).
- Use `OrderMap` for output and hashes. Never depend on unordered `HashMap::iter`
  (`requires_deterministic_collections`). Keep spans item-relative with `RelSpan`.
- Exclude NaN and infinity with `FiniteF32`/`FiniteF64`. Require `Align` for power-of-two alignment.
- Enforce `denies_finite_enum_wildcards` independently of the workspace ban (invariant 3).
  Mark bootstrap crates `#[blaze::stage0]`.

See [docs/no-rustc.md](../../../docs/no-rustc.md).

## useful-not-parity (rule 5)

rustc and cargo are references, never specs. Judge everything blaze does by how useful it is to the
person or agent using it, not by how closely it matches them: errors, warnings, lints, CLI commands
and flags, printed and JSON output, progress, the target directory's layout, file formats, caches,
symbol names, debug info, what a build or test run does and in what order. Match them only where
real code or tools depend on it (a program's behavior, a published crate's manifest, an editor
reading the JSON); everywhere else pick the better design and delete the copy. Their style is no
constraint either: how cargo or rustc words, colours, lays out or orders a message, a progress line,
a summary or a flag is not a reason for blaze to do the same; design it as blaze would from scratch
— **everything LLM-first** with maximal high-bandwidth structured primitives (even when alien to
normal human tools), and whenever a command or view IS something humans run or see directly, make it
genuinely clear and great for humans while always also providing an optimal, full-power LLM-native
interface to the exact same data/capabilities (`scripts-take-typed-input`, never weakening LLM power
for human ergonomics) — and change it freely when a better way is found. Tests check what makes the
result useful and correct, never that it equals rustc's or cargo's. `superset-of-rust` still holds
what blaze accepts: every program the pinned nightly builds still builds, and runs correctly by
Rust's semantics, except one that only builds through a rustc soundness bug.

## blaze-uses-its-extensions (rule 6)

Break public APIs across `bstd`, compiler crates, runtime and tools whenever a cleaner,
safer or canonical abstraction exists. Port all callers together. Delete compatibility
shims, deprecated aliases and duplicate shapes.

Default to Blaze proof primitives in compiler crates, libraries, tools and tests. Start with the
signature that rules out an invalid call. Check that Blaze rejects a raw input at a verified sink,
a lost linear obligation on early return and an ambient effect in a pure function.

Keep core crates (`blaze-cli`, `blaze-launcher`, `scripts` and core libraries) source-compatible
with the pinned nightly (`pins/toolchain`, `blaze-builds-blaze`). Register tool attributes with
`#![register_tool(blaze)]` (`#[blaze::pure]`, `#[blaze::linear]`, `#[blaze::sans_io]`,
`#[blaze::consumes]`, `#[blaze::verified_by(fn)]`). Gate Blaze-only syntax with `#[cfg(blaze)]` while preserving the same
invariant through private constructors and typed interfaces. Use full syntax directly in
`edition = "blaze-2026.11"` crates, apps, demos and extension tests. Build and test with `blaze`.

Trace [pipes and postfix match](../../../docs/plan/design/edition.md#pipes-and-postfix-match)
through each stage. `x |> f(a)` lowers to `f(x, a)`. Syntax recognizes a direct slot in
`x |> f(a, _)`, a piped scrutinee in `x |> match { ... }` and postfix `x.match { ... }`.
Parser acceptance alone establishes neither lowering nor formatter support.

## sandbox-everything (rule 9)

Confine build scripts, proc macros, user programs and REPL input. Refuse execution
when the required sandbox is unavailable. Record file and environment reads.

The target tiers are compile-time reflection in Blaze code (Tier 0), AArch64
software fault isolation for pure Rust (Tier 1), and owner-authorized hypervisor
isolation for native tools, unsafe code and FFI (Tier 2, `hvbox` on macOS).

Today the [proc-macro host](../../../crates/blaze-proc-macro/src/host.rs) runs
`verified-safe` modules in process with explicit grants. Expansion of `sfi-verified`
modules fails because the executor is unavailable. Other modules run in an
OS-confined worker (Seatbelt on macOS, Landlock and seccomp on Linux).

External tools or libraries enter only
as pinned native inputs (`[workspace.metadata.blaze.native.<name>]`,
docs/plan/design/native-inputs.md) mounted read-only at `/native/<name>`.

See [docs/plan.md#8-user-code-is-sandboxed-and-its-reads-are-its-key](../../../docs/plan.md#8-user-code-is-sandboxed-and-its-reads-are-its-key).

## proc-macros-on-wasm (rule 10)

Apply rule 9 to crates.io proc macros. Test expansion against the constant evaluator.
Keep manifest rejection (`forbids_scripts_and_proc_macros()`)
separate from the language policy (`denies_macros()`).

See [docs/plan/design/proc-macros.md](../../../docs/plan/design/proc-macros.md).

## keys-cover-every-input (rule 21)

A query key, store key, fold key or template key covers every input its value depends on, including
the data a constant points to and the identity of a closure callee. Two different values under one
key is a refusal with a typed error, never an overwrite, and the fix is the key, never the check.

## deterministic-output (rule 25)

Nothing of the machine is in what is kept or shared: no absolute path, host name, user, time,
address or thread order in a key, a record or an output. Two builders of one key, on any machine,
produce byte-identical values: that is what lets the machine's store keep one copy for every
checkout, and a remote cache, where one is chosen, serve a record instead of making it, so it is a
protocol requirement, and a push refuses a key whose bytes differ from what the cache holds. How:
make a path relative to its root (the workspace, the toolchain, the registry archive) before it
enters a key; fill a time or an absolute position in only when printed; order by construction, never
by arrival. No output (an object, a diagnostic's order, a store key, a profile row's identity)
depends on hash-map iteration order, thread timing, addresses or the wall clock. Hashers have fixed
seeds, except a table whose keys an attacker may pick (names, paths, literals), which is keyed by a
`blaze_hash::SipKey`: random when nothing persists its layout and nothing output depends on where a
key lands, or `blaze_ids::index_key` of its content when an image lays it out; a hot one may instead
be adaptive (`blaze_hash::adaptive`): the fixed hash until a lookup walks a run no honest keys make,
then a random `SipKey` for good. Anything iterated into output is sorted or ordered by construction;
a test builds twice and compares bytes.

## semantics-in-front-end (rule 31)

Language semantics (ZIR and AIR building and passes, borrow checking, const eval, layout,
code-identity hashes) go in the front end's crates in `crates/` (`blaze-scope`, `blaze-solve`,
`blaze-ty`, `blaze-typeck`, `blaze-zir`, `blaze-flow`, `blaze-borrow`,
`blaze-consteval`), in a crate of their own where possible. They ask for items only through
`blaze-surface`'s traits `Items` and `Source` (docs/plan/design/bottom.md), every answer a record
keyed from text before the work (`outputs-are-records`). Codegen, the store, the driver, cargo
integration and the runtime stay outside the front end.

See [docs/contributing.md#where-new-code-goes](../../../docs/contributing.md#where-new-code-goes).

## library-over-language (rule 32)

Before adding an attribute, intrinsic or special case to the compiler, write the feature as library
code on what the language already has: traits, generics, const eval, compile-time reflection
(`core::mem::type_info`), allocators, effects and the purity proof. When it cannot be written that
way, the language is missing a primitive: add the smallest general one that makes the library
possible (nightly's API where one exists, otherwise an opt-in blaze extension), and keep the set of
primitives small. The compiler proves and exposes facts (purity, code identity, layout, reflection);
policy (caching, storage, hash formats, how code is executed) lives in libraries anyone can read or
replace. Example, a design and not yet code (docs/plan/design/comptime.md; the first `blaze-cache`
crates were deleted on 2026-10-30): a `Canonical` trait is library code over `type_info`, and
`#[blaze::cache]` lowers to a call on a library `Executor`; the compiler generates neither the
hashing nor the caching.

See [docs/contributing.md#where-new-code-goes](../../../docs/contributing.md#where-new-code-goes).

## own-the-language (rule 55)

Use Blaze's type system first across the stack. Put reusable abstractions in `bstd` and port all
callers together. When a guarantee needs compiler support, extend the smallest general primitive
(rule 32). Keep extensions opt-in for plain Rust. Apply the
[compiler invariants](#prevent-by-construction-invariants) throughout.

1. **Capabilities.** Lower `#[track_caller]` (`using caller: Location`), trait witnesses and
   `using alloc` through one `using` mechanism. Distinguish `Scratch` and `Stretch` by region type
   so temporary storage cannot escape. Use `region` and `DropWith<Alloc<'_>>` for teardown.
   Keep `using fs` and `using env` in drivers. Check `#[blaze::pure]` transforms and sans-IO cores
   at compile time so daemon and test runs depend only on supplied inputs.
2. **Refinements.** Express bounds and IR subsets as `T is P` (e.g. `u16 is 0..64`). Share
   pattern types for `Expr`, `Pat`, `Def`, `Op` and `PNode`. Require proof of semantic checks at
   sinks (rule 74).
3. **Linear typestate.** Lower `Drop`, `DropWith` and `#[blaze::linear]` through one
   `LinearObligation`, and async, actors and generators through one `machine`. Require each
   irreversible transition to consume the prior state. Across `?`, retain the obligation in an
   owner variant (`TxState::Publishing`) or return a progress token (`ReadProgress`). Every path
   must discharge or transfer it. A bare `bool` cannot enforce recovery.

Change pinned `std`/`core`/`alloc`, MIR/LIR, ABI, JIT, runtime, builder or CLI as needed to
eliminate workarounds. Remove copies, boxing, locks, duplicate IRs and runtime indirection
introduced solely to express a static fact. Prefer in-process primitives over extra ISAs, JITs,
child processes or libc interposition. Use `bstd` in tools, apps, demos, passes and harnesses.

Build a missing primitive in its canonical home in this lane or start its lane immediately.
Track it in a decision row. Allow an interim form only while that work runs. Mark it in place
(`// when <piece> lands: <what changes>`), list it in the report and decision row, and remove
it when the primitive lands. Flag large work explicitly (`flag-jank-or-monumentous-in-all-caps`).

See [docs/plan/design/edition.md](../../../docs/plan/design/edition.md).

## reflection-first (rule 56)

Aggressively use Blaze compile-time reflection (`inline for (name, field) in v`, `inline for (name,
field) in dst`, `zip_fields`, `core::mem::type_info`) — NOT hand-written boilerplate, auto traits,
proc macros, bridge macros, or copy-pasted per-type match/encode/decode/hash/diff/visit/SOA logic —
to eliminate jank and duplicate code across blaze, `bstd`, and pinned `std`/`core`/`alloc`. Any
property or operation that follows from a type's shape (binary record encoding/decoding, content-key
hashing, `SoA`/`CSR` column packing, layout/alignment/version checks, zero-copy validation,
`Acyclic`/capability/purity proofs, diffing, tracing/debug formatting, live-patching) MUST be
written ONCE as a generic function over compile-time reflection and reused everywhere, deleting the
hand-rolled copies (`whole-ports`, `one-concept-one-home`). Never write a Rust bridge macro (e.g.
`reflect_struct!`) or `#[derive]` workaround just to compile with `rustc`: compile with `blaze` and
use comptime reflection directly (`blaze-builds-blaze`). Whenever reflection cannot yet express a
pattern cleanly (a missing `type_info` query, enum/variant/tuple/field-attribute introspection,
const-generic bound, or body inspection), extending reflection IS the primary work
(`own-the-language`) — never leave hand-rolled jank standing in its place.

See [docs/plan/design/comptime.md](../../../docs/plan/design/comptime.md).

## granular-caching (rule 65)

**Partition-Invariance Law (Item-Granularity Speed Floor):** For any item DAG $G=(I,E)$ and any
crate/file partition $\Pi$ (from $1$ mega-crate/mega-file to $|I|$ micro-crates/micro-files): (1)
**Cold span invariance:** $T_p(G,\Pi) = O(W(I)/p + T_\infty(G_{\text{item}}))$ — zero crate-level or
file-level serial loops or barriers ($\max_\Pi T_p / \min_\Pi T_p \approx 1$); (2) **Incremental &
store invariance:** $T_{\text{inc}}(\Delta,\Pi) = O(|\text{Cone}_G(\Delta)|)$ — independent of
enclosing crate size $|C|$, file size $|F|$, and store size $|S_{\text{store}}|$.

Whatever blaze keeps to avoid work (a body, inference, MIR, a signature, an impl table, a name
table, a unit record, compiled code) is keyed at the grain of the smallest thing that can change
alone: a function, a type, an impl, a name, a module's scope. The key is computed from text before
the work it saves runs: the item's own tokens (positions item-relative, `item-relative-positions`),
and for each name it mentions the key of what that name resolves to in its scope (absent is a
resolution too), plus the settings that change its meaning (edition, cfg, target, tool). Finding an
entry costs hashing that text and one lookup, never a replay of the work or a walk over recorded
reads. A list of traced reads is kept only for what text cannot name: a build script's run and a
proc macro's expansion (the files, variables and outside state they read), and the environment; such
a record is keyed by the code's identity and its declared inputs, and its traced reads are checked
on the next use. Where a text key is coarser than the reads would be (a macro outside item position,
a common name whose edit moves many keys), the coarseness is measured and stated in the design,
never patched by adding traced reads to front-end results. Editing one function misses that
function's entries and those of the items that read the part that changed, and nothing else: not the
rest of its crate, not the crates above. A key at crate level (a crate's content key, an image key,
a whole-interface digest) is never the key of an entry; it may stand in front as a quick first check
that nothing in the crate moved, and a crate may be the container entries are packed in for storing,
pinning and exporting. Two forms for one thing (a coarse one for quiet crates and a fine one for
edited ones) is a duplicate to merge into the fine one. An existing crate-keyed cache is a defect to
fix when met. Test it by counts: edit one item of N in a crate and N-1 entries hit with none of the
saved work run, with a control keyed by the crate that misses all N.

See [docs/plan/design/end-state.md#d159-one-body-one-store-one-answer-form-code-made-ahead](../../../docs/plan/design/end-state.md#d159-one-body-one-store-one-answer-form-code-made-ahead).

## item-relative-positions (rule 71)

A position kept in a key or a record (a diagnostic, a span, a body record, a debug-info line, a
panic location) is the item's path (the function's, the impl's, the type's) and an offset from the
item's start. It becomes `file:line:col` only at the last step, printing or emitting, from the file
image's line table. So an edit above an item (a comment, a new function) changes that file's line
table and nothing keyed by its items: a comment edit reparses one file and reuses every body record.
Where the program can observe an absolute position (`line!()`, `column!()`, `Location::caller`, a
panic message), the absolute value is filled in late from the line table, at the one site that needs
it, or is an input of that one record's key; it is never left out of the key
(`keys-cover-every-input`). A printed error still carries the file and line
(`errors-name-the-thing`), worked out when it is printed. A type for each kind of position
(`item-relative` and `absolute` as different types) keeps the two from mixing
(`type-then-lint-then-rule`).

## verify-once (rule 74)

**Make the checker the sole constructor.** Consume unchecked input and return a proof bound to
the exact value and its snapshot, boot or generation. Use `#[blaze::verified_by(fn)]` or a private
constructor. The checker accepts only unchecked input and the sink accepts only the proof.

- Require `ClosedBundle` before publishing, `CheckedValue` before using a validated constant,
  `CodeUnit` for a complete code digest and `CompleteListing` for a directory digest.
- Only a fully drained search may produce `ExhaustedWorklist` for a negative inference or cache
  entry. Depth or step exhaustion returns typed `Limit`. Never treat incomplete work as absence.

- **Untrusted proposer + tiny `O(n)` fail-closed checker:** pair fast, aggressive emitters and
  optimizers with small linear validators (`SfiAArch64_v1`/`SfiX86_64_v1`, translation validators,
  VOPR oracles) backed by a deterministic fallback rather than trusting complex lowering or
  expanding the TCB. Any validator rejection fails closed into the deterministic fallback.

**Prove the transformation once.** Use native `requires`, `ensures`, `recommends`, `decreases`
and `invariant` clauses (with named return `-> (r: T)`) checked by `blaze-prove`
(`blaze check --verify`), backed by `#![no_std]` `blaze-verify::solver` (QF_IDL, congruence
closure and intervals) and `blaze_cert::bv_lrat` (native bitvector CDCL+LRAT for LIR translation
validation, never Z3), for pure LIR/codegen algebraic and bitwidth rewrites and small
state-machine protocols. Check equivalence at the target width, including signedness, overflow
and shift bounds. For protocols, prove the initial `invariant` and its preservation on each
transition, including failure. An inconclusive result proves nothing. Pair each proof with
`< 5 s` runtime boundary tests and `blaze-sim` differential oracles comparing the production path
with reference results or allowed transition traces.

**Reuse verified work.** Count checks and recomputations by kind per request. Have the simulation
oracle reject a second check of the same fact in one snapshot.

- An equal, complete key ends the lookup. Descend only through changed parents. A certified
  request, unchanged crate surface or valid unit manifest covers its children. Verify a read
  list once per item and snapshot and file the result under the new key.
- Trust segments written by this process. Verify prior-boot segments in full once per boot and
  fetched signatures and digests once at fetch. Record the result in the manifest. Reads within
  a verified segment need no further check.
- Rehash files only on changed stamps (apply the racy-stamp rule). With a watcher journal,
  inspect only named paths. Reuse records across requests without retaining reconstructible
  state. Skip duplicate writes and keep syncs off the edit path.

See [docs/plan/design/bottom.md](../../../docs/plan/design/bottom.md).

## findings-are-records (rule 81)

**Run semantic lints on typed ZIR/AIR.** Scan tokens only for lexical and syntax hygiene.
Hand-rolled scanners misread nested closures, `|>`, `r#ident` and attributes. Tokens cannot tell
whether `map_err` converts between unit errors or discards an `AllocFailure` payload.

Cache each finding by body key, pass, version and inputs read beyond the body. Omit lint levels
and use `item-relative-positions` so level changes and item moves leave keys unchanged.
Run passes with any lint at deny or above before answering, advice immediately after. Run costly
checks in the background on the command snapshot. New commands cancel them. File changes never
start them (`act-on-snapshots`). Report pending work in every reply. Plain Rust adopts checks via
`step = "rust" | "suggest" | "edition" | "strict"` in `[workspace.metadata.blaze.lints]`.
`blaze::suggest` recommends blaze features or tighter types. Start with a few lints on the item
layer (docs/plan/design/bottom.md, "Diagnostics and lints", end-state.md, D164).

## alarm-on-any-compile-failure (rule 90)

Whenever any target repository, workspace, or crate fails to compile, exits non-zero, or leaves even
a single item unchecked (including partial checks, missing sandboxed macro or build-script
or `CrateScope` records, failing build scripts or proc macros, or incomplete typeck/borrowck), flag
it prominently at the top of your reply in clear plain English (no siren emojis or ALL CAPS). Never
bury partial compilation failures in footnotes, never treat a subset passing as the whole repo
working, and never report benchmark timings from an incomplete check without explicitly naming the
repo, exit status, unchecked item count, and root cause upfront.

For bootstrap AIR/LIR `Select(NoImpl)` errors, read the trait and method lines below the
failing body's name. `describe_selection_error` in `crates/blaze-bootstrap/src/front.rs`
prints each indexed item's name and source location when available.

## failing-e2e-first (rule 102)

Apply the live-caller requirement (invariant 3) across compiler passes, runtime, transports,
incremental caches, remote CAS, protocols, `bstd`, CLI, UI, GPU drivers and apps.

- Before implementing or parallelizing any user-facing or cross-layer feature or fix, trace
  every stage from the production entry point to the backend (parser → body-build/typeck →
  lowering → IR → backend for the compiler). Write one minimal E2E acceptance
  test through that entry point and observe it fail at the missing connection. Never route a
  test or demo through a legacy path or macro shortcut.
- Mark decisions, session guards, handles and plans from cores or builders `#[blaze::linear]`
  or `#[must_use]`. Callers must consume them. Forbid no-op replacements, stub callbacks and
  placeholder probes in production (`no-fallback`).
- Use crate-local tests for diagnosis. Continue past partial PRs until the E2E test passes
  through the new production path and every replaced path is deleted (`whole-ports`).

## author-lints-vs-optimizer (rule 103)

**3-Layer "Author/Lints vs Optimizer" Contract:** Keep strict ownership boundaries between source
authoring/checking, deterministic abstraction erasure, and silicon lowering: (1) **Author +
types/lints own layout, effects, and algorithms:** express data layout (`#[repr(soa)]`, `Soa<C>`,
`Buckets`, `Lists`, `BitCol`), purity and effects (`#[blaze::pure]`, explicit `using` capabilities,
`#![blaze::sans_io]`), explicit allocation (`using alloc: Alloc<'_>`, `region`), and algorithmic
complexity directly in source and types. Never ask the optimizer to guess data layout or rescue bad
imperative code — enforce layout, effect, allocation, and algorithmic discipline at check time via
types and deny-by-default lints (`type-then-lint-then-rule`), and surface hot optimization blockers
via PGO-guided diagnostics (`blaze-lint::pgo`, `pgo-by-default`) instead of adding slow, brittle
heuristic heroics to the optimizer. (2) **Write high-level functional composition; the optimizer
guarantees zero cost:** prefer pure, high-level expressions (`.iter().map`/`.filter`/`.fold`,
`zip_exact`, associative `reduce`, `machine`, `#[repr(wire)]`, `Soa`+`Idx` transforms;
`sans-io-cores`) whose abstraction the optimizer deterministically erases — `defunc`, inlining,
SROA, `PURE` hoisting, `stream_fusion`, `bce_hoist`, and TCO — down to the same tight IR as
hand-lowered scalar code. When high-level functional code fails to erase cleanly, fix the
deterministic erasure pass in the optimizer rather than regressing first-party code to brittle
hand-unrolled imperative loops (`own-the-language`). (3) **Optimizer alone owns silicon lowering:**
register allocation, SIMD/GPU vector width (`NEON`/`SVE`/`SME2`/`AVX`), loop unrolling, and
instruction scheduling belong in the compiler (`blaze-lir` / `blaze-emit`), not hand-tuned in user
code (outside isolated hardware-floor `bstd`/driver escape hatches where no portable abstraction
exists, `hardware-floor-bstd`). Keep automatic layout/allocation rescue passes (auto-SoA,
heap-to-stack) cheap and bounded strictly as a safety net for third-party `crates.io` code — never
as a crutch for first-party code.

