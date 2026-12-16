---
name: compiler-correctness
description: "What blaze must compile and how: never rustc, every program the pinned nightly builds behaves the same (except rustc soundness holes), usefulness over parity with rustc and cargo, semantics in the front end's crates (asking for items through `Items` and `Source`), keys that cover every input and are computed from text before the work, checks done once with a proof type later code takes, positions item-relative in every key and record, deterministic output, **4 orthogonal PL unifications** — (1) one `using` capability lowering (`using caller: Location` for `#[track_caller]`, `using alloc: Alloc<'_>`, trait witnesses — zero ad-hoc side channels), (2) exhaustive pattern-typed IR subsets (`Expr`/`Pat`/`Def`/`Op`/`PNode`, `wildcard-in-ir-match` denied — zero `_ =>` classifier drift), (3) lossless union errors (`ErrA | ErrB` / attached causes — never lossy `map_err(|_| Generic)`), and (4) one `LinearObligation` (`Drop`/`DropWith`/`#[blaze::linear]`) + one `machine` (`async`/actors/generators) — the 3-layer Author/Lints vs Optimizer contract (author + types/lints own layout `#[repr(soa)]`, effects `#[blaze::pure]`/`using`, explicit allocation & complexity via check-time lints + PGO diagnostics rather than heuristic heroics; functional composition `.iter().map/filter/fold`/`zip_exact`/associative `reduce`/`machine`/`#[repr(wire)]` deterministically erased via `defunc`/inlining/SROA/`PURE`/`stream_fusion`/`bce_hoist`/TCO; optimizer alone owns silicon lowering — regalloc, `NEON`/`SVE`/`SME2`/`AVX`/GPU width, unrolling, scheduling, keeping auto-SoA/heap-to-stack cheap only as a crates.io safety net), and Blaze's 3-tier native execution & confinement model: Tier 0 (`#[blaze::reflect]` + `inline for` + `#[blaze::soa]`, zero proc macros for Blaze/`bstd` code), Tier 1 (pure-Rust proc macros, `build.rs`, and generic Rust `std` compiled to Lean-4-verified base-relative AArch64 SFI via `blaze-sfi-verify`, zero `SVC`, `x26` base + in-slice shadow stack + `x23` `std::sys::pal::ix` / deterministic `host_comptime_frame`, 100% sandboxed, deterministic, and relocatable/live-migratable across nodes at native speed without WASM), and Tier 2 (`Command::new` `build.rs` and explicit opt-in `unsafe`/C/FFI confined in Blaze's cross-OS deterministic hypervisor `hvbox`/KVM/WHPX driving one sans-IO `DeterministicSentry`, never silently falling back to unconfined execution). A cache of a function's results keyed by code identity, and what the store holds, are the `memory-and-data` skill. Load before changing the front end, optimizer/passes, codegen, the linker, caching or store keys, diagnostics, proc-macro or build-script execution, or the sandbox."
---

# Compiler correctness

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

Core compiler crates (`blaze-cli`, `blaze-launcher`, `scripts`, and core libraries) stay cleanly
buildable on our pinned nightly `rustc` (`pins/toolchain`, `blaze-builds-blaze`) so compiler
iteration and testing run in seconds: they express Blaze annotations as tool attributes
(`#![register_tool(blaze)]`: `#[blaze::pure]`, `#[blaze::linear]`, `#[blaze::sans_io]`,
`#[blaze::consumes]`), and gate Blaze-only syntax (such as `inline for`) under `#[cfg(blaze)]` so
`blaze` enforces them while pinned nightly `rustc` builds the core cleanly. Non-core Blaze-edition
crates (`edition = "blaze-2026.11"`), apps, demos, and language extension tests use Blaze's full
syntax directly and are built and tested by `blaze`.

## sandbox-everything (rule 9)

3-Tier Native Execution & Confinement Model across ALL Blaze execution (`build.rs`, proc macros,
`blaze run`, `blaze test`, `blaze repl`, and user programs): (1) **Tier 0 (`#[blaze::reflect]` +
`inline for` + `#[blaze::soa]`):** compile-time reflection eliminates proc macros altogether for
Blaze/`bstd` code. (2) **Tier 1 (Lean-4-verified base-relative AArch64 SFI — `blaze-sfi-verify`):**
pure-Rust proc macros, `build.rs`, and generic Rust `std` programs compile to offset-addressed
AArch64 SFI (`x26` base register + in-slice shadow stack + zero `SVC` instructions + `x23`
`std::sys::pal::ix` / deterministic `host_comptime_frame` hostcalls), proving memory isolation,
determinism, exact file/env read-tracing, and 100% relocatability/live-migratability across nodes at
native speed without WASM. (3) **Tier 2 (`Command::new` `build.rs` & explicit opt-in
`unsafe`/C/FFI):** refused loudly by default everywhere unless explicitly opted in
(`--allow-unsafe=<crate>` or `[workspace.metadata.blaze.unsafe]`), and confined in Blaze's cross-OS
deterministic hypervisor (`hvbox`/KVM/WHPX driving one sans-IO `DeterministicSentry`) + OS kernel
confinement (macOS Seatbelt / Linux Landlock + seccomp / Windows Job Objects + AppContainer) with
deterministic prefix maps and read tracing. Fail loudly if no sandbox can be made; **never**
silently fall back to unconfined execution (`no-fallback`). External tools or libraries enter only
as pinned native inputs (`[workspace.metadata.blaze.native.<name>]`,
docs/plan/design/native-inputs.md) mounted read-only at `/native/<name>`.

See [docs/plan.md#8-user-code-is-sandboxed-and-its-reads-are-its-key](../../../docs/plan.md#8-user-code-is-sandboxed-and-its-reads-are-its-key).

## proc-macros-on-wasm (rule 10)

Three-tier native execution for proc macros and build scripts (rule id kept stable; no
WASM/Wasmtime): (1) **Tier 0:** `#[blaze::reflect]` + `inline for` + `#[blaze::soa]` for
blaze/`bstd` code, which needs zero proc macros; (2) **Tier 1:** pure-Rust proc macros and
`build.rs` compile directly to Lean-4-verified AArch64 SFI (`blaze-sfi-verify`, zero `SVC`,
base-relative offset-addressed `TenantMemorySlice` via `x26` + in-slice shadow stack + deterministic
`host_comptime_frame` / `x23` `std::sys::pal::ix` hostcalls), giving hermetic capability sandboxing,
determinism, and exact file/env read-tracing at native speed with zero WASM overhead; (3) **Tier
2:** shelling-out `build.rs` (`Command::new`, native C tools like `clang`/`cc`/`cmake`) and explicit
opt-in `unsafe`/FFI run inside Blaze's cross-OS deterministic hypervisor (`hvbox`/KVM/WHPX driving
one sans-IO `DeterministicSentry`) with deterministic prefix maps and read tracing (failing with a
typed error naming the crate if unavailable). Native code comes solely from blaze's own back end.
The constant evaluator stays for const eval and as the reference a macro's output is tested against.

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

blaze vertically owns and may freely modify **ANY layer of the stack** — language, type system,
pinned nightly (`std`/`core`/`alloc`), `bstd`, MIR/LIR, ABI, JIT/opt optimizer, runtime, builder,
and CLI/REPL/MCP — specifically to **hit the speed-of-light & hardware floor and make the old/slow
way impossible**: the limits of stable Rust, upstream `std`, legacy protocols, and rustc's
unfinished features are NEVER blaze's limits. **Enforce Blaze's 4 Orthogonal PL Unifications
(`one-concept-one-home`):** (1) **One `using` capability mechanism:** unify `#[track_caller]`
(`using caller: Location`), `alloc` (`using alloc: Alloc<'_>`), and trait witnesses under ONE
`using` capability lowering — zero ad-hoc special-case side channels. (2) **Exhaustive IR subsets
(no wildcard drift):** classify IR nodes (`Expr`, `Pat`, `Def`, `Op`, `PNode`) via pattern-typed
subsets / exhaustive enums (`wildcard-in-ir-match` denied on IR enums — zero duplicated hand-written
`_ =>` classifiers). (3) **Lossless union errors (`ErrA | ErrB`):** never swallow underlying causes
via lossy `map_err(|_| Generic)` — preserve causal error provenance via structural union errors /
attached causes. (4) **One `LinearObligation` + one `machine`:** unify `Drop`, `DropWith`, and
`#[blaze::linear]` into one linear-obligation lowering, and `async`/actors/generators into
`machine`. Never ship band-aid or incremental workarounds (and NEVER Python,
`no-python-dogfood-blaze`) when the end-design is cleaner, and never default to heavy external-world
runtime indirections — second ISAs (Wasm/LFI), extra JITs (Wasmtime/Cranelift), child-process IPC,
fragile `libc` interposition, or stored allocator fields in `#![blaze::sans_io]` ADTs — when the
compiler, pinned `std` overlay, `bstd`, linear typestates (`Boot`, `#[blaze::linear]`),
protocol/layout primitives (`machine`, `#[repr(wire)]`, `#[repr(soa)]`), contextual teardown
(`DropWith<Alloc<'_>>` + `region` + unified `using alloc` containers), or capability/effect types
(`using`, `#[blaze::capability]`, `SyscallSet`, `blaze::process_static`) we own can solve it
directly in-process at compile time at the hardware/wire floor. **Dogfood & grow `bstd` as a mega
standard library (`one-concept-one-home`):** whatever you build — tools, apps, demos, compiler
passes, harnesses, or PoCs — MUST actively dogfood `bstd`, and whenever you build ANY reusable
primitive (storage, concurrency, actors, alloc-brand, containers, telemetry, codecs, parsers,
protocols, crypto, UI/GPU, math, testing) that could help other programs, ALWAYS add/graduate it
directly into `bstd` rather than siloing it inside one app or crate, and port callers in one
`whole-ports` sweep (zero backward compatibility; break `bstd` freely whenever a cleaner 2040
abstraction emerges). Whenever code gets ugly, janky, slow, or duplicated because Rust, `std`, or
`bstd` lacks a primitive, DO NOT write a clunky workaround: extend the language, modify pinned
`std`/`core`/`alloc` or `bstd`, and delete the jank/boilerplate completely (`one-concept-one-home`,
`whole-ports`). Use opt-in extensions that change no plain Rust program that does not use them
(`superset-of-rust`), and dogfood them across blaze's own crates (`blaze-uses-its-extensions`). Any
abstraction paying runtime cost (`dyn`, clone, heap box, lock, copy hop, duplicate solver/IR) or
manual boilerplate solely because the language or stdlib cannot express it statically is a bug to
fix at the language/stdlib layer (`guard-the-cause`). The same holds for the whole tree: a design
that says "this would use X, but X is not in the tree" is not finished. The missing piece is part of
the work: specify it, build it in its right home and use it, in the same lane or one started at
once, with a decision row so it is tracked. An interim form is allowed only while the piece is being
built: it is marked at the spot (`// when <piece> lands: <what changes>`), listed in the lane's
report and its decision row, and removed when the piece lands. Never leave the weaker design
standing with a note that the tree lacked something. If the piece is large, say so
(`flag-jank-or-monumentous-in-all-caps`) and start it; do not quietly scope it out.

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

Every check has one place where it happens and a value that proves it happened; code that needs the
checked thing takes the proof, so checking twice cannot be written and skipping the check cannot
either. (1) A proof is a type only its checker can make (`Verified<Segment>`, `Certified`,
`Holds<K>`), branded with what it is valid for (the snapshot, the boot, the generation) so it cannot
outlive it. Checking consumes the unchecked value and returns the proof; there is no way to ask for
a check of something already proved. (2) A proof at a coarse level is the proof for everything under
it: a certified request checks nothing below it; an unchanged crate surface means no dependent is
looked at; a unit manifest that holds settles every body it names without a lookup each; only under
a parent that moved is the next level compared. (3) An equal key is followed by no other check
(`keys-cover-every-input` is what makes that sound). A read list is verified at most once per item
and snapshot, and its result is filed under the new key so the next request hits by key. (4) Bytes
are verified once per boot or fetch, never on each read: a segment this process wrote is trusted; a
segment from an earlier boot is checked in full once and the result recorded in the manifest; a
fetched segment's signature and digest are checked once at fetch and recorded; a read of a record in
a verified segment checks nothing. (5) A file is hashed again only when its stat stamp moved (the
racy-stamp rule decides the edge case); with a watcher journal, only the paths the journal names are
looked at. (6) A put of bytes the store already holds writes nothing, and nothing syncs on the edit
path. The counters that show it are checks per kind per request; a second check of one thing in one
snapshot is a bug the simulation's oracle catches. This is `type-then-lint-then-rule` applied to
verification: the type makes the second check impossible to write. The same holds for all work: it
is done once, or not at all. Never compute at request time what a key computed before the work can
skip (`granular-caching`): an equal key is a hit, with no other check. Never rebuild what a record
already holds (`outputs-are-records`), never hold in memory what a fresh process could rebuild from
records (`no-state-between-requests`), and never write what the store already holds. How: for each
step on a hot path, ask what makes it necessary on this request; if the answer is "it might have
changed", find the key, stamp or proof that says whether it did and skip on that. Count checks and
recomputes per kind per request in the profile; a second of one thing in one snapshot is an
invariant the simulation's oracle checks.
Bounded proof searches must fail closed (`Limit`) on depth/step exhaustion and never synthesize or memoize a negative proof from an incomplete traversal.

See [docs/plan/design/bottom.md](../../../docs/plan/design/bottom.md).

## findings-are-records (rule 81)

A lint finding is a record keyed like the check it comes from (the body's key, the pass and its
version, and what the pass read beyond the body), so a finding is computed once and found again by
key. It holds no level and no file position: its range is relative to its item
(`item-relative-positions`), so changing a level or moving an item changes no key. Passes run in
three classes: a pass with any lint at deny or above runs before the answer, so a gate never passes
unchecked; advice runs right after the answer; expensive analyses (workspace folds, test strength,
duplicates across crates) run in the background on the command's snapshot, are cancelled by a newer
command and are never started by a file change (`act-on-snapshots`). Every reply says what is still
pending. A project that is plain Rust adopts blaze's checks one step at a time (`step = "rust" |
"suggest" | "edition" | "strict"` in `[workspace.metadata.blaze.lints]`), and `blaze::suggest` says
where a blaze feature or a tighter type would pay. The lints are rebuilt this way on the new item
layer, a short list first (docs/plan/design/bottom.md, "Diagnostics and lints"; end-state.md, D164).

## alarm-on-any-compile-failure (rule 90)

Whenever any target repository, workspace, or crate fails to compile, exits non-zero, or leaves even
a single item unchecked (including partial checks, missing Tier-1 SFI / Tier-2 Sentry macro/script
or `CrateScope` records, failing build scripts or proc macros, or incomplete typeck/borrowck), flag
it prominently at the top of your reply in clear plain English (no siren emojis or ALL CAPS). Never
bury partial compilation failures in footnotes, never treat a subset passing as the whole repo
working, and never report benchmark timings from an incomplete check without explicitly naming the
repo, exit status, unchecked item count, and root cause upfront.

For bootstrap AIR/LIR `Select(NoImpl)` errors, read the trait and method lines below the
failing body's name. `describe_selection_error` in `crates/blaze-bootstrap/src/front.rs`
prints each indexed item's name and source location when available.

## failing-e2e-first (rule 102)

**No Unit-Tested Islands & Red-to-Green Vertical E2E Gate (all domains — compiler passes, runtime
subsystems, transports, CLI, UI):** Building isolated passes, drivers, handlers, or endpoints whose
crate-local unit tests pass while the live production seam stays unwired (or routing a demo through
a legacy macro/path to get green output) is a **false completion**. Enforce four structural
invariants across every domain — (1) language/compiler passes (`parser -> body-build/typeck -> lower
-> IR -> backend`), (2) runtime subsystems, transports, caching/incremental/remote-CAS/protocol
handlers, and (3) `bstd`/CLI/UI/GPU drivers and apps: (a) **Live non-test caller required
(`blaze::test_only`):** every new production pass, driver, or handler MUST have a live non-test
caller wired into its real production entry point — never leave production code reachable only from
`#[cfg(test)]` (enforce via `blaze::test_only`); (b) **Never silently discard decision/session
values (`#[blaze::linear]` / `#[must_use]`):** decision structs, session guards, handles, and plan
outputs returned by cores or builders must be linear/must-use and actually consumed by the caller —
never dropped unread or replaced with no-op placeholders; (c) **Zero hardcoded stub callbacks
(`no-fallback`):** never ship production wiring backed by stub closures or placeholder probes (such
as always-`NotFound` lookups, empty fetchers, or constant-`false` gates) that make tests compile
while bypassing real behavior; (d) **Trace live callers & write a failing E2E acceptance test
FIRST:** before writing implementation code or fanning out parallel lanes on any user-facing or
cross-layer feature/fix, grep/inspect from the real production entry point down to the backend to
verify every middle seam, write one minimal failing E2E acceptance test exercising the exact
capability through the real production entry point with zero legacy/macro shortcuts, and observe it
failing on the missing seam before implementing. Crate-local unit tests are inner-loop diagnostics,
not completion — a task is NEVER done (and you NEVER stop after a partial "Wave 1" PR) until the E2E
test passes end-to-end through the real new path and any replaced legacy path is deleted
(`whole-ports`).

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

