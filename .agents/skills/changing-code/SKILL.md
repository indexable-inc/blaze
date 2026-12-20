---
name: changing-code
description: "Use before designing, changing or refactoring Blaze code, moving APIs, adding crates or lints, optimizing or fixing recurring failures. Default to Blaze type proofs for state transitions, bounds, verified inputs, region roles, effects and errors. Covers sans-IO architecture, whole-tree migrations, syntax-aware edits and duplication checks. See testing for durable or concurrent state."
---

# Changing code across blaze

## fix-through-blaze-lints (rule 13)

Merged into rule 72, `edit-rust-by-syntax` (`changing-code` skill).

## sans-io-cores (rule 14)

Every core is a synchronous state machine. Mark core modules `#![blaze::sans_io]` and
`#![deny(blaze::sans_io_core)]`. Mark pure decisions `#[blaze::pure]`. Prefer functional transforms
(~85% of logic, `Soa` + `Idx`, map/filter/reduce/tabulate, linear FBIP, `bstd::automaton`/Datalog).
Confine mutation (`&self.{mut a}`, `region`, `x.do`) to stateful operations such as ring updates.

- **Allocation.** Pass `using alloc` with distinct region types for temporary `Scratch` and retained
  `Stretch` storage. Require the destination role in the signature so a scratch allocation cannot
  escape into a retained result. Never store an allocator in a core ADT.
- **Effects.** Only thin, separate driver modules receive `using fs` and `using env`. Pass observed
  values, process facts and time (`advance_clock(now)`) into the core. The transitive lint rejects
  ambient clock, file, network, thread, process, environment, randomness and OS calls, including
  through workspace helpers. No line exemptions. Daemons and tests replay the same inputs.
- **Decisions.** The core owns scheduling, leases, retries, ordering and deadlines
  (`take_decisions`, `next_deadline`). Drivers execute effects and return completions. Report the
  path on failure and a typed error on a stalled step with no pending effect (`bounded-progress`).
  Protocols take bytes and emit bytes and events. Use rustls's byte-oriented `Connection` for TLS.
  Replace runtime-bound connectors (hyper, reqwest, tokio-rustls) with this split.
- **Durability.** Request every write, sync, rename, delete and lock as a blaze-core `Effect`.
  Advance on `Completion` so `blaze_core::sim::Sim` can tear unsynced writes and check ordering.
  Replay a clock-free transcript and simulate the production core. Delete duplicate models and
  mocks. Merge cores that make the same decision and ban the removed name.

Apply this split from request loop and build helper (build only on request) through scheduler,
watcher, store, linker, launcher, client and hub. Extract embedded IO in the same change. If blocked,
record the file and blocker in `agents/kb/facts.jsonl` via `scripts/src/bin/kb.rs` and a decision
row when needed.

## whole-ports (rule 24)

**Break public APIs freely whenever a cleaner, safer, or canonical shape exists.** Across `bstd`,
compiler crates, runtime, CLI, and tools, never preserve an outdated or panicking public API for
compatibility — break it cleanly, migrate every workspace caller, sibling command, script,
workflow, and doc in one atomic whole-port, and delete old paths, shims, aliases, deprecated
wrappers, and dual decoders. Apply this to syntax, IRs, backends, containers, configuration,
environment variables, disk formats, and wire protocols. Use `blaze codemod`, astlog, `ast-grep`,
or parallel agents. Keep every save point compiling.

Apply the same rule to build, CI and developer infrastructure. Whenever you see a slow runner,
OS matrix, sidecar script/workspace, duplicate workflow/job, dead crate, dual pipeline or wrapper,
question its existence. Absorb needed behavior into `blaze`/`bstd` and delete redundant layers
unprompted in the same change. Prefer `blaze check`, `blaze ci`, `blaze mcp` and
`blaze codemod` over external task runners (`justfile`, `Makefile`) or Python/shell glue.
Aim for negative net LOC when retiring a mechanism.

## best-long-term-design (rule 28)

Merged into rule 62, `sota-first` (`changing-code` skill).

## spec-then-build (rule 29)

Before a change that spans crates, adds a concept, or changes a persisted format, a protocol or a
hot path, write a short spec as a `plan` doc under `docs/` (what, why, the chosen design and the
losing alternative in a line, the cost budget, the migration, how it is proven: for concurrent,
durable, billing or data-deleting code, the DST and the invariant its oracle checks). Have a fresh
reviewer check it against the code when it is large. Then start building it in the same lane, in the
same session, without waiting to be asked: fan out the code, build, land. The spec ships in the same
pull request as the first code that implements it, and is marked `current` (or rewritten to describe
what was built) once the work lands. A spec with no code behind it is unfinished work, not a result;
a lane that cannot build what it specified says what blocks it and who it handed the work to.

See [docs/contributing.md#documents](../../../docs/contributing.md#documents).

## one-concept-one-home (rule 30)

Give each concept one canonical name, type, constant/path, rule and computation (`whole-ports`).
Keep closed vocabularies (wire/magic tags, CLI flags, env vars, paths, JSON/CBOR/schema keys)
in one enum or `const` table (`bstd::reflect::Enum` / `#[comptime]`). Share formatting, parsing
and escaping helpers across modules, crates and tests. CLIs use `bstd::cli`, never `clap`.
`blaze-cli-spec` (`BLAZE_APP`) alone defines `blaze` and `blaze-shell` completions.

**Give each proof one owner.** The module that checks an invariant owns its constructor and
exports the proof to every sink (rule 73). Share a single pattern type for each subset of
`Expr`, `Pat`, `Def`, `Op` or `PNode`. Delete parallel predicates, validity flags and raw overloads.
Deny `wildcard-enum-match` globally (#3828). Match every finite enum explicitly, never with
`_ =>`, so a new variant forces every consumer to decide how to handle it.

Use the common lowerings in `own-the-language` (rule 55) for capabilities, linear obligations
and machines. Propagate `ErrA | ErrB` through callers and retain the cause when adding context.
Never discard failures with `.ok()`, `continue` or `map_err(|_| Generic)`.

On duplicate logic, scattered literals or redundant wrappers/sidecars, spawn a subagent to
unify the home, sweep callers, ban copies via a gate or lint (`edit-rust-by-syntax`)
and land the change. Filing an issue alone is insufficient.

**Canonical compiler crate architecture.** Extend these three homes.

- One sans-IO world combines `blaze_build::compiled_world` (`CompiledWorldBuilder`, `ShardSet`)
  with `blaze_ty::unified::InternPool`.
- Keep per-body operations in `blaze_ladder::run::make_one::session::CompileSession`.
  In `blaze-cli`, use `own_process` (`compile`/`cache`) and the `native_module_compile::CodeShard::Toolchain`
  host-`std` shard. Never spawn separate drivers for `build.rs`, proc-macros, LTO or bootstrap.
- One store mounts `BZEX01` zero-copy mmap extents (`blaze_ids::extent::UnifiedExtentManifest`)
  in `blaze-cas` and commits only dirty data via `BLPD` deltas (`blaze_cas::plain::format::ManifestDelta`).

**Crate structure and pre-PR gate.** Before adding any crate, file or helper, check
`tools/homes.txt` and run `dups check` and `dups jank` below. Look up constants and paths too.
Use a module in the existing crate or a zero-dependency `#![no_std]` (`core`-only) leaf shared
by bare crates, tests and scripts without cycles. Reuse existing leaves for shared primitives,
paths and wire constants. Never split for rebuild speed or add a sibling wrapper crate.
Register new homes in `tools/homes.txt`. Add a `tools/switches.txt` row when replacing code
and remove it with the old path as soon as the replacement passes, in the same change.

`tools/gate.txt` enforces `homes all` (orphans, switches, homes) via `structure`,
`dups vocab-check` (`tools/ratchets/vocab.txt`) via `ratchets` and `dups check` directly
(`tools/ratchets/dups.txt`). Both lists must match current per-crate counts exactly.
When the base has a list, no count may grow after accounting for moves between crates.
List each library with no dependents and its reason in `tools/ratchets/orphans.txt`.
Before every PR run the three commands below.
Review `jank` for orphaned `.rs` files, cross-crate public struct/enum name collisions and
files over 5,000 lines.

```sh
blaze run -q -p scripts --bin dups -- '{"command":"check","base":"origin/main"}'
blaze run -q -p scripts --bin dups -- '{"command":"vocab-check","base":"origin/main"}'
blaze run -q -p scripts --bin dups -- '{"command":"jank"}'
```

## scripts-take-typed-input (rule 42)

**REPL-First Primary Interface (LLM-first; minimal CLI; schema-first over one typed core; rule id
kept stable):** (1) **Primary typed interface (`blaze repl` / stateful `blaze eval --session` /
`blaze_eval`):** `blaze repl`, stateful `blaze eval --session`, and `blaze_eval` MCP (plus
`blaze-shell`/`blaze-sh`) are the **primary** typed interface for agents and power workflows; keep
the CLI minimal (`check/build/run/test/repl/eval`) for first-time humans. LLMs run ~95% of work and
express far richer operations than humans — Bash text streams and CLI flags are too limited for
rich, stateful, typed workflows. Always expose tools and capabilities as typed callable APIs in
**`blaze-repl`** and **`blaze-shell`/`blaze-sh`** (structured shell language + native GUI shell),
plus the most powerful, high-bandwidth structured interfaces possible (**strict typed ADT schemas**,
**multi-hypothesis weighted queries**, **relational/AST constraints**, **faceted histograms**,
**batch operations**, zero-ambiguity IRs, and raw structured columnar data), **even when they look
alien or out-of-distribution compared to normal human tools**. (2) **Dual front ends over one typed
core (human surfaces never nerf LLM power):** pair a **non-terminal front end** (structured
`blaze-repl`, stateful `blaze eval --session`, `blaze-tab`/Parquet, deterministic CBOR/RPC, thin
`blaze mcp`, zero PTY/ANSI friction for LLMs, IDEs, and apps) with a **terminal / `blaze-shell`
front end** (`blaze-shell` + `blaze-sh` + `blaze-vt`, so people who prefer familiar terminals keep
`cd`/`ls`/commands/pipes/TUIs while calling the exact same typed Blaze APIs). Whenever a command or
view *is* something humans run or see directly, make it genuinely clear and great for humans while
**ALWAYS** preserving full-power LLM-native access to the exact same underlying data and
capabilities (never weaken, flatten, or dumb down LLM power for human ergonomics;
`useful-not-parity`). Being CLI-flag-first is an anti-pattern: it breeds flag soup, Bash
text-munging, quoting/escaping bugs, untyped stringly-typed arguments, hidden env vars, and brittle
stdout/stderr scraping. Design every tool, query language, IR, compiler command, script, and
subsystem around **one strict typed Algebraic Data Type (ADT) schema** as its single canonical core
(`one-concept-one-home`): (a) **Strict typed inputs** — decode a single typed value strictly via
`bstd::data::decode_strict` in JSON or TAB (file path, stdin `-`, or inline; refusing unknown fields
and ambient env vars; existing scripts using `blaze_script::Input` move onto this strict ADT
decoding when next touched); (b) **Raw high-bandwidth structured outputs** — emit structured
`blaze-tab` / Parquet (and typed `Report`) data, faceted histograms, and batch results directly
rather than prose meant to be scraped; (c) **Callable REPL/shell + thin MCP/RPC connector** — expose
the same typed `blaze-api` ADT directly via **`blaze-repl`** (`blaze repl` / stateful `blaze eval
--session`), **`blaze-shell`/`blaze-sh`**, `blaze rpc`, and the thin zero-dep stdio MCP connector
(`blaze mcp` exposing `blaze_eval` + `blaze_rpc`), with zero multi-language TS/Py SDKs to drift and
zero MCP tool sprawl (`whole-ports`, `one-concept-one-home`); (d) **Minimal CLI/terminal adapters
over the same core** — keep the human CLI minimal (`check/build/run/test/repl/eval`) and clean over
that exact underlying core, with zero flag soup, zero aliases (`whole-ports`,
`one-concept-one-home`), and never stripping capabilities from the LLM-native interface.

## guard-the-cause (rule 54)

**Prevent-by-Construction on Failure (never stop at a point-patch):** On **any** build, test, CI, or
runtime failure, stop and explain in plain prose: (1) *why did it fail?* and (2) *what cleaner code,
type/invariant, PL/`bstd` feature, or lint would have prevented the entire failure class by
construction?* (e.g., hiding partial caches behind a `CacheHit`/total query instead of raw
`Map::contains_key`, or turning implicit call-order/state assumptions into proof, linear, or
typestate types) — **and implement that structural prevention** instead of stopping at a
point-patch. Bad, suboptimal, WET, or drifted code — manual boilerplate, or an urge to reshape code
that shouldn't need to change — is a symptom. **Never distort codebase structure to appease a slow
tool, compiler limitation, or surface symptom** (e.g. splitting crates solely to work around
`rustc`'s crate-grained rebuilds, or rewriting clean code to dodge a compiler/harness bug): whenever
anything fails to work as expected, feels slow, demands a large refactor, duplicates code/literals,
or drifts from the architecture — STOP, diagnose **why** it was written that way via 5-Whys, find at
least 3 similar cases across the codebase or system, name the problem class, pick the
highest-leverage fix along the ladder (**language/`#[comptime]` or `bstd` primitive -> closed/proof
type -> compiler lint / ambient ratchet -> instruction/skill**; `type-then-lint-then-rule`,
`own-the-language`), sweep every remaining instance of the class, and land it agentically (PR +
smoke + admin-merge) instead of working around it or stopping at a write-up. Ask why it was written
that way and why nothing caught it: a missing language/`#[comptime]` primitive, a missing `bstd`
abstraction, a missing closed/proof type, a missing compiler lint or ambient ratchet, a harness that
was broken or bypassed, a rule that did not say, a skill that told nobody how, an interface that
made the wrong thing the easy thing, or a measurement nobody ran. The fix is not done until the
guard exists, has been run over the whole tree, and has landed. Do it proactively: you do not wait
to be asked, and you say in your report what the cause was and what now guards it. A guard that only
describes the one instance you found is not one; state the general rule it enforces. Do it for small
things as much as large: a command that needed a flag you forgot, a test that passed while running
nothing, a number that had to be retracted, a file that two lanes both edited. The method is five
whys, written down: why did it happen; why was that possible; why did nothing catch it; why was the
easy path the wrong one; why does the system have that shape. Stop when the answer is a property of
the design rather than an event (`the test filter matched nothing` is an event; `a run that executes
zero checks reports success` is a property). Then name the class (every instance that property
allows, not the one you met), choose the highest rung on the ladder, build it, sweep the tree, and
land it. The size of the right fix is not a reason to prefer the wrong one: if it is large, say so
(`flag-jank-or-monumentous-in-all-caps`) and start it. Record the root cause and class in
`agents/kb/` via `scripts/src/bin/kb.rs` (`facts.jsonl` for code-anchored gotchas/facts or
`dead_ends.jsonl` for tried-and-reverted approaches), so the next agent sees the class, not the
anecdote. When several entries share a class, that class is the work: one architectural change, not
one patch per entry.

See [docs/contributing.md#what-a-change-needs](../../../docs/contributing.md#what-a-change-needs).

## build-the-missing-piece (rule 58)

Merged into rule 55, `own-the-language` (`compiler-correctness` skill).

## unease-is-work (rule 59)

Merged into rule 54, `guard-the-cause` (`changing-code` skill).

## sota-first (rule 62)

Design every architecture, protocol, language primitive and product/UX for 2040 from physics.
Before designing, optimizing or tuning unexpected profile costs, question the protocol, approach,
data model and primitives. Read the best competitor's code, literature and profile. Name the
better design and replace flawed layers outright (`whole-ports`, `own-the-language`). Delete
unnecessary layers before tuning. Effort alone never rules out a clean `#![no_std]` `bstd` rewrite
of dependencies, front ends or protocols. Apply `scripts-take-typed-input` to every capability.

**Derive the floor.** Minimize RTTs and wire bytes (0-RTT, overlapped prefetch), account for IPC,
L1/L2 cache lines, SIMD width and RAM/NVMe IOPS, and eliminate copies, needless syscalls and
allocations. Lock in the optimal path with types (`using`, `machine`, `#[blaze::linear]`,
`#[repr(wire)]`, `#[repr(soa)]`, proof tokens) and deny-by-default lints.

- Replace regex/text checks and per-file AST rescans with structural types or one incremental
  semantic/Datalog/comptime-typed pass.
- Replace tree walks, crate-wide revalidation and linear/quadratic scans with item-grained
  content-addressed records, inverted indexes and packed SoA (`incremental-first`, `granular-caching`).
- Replace legacy protocols, cache tarballs, sequential probes, multi-RTT handshakes, repeated
  spawns, deserialization/copy hops and phase barriers. Consider single-flight framed streams,
  content-addressed Bloom/batch deltas, speculative multi-source racing with proactive cancellation,
  cooperative BDP work-stealing, Kahn forward-wake DAGs, zero-copy `mmap` records, in-process
  native/JIT execution and batched sans-IO protocols.

Before building, write the oracle floor beside the design cost for no-op, comment edit, body edit,
interface edit under many dependents, restart, idle/peak memory and disk bytes. Give formulas in
entries, reads, files and dependents. Count constants too. Reject work proportional to reachable
items when only changed items matter. State the tradeoff, who pays and unavoidable costs (direct
readers rerun, every instantiation of an edited generic recompiles, Linux restart stats every file).

The oracle knows which results changed. Redo those and their direct readers (to discover further
changes), plus unavoidable IO (process start, socket RTT, result bytes). Aim at that floor from
the first design. Budget bookkeeping at most max(10% of that work, a few milliseconds). Report
changed results, direct readers rerun, everything else touched and the ratio of the last to the
first two in every edit-loop measurement. Assign an owner to any ratio over 1.1 as a defect.
Compare compiler throughput (type checking, codegen) against the best tools, as it has no
theoretical floor. When ranking or comparing options or work items, show both unitless proportional
bars for each, e.g. `Effort [███░░░░░░░] · Impact [█████████░]`.

**Build the end state directly.** Target latest specs, hardware and OS/API versions (Metal 4.x /
MSL 4.1 + `tensor_ops`, Vulkan 1.4, DX12/WHPX, C23, `io_uring`/Winsock `RIO`, ARMv9/x86-64)
unless compatibility is explicitly required. Change any layer we control, from language, types,
`bstd`, MIR/LIR, ABI and JIT/SOTA to runtime, builder and CLI/REPL/MCP. Dogfood in apps/PoCs
and promote every proven general primitive directly to `bstd`. For objective improvements shown
by measurement, profiling or analysis with no contested tradeoff, implement immediately, verify
with proof/DST/oracles/smoke and admin-merge via PR without asking.

Use disjoint parallel write-only lanes (`agents-are-a-cost`, `fan-out-write-only`). Wire everything
together, then build, verify and measure once as a whole. No placeholders, stopgap waves or
per-wave check/profile loops. Mechanically bind any unavoidable one-release bootstrap workaround
(CI/release scripts, compiler flags, runtime/protocol pins, migrations) to the exact broken version,
pin or condition (`if pin != "<broken>" { fail("delete stopgap") }`). Advancing the pin or fixing
the fault must force immediate deletion.

**Stop on the second fix.** Count by mechanism and symptom regardless of cause. Before a second
fix in one week to either lands, halt every lane working on it. Also stop for a conditional fast
path over a slower default, growing special cases, a second mechanism covering the first's gap
or a fix explained by guesswork. Resume only after an outsider decides whether the mechanism
should exist. Use a person or a fresh agent given the code and best competitor's source without
your reasoning. Delete an unjustified mechanism and what made it necessary, however quick a fix.

**Prove the result end to end.** Measure before and after on a quiet machine. Build real targets
and pass their own tests under blaze (tempoxyz/tempo and paradigmxyz/reth first,
`verify-on-real-projects`). Test and simulate blaze invariants (`testing`), fuzz hostile-byte
parsers and beat the best competitor on the same machine on every row (`incremental-first`
sets priority). Finish only when real targets work and the comparison is won, or document
remaining blockers with evidence.

See [docs/plan.md#how-the-work-is-run](../../../docs/plan.md#how-the-work-is-run).

## agents-json (rule 63)

`agents/kb/` holds three git-tracked, code-anchored JSONL tables managed by `scripts/src/bin/kb.rs`
(canonical 1-line JSON, sorted by `id`): `agents/kb/facts.jsonl` (operational, build, test, and
codebase facts, gotchas, and how-tos anchored to file SHA-256 `path_hashes`),
`agents/kb/dead_ends.jsonl` (tried-and-reverted experiments with measured effect, root cause, and
failure class so agents never repeat dead ends), and `agents/kb/baselines.jsonl` (measured
hardware-floor and Amdahl decompositions per machine/workload/commit). Before working in an area,
query the knowledge base by target paths, crates, symbols, or keywords: `blaze run -q -p scripts
--bin kb -- '{"command":"query","paths":[...],"crates":[...]}'` (ranked by exact path > prefix >
crate > symbol > text). Every returned `facts` entry is checked against current file SHA-256
`path_hashes` on disk; if a file changed or disappeared, `kb` flags `[STALE: ...]`. When you verify
or update a stale fact against the current tree, refresh its hashes with `blaze run -q -p scripts
--bin kb -- '{"command":"refresh","id":"<id>","commit":"<sha>","date":"YYYY-MM-DD"}'`. Record new
facts/gotchas, reverted dead ends, or measured baselines the moment you discover them via `blaze run
-q -p scripts --bin kb -- '{"command":"add","table":"facts"|"dead_ends"|"baselines","entry":{...}}'`
(`kb` hashes anchored `paths`, refuses missing paths and duplicate IDs unless `"overwrite":true`,
and writes canonically sorted JSONL). `kb '{"command":"check"}'` validates all three tables in CI.
What must always hold belongs in a type, lint, or rule (`type-then-lint-then-rule`,
`guard-the-cause`), not a KB entry; when several entries share a failure class, fix the class
architecturally.

## end-state-not-hill-climb (rule 66)

Merged into rule 62, `sota-first` (`changing-code` skill).

## within-ten-percent-of-the-floor (rule 67)

Merged into rule 62, `sota-first` (`changing-code` skill).

## edit-rust-by-syntax (rule 72)

Every change to a `.rs` file goes through the agent's edit tools (Edit, or Write after a Read) or a
syntax-aware Rust tool: `blaze codemod` (token-pattern `$x`/`$...args`, path renames, and
string-literal/prefix rewrites with dry-run diff + `--apply`), an astlog rules file, or `ast-grep`
(`ast-grep run --lang rust --pattern '<pattern>' --rewrite '<rewrite>' <paths>`), scoped to the
paths named with the diff read afterward. Never `cat <<EOF > x.rs`, `sed -i`, `perl -pi`, `awk`, `rg
--replace` written back, or a Python, TypeScript or shell script that writes Rust as strings: they
write what the quoting made of the text, miss what the pattern did not foresee, and leave nothing a
reviewer can check against intent. A checked-in generator of Rust (a build script, a script that
writes a table) is code itself, reviewed as code, and exempt. A lane brief says this in one line.
Reach for `blaze query` + `blaze codemod` or astlog first for any change of many sites, and for the
question before it. astlog (tools/astlog) is a Datalog over syntax trees: a rules file under
tools/astlog/rules/ matches Rust code patterns with captures and joins them by tree position, by
value or recursively; its joins with what the front end knows (types, resolution) come back on the
new item layer. Before a refactor, a query lists every site the change must touch, the hard ones
included, so they are known up front and not found by breaking the build; then the same file's
`(rewrite ..)` actions make the edit (the diff read), and the file is checked in so the change can
be run again and reviewed against intent. Do not write a one-off script that loops over compile
errors, and do not hand a mechanical change of many sites to lanes to make by hand: write a `blaze
codemod` or astlog rule. Where blaze cannot yet check a crate, say so, fix that, and use the
compiler's error list for that crate meanwhile. A change that moves a type, path, API or idiom
across the code and must keep holding afterward needs a `blaze-lint` rule with a replacement.
Use name resolution to cover imports, renames, globs and re-exports. See docs/plan/design/bottom.md.

## type-then-lint-then-rule (rule 73)

**Default to Blaze type proofs across the tree.** Start at the sink. Identify what it assumes,
who can establish that fact and when it expires. Make the shortest call require that evidence.
Apply these steps in order and port all callers together (`whole-ports`).

1. **Encode the invariant in the API.** Change public signatures to require canonical types
   (`cap::Vec`/`BrandedVec` store zero allocator bytes). Replace panics with typed `Result`s
   where failure remains possible. Extend missing primitives (`own-the-language`).
   - **Bounds and identity.** Use refined pattern types (`T is P`, e.g. `u16 is 0..64` for a
     64-bit shift count). Check dynamic inputs once. Give each ID, table index, digest, key,
     name, unit and position kind its own type, even for one use. Use checked arithmetic for
     lengths, offsets and counts. Keep absolute and item-relative positions distinct.
   - **Verified inputs.** Restrict construction with `#[blaze::verified_by(fn)]` or a private
     constructor. Require `ClosedBundle` to publish, `CheckedValue` to consume a validated value,
     `CodeUnit` or `CompleteListing` to hash complete inputs, and `ExhaustedWorklist` to cache
     a negative result (`verify-once`). Reject unchecked inputs at compile time.
   - **Transitions.** Put the obligation in a `#[blaze::linear]` token or variant. Enter
     `TxState::Publishing` before fallible publication and carry partial reads in `ReadProgress`.
     Every exit, including `?`, must discharge the obligation or preserve it for recovery.
     Never carry irreversible state across `?` in a bare `bool`.
   - **Interfaces.** Narrow capabilities monotonically (`Dir<ReadOnly, Flat>`, `Leaf`, `Budget`,
     rule 14). Use enums or `#[blaze::args]` options for choices and named structs for results.
     Avoid swappable primitive arguments and anonymous tuples (`blaze::bool_param`,
     `blaze::swappable_parameters`, `blaze::primitive_meaning`, `blaze::anon_tuple_return`).
2. **Prove behavior.** For pure LIR/codegen algebra and bitwidth rewrites or small state-machine
   protocols, write native `requires` / `ensures` / `recommends` / `decreases` / `invariant`
   clauses (with named return `-> (r: T)`) verified by `blaze-prove` (`blaze check --verify`)
   over `blaze-verify::solver` (QF_IDL, congruence closure, intervals) and `blaze_cert::bv_lrat`
   (native bitvector CDCL+LRAT for LIR translation validation, never Z3), paired with `< 5 s`
   runtime tests and `blaze-sim` differential oracles (rule 74). Report any remaining dynamic
   violation immediately with its cause.
3. **Enforce remaining constraints mechanically.** List matching lints in `crates/blaze-lint/src`
   and extend one or explain why none fits. Use a deny-by-default lint with a MachineApplicable
   fix, an `ambient` ratchet, a gate or a simulation invariant. Sweep the whole tree.
4. **Use prose last.** Put residual guidance in the narrowest applicable skill before considering
   an always-on rule.

**Preserve six safety guarantees by construction.** `crates/edition` defines the canonical
policy queries on `PackageEdition`, `BlazeEdition` and `Edition`. Use `PackageEdition` for
manifests because `Edition` records only Rust syntax. All six queries (including
`is_blaze_safe_by_default`) return `false` for Rust 2015–2024 to preserve crates.io parity
and `true` for `blaze-2026.11` and later Blaze editions. The compiler, lints and `bstd`
enforce the returned policy.

- Deny production `unwrap`, `expect`, `todo!`, `unimplemented!`, `unreachable!`, `panic!`,
  unchecked indexing and narrowing `as` casts (`denies_prod_panics`).
- Default to `#![forbid(unsafe_code)]` (`forbids_unsafe_by_default`). Use semantic
  `Published*` atomics and `#[blaze::linear]` FDs.
- Bound wire allocations with `WireSlice::checked_reserve_count` and recursion with
  `Depth<MAX>` (`enforces_bounded_wire_alloc`).
- Use `OrderMap` for output and hashes. Never depend on unordered `HashMap::iter`
  (`requires_deterministic_collections`). Keep spans item-relative with `RelSpan`.
- Exclude NaN and infinity with `FiniteF32`/`FiniteF64`. Require `Align` for power-of-two alignment.
- Name every finite-enum variant (`denies_finite_enum_wildcards`). Independently, the Blaze
  workspace bans wildcard arms on finite enums for every edition. Mark bootstrap crates
  `#[blaze::stage0]`.

## correct-by-construction (rule 76)

Merged into rule 73, `type-then-lint-then-rule` (`changing-code` skill).

## strategy-is-a-type-parameter (rule 78)

**Generics vs capabilities (`<T>` vs `using`/`&dyn`):** use `<T>` generics for data layout,
constructors, value types, `comptime`, and static strategy/oracle seams (planted-bug controls,
equality-tested pairs); use `using` / `&dyn` for runtime capabilities, IO drivers, and dynamic seams
(`Optimizer` CHA/PIC devirtualizes hot sites, avoiding monomorphization bloat without paying
indirect-call overhead on hot paths). Where blaze can do one thing several ways (keep results
resident or not, run a task here or on a remote worker, how outputs are placed, or a planted-bug
control), put the choice behind one seam so code on either side does not know which implementation
runs, choose once up front from stated facts and report it (`no-fallback`, never switch mid-run,
never a `cfg` split that leaves one side uncompiled), and test every implementation observationally
equal under simulation: the same requests give byte-identical records and answers (`Resident`
refines `RecordsOnly`), with a planted divergence the test catches. How: name the trait for the
decision or capability, not for an implementation, and put the equality test beside it.

## interfaces-first (rule 79)

For a rewrite or new subsystem, apply the crate gate in `one-concept-one-home` first. Define one
small interface of types, traits and sans-IO state machines in its canonical crate (`blaze-keyed`
for the target design). Land it compiling on green head with a driving simulation and oracle
before splitting lanes. Change the interface only by whole ports (`whole-ports`).
Each brief names the interface, owning crate and disjoint module or crate the lane writes
(`agents-are-a-cost`, `fan-out-write-only`). Build replacements alongside the old code without
editing it in place. Switch over and delete it as soon as the replacement passes in the same
change (`sota-first`).

## options-struct (rule 83)

A type made from more than one input, or with any tunable, has ONE constructor, `T::new(opts)`
(`T::try_new` when making it can fail), which takes one plain struct of named public fields,
`<Type>Opts`: never a family of names (`new_in`, `with_capacity_in`, `with_hasher_in`,
`with_capacity_and_hasher_in`, `from_iter_in`), a builder, or positional flags. A field WITHOUT a
default is a decision the caller must write: every capability (the allocator, the clock, randomness,
a grant), every strategy (the hasher, an ordering) and any input with no value that is right
everywhere. An input that changes what the reader should expect of cost or behaviour is written too,
even when its usual value is nothing: a table's `capacity: Option<usize>` has no default, and most
calls say `capacity: None`. A field WITH a default (`pub shards: usize = 64`: nightly's
`default_field_values`, named in the crate's features, and on unasked in a blaze edition) is only a
tunable almost no caller should think about, its default safe and stated in its doc. The call names
what it sets and takes any such rest by `..`: `Map::new(MapOpts { hasher: FixedState, alloc: frame,
capacity: None })`. An options struct is a call's named arguments and nothing else: it is marked
`#[blaze::args]`, and a value of it is only ever written as a struct literal directly in the call
that takes it, never bound by a `let`, kept in a `const` or `static`, held in a field or returned
from a helper (lint `args-inline`), so every choice is read at the call. The same holds for a
function with a flag, an optional input, two parameters of one type or more than three parameters:
it takes one struct of named fields. A conversion from one value (`from`, `as_*`) and a hot leaf
with one or two distinct inputs stay positional. Length at the call is not a cost: models write and
read this code, and a name at the use is where a mistake is seen. bstd's API follows this wherever a
thing is made, and blaze's own crates use it (`blaze-uses-its-extensions`). blaze builds it: a
struct expression with `..` and no base takes each unset field's default, a constant of the field's
type.

## newtypes-and-named-returns (rule 85)

Merged into rule 73, `type-then-lint-then-rule` (`changing-code` skill).

## flag-jank-or-monumentous-in-all-caps (rule 89)

Never quietly slip in a hacky workaround or partial stopgap, or silently sink into a monumental
multi-day undertaking. If you cannot solve something the proper way (you are considering a hacky
workaround just to get it working) or you find the proper fix is a multi-day task whose scope the
user may not yet realize, flag it clearly upfront in plain English (no ALL CAPS shouting): (1) what
is a workaround or multi-day effort, (2) why the proper fix is huge or blocked, and (3) the options.
Then carry on with the long-term design (`sota-first`, `own-the-language`) without waiting for an
answer; an interim form is marked and listed as `own-the-language` says. Stop and wait only when the
next step cannot be undone (deleting data, a published interface, a change of direction).

## narrow-collection-views (rule 91)

Do not pass bare `&mut Vec<T>` across trait or API boundaries when the callee only needs one narrow
role — consuming a batch (`Driver::submit`), appending outputs (`Driver::poll`,
event/decision/diagnostic sinks), or iterating. Bare `&mut Vec<T>` grants over-broad authority
(pushing into a consume-only queue, clearing/mutating an append-only output, or returning a
mismatched count) and hard-wires `Vec` and its allocator into the signature. Wrap the caller's
reusable buffer in a minimal-capability newtype view (drain-only / `IntoIterator` for consumers,
push-only `Sink` tracking count for producers) so callers keep zero-alloc buffer reuse while backing
storage can move freely to `blaze_own::Vec`, `Soa`, or archetypal per-variant storage without
touching callers.

## rename-surprising-methods (rule 92)

Whenever you encounter a method, function, type, or flag and mispredict what it does — its side
effects, ordering, durability, allocation/time complexity, or error behavior — before reading its
implementation, treat the misprediction as a defect in the name itself. Immediately rename it to an
unambiguous name that makes the real behavior obvious at the call site (e.g. `unordered_iter`,
`drain_by_variant`, `insert_shift`, `remove_swap`, `write_unsynced`) and port all callers in one
batch (`whole-ports`). Never leave a misleading name behind with a doc comment hoping the next
reader checks the body.

## no-manual-enum-from (rule 93)

Never hand-write repetitive `impl From<Inner> for Enum` boilerplate (or manual tag/variant dispatch
tables) for enum variants. Use `bstd::define_union!` for concrete error/value union enums (which
generates `From<Member>`, `Display`, `Error`, `narrow`, and `widen_into` in one declaration),
`bstd::enum_from!` (`bstd::comptime`) for generic/lifetime/mixed enums, `bstd::enum_tags!` for dense
variant tags/names, or Blaze's `#[comptime]` reflection (`inline for` over variants). For
`#![no_std]` leaf crates below `bstd`, define a tiny local declarative `macro_rules!` helper rather
than repeating `impl From<T> for E` blocks by hand.

## soa-for-parallel-vecs (rule 95)

Never pass or store bundles of three or more equal-length parallel `Vec` columns indexed by the same
entity/node/block/row id, nor `K` separate same-type vectors for fixed-`K` partitions, nor
`Vec<Vec<T>>`, nor parallel `Vec<bool>`/`Vec<u8>` flag columns. Separate parallel vectors duplicate
`(ptr, len, cap)` headers, multiply allocator traffic and power-of-two doubling waste, and repeat
bounds checks on every column access. Reach for the canonical 0-byte-stored-allocator `using alloc:
Alloc<'_>` data-oriented primitives (migrating existing `Unmanaged*`/`Frame*`/`A*` duplicates toward
them; never adding new duplicates, see `docs/plan/design/using-alloc-unification.md`): (1)
**`Soa<C>`** (+ `soa!` + `BrandedIdx<'len>` / `with_soa_branded` / `with_soa_cols!`) — 16 B header,
1 alignment-sorted slab, single length proof; (2) **`Buckets`** (`BucketCounts` / `BucketBuilder`) —
1 contiguous backing buffer + `[u32; K]` section ends instead of `K` separate vectors; (3)
**`Lists`** — flat CSR replacing `Vec<Vec<T>>`; (4) **`BitCol` / `SmallTagCol`** (wired into
`BrandedBitCol`), **`bstd::packed_flags!`** for bitflags, and **`archetypal!`** for heterogeneous
enum tables. Keep separate vectors only for genuinely different-length append logs, and wrap those
in narrow push-only/drain-only views (`narrow-collection-views`).

See [docs/plan/design/using-alloc-unification.md](../../../docs/plan/design/using-alloc-unification.md).

## refactor-friction-by-construction (rule 96)

After every research pass or code change, pause and ask two questions: (1) What took extra reading
or cross-file archaeology to understand (oversized god-files, sprawling multi-argument functions,
duplicated setup, unclear ownership or lifecycle boundaries)? (2) Which invariants were fragile or
enforced only by convention/call order (a value that looks usable before a setup step ran, a
snapshot that goes stale across a mutation, a second call that silently overwrites an earlier
write)? Do not leave a mental note or a doc comment hoping the next reader catches it: fix the
friction by construction — split oversized files into cohesive phase submodules, collapse repeated
parameter bags into one context/session struct, and replace implicit call-order invariants with
proof/typestate types (`type-then-lint-then-rule`, `verify-once`, `rename-surprising-methods`) — so
every future reader understands the module in a fraction of the time and cannot express the wrong
order.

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
- **Untrusted proposer + tiny `O(n)` fail-closed checker:** pair fast, aggressive emitters and optimizers with small linear validators (`SfiAArch64_v1`/`SfiX86_64_v1`, translation validators, VOPR oracles) backed by a deterministic fallback rather than trusting complex lowering or expanding the TCB. Any validator rejection fails closed into the deterministic fallback.

## codex-for-big-refactors (rule 104)

1. **Deterministic sweep first:** run `blaze codemod`, `astlog`, or `ast-grep` for syntax-driven token, rename, and AST rewrites (`edit-rust-by-syntax`).
2. **Code-only Codex fast mode:** use `bunx @openai/codex@latest exec --yolo -m gpt-6.3-astra -c model_reasoning_effort=low -c service_tier=fast` for heavy exploration, bug diagnosis, or big mechanical edits in an isolated git worktree (escalate to `medium`/`high` only if stuck on a hard bug). Strict boundary: code and read-only analysis ONLY — NEVER run builds/tests or git/PR/CI/Cloudflare/deploy ops inside Codex.
3. **Sub-second deterministic checks first:** run sub-second deterministic checks/tests/oracles (`zig build test`, `blaze test`, formal/soundness checkers) instead of burning minutes on pre-test LLM diff reviews. If `difft` panics on a non-UTF-8 environment variable, use `git diff --no-ext-diff -- <path>`.
4. **Built-in `inherit` workers own verification & landing:** inspect diffs, run `blaze check`/`blaze test` and Rule-68 smoke, open/merge PRs, and clean up worktrees.
