---
name: changing-code
description: "Use before designing or refactoring Blaze code, moving APIs, adding crates or lints, removing duplicates, optimizing a system, or fixing a recurring failure. Covers compiler architecture, whole-tree migrations, syntax-aware edits, and pre-PR duplication checks. For durable or concurrent state tests, use the testing skill."
---

# Changing code across blaze

## fix-through-blaze-lints (rule 13)

Merged into rule 72, `edit-rust-by-syntax` (`changing-code` skill).

## sans-io-cores (rule 14)

**Functional-first 85/15 core idiom:** prefer pure functional data transforms (~85% of core logic:
`using {}` / `using out: Alloc`, `Soa`+`Idx` pipelines, `map`/`filter`/`reduce`/`tabulate`, linear
FBIP, `bstd::automaton`/Datalog) inside `#![blaze::sans_io]` cores, confining explicit mutation
(`&self.{mut a}`, `region`, `x.do`) to the ~15% inherently stateful seams (hash tables, rings,
WAL/CAS, OS drivers). Every core (a scheduler decision, a protocol, a retry or backoff policy, a
lease, a maintainer's plan) is a synchronous state machine that reads time only from an injected
clock (`advance_clock(now)`), owns no socket, file, thread, timer or sleep, and hands back decisions
and deadlines (`take_decisions`, `next_deadline`). Drivers do the IO and stay thin. A test replays a
transcript with no real clock, and a deterministic simulation test drives the core through
`blaze_core::sim::Sim` (`testing` skill): a core that does its own IO cannot be simulated, so it
cannot be proven. Protocol code is a core too: an HTTP client or server, TLS (through rustls's own
byte-in/byte-out `Connection`, never `tokio-rustls`), the client's wire protocol to a build's helper
process, a shared-cache or registry client. Its interface is bytes in, bytes and events out, so any
IO backend can drive it by writing one thin driver, with no change to the core. A dependency that
ties protocol logic to one runtime (hyper's connectors, hyper-util, reqwest, tokio-rustls) is
replaced by a core and a driver, not wrapped. Persisted state is a core too: a writer of files that
must survive a crash (a manifest, a journal, a history, a store) asks for each write, sync, rename,
delete and lock as a blaze-core `Effect` and takes `Completion`s, so `Sim` sees every one and can
tear what was not synced; its durability is the order of the effects it emits, never a direct
`fsync`, `F_FULLFSYNC` or `flock`. Each core module carries `#![blaze::sans_io]` and
`#![deny(blaze::sans_io_core)]`: the lint walks every call the module makes, through workspace
functions, and refuses the clock, `std::fs`, `std::thread`, `std::net`, `std::process`, `std::env`,
OS randomness and `libc`/`rustix`/`nix`. What a core needs of its process beyond IO (its pid,
whether another process lives, symbols to name a stack) comes through a trait the driver implements,
passed via `using` / `&dyn` or a strategy parameter: calls through it are the driver's, not the
core's. Drivers are separate, unmarked modules, so the exemption is by module, never by an allow on
a line. A core's errors carry the path the driver will report, and a step that waits on no effect is
a typed error (`bounded-progress`). There is no part of blaze this does not cover: the request loop
(one command's process), a build's helper process (no `watch`: nothing builds unless asked), the
build plan and the scheduler, the file watcher, the store, the linker's writes, the launcher, the
client, the hub. Logic that does its own IO (reads a file, the clock or the environment, starts a
thread or a process, opens a socket, sleeps) is not finished work, whoever wrote it and however long
it has been there. When you meet such code in what you are changing, cut the seam in the same change
without being asked: the decisions go into a core, the IO into a driver that only performs effects
and returns completions; when it is too large for the change, record a fact/gotcha in
`agents/kb/facts.jsonl` via `scripts/src/bin/kb.rs` naming the file and what blocks it, and record a
decision row if it needs one. One implementation, the real one: the code that ships is the code the
simulation runs. A fake, mock, stub, test double or second model written because the real code could
not run in a test (a simulated request loop beside the real one, a toy scheduler in a test, a
hand-written in-memory store with its own logic) is a duplicate (`one-concept-one-home`) that proves
nothing about what ships: make the real code sans-IO, drive it with `Sim`, and delete the fake in
the same change. What stays outside the cores is only the drivers, and a driver holds no decision:
no branch on state, no retry, no ordering choice; if a driver needs a test of its logic, that logic
belongs in the core. The same unifying goes for two cores that decide the same thing: merge them and
ban the removed name.

## whole-ports (rule 24)

**Subtraction-First / Delete-on-Sight.** Zero backward compatibility. Ship the cleanest 2040
abstraction in one atomic whole-tree port. Replace IRs, backends and containers in a single cut.
Port every caller, sibling command (`check`, `build`, `run`, `test`), script, workflow and doc together
using `blaze codemod`, astlog, `ast-grep` or parallel agents. Keep every save point compiling.
Delete old shapes, shims, synonyms, aliases, `#[deprecated]` wrappers, legacy modules and dual paths
or decoders across language syntax, `bstd`, types, methods, APIs, CLI, config keys, env vars,
on-disk formats and wire protocols.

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

**Four orthogonal PL unifications** (`own-the-language`)

- Lower `#[track_caller]` (`using caller: Location`), `using alloc: Alloc<'_>` and trait witnesses
  through one `using` capability mechanism with no side channels.
- Classify `Expr`, `Pat`, `Def`, `Op` and `PNode` via pattern-typed subsets or exhaustive enums.
  Deny `wildcard-in-ir-match` on IR enums and remove duplicate `_ =>` classifiers.
- Preserve causes via structural union errors (`ErrA | ErrB`) or attached causes. Never use
  lossy `map_err(|_| Generic)`.
- Lower `Drop`, `DropWith` and `#[blaze::linear]` to one `LinearObligation` and async, actors
  and generators to one `machine`.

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

When you see suboptimal, WET, drifted, slow, or error-prone code (yours, a lane's, or existing in
the tree), diagnose **why** it was written that way and make the old/slow way impossible along this
strict ladder, deleting old paths in one whole-port (`whole-ports`), then sweep the whole class and
land it agentically (PR + smoke + admin-merge). (1) **Language/`#[comptime]` or `bstd` primitive ->
closed/proof type** so the wrong, slow, copying, or duplicated code cannot even be written: `using`
explicit capabilities, `machine` protocol/state-machine types, `#[blaze::linear]` obligations,
`#[repr(wire)]` zero-copy wire layouts, `#[repr(soa)]` cache-line-packed layouts, unified `using
alloc` `bstd` containers (`Soa`, `Buckets`, `Lists`, `BitCol`), `#[comptime]` reflection
(`bstd::reflect::Enum`), an allocator parameter with no default, a position type that is
item-relative, a lock that cannot be made without a name, a key type built only from all its inputs,
one home for a closed vocabulary, a tool whose only mode is the right one. Embrace the newtype: when
a number, a string or a `bool` means something (an id, an index into one table, a byte offset, a
line, a length, a count, a tick, a size in bytes, a percentage, a name of one kind), wrap it, even
for one use, and when in doubt, wrap; it costs nothing at run time. A key, a digest or an id is its
own type per kind (a digest per record kind, a dense id per table), never raw bytes, a `u64` or a
`usize`; a length, an offset or a count has checked arithmetic; item-relative and absolute positions
are two types (`item-relative-positions`); a state is an enum or a typestate, not a flag beside the
data; a unit (bytes, pages, nanoseconds) is in the type. A value that must be handed over or
consumed (a lease, a reservation, a write to commit or abort) is linear (`#[blaze::linear]`):
dropping it is an error. What was checked is a proof type only its checker can make (`verify-once`).
At function and capability boundaries, a bare `bool` flag is a two-variant enum or a
`#[blaze::args]` options struct (`options-struct`), adjacent parameters of one primitive type are
avoided (`blaze::bool_param`, `blaze::swappable_parameters`, `blaze::primitive_meaning`), a result
is a named struct, never an anonymous tuple like `(Option<T>, bool)` or `Option<(A, B, C)>`
(`blaze::anon_tuple_return`), and capabilities narrow monotonically (`Dir<ReadOnly, Flat>`, `Leaf`,
`Budget`). Where the language cannot state the type, extend the language (`own-the-language`). (2)
Where no type can hold it, make it loud: the wrong thing fails at once, naming itself. (3)
**Deny-by-default compiler lint or ambient ratchet** — a `blaze-lint` with a MachineApplicable fix,
an `ambient` ratchet (`scripts/src/bin/ambient.rs`), a gate check, or a simulation invariant.
Deny by default and sweep the whole tree in the same change.
(4) **Instruction/skill/rule last:** only last, a line in
`AGENTS.md`, a skill, or a how-to, because prose relies on its reader and is the
weakest guard. Design every API so the obvious call is the correct one: the safe form is the short
one, and the risky form is longer and named for its risk. Before adding a lint, list the lints that
already cover the same mistake in `crates/blaze-lint/src` and extend the one that
covers it, or say in the change why none does.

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

## codex-for-big-refactors (rule 104)

1. For mechanical token patterns, path renames and AST rewrites, start with `blaze codemod`,
   astlog or `ast-grep` (`edit-rust-by-syntax`).
2. Use built-in workers for scoped edits and refactors as specified in `AGENTS.md`.
   Only when explicitly requested, use the external Codex CLI with `gpt-6.3-astra` at
   `medium` effort in a dedicated git worktree.
   External workers may only edit code or perform read-only analysis. No git remote
   actions, push, merge, `gh pr`, CI triggers, Cloudflare, release, ops, deployment or publishing.
3. Before builds or tests, run a fast read-only `git diff`
   review (`sharpen-your-tools`). Fix obvious bugs, missed edge cases, unwired seams and compile
   errors first. If `difft` panics on a non-UTF-8 environment variable, use `git diff --no-ext-diff -- <path>`.
4. Our `inherit` workers scope briefs, orchestrate lanes, inspect diagnoses and worktree diffs,
   run `blaze check`, `blaze test` and exact-tree Rule-68 smoke, open and merge the PR, then
   remove the temporary worktree.
