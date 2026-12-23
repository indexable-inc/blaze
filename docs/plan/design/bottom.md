---
status: plan
summary: "The item layer and the commands above it, rebuilt from scratch, one consolidated spec: goal order, principles, keys and records, files, the name rules R1 to R11, expansion, signatures and bodies, commands, code rules, Relax, the ladder and floors. Pull at item grain; names, the driver and the store are as decided in end-state.md (D157 to D161), linked from sections 6, 9 and 10. run, test, check and build run code records in the program's own process. Zero third-party crates, no std or alloc in blaze's own code, with dated exceptions."
date: 2026-11-15
phase: partial
built: [crates/blaze-zir, crates/blaze-surface, crates/blaze-scope, crates/blaze-typeck, crates/blaze-solve, crates/blaze-engine, crates/blaze-drive, crates/blaze-cas, crates/blaze-run]
---
# The bottom layer, from scratch

Andrew, 2026-11-15: "we can scrap everything imo and build the lints FOR this new design ...
delete old code and just start from scratch"; "start with the right design and then iterate ...
iterate fast".

**Why.** The inherited item layer (hir-def, hir-expand, base-db: 189k lines) resolved a crate
whole, named items by arena slots, kept syntax trees alive, and let any question about any item
fall into source text. On 2026-11-15 a cold `check --no-daemon` of hello-world cost 21 to 45 s
and 3.4 to 4.6 GiB, because every item of `core`, `alloc` and `std` was resolved to answer
questions about a few hundred of them. That layer was deleted on 2026-11-15 (#2197).

Each decision is stated once, in its final form; detail lives in
[run.md](run.md), [typeck.md](typeck.md), [end-state.md](end-state.md),
[std.md](std.md#two-builders), and [third-party.md](../third-party.md).

## Today

- **Built:** the item-layer crates live and serve `check`, `build`, `run`, and `test`:
  `crates/blaze-zir` (outlining, ZIR, and token keys), `crates/blaze-surface` (record formats
  and `Items`/`Source` traits), `crates/blaze-scope` (name resolution and module cells),
  `crates/blaze-typeck` and `crates/blaze-solve` (per-body type checking and trait solving),
  `crates/blaze-engine` and `crates/blaze-drive` (task driver and keys), `crates/blaze-cas`
  (content-addressed plain store), and `crates/blaze-run` (in-process run/test machines).
- **Not built:** finishing the three live switches tracked in [end-state.md](end-state.md)
  (in-node regions D156, single ready-set `TaskKind` driver D157, and module-cell names D158),
  aspect-grained item digests, and retiring remaining third-party/std exceptions listed in
  `tools/ratchets/`.

## 1. Goal order

Trade off in this order:

1. Incremental checks and lints, including huge crates/files and cold restarts. Never
   recompute a crate on edit. Validate crate lookups by module digest. Whole-file outline
   costs ~1 µs/line (30 ms for 30k lines). Explore item ranges (§5). After restart, stat
   sweep and one valid certificate suffice. Pack indexed records together. Skip rehash
   when stat proves unchanged. Key lints on one item's actual facts.
2. Memory. Read in place, hold only pulled records, cache only in OS page cache. Columns (§13).
3. Cold compile. Share content-deduplicated machine store across checkouts.
4. Nonblocking cleanup. Compact immutable segments and unlink.
5. Disk use.

Remote support requires machine-independent records without sacrificing ranked goals.
Scale one path from Macs to 128 cores: lock-free interner reads, sharded caches, task-local
scratch, parallel initial name fill by module group. Relax lost 20% of an app's cycles
spinning on one mutex and serializes collection and import fixpoint.

**Incremental tests (design).** Record entered code identities. Rerun tests without records
or with changed functions in their lists. Report other stored verdicts explicitly as reused.
Floor: certificate alone unchanged, otherwise one postings lookup per changed function and
affected tests. See [run.md](run.md) (`Tests`).

## 2. Principles

1. Pull one requested item or name cell at a time. Read existing records in place. Each
   missing record has its own producer.
2. Andrew: "why not explicit state machine sans io". Use hand-written `step(event) -> effects`
   for resolution, runs and drivers (rule 14). Recursive tasks such as type checking return
   `Need`, release the worker and resume after producers merge (§9).
3. Remember a body's needs to prefetch on recheck. Usually one pass.
4. Dependencies supply records. Their own tasks produce missing ones or stop with typed
   fact and item. Askers never parse dependencies.
5. blaze-surface stage boundaries take `&impl Items` (any crate, records only) or
   `&impl Source` (`Source: Items`, current crate, text requires `HasText`). Helpers use
   the concrete DB. Each `ItemKey` query also accepts task-local `Local`.
6. Share equal content across forks.
7. Put runtime choices in slot versions (§11).

## 3. Identity and keys

| Identity | Inputs and use |
|---|---|
| `CrateItemKey` | Package identity independent of cfg, features and target ([end-state.md, D158](end-state.md#d158-names-at-module-grain-one-crate-key-cfg-is-read)). Fix stale `blaze_id::CrateItemKey` docs. |
| `blaze_id::ItemKey` | Hash enclosing module/impl/trait/enum/body, kind, name, index among equals (`Item::disambiguator`), macro call place if generated. Bytes 0..8 prefix from crate key. Byte 8 high bit marks body-local. Renames make new items. Key own body as "self" for reuse without rename detection. |
| Snapshot IDs | One-instruction comparisons. Neither `Local` nor anything holding `Gid` meets `blaze_id::Portable`, required for blaze-format records and `blaze_id::Carried` tables surviving snapshots. Encode/decode via `blaze_id::key_of` and `blaze_id::resolve` (one crate index probe or `NoItem`). Built, no outside callers yet. |
| Record key | Own text, tool (Blaze and pinned nightly), namespace, all known before work. |
| Read list | Actual (fact,digest) pairs including absences, `ReadKind::Cfg` outcomes, module `FileItems`, `ModuleDecls` and path resolutions. These replaced cascading record-key inputs (read-addressed.md). See [run.md](run.md). Target layout (sizes, alignment, ABI) belongs in code keys only. |

Check byte equality of `core`, `alloc` and `std` surface records across processes with
different interning orders (one and N threads). Open: distinguish duplicate trait impls
beyond index, which shifts when inserting an equal impl.

**Code inputs.** Calls read resolved interfaces, types read layout and interface, constants
read resolved content. Number local bindings. Include names/positions only when observed:
`type_name`/`TypeId` read nominal argument keys, `module_path!` and `stringify!` yield
literals, `file!()`, `line!()` and `column!()` may supply values in `#[track_caller]` bodies,
consts and promoteds. Include exports, `#[no_mangle]`, `export_name` and requested debug
types. Local symbols use instance content hashes.

**Presentation.** Sort output and keys by item key. Rule 71 keeps positions item-relative
except file-byte-keyed `FileItems` starts. Keep slots/node IDs in check and code records.
Resolve panic `Location`s and line rows via `SpanRef { anchor, index }` and anchor span
tables (`blaze_format_core`). A separately hashed presentation record holds binding and
label names by position, item name, module and file paths and positions. Fill rustc-compatible
debug, diagnostic, symbol, macro and caller locations on read or print. Moves and renames
invalidate only readers. Require fresh-build byte equality.

**Report IDs (owner, 2026-10-30, unbuilt).** Semantic hash (signature hash for signatures)
plus node position in anonymous body. Stable across moves and renames. Show beside
`file:line:col` only in Blaze test, event, diagnostic and agent records. Panic hook maps
`&Location` to ID on side channel. Program stdout, stderr and panic text stay unchanged.
`locate(id)` uses identity index and per-item history for current location or `edited: true`
without node position.

**Instance identities.** Neither includes positions, paths, spelling or item order.

- Compile identity keys code records and folding. Include type facts (layout and shape,
  allowing `Vec<&A>` and `Vec<&B>` to share), constant values, callees' compile identities
  and every setting read by codegen.
- Behaviour identity (`CodeId`) keys `#[blaze::cache]` and `fn_info(f).code_id`. Include
  full type identity, effective per-instance overflow checks and all possible dispatch:
  calls, closure and fn item `Fn*`, drop glue, reified pointers, vtables, `async` `poll`.
  Debug/release versions of the same step share this ID.
- Both use Merkle graphs. Hash each SCC once across roots, including singleton nodes,
  from member content and callee identities. Order members by local hash, breaking ties
  by stable name. Self-read returns typed `Unidentified`.
- Edit fuzzer: comments, whitespace, formatting and item order preserve both identities.
  Behaviour changes alter `CodeId` exactly for reaching roots. Query order, process and
  checkout path preserve bytes.

## 4. The records

`K` is the key, `R` the read list. Crates: surface = blaze-surface, scope = blaze-scope, expand
= blaze-expand, impls = blaze-impls, typeck = blaze-typeck, run = blaze-run.

| Record | K (before the work) | R (validity) | Holds | Crate, state |
|---|---|---|---|---|
| `FileItems` | the file's bytes, edition, outline version | none | items in order: kind, name, disambiguator, content and signature hashes, item-relative ranges of signature, body and attributes; `mod`/`use`/macro-call entries. No tree | surface; built (from `blaze_zir::file_items::Outline`) |
| `ModuleDecls` | the module's place in its file's text, the file's content, the edition | the cfg outcomes it read | names the module declares, by namespace; an item under an attribute macro is not a name until it expands | surface; built |
| `ModuleFile` | the `mod` item | negative reads of `foo.rs` and `foo/mod.rs` | which file, relative to the crate root | surface; built |
| `TextualEntry` | the module | the parent's entry, earlier `#[macro_use]` siblings | the `macro_rules!` scope at the `mod` line | surface; built |
| `CrateRoot` | the crate key, the root file's content | cfg outcomes | edition, `no_std`, preludes, extern prelude (with `extern crate self as`), `register_tool` | surface; built |
| `ModuleScope` | the module's key | its own `ModuleDecls`; per-name reads: `(module, ns, name)`, `Exports` digests, textual entries, derive helpers | bindings by (namespace, name): target key, visibility, origin, state; an `Exports` digest per visibility class | surface (form), scope (maker); built, 16/2 tests on 2026-11-15 |
| `KeyIndex` page | the module's key | its `ModuleDecls` and expansions | item key to place: `resolve` is one probe | surface; built |
| `MacroDef` | the definition's content (`MacroContent`), never its item key | none | kind, tokens, edition, flags, a derive's helpers, transparency | surface, expand; built |
| `Expansion` | the call's tokens, the definition's content, the call-site hygiene | env, cfg, included files, positions inside eager input | tokens with origins, hygiene contexts by structure, `Hole`s for `line!()` and the like outside eager input | expand; written, tests not compiling on 2026-11-15 |
| `Signature`, `Fields`, `Variants`, `AssocItems`, `Predicates`, `Supertraits`, `TypeAttrs` | the item's signature text (`signature_hash`) | what its paths resolve to, and each named item's key and signature hash (D51) | the lowered signature (types by item key), split so each is cut off on its own; `repr`, `non_exhaustive`, `fundamental`, stability, `#![feature]` | not built |
| `ImplHeader` | the impl's header text | resolutions of its paths | trait ref, self type, generics | not built |
| Impl directory and bucket | the crate key; the bucket key (trait for a self shape, blanket, inherent of a shape) | each module's impl digest (below) | the impls of one bucket, sorted by impl key | impls; built |
| `NoImplsOf`, `LangItems` | the crate key | each module's impl digest and `#[lang]` digest, from its `ModuleDecls` and expansions | "crate C has no impl of T"; lang items by name | surface; built from a list the caller hands |
| `CrateGraph` | the lock file and workspace manifests by content | none | crates by key, dependencies by name | surface; built |
| `BodyFacts` | the body's text | the signatures it read | what a body gives others: hidden types, const values, discriminants | not built |
| Checked body | the body's text, with its own item as "self" | the `World` reads, sealed (typeck.md) | types, adjustments, callees, captures, diagnostics; `needs` for next time | typeck; in writing |
| Finding | as its check's | as its check's | one lint or error, item-relative range, no level | not built |
| Fast code, optimized code, program manifest, test result | see [run.md](run.md) | see run.md | code records and what a run reached | run; machines built, drivers not |
| Certificate | the tool, the request's shape | the request's reads | the answer: findings' and manifest's keys | not built on the new layer |

Rule 21 replaced root-only keys for `NoImplsOf`, `LangItems` and `CrateGraph`. Impl and
`#[lang]` declarations occur anywhere. Allow crate-wide exclusion lookups (including impl
directory) validated by module digests. Each record is one blaze-format buffer in caller
memory, verified once for in-place reads. Sort lists at `finish` for byte equality (rule 25).

## 5. Files

`blaze_file_items::outline` streams parser events once in caller memory. Keep module items
at every depth, no tree. Flag body-local items for the body record. `FileItems` and
expansions use Relax's four-byte tokens and LEB128 positions (§17).

Pending: defer body parsing to its own task. Outline currently parses full bodies without
extensions (9 syntax errors in `core`, 1,531 in Blaze). Try restarting at the preceding item
boundary and reusing unmoved bytes on reth and tempo's largest files.

## 6. Names

[end-state.md, D158](end-state.md#d158-names-at-module-grain-one-crate-key-cfg-is-read):
`decide` in `crates/blaze-scope/src/cells/` resolves (module, namespace, name) on demand.
Module text keys declarations, named imports and glob edges (source module/enum, visibility,
expansion depth). Log every hop and probed edge set including misses. Adding a public item
leaves glob importers' records intact. Union visible source candidates narrowed by edge
visibility. Keep widest visibility across routes to the same item.

### Name resolution: the rules

Sources: Rust Reference `names.resolution.expansion.*`, `items.use` and RFC 1560. Check
solver and `crates/blaze-scope/src/tests/oracle.rs` against `crates/blaze-scope/src/tests/name_rules.rs`
(`rNx_*` fixtures) in calm and 64 drawn completion orders. Compiler behaviour has no authority.

1. **R1 shadowing.** Items and named imports shadow same-namespace globs
   (`items.use.glob.shadowing`). Expanded items shadow glob bindings unless already used
   in early resolution (`GlobVsExpanded`). r1a–r1c.
2. **R2 globs.** Deduplicate by final definition through re-exports. Different definitions
   error only at use (`...ambiguity.glob-vs-glob`). Every segment counts: ambiguous `m2`
   in `self::m2::m0::*` fails there before `m0`. Even a bound name waits for pending globs
   and undecided sources. r2a–r2e, oracle `two_globs_*`, plant `R2BoundStopsWaiting`.
3. **R3 cycles.** Least fixed point (RFC 1560). No binding anywhere in cycle means missing.
   r3a, oracle `a_glob_cycle_through_a_found_binding_resolves`.
4. **R4 privacy.** Import only names visible at importer (`items.use.glob`). r4a, oracle
   `a_glob_that_brings_in_private_items_is_caught`.
5. **R5 stall.** At quiescence retry sink SCCs treating undecided lookups as absent. R6 may
   then find outer bindings. Commit only resolved members and retry others. With no progress,
   fail group as missing. The oracle iterates. Cell solver takes the least fixed point.
   Approved exception: spare a member waiting textually on one same-group macro call, ordered
   solely by program text. A spared call can still expand. Fail only calls its textual read
   awaits and retry others to preserve final definitions. r5a–r5f, oracle faults 1–3,
   plants `R5NoStall` and `R5SparesAll`.
6. **R6 lexical lookup (D56).** First segment searches module, extern prelude, standard
   prelude, builtins. If only expansion can grow inner scope (module calls, root calls for
   extern prelude), accept outer binding. A later inner definition from a non-enclosing
   expansion creates ambiguity at the definition in every order. Enclosing expansion wins.
   Without an outer binding use the emerging inner one. r6a–r6d.
7. **R7 pending imports.** Wait for inner named and glob imports. Named shadows outer
   (`...imports.shadowing`). For imports or macro invocations, glob vs different outer
   candidate fails on first segment and binds nothing (`...ambiguity.glob-vs-outer`).
   Identical definitions count once (D57). r7a–r7g.
8. **R8 extern prelude.** Dependencies final. Root macro-generated `extern crate X as n;`
   adds names visible everywhere (`names.preludes.extern`). Replacement errors even unused
   (D56). Candidate-less first segments wait on root calls. r8a–r8d.
9. **R9 builtins.** One-segment type paths prefer builtins over modules
   (`use core::str; fn f(_: &str)`). Modules remain prefixes. Structs shadow builtins.
   r9a via reference `type_path` and `names::path`, tests/entry.rs
   `builtin_type_name_beside_a_module_of_its_name`.
10. **Expansion text (2026-11-16).** Imports, items, `extern crate` and calls join the
    call's module at expansion. Before that, R6 applies. Key imports by fragment
    (`UseSite { expansion }`). Nested calls' expansions are enclosed by outer expansion.
    R6 ambiguity covers non-enclosing item, `mod`, `extern crate` and import definitions.
    r6f–r6k.
11. **R5 later segments (2026-11-16).** Treat undecided later segments as absent too. r5g.

## 7. Expansion

- Pure `blaze_expand::expand` maps definition and call tokens to `Expansion` or
  `NeedsExpanded` for nested eager input. `ExpandCx` logs env, includes, cfg and eager
  positions. Outside eager input fill `Hole`s for `line!()`, `column!()`, `file!()` and
  `module_path!()` from outermost call at printing/lowering.
- Store mark chains over edition roots for `$crate` and def-site hygiene. blaze-expand
  implements token-to-token derives and function-like builtins plus declarative matcher
  and transcriber (`crates/blaze-expand/src/rules`). Deleted mbe, tt, span, syntax-bridge,
  blaze-memo.
- Proc macro plan (rule 10, [proc-macros.md](proc-macros.md)): `blaze-lir` → wasm64
  memory64 in-process Wasmtime (§13 records retirement). External runner takes `ProcCall`
  (kind, input, attribute args), returns `Produced` (tokens, origins, traced reads).
  WASI imports allow only runner reads, logged to expansion, no network.
- Andrew, 2026-11-15 20:20, long-tail priority: (1) builtin serde, thiserror, clap and std
  derives only for matching macro crate content digests, preserving exact output. (2)
  Sandbox others, needed for reth/tempo dependencies (rule 4, native compiler at
  `crates/blaze-cli/src/native_module_compile.rs`). (3) Share input-keyed expansions.
  (4) Recommend reflection replacements, error only in Blaze crates (rule 56).
- Sandbox build scripts (rule 9). Key `ScriptRun` by program, package, declared env,
  settings and validate traced reads. blaze-build-script models Cargo env and directive
  routing. Parse constant directives directly. Plan pure Rust via wasm64, native tools
  or C linkage via experimental micro-VM ([hvbox.md](hvbox.md), [build-scripts.md](build-scripts.md)).

## 8. Signatures, impls, lang items, bodies

- Separate invalidation per signature record (`crates/blaze-ladder/src/front2/head_record.rs`).
  Body task produces `BodyFacts`.
- `blaze_impls::candidates` checks eligible crates' `NoImplsOf` before directory and one
  or two buckets. Index blankets by trait. Record negative reads. Binary search lang
  items by name in one record per crate.
- `crates/blaze-typeck` ([typeck.md](typeck.md)) uses Rust's next-generation solver,
  explicit work stack in rustc inference order and sealed reads. One record per body.
  Borrow checking: blaze-flow ([flow.md](flow.md)).

## 9. The driver

Decided in [end-state.md, D157](end-state.md#d157-one-driver-a-stage-is-a-kind-of-task) and
[D161](end-state.md#d161-a-task-that-lacks-a-fact-waits-on-it-nothing-starts-over): one ready-set
driver in blaze-engine, each stage a kind of task; a task that lacks a fact returns `Need`, parks
and resumes when its producers merge. The edit path's floor is
[D168](end-state.md#d168-an-edit-costs-the-body-it-changed-the-edit-paths-floor-2026-11-20).

## 10. Storage

Decided in [end-state.md, D159](end-state.md#d159-one-body-one-store-one-answer-form-code-made-ahead)
and [D160](end-state.md#d160-a-stores-format-is-part-of-its-place): one store, records written once
and read in place (small ones by `pread` into the task's frame, large plain arrays mapped
read-only), the page cache the only cache; how a restart opens it is [store-next.md](store-next.md).

- **Writes.** Each process appends its own segment; the generation flip is the only lock; nothing
  syncs on the edit path (the store is rebuildable: checksums, the flip, a torn tail dropped and
  reported by name). A put of bytes the store holds writes nothing. Collection never stops a build;
  only cold segments are compressed.
- **Determinism is part of the protocol.** Two makers of one key write byte-identical values: a
  second, different value is `Put::Other` (crates/blaze-keyed/src/store.rs), refused with the kind
  and key and never written over (rule 21); a test builds twice and compares bytes.
- **Verified once.** A segment this process wrote is trusted; one from an earlier boot is checked
  once and the check recorded; a read of a record in a verified segment checks nothing (rule 74;
  end-state.md D163).
- **Remote** (blaze-remote; built, off unless chosen): a pack's index once, then byte ranges in
  parallel; one format for R2 and a peer.
- **Trust** (when the remote is chosen). A key names inputs, not a value, so only a statement
  signed by a trusted builder (CI, later the remote workers) binds a key to a digest; the
  signature, digest and size limits are checked before a byte is mapped. A developer's machine
  never writes a shared namespace; private code, read lists and names never leave their
  organisation's namespace.
- **std's records** are made locally like any dependency's and kept in the machine's
  content-deduplicated store. A CI-built signed std bundle (per toolchain, target, std features
  and profile settings) is an option, off unless chosen.

## 11. Commands

Andrew, 2026-11-15 18:45: "blaze run / test / check that are fast"; "everything in JIT world".
The commands are `run`, `test`, `check` and `build`.
Detail: [run.md](run.md).

- `blaze run` and `blaze test` place records in the program process. One slot word per
  function. First call asks parent for cached or new code and publishes it. Compile likely
  successors in background. Tests run as programs. No executable or link step.
  `blaze check` emits no code.
- `blaze build --release` writes one native Mach-O/ELF with optimized reachable functions,
  launcher layout and no stubs. Retain nothing. Retired file patching (slots, padding,
  growth limits, unwind patches, re-signing) and eager whole-graph compilation before run.

**Run gate (Andrew, 2026-11-15 20:43).** Fail runs and tests on check errors including
lints across entire workspace packages the program depends on. Leave unrelated monorepo
packages to `blaze check` and CI. Proposed mechanism pending confirmation:

1. Replay unchanged findings from machine store even on fresh clones. Block known errors
   before launch.
2. Otherwise launch immediately. Check each item before first execution and check remaining
   items on spare cores. First error stops execution, prints findings and fails command.
   Wait for check completion before reporting success, including test passes.
3. `--reached` checks only executed code and labels verdict accordingly. Alternative:
   finish check before starting.

**All configurations (Andrew, 2026-11-15 20:49, proposed).** Cross declared targets
(default three hosts, each fixes `target_*`), dependency-closed feature sets per package, `test`, `debug_assertions`
and `--cfg` flags. Preserve `#[cfg]` in outline, omit from item identity, record outcomes.

- Start with all allowed configurations. On unknown atom, return `Need(Cfg(atom))`,
  resume per feasible outcome under narrower partial assignments. Store actual condition
  read. Reuse when request implies it. No cfg reads means one check, two atoms at most
  four. Findings report minimal conditions, e.g. Windows without feature `x`.
- Group values by variable (`target_os` mutually exclusive), enumerate targets once.
  Above 64 conditions issue typed finding naming item and atoms. Never sample silently.
- Run scripts per target and log outputs. Build target `std` records locally. Const
  evaluation reads target when layout matters. Only host gets code and test runs.
  `blaze run` gates current configuration by default, `check` covers all. Broader run
  gate remains open.

**Runtime.** Fast tier calls through slots. Prologue increments slot counter (stub runs
only once). Control thread samples, queues each hot function once per run. Compare PC
sampling (run.md 1). Optimizing tier records inlined callees' code identities. Callee edit
returns stale callers to fast tier until rebuilt. Publish by one word write.

- Andrew's dynamic toggles: paired viewer requests slot versions keyed by function and
  hook set for function/module tracing, effects, exact counts/times, stack-preserving
  breakpoints, coverage, allocation tracking, overflow, bounds or contract checks. Share
  versions. No plain-code flags. Justify compile-time switches. Types, borrows and
  capabilities stay compile-time.
- Observed `dyn` targets, layout counts or recurrent arguments enter optimized keys
  (rule 25). Keep local and guard with exit to plain version. Measure vs ordinary
  optimization on reth before building (regret 3).
- Test selection §1 ([test.md](test.md)). Discover `#[test]` from per-module
  `ModuleDecls` and expansions after cfg, including generated attributes. Generate
  manifest harness entry calling selected tests (run.md, `Tests`). Open: libtest
  CLI/output, `harness = false` and [doctests.md](doctests.md).
- Each code record carries unwind table and symbol. Register placed code as image for
  backtraces (blaze-launch-rt `unwind` and `symbols`). Open: live lldb/gdb registration
  and `blaze build` side file ([debug-side-file.md](debug-side-file.md)).

## 12. Diagnostics and lints

Rule 81: record user errors as values, independent of level. Place ranges using current
`FileItems` starts and line table. Print `file:line:col` only on terminal. Open: store
line table in `FileItems` for restart printing or derive on demand. Valid certificate
prints stored findings before loading (Relax).

Old lints deleted 2026-11-15. Rerun per changed item facts, use summaries for global lints.
First rebuild `Send` across waits (§13), then string errors, implied allocators, dropped
errors, ambient reads, unnamed/unbounded waits, map-order output, incomplete keys and
`todo!`. Turn Relax's MIT tests and `KNOWN_GAPS.md` entries into regressions.

## 13. Code rules

**Zero third-party crates** (Andrew, 2026-11-15: "we should have 0 third party and all the things
you said worth adding"). The end state: every crate the `blaze` binary links depends only on
crates of this workspace. A gate ratchet (scripts/src/bin/thirdparty.rs, its list
tools/ratchets/third-party.txt) holds the count per crate and lets it only fall; a new crate may
depend only on workspace crates already at zero. Measured on main after the delete, 2026-11-15:
413 third-party packages in the lock graph, 102 used directly (serde by 25 crates, serde_json 16,
tracing 14, libc 12, crossbeam-channel 10); `blaze-id` pulled 58 through `blaze-ids` and
`blaze-hash` (blake3, hashbrown, crossbeam, futures). Since then blaze-blake3 and blaze-swiss
replace blake3 and the probe; hashbrown is the one edge left under blaze-id ([third-party.md](../third-party.md)).

The exceptions, each dated 2026-11-15:

| Exception | What it is | How it ends |
|---|---|---|
| The trait solver | The reference was rustc’s next-generation solver | `crates/blaze-solve` implements the rules in Blaze |
| Wasmtime | The proposed runner for wasm64 proc macros and build scripts | The vendored runner was removed |
| Proc-macro modules from a bootstrap builder (2026-11-16, D52; rule 1's named interim exception — **retired in Wave 3**) | the interim `proc_macro_modules` builder compiled proc-macro crates for `wasm32-wasip1` with rustc; deleted once blaze's own native comptime self-compilation (`crates/blaze-cli/src/macros.rs`, `native_module_compile.rs`) took over | retired |
| zstd | Compression of stored records | `crates/blaze-zstd` replaces the C dependency |
| LLVM | the optimizing backend | the Rust bindings go (declared `extern "C"` from LLVM's headers); LLVM stays a C++ library until blaze's own backend is the top tier |
| What third-party.md marks hard | TLS and signatures, zstd, the profile's file format, tree-sitter, Cargo's formats | the option third-party.md names for each |
| `ring` for signing (2026-11-16) | blaze-remote's Ed25519 signer (builder and anchor seeds) and SigV4's SHA-256 and HMAC, linked only under its `sign` feature (and `bucket`); verification is blaze-ed25519 in every shape, and the `blaze` binary links no `ring` (remote-read.md, "Ed25519, written here") | signing stays on `ring`: code holding a secret needs constant time, and blaze writes no signer; SigV4 moves to `crates/blaze-sha256` |

**No `std` and no `alloc` in blaze's own code** (Andrew: "can we not even depend on the std library
for anything here? our own std library ... blaze-std"; "no alloc! we should have our own").
`core` stays: it is the language. `std` is replaced by bstd (`crates/blaze-std`), split so rustc
builds its base and blaze adds what needs its extensions under `cfg(blaze)`
([std.md](std.md#two-builders)). `alloc` is replaced by collections of our own (crates/blaze-own:
`Vec`, `Box`, `Arc`, `Rc`, `VecDeque`, sorted maps, `Cow`, the column vector `Soa`) with no
default allocator: `new_in(alloc)` is the only constructor, so rule 11 is held by the types.
bstd's entry installs the global allocator. Nightly features are allowed for it:
`coerce_unsized`, `dispatch_from_dyn`, `arbitrary_self_types`, `deref_patterns`,
`dropck_eyepatch`, `min_specialization`. Known cost: the compiler's own `Box` moves out with `*b`;
ours uses a method.

The interim, replaced crate by crate: under D25 (2026-11-11), a new crate
may sit on `core` and `alloc` and says so in its header (blaze-id, blaze-scope, blaze-impls and
blaze-run name `alloc::vec::Vec` today; they move to blaze-own); blaze-surface is on `std` because
blaze-format's `record!` names `::std::vec::Vec`, blaze-file-items because the parser is on `std`,
and each turns `no_std` when its base does. Parked crates are moved by astlog rules once blaze
checks itself. Replaced: "a new crate is `#![no_std]` with no `extern crate alloc`", because D25
and the code hold this interim.

**Layout: columns** (Andrew: "use soa as much as possible ... and other things that will
optimize"). A record, and an in-memory table of more than a few rows, is a struct of arrays: one
packed column per field, one length, one buffer. Rows of structs only where every access reads
the whole row. With it: fields read on every lookup apart from fields read rarely; a `u32` index
into a column, never a pointer; a sorted column with binary search or a perfect hash, never a
linked map; a bitset for a yes-or-no fact; variable data in one side table by offset; no
allocation per item; LEB128 for positions. The in-memory container is `blaze_own::Soa`, declared
by `soa!`. The type checker's own trees are not reshaped by this rule; that is done where a
profile says it pays.

**Encoding inside a column.** A node is a `u8` kind in one column and a `u32` data word in
another; a variant that needs more keeps it in one shared `extra: [u32]` array and stores its
index (Zig's encoding), never a Rust `enum` with payloads in a hot array. Children, arguments,
edges and projections are `(start, len)` ranges into one flat array per kind (CSR), never a
`Vec` per node. Names are symbol ids, never `String`; long-lived data holds no `Box`, `Arc` or
`Option<Box<_>>`. Sizes are held by `const` asserts beside each type: a token 4 bytes, a syntax
event 8, an LIR instruction's hot part 8 (`crates/parser/src/lexed_str.rs`,
`crates/parser/src/event.rs`, `crates/blaze-lir/src/func.rs`). A phase runs over every item of
one kind at once (hash every changed body in one BLAKE3 batch, lex every file), and tiny tasks
are grouped so the scheduler's cost per task stays below the task's work.

**Cleanup on every exit is `core::mem::DropGuard`** (stable in the pinned library; Andrew: "like
zig's drop thing"): `new(value, |v| ..)` runs the closure on every exit path, `dismiss(guard)`
gives the value back and runs nothing. It replaces a hand-written `Drop` struct, for cleanup that
cannot fail or wait; what must finish with a result or a deadline is a linear type
(`#[blaze::linear]`) with `finish(cx)`. `async_drop` is not used.

**Fibers and `Send`** (Andrew: "wont we not have proper protection against using things like ...
Rc"). Fibers are bstd's convenience for sequential code of an ordinary program (no `async`, one
kind of function), until blaze generates the state machine from straight-line code; the
compiler's own tasks do not use them (section 2). Rust checks `Send` across an `.await`, not
across a fiber's wait, so a fiber holding an `Rc`, a lock guard or a thread-local borrow that
wakes on another thread is a data race rustc accepts. So: built by rustc, a fiber of bstd never
changes its thread after it starts (new tasks are spread, a started one stays), which is sound
unchecked; built by blaze, "a value that is not `Send` is live across a call that can wait" is a
compile error (rule 27; std.md's "What the compiler checks"), and a fiber may move. That check is
the first lint rebuilt. bstd has no thread-local storage; its one-thread types check in debug
builds that they end on the thread that made them.

## 14. Observability

- **Every run answers**: it registers (run.md's `Registry`) and answers on a local socket; the
  loader is ours, so a run can pause on a panic with its stack, say why it hangs, sample itself.
- **The viewer** (Andrew: "doing separate blaze view seems annoying ... ix.dev thing show
  automatically whatever is running or building"). No command of its own: any blaze command
  starts it when nothing listens on its fixed local port. It lists live runs, serves their events
  and the profile history, never builds, and holds nothing a record does not. It exits a fixed
  time after the last registered run ended; a connected page does not keep it alive (rules 70 and
  18). Replaced: "it ends when no blaze process is alive and no page is connected", because an
  open tab would keep it alive with no expiry. Open: the length of the expiry.
- **The page and privacy.** The page is hosted on ix.dev. The viewer answers only that origin,
  read-only, after a browser was paired once (the page shows a code, the next blaze command asks).
  Data goes to the browser and no further. Because the browser runs the page's script against
  local data, the script must be fixed by the blaze release: pinned by digest, or served by the
  viewer itself. Open: which of the two.
  Toggles (section 11) are a permitted action of a paired browser only, sent to the run's parent.
- **Many machines** (Andrew: "a monitor of what might be happening even on multiple machines").
  The events (a command began or ended, what it runs, compiles or tests, on which machine and
  checkout, time and memory) are one stream. When an organisation opts in, the viewer also sends
  it to a relay on ix.dev tied to an ix account, and the page shows every machine; machines make
  outgoing connections only. Off by default; activity only, not code or item names, unless chosen.
  Makepad's devhub (warm machines per agent, a warm cache at the tip) is the comparison.
- **Every effect is an event** (Andrew: "it can log the system calls ... and where they came from
  ... in the panel and in data"). In bstd a program reaches the system only through `Io`; each
  call is one `Effect` given to the one driver under a `Cx` that knows its task and span. Effect
  logging is a hooked version of the `Io` entry functions (section 11), so with the hook off the
  entry runs its plain code. Logged per effect: its kind and argument sizes, when it was asked,
  started and done, its outcome, the task and span, and the call site. Argument values (paths,
  hosts, bytes) are kept only when asked and never leave the machine without the opt-in. The
  simulation implements the same driver, so a test can state what a function may do ("no
  network", "writes one file"). A program on Rust's own `std` does not pass through it; since
  blaze compiles `std` itself, its system layer can carry the same hook: later. Replaced: "always
  on" and "off costs nothing" inside the driver, because recording in the driver costs a test on
  every effect. Open: the call site by `#[track_caller]` passes a hidden argument; its cost is
  untested (a microbenchmark), and the hooked version may take the site from its return address
  instead.

## 15. Relax

Relax (makepad, MIT; read at commit f05459f on 2026-11-15, source only) is the compiler this one
is judged against. What its code does:

- **Names**: eager collection, an import fixpoint over the whole program's import list
  (`front/src/program.rs`), lookups memoised per (module, name, namespace), and every binding
  change clears the memos of the whole program: it resolves whole, as rustc does. It keeps a full
  AST of every file for the process's life; positions are absolute byte offsets, so a line
  inserted above a function changes that function's code key.
- **Cache**: one mmap'd file per crate version (a header, a sorted index, append-only payloads of
  raw in-memory structs, readable only by the same build), keyed by absolute worktree paths: not
  shareable; std is compiled per workspace. `check`'s verdict is per crate, keyed by every file's
  text; a signature edit drops every body verdict of the crate; a body with a warning is never
  stored.
- **Its speed** comes from elsewhere: compile on first call (stubs), a warm start that maps the
  resolved program in place after a stat-only certificate, stored diagnostics printed with no
  load, and no link step.

Taken: compile on first call (section 11; the largest part of its lead on time to first run);
the early record (12); stat stamps with a racy window (9); one mapped pack per crate with a sorted
index (10); packed tokens and LEB128 position tables, bodies skipped at load (5); a key that
covers what a name can find (its per-item name graph with a Merkle hash per strongly connected
set is the per-name read list; blanket impls indexed under the trait); its known gaps as tests.
Not taken: absolute positions and paths in keys, crate-grain verdicts, raw in-memory structs as
the stored form, whole-program memo flushes, ASTs kept alive, dependencies read from source.

### More taken from Relax (second survey, 2026-11-15 20:00; file names are Relax's)

Adopt, by value to the goal order:

| What | Why | Size | Where in Relax |
|---|---|---|---|
| Relocated fields emitted as zeros, filled at install | code bytes do not depend on their address, so a code record is shareable and cacheable | small | backend rir.rs:542-760 |
| Slot table: thunk, lazy stub, table word, tier record per id; a thunk head patched to a direct jump when in reach | first-call slots and hooks | medium | rir.rs:588; jit.rs:19596 |
| Store file: two index slots with a header flip, append-only payloads, a new generation per rewrite, never renamed over | crash safety and restart | medium | compiler store.rs:1-38 |
| Startup image: what ran before the first frame last time, relocations against identity tables, linked in one pass | warm restart | medium | cache/image.rs |
| A backend memo keyed up to renaming of slots: generic instances that differ only in callees share one codegen result | cold time, memory | medium | bmemo.rs |
| Two views of the same pages for W^X (memfd on Linux, `mach_vm_remap` on macOS), not `MAP_JIT`: a program's own `pthread_jit_write_protect_np` flips every `MAP_JIT` page of its thread | correctness | small | os/mem.rs:301, 672 |
| An entry-mark thunk in the table word, a byte in a per-thread bitmap: which functions a test entered, at no cost outside live tests | incremental tests | small | harness_reach.rs |
| Invalidated code in page-aligned groups set `PROT_NONE`, addresses never reused; a stale access parks its thread | safety of retirement | medium | invalid.rs |
| Hooks (count, break, heap) as a patch group whose removal rolls back with no recompile | decide at run time | medium | instrument.rs; heap.rs |
| Channels with credit flow control, a replay ring, a hub that reopens feeds by sequence number, an ssh relay | the monitor and the relay | medium | libs/remote |
| A flight recorder of lock-free per-thread rings; a stack sampled once a wait passes a bound | the monitor | medium | flightrec.rs |
| A fixed-table wait registry written only on blocking paths: why a program hangs | tooling | small | base waits.rs; hang.rs |
| An unwind trailer per function instead of DWARF | cold time | medium | rir.rs:2340 |
| A one-pass baseline register allocator and assembler for the fast tier | cold time | medium | regalloc.rs:3085 |
| A process-wide CPU budget so a person's work never waits behind background builds | the edit loop on a Mac | small | libs/cpu_budget |
| Random IR programs run through every tier and compared with an evaluator | correctness of tiers | medium | codegen tests/fuzz_tiers.rs |

Also ready to adapt for "no third-party crates" (MIT, with sizes): TOML (2.8k lines), a small
serializer (4.5k), strict JSON (0.8k), base64, inflate and deflate (5k, a miniz port), sha256,
tar, an HTTP client over the OS's TLS (1k), git over smart HTTP (2.3k), an ELF/Mach-O/DWARF
reader (1.9k), disassemblers for x64 and arm64 (5.7k).

Not taken: a non-SSA IR for the top tier (their own list of why their code is slower starts
with register copies); one owner thread that every change goes through (their waits of
374 to 583 ms; against the 128-core rule); code that only grows (memory); running real cargo
for C dependencies; their sandbox by address masking.

## 16. Ladder, referee, switch

- **The ladder.** `blaze run` of `fn main() {}` and of `println!` (every merge's smoke, rule 68);
  then ripgrep; then reth and tempo, their own tests passing (rule 7). No executable is written
  for a run and there is no link step.
- **Stops are the work list**: a question not answerable yet is `NotBuilt { method, item }`.
- **Referee** for the item layer: the tree before the delete (#2197), kept as a reference
  checkout: for every item of real `core`, `alloc` and `std`, each `Items` question answers equal.
- **How the work runs**: one directory for all lanes; lanes write and commit, and the coordinator
  builds and admits (rules 35, 48). A merge's proof is a release blaze running, checking and
  testing hello-world on the exact tree, quoted (rule 68).

## 17. Measurements, floors, open experiments

**Measured.** `blaze_file_items::outline` (a file's text to its items, hashes and ranges; one
thread, an M-series Mac, release, 2026-11-15, bodies parsed in full): `core` 299 files, 180,413
lines, 13,443 items in 132.5 ms; `alloc` 64.2 ms; `std` 170.9 ms; all of `library/` (1.53 M lines,
207,552 items) 1,671 ms; blaze's own crates (2.63 M lines, 321,674 items) 3,332 ms: about 1
microsecond a line, 32 to 51 MB/s. The old path, 2026-11-15: cold hello-world check 21 to 45 s
and 3.4 to 4.6 GiB; repeat with nothing changed 2.2 to 3.3 s.

**Floors** (rule 67). The floor is the work this design says the case is; each floor time below
is an estimate from that work, not a measurement. Each case's target is its measured floor plus
10%; the milestone is the old text's number, kept as a first checkpoint, and misses rule 67 by
the ratio shown.

| Case | Floor: the work | Floor estimate | Milestone | Milestone / floor | Measure by |
|---|---|---|---|---|---|
| Repeat check, nothing changed, warm | exec, one certificate read, the stat sweep | about 2 ms for hello-world (exec 1 ms, a few `pread`s, a few stats) | 20 ms | about 10 | profile hello-world and reth on the ladder |
| Repeat after a restart | the above plus the index pages and certificate from disk | open: needs the page count | 20 ms | open | count pages touched |
| Cold check of hello-world, std's records local | the items reached (a few hundred), each one record read and one scope probe; main's body checked | about 5 to 10 ms (a few thousand reads of 1 to 5 us); memory: the mapped records reached plus the process, tens of MiB | 1 s, 200 MiB | about 100 to 200 | profile hello-world |
| Body edit | stat sweep, re-outline of one file (1 us a line), one body task, one finding record | about 2 ms for a 1k-line file; 30 ms for 30k lines unless re-outline is per item | 100 ms | about 50 (small file) | profile a body edit on reth's largest files |
| `blaze run` to main's first instruction | certificate, one spawn, socket, mapping, entry and pre-main records placed (run.md) | about 3 ms past the certificate | 25 ms in all | about 5 | run.md's floors |
| One stub miss, record present | resolver, queue, wake, one `pread`, fixups, store, wake (run.md) | about 10 us | — | — | run.md |

**Unmeasured, and what settles each:**

| Claim | Measurement |
|---|---|
| The outline divides by N cores (a file is independent) | outline `library/` at 1, 8 and 16 threads |
| With bodies skipped the outline falls further | time the outline with bodies skipped |
| Relax builds in about a minute with no third-party crate | time it |
| `#[track_caller]` costs nothing at run time | a microbenchmark |
| A private fn added rewrites about three records | count records rewritten per edit class |
| Glob cycles are small | the size distribution on std, reth, tempo |
| A repeat touches a bounded number of pages | count pages touched by a repeat check after a restart |
| Observed-value optimization pays | its speedup over the plain optimized tier on reth |
| A prologue counter and a test-lane store are worth their cost | reth's suite against program-counter sampling (run.md 1 and 3) |
| Zero third-party is affordable before hello-world | add up third-party.md's replacement lines; schedule after the first rung |

### Structures and algorithms, by the goal they serve (2026-11-15)

Started on 2026-11-15, each with a floor and a measurement owed:

| what | where | why |
|---|---|---|
| Presence conditions as decision diagrams (`blaze-cond`, conditions.md) | every record entry, for the all-configurations check | one real crate root reads 21 (tokio), 33 (rustix), 48 (std) cfg switches; a fork per switch cannot hold that |
| Entry digests over raw bytes, and a file outlined per top-level item | the outline | bodies need no lexing; an edit to a 10 MB file costs the edited item |
| Batched lookups with prefetch (`get_many`) | the hash tables | cache misses of independent lookups overlap |
| `find_many`: finds in key order with read-ahead | the store, after a restart | index pages touched once, read in parallel, not one fault at a time |
| A discrimination tree over impl headers | the impl index and the solver's prefilter | one walk returns the impls that can unify, where rustc filters one level |
| Dictionary and delta encodings in the Parquet writer | profile files | plain files are 22 times the old size |

Not started: each waits for the piece it serves.

| what | waits for | why |
|---|---|---|
| Git's index as a source of content digests and per-directory digests | a measured file sweep on a real monorepo | a tracked file whose stat matches the index needs no read; a tree id proves a whole crate unchanged; filters and SHA-1 need care |
| Content-defined chunking of large records | the shared cache | a transfer in proportion to the change |
| Set reconciliation between peers (rateless IBLT) | peer-to-peer records | finding what a peer lacks costs the difference, not the set |
| A history-independent tree for a program's manifest | the first linked program | two builders write equal bytes; two manifests share all but the edit |
| Heartbeat scheduling for bstd's parallel loops | bstd's runtime passing its tests | latent parallelism at item grain with no task per item |
| An acyclic e-graph middle end with proved rules | the optimizing tier | one pass of rewrites, numbering and hoisting |
| Quantile and heavy-hitter sketches in tracing | the trace lane's floor | always-on summaries in constant memory |

## 18. Superseded and disagreeing docs

- Disagreeing with this page, to fix in their own changes: AGENTS.md rule 12 (names papaya and
  crossbeam); `blaze_id::CrateItemKey`'s doc (cfg in the
  crate key); `CrateGraph` is defined in blaze-scope and blaze-world, and `Edition` in crates/edition, blaze-surface, blaze-typeck,
  blaze-manifest and blaze-fmt (rule 30).
- Old section names that code cites: "Also decided on 2026-11-15" is now sections 13 and 14; "The
  commands" and "Decide at run time", 11; "How a task waits", 2; "Layout: columns" and "Known
  cost", 13; "A binding has states", 6.
