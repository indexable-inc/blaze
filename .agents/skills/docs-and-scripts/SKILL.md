---
name: docs-and-scripts
description: "Conventions for blaze's documents, scripts, tools and agent-facing interfaces: docs/ front matter (current, plan, record, superseded) and the `docs` script (`scripts/src/bin/docs.rs`), **write EVERYTHING in Blaze (`#![no_std]` Rust/`bstd`), NEVER Python** (`tools/python-allowed.txt` is frozen legacy — zero new `.py` files; if Blaze feels slow or lacking, log in `agents/feature-requests.md` and fix Blaze), and **REPL-first primary interface (LLM-first; minimal CLI)** — `blaze repl` / stateful `blaze eval --session` / `blaze_eval` MCP (plus `blaze-shell`/`blaze-sh`) is the primary typed interface for agents and power workflows, with minimal CLI (`check/build/run/test/repl/eval`) for first-time humans. LLMs run ~95% of work and express far richer ops than Bash text-munging, so expose tools/capabilities as typed callable APIs with maximal high-bandwidth structured interfaces (strict `bstd::data::decode_strict` ADT JSON/TAB input, multi-hypothesis/relational/AST queries, faceted histograms, batch ops, raw structured `blaze-tab`/Parquet outputs, `blaze rpc` over `blaze-api`, thin zero-dep stdio MCP connector `blaze mcp` exposing `blaze_eval` + `blaze_rpc`; zero flag soup/aliases and zero multi-language TS/Py SDKs or MCP tool sprawl), even when alien or out-of-distribution to normal human tools; ship **dual front ends over one typed core** — a **non-terminal front end** (structured REPL, `blaze-tab`/CBOR/RPC, zero PTY/ANSI friction for LLMs/IDEs/apps) paired with a **terminal / `blaze-shell` front end** (keeping familiar `cd`/`ls`/commands/pipes/TUIs while calling the exact same typed Blaze APIs) so human-run/viewed surfaces feel great while never weakening LLM power. Load before writing or editing a doc under docs/, writing or changing a script, or designing any tool, shell, query language, IR, compiler command, REPL, MCP, or interface agents call."
---

# Docs, scripts and agent interfaces

## no-mcp (rule 33)

High-throughput/binary agent and runtime IPC uses a Unix socket or HTTP with one versioned schema in
deterministic CBOR (`blaze-cbor` / `blaze-protocol`), and what a command says is a typed `Report`
(`blaze-report`), the same value an agent reads. For MCP-capable LLM hosts (Claude, Codex, Cursor,
Antigravity), `blaze mcp` is strictly a tiny, zero-dep `#![no_std]` sans-IO stdio JSON-RPC 2.0
connector exposing exactly two primitives over the same `blaze-api` core: `blaze_eval` (primary
persistent JIT-compiled Rust REPL session via `blaze repl` / stateful `blaze eval --session` against
`blaze-api`/`bstd`) and `blaze_rpc` (strict `blaze-api` ADT requests). Never duplicate logic into
bespoke MCP tool sprawl or multi-language TypeScript/Python SDKs (`scripts-take-typed-input`,
`one-concept-one-home`).

See [docs/plan.md#9-one-interface](../../../docs/plan.md#9-one-interface).

## docs-say-what-they-are (rule 41)

Every doc under `docs/` has front matter: `current` (kept true), `plan`, `record` (dated history) or
`superseded` (naming its replacement). Trust current docs; read plans and records as of their date.
A change that makes a current doc untrue fixes it or marks it superseded in the same change; `blaze
run -q -p scripts --bin docs -- check` holds them to the tree. Every doc, skill, rule, and interface
name states its exact action or role unambiguously (e.g. `authoring-prompts`, never a vague topic
noun that hides direction or purpose).

See [docs/contributing.md#documents](../../../docs/contributing.md#documents).

## scripts-take-typed-input (rule 42)

Break public APIs in `bstd`, compiler crates, runtime and tools for a cleaner, safer or
canonical abstraction. Port callers, examples and schemas together. Delete compatibility
shims, deprecated aliases and parallel shapes.

- Define one typed `blaze-api` request. Decode JSON or TAB with `bstd::data::decode_strict`
  from a path, stdin (`-`) or inline input. Reject unknown fields and ambient options.
  Migrate `blaze_script::Input` when touched.
- Expose batch operations, relational and AST queries, weighted hypotheses and faceted
  histograms through `blaze repl`, stateful `blaze eval --session` and RPC. Return typed
  `Report` or raw `blaze-tab`/Parquet without PTY, ANSI or prose scraping.
- Keep the CLI minimal (`check/build/run/test/repl/eval`). Give `blaze-shell`/`blaze-sh`
  and `blaze-vt` the same typed core for familiar commands, pipes and TUIs. Preserve full
  programmatic access without flag aliases, duplicate SDKs or bespoke MCP tools.

For `edition = "blaze-2026.11"` and later, exclude `macro_rules!` and procedural macros
from scripts and examples. Use `#[blaze::reflect]` and `inline for` with Zig-style
`comptime fn(...) -> type` for struct and enum synthesis. Rust 2015–2024 retain crates.io
compatibility for sandboxed proc macros. Distinguish syntax examples
from runnable code for [pipes and postfix match](../../../docs/plan/design/edition.md#pipes-and-postfix-match).

## docs-stay-small (rule 49)

The plan is one page (`docs/plan.md`), with the decisions (`docs/plan/decisions.json`), the bounds,
lasting owner philosophy/direction insights (`docs/philosophy.md`, kept crisp and non-redundant),
and one spec per design that is not yet built. Write no lane notes, pass reports, status files or
indexes of indexes: what was done is the commit and the pull request. A design that changes edits
its spec in place; a spec whose design is built is deleted or becomes a current doc. Delete a doc
that is no longer true or needed in the same change; git keeps it.

See [docs/plan.md#how-the-work-is-run](../../../docs/plan.md#how-the-work-is-run).

## fraction-for-progress (rule 94)

When giving a status update or describing multi-step work in user-facing replies, describe where
things stand in plain English rather than using opaque internal lane codes like `P2-A`, `W8b`, or
bare `Wave 6`. You do not need forced fraction syntax on every mention — just make progress clear to
a human reader without decoding internal labels.

## no-python-dogfood-blaze (rule 101)

**Write EVERYTHING in Blaze (`#![no_std]` Rust + `bstd`), NEVER Python (`tools/python-allowed.txt`
is frozen legacy — zero new `.py` files):** Every repo script (`scripts/src/bin/*.rs`), task queue,
test/bench harness, code/asset generator, and CI helper MUST be written in pure Blaze (`#![no_std]`,
`bstd::cli`, strict typed JSON/TAB input per `scripts-take-typed-input`), NEVER Python or any ad-hoc
external scripting language. `tools/python-allowed.txt` is a strictly shrinking legacy list enforced
by `blaze run -q -p scripts --bin docs -- check`: NEVER add a path to `tools/python-allowed.txt` and
NEVER create a new `.py` file; delete legacy `.py` files as they are replaced in Blaze. **Dogfooding
reflex (treat temptation as a P0 Blaze bug):** if you ever feel tempted to reach for Python because
`blaze run` startup/cold-build feels slow, or because `bstd`/CLI/tooling lacks a library or
ergonomic feature, **STOP immediately** — DO NOT bypass Blaze with Python. Instead: (1) write the
tool in pure Blaze (`scripts/src/bin/*.rs` or `bstd`), (2) log the exact friction, latency, or
missing library primitive in `agents/feature-requests.md`, and (3) fix the root cause in Blaze or
graduate the missing primitive into `bstd` (`own-the-language`, `guard-the-cause`,
`sharpen-your-tools`). Every tool we dogfood in Blaze exposes real latency and ergonomics bugs that
make Blaze better for every user.

See [docs/plan/design/scripts.md](../../../docs/plan/design/scripts.md).

## Checking docs

`blaze run -q -p scripts --bin docs -- check` holds every doc's links, and a current doc's anchors,
repository paths in backticks and `BLAZE_*` settings, against the tree, and refuses a `.py` file
that is not on `tools/python-allowed.txt`; `blaze run -q -p scripts --bin docs -- write` regenerates the index,
docs/README.md. The gate runs it from the cargo-built scripts (`tools/gate.txt`; still built through cargo, a gap). The front-matter fields
are in `scripts/src/bin/docs.rs`'s module comment. A `current` or `plan` doc that names a `crates/...`
path in backticks that does not exist is refused, so a deleted crate is never described as built;
a plan lists the crate paths still to come under its `unbuilt` front-matter field (a listed path
that exists, or that the doc does not name, is refused too).
