---
status: current
summary: The harnesses that test blaze (real crates' own tests, and blaze held to itself), what each checks, and how CI runs them.
---
# The harnesses

blaze is held to real crates' own test suites and to itself, not to rustc. No harness compares
blaze's output with rustc's or cargo's: that was dropped on 2026-10-30 ("we use other ppl['s]
test[s] [of] the other crates ... it over-constrains us", Andrew), so how a rule of rustc's is
proven ported is a crate whose own tests exercise it, or a unit test
([AGENTS.md](../AGENTS.md), best-long-term-design).

On 2026-11-15 the daemon, `blaze build`, blaze-engine and with them most harness scripts were
deleted; they stay in git history. What is left is the scripts below and the workspace's unit
tests, which CI still runs through cargo; a gap ([CI](#ci)).

## Running them

The repository's scripts live in `scripts/` (run via `blaze run -q -p scripts --bin <name> -- '<json>'`).
Each script takes one typed JSON input (AGENTS.md, scripts-take-typed-input) parsed by
`crates/blaze-script`; the fields are in each script's docstring. Those that ask rustc for the
host need the pinned nightly (`tools/pins/toolchain`).

## What each one checks

### Correctness of generated code

| Script | What it checks |
|---|---|
| `answers.py --write` | Not a check: writes what the pinned rustc answers to the questions blaze answers in its place (`-vV`, `--print cfg`, cargo's probe of file names, `target-spec-json`) into `tools/pins/answers/rustc.json`, after a toolchain bump, on each CI host ([no-rustc.md](no-rustc.md), step B) |
| `scripts/src/bin/toolchain_pins.rs` | That the sha256 and size of each file of blaze's own Rust (`tools/pins/rust.txt`) are what the release's manifest at static.rust-lang.org says, for every host blaze ships for; `'{"write": true}'` regenerates them when blaze moves to another release. Needs the network |
| `nightly_features.py '{"dry_run": true}'` | Not a check: keeps the GitHub issue tree of the pinned nightly's unstable features (#967), so every `#![feature(..)]` blaze has to accept is tracked. Each language feature of rustc_feature's `unstable.rs` at library/UPSTREAM's commit is an issue labelled `nightly-feature` under a group of at most 100 sub-issues; the library features (the `#[unstable]` and `#[rustc_const_unstable]` attributes of the sysroot crates in library/) are one issue, #969, for what blaze has to do for all of them (`'{"library": true}'` makes one each). A rerun creates only what is missing (by a hidden marker in each body), links what is not under its group, and comments on and closes the issue of a feature stabilized or removed since. `'{}'` makes the changes, paced under GitHub's limits. Needs `gh` |

### Reading the workspace as cargo does

The workspaces of `crates/blaze-manifest/tests/fixtures` (inheritance, members and targets
discovered, a package outside its workspace's members, config and manifest errors) have their
expected output committed next to them, so the crate's unit tests check them without the
network. The files were first written from what cargo printed; they are not written from cargo
again, and a change to one is a change to what blaze expects.

### Timing

Nothing here gates; a build's profile answers why a build was slow (`.blaze/profile.txt`,
`--stats`). `counters.py` is how every harness counts instructions and cycles
(Linux's `perf_event_open`, macOS's `proc_pid_rusage`), null with the reason where it cannot.
`memory.py` is how every harness measures memory: `memory.run` runs a command and returns its
time with the exact peak of its largest process (`wait4`) and the peak of its whole tree
(sampled), `memory.Sampler` follows a long-lived process with its children,
and `memory.in_child` measures a function that runs commands itself; a harness that reports
memory uses it rather than a way of its own.

### Which packages a change touches

`scripts/src/bin/changed.rs` checks nothing itself: it prints the workspace packages a change
touches and the packages that depend on them, each after what it needs, as `-p` arguments
(`"print": "args"`), for a check of a change in minutes
([contributing.md](contributing.md#checking-a-change-fast)).

## Adding a test

A bug found in a real crate is proven fixed by that crate's own tests passing under blaze
(`blaze test` in the crate), or, where it
is small enough to state, by a unit test beside the
code that was wrong. A test states its expected result itself; none is "what rustc does".

## Reproducing a failure

Start from the script's last lines; the stepwise ones take `--only TEXT`, `--from N` and
`--keep` (see each docstring).

For wrong generated code:

1. Reproduce against a unit test in `crates/blaze-air`, `crates/blaze-build`, or `crates/blaze-emit` to inspect the lowered body or LIR.
2. Reduce it to a test ([Adding a test](#adding-a-test)), and fix it there.

For a CI failure, the last line of the harness step lists which scripts failed.

## CI

| Workflow | When | What runs |
|---|---|---|
| `ci.yml` | pull requests | `zig build quick`: format, layers and type checks for every system, no compiler test |
| `ci.yml` | `main` and manual runs | the native compiler's full test suite on four systems |
| `archive.yml` | `main`, when what a release ships changes | builds each system's archive and uses it as a new user does |
| `install.yml` | pull requests that change an installer | installs the published release in each way |
| `ecosystem.yml` | daily, on release tags, and when `tools/ci/` changes | `dev ecosystem`: open-source projects from `tools/ci/ecosystem.json`, built and run by the released Rust compiler |
| `release.yaml`, `site.yaml`, `lean.yaml` | switched off in the repository settings | the older Rust compiler's release, the site, the Lean proofs |

A pull request merges after one quick job. The slow tests run on `main` after the merge.

On `main` one run goes at a time. It is never cancelled. While it runs, one commit waits, and a newer
one takes its place, so ten merges in a row cost two runs. A commit that was overtaken has no result
of its own: the run of the later commit covers it. A run that fails lists every commit since the last
one that passed. `dev land` tells each author when `main` fails.

The labels `ci:windows`, `ci:macos`, `ci:linux` (or `ci:linux-arm64`, `ci:linux-x86_64`) and `ci:all`
run the full suite on those systems before the merge. Use one for a change that is likely to break a
system you cannot test.

A change of only Markdown, images or PDFs at the root or under `docs/` or `.agents/` runs nothing. On
`main` that is judged from the last commit that passed, so a skipped commit is never missed. A list of
files that is missing, incomplete or has 300 entries or more counts as code.

The `main` ruleset requires `ci`, which fails unless every job that was asked for passed. Admins can
merge without it. The same commands run locally:

```sh
(cd compiler && zig build quick)     # before a merge
(cd compiler && zig build test)      # what main runs
dev ecosystem ripgrep       # one project, with the released `blaze` on PATH
```

`.github/actions/zig` installs Zig, checked against its SHA-256. It is the only place that names
Zig's version for CI. No workflow runs the checks in `tools/gate.txt`; run those yourself for changes under `crates/`.

What is known to be wrong is written down, says why, and does not fail the run. Once it comes
out right, it fails the run until it is taken off the list:

- `tools/harness/known-failures.toml`: Rust unit tests that are known to fail, by crate and full name,
  each with a one-line cause (legacy Python runners `failures.py` and `unittests.py` were removed;
  tests run directly with `blaze test`).

A failure joins the list only with an owner and a cause, in the change that explains it.
