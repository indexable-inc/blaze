---
status: current
summary: The harnesses that test blaze (real crates' own tests, and blaze held to itself), what each checks, and how CI runs them.
---
# The harnesses

blaze is held to real crates' own test suites and to tests that state their expected result, not to the output of
rustc or cargo. A rule of rustc's is proven ported by a crate whose own tests exercise it, or by a unit test.

## Running them

| What | Command |
|---|---|
| the native compiler's tests | `zig build test` in `compiler/`, one topic with `-Dfilter=TOPIC` ([compiler/README.md](../compiler/README.md)) |
| real crates, stage by stage | `zig build ladder -- DIR --rung=R` in `compiler/` ([AGENTS.md](../AGENTS.md)) |
| a project's own tests | `blaze test` in the project |
| open-source projects with the released blaze | `dev ecosystem NAME` |
| a crate of `crates/` | `blaze test DIR` |

The older scripts live in `scripts/`. Run one with `blaze run -q -p scripts --bin NAME -- '<json>'`. Each takes one typed
JSON input, parsed by `crates/blaze-script`, and the text at the top of its source lists the fields.

## What each one checks

- `toolchain_pins` checks that the sha256 and size of each file of blaze's own Rust (`tools/pins/rust.txt`) are what the
  release's manifest at static.rust-lang.org says, for every host blaze ships for. `'{"write": true}'` regenerates them
  when blaze moves to another release. It needs the network.
- `changed` checks nothing itself. It prints the workspace packages a change touches and the packages that depend on
  them, each after what it needs ([contributing.md](contributing.md#checking-a-change-fast)).
- `crates/blaze-manifest/tests/fixtures` holds workspaces (inheritance, members and targets discovered, a package
  outside its workspace's members, config and manifest errors) with their expected output beside them, so the crate's
  tests need no network. The files were first written from what cargo printed. A change to one is a change to what blaze
  expects.

## Adding a test

A bug found in a real crate is proven fixed by that crate's own tests passing under blaze
(`blaze test` in the crate), or, where it
is small enough to state, by a unit test beside the
code that was wrong. A test states its expected result itself; none is "what rustc does".

## Reproducing a failure

`dev ci RUN` prints the failures of a CI run. For wrong generated code in the native compiler, start at the
[table of symptoms](../compiler/README.md#where-to-change-things). In the older compiler:

1. Reproduce against a unit test in `crates/blaze-air`, `crates/blaze-build`, or `crates/blaze-emit` to inspect the lowered body or LIR.
2. Reduce it to a test ([Adding a test](#adding-a-test)), and fix it there.

## CI

| Workflow | When | What runs |
|---|---|---|
| `ci.yml` | pull requests | `zig build quick`: format, layers and type checks for every system, no compiler test |
| `ci.yml` | `main` and manual runs | the native compiler's full test suite on four systems |
| `archive.yml` | `main`, when what a release ships changes | builds each system's archive and uses it as a new user does |
| `install.yml` | pull requests that change an installer | installs the published release in each way |
| `ecosystem.yml` | daily, on release tags, and when `ci/` changes | `dev ecosystem`: open-source projects from `ci/ecosystem.json`, built and run by the released Rust compiler |
| `release.yaml` | by hand, on `main` | publishes a release ([release.md](release.md)) |
| `blazepkgs.yml`, `blazepkgs-labels.yml` | pull requests | the [catalog](blazepkgs.md) |
| `site.yaml`, `lean.yaml` | switched off in the repository settings | the site, the Lean proofs |

A pull request merges after one quick job. The slow tests run on `main` after the merge.

On `main` one run goes at a time. It is never cancelled. While it runs, one commit waits, and a newer
one takes its place, so ten merges in a row cost two runs. A commit that was overtaken has no result
of its own: the run of the later commit covers it. A run that fails lists every commit since the last
one that passed. `dev land` tells each author when `main` fails.

The labels `ci:windows`, `ci:macos`, `ci:linux` (or `ci:linux-arm64`, `ci:linux-x86_64`) and `ci:all`
run the full suite on those systems before the merge. Use one for a change that is likely to break a
system you cannot test. Add `ci:archive` to build and smoke-test the release archives on every target without publishing them.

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

A Rust unit test that is known to fail has a row in `tools/harness/known-failures.toml`, by crate and full name, with a one-line
cause. No tool reads the list now, so compare a failure with it by hand, and delete the row of a test that passes again.
A failure joins the list only with an owner and a cause, in the change that explains it.
