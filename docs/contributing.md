---
status: current
summary: "How to build, test and change blaze: AI use, where new code goes, rules for code, working in parallel, landing."
---
# Contributing

## AI use

Models wrote most of this code and these documents, under human direction. The same is true of the reports under
`fed1eb428d:docs/reports/`, where "I ran" means that the session that wrote the report ran it.

Whoever or whatever wrote a change, the same holds: you understand it, you ran the checks, and you say what you ran
and what you did not. A change lands when real crates' own test suites and tests that state their expected result
pass. Code from a model looks right when it is wrong, so reading it is not enough.

rust-analyzer has its own AI policy for contributions to rust-analyzer. It applies to what
you send them, including fixes you find here and want to upstream.

## Layout of the tree

The root holds only what a reader needs first or a tool requires there; everything else is
one level down:

    compiler/                 the native compiler, in Zig; fix compiler bugs here (compiler/README.md)
    crates/                   bstd, and the older Rust compiler (below)
    pkgs/                     the Blazepkgs catalog
    library/                  the standard library the older compiler builds, upstream's sources with changes
    tools/                    what checks and measures blaze: dev/ (the `dev` command), ratchets/, astlog/, pins/ (the
                              pinned toolchain), lean/ (the proofs) and harness/ (test harnesses and fixtures)
    scripts/                  the older checks, run with `blaze run -p scripts`
    docs/                     these documents; docs/plan.md and docs/plan/ the plan, bounds, decisions
                              and design specs; docs/future/ plans not started; fed1eb428d:docs/reports/
                              historical working reports; docs/licenses/ NOTICE and the license texts of
                              code blaze includes
    site/                     the website, and install.sh, the installer `curl | sh` and CI run
    Cargo.toml                the Rust workspace
    nix/                      release pins, the package and the overlay, for default.nix and flake.nix

The crates of the older compiler to know first:

    crates/blaze-cli/          the program `blaze` (its commands: crates/blaze-cli-spec/)
    crates/blaze-engine/       the execution engine: one driver, tasks that end Done, Need or Failed
    crates/blaze-cas/        the content-addressed store of everything blaze keeps, which knows nothing about Rust
    crates/blaze-build-script/ build scripts run as cargo runs them, with no cargo (no-rustc.md, step I)
    .github/SECURITY.md       what to know before sharing a store, and how to report a problem
    crates/syntax/, crates/parser/
                              rust-analyzer's parser and syntax tree (below)
    crates/blaze-scope/, blaze-ty/, blaze-typeck/, blaze-borrow/, ...
                              the front end (Where new code goes)
    crates/syntax-tree/             rowan 0.17.0 with a flat kind of tree behind its cursor (flat-syntax.md)
    tools/pins/library.rev     the commit of the old development branch this tree last took from

`crates/blaze-air` defines the verified bodies that `blaze_build::lower_lir` lowers
to LIR. `blaze_lir::simplify` optimizes LIR and `blaze-emit` emits machine code.
The front end's crates depend on none of blaze's machinery
(the code generator, the store).

## rust-analyzer

`crates/syntax`, `crates/parser` and `crates/syntax-tree` started as
rust-analyzer's (DioxusLabs' rustd branch merged with upstream master at `0b21bd6596`); until
2026-10-28 they were a subtree under vendor/. They are not synced with upstream or with a fork
repository, and keep rust-analyzer's crate names. Edit them, build and test from the root, and
commit like any other file.

## Build

    git clone https://github.com/indexable-inc/blaze && cd blaze/compiler
    zig build

This needs Zig 0.17.1 and writes `zig-out/bin/blaze`, the native compiler.
[compiler/README.md](../compiler/README.md) has the other steps. The older compiler in `crates/` no longer builds itself:
releases take it from an earlier release ([release.md](release.md#what-an-archive-holds)).

## Where new code goes

Code that many programs need belongs in the library, so that each of them can name it and not write it again: `bstd`, in
`crates/blaze-*`. Break its public API when a simpler design replaces it, move all callers in the same change, and delete
the old one.

A change to the compiler goes into `compiler/src/`, by [symptom](../compiler/README.md#where-to-change-things). The rest of
this section is about `crates/`.

New code that is the language's semantics goes in the front end's crates: name resolution
(`blaze-scope`), traits (`blaze-solve`), types (`blaze-ty`, `blaze-typeck`), the body and its
lowering (`blaze-zir`, `blaze-typeck`), the flow and the borrow check (`blaze-flow`,
`blaze-borrow`), const evaluation (`blaze-consteval`), layout, and the hashes that say what a
function's code is made from. They ask for items only through `blaze-surface`'s `Items` and
`Source`. Where blaze's body differs from rustc's semantics, the fix goes in the lowering, and
the code generator relies on it: codegen does not compensate. A crate of its own is better than
growing one of these.

Borrow a slice or write into the caller's buffer when possible. For owned storage use
[`bstd::cap::Vec<T>`](plan/design/using-alloc-unification.md) and supply `using alloc: Alloc<'_>`
on growth. The vector stores zero allocator bytes. Use `blaze_own::cap::BrandedVec<'id, T>`
when the type must tie growth and teardown to one allocator.

The [allocation gate](../scripts/src/bin/allocs.rs) allows a new crate no
`// alloc:` comments or `allow`/`expect` exemptions for `blaze::implicit_allocator` outside tests.
Existing limits in `tools/ratchets/alloc-sites.txt` can only shrink. The gate starts
enforcing the `Global` limits once the last `// alloc:` comment is gone.

A function that can fail returns an error type of its module: an enum or struct naming what
failed and the thing it failed on, with `Display` (rule `errors-name-the-thing`), never
`Result<_, String>`, `&str`, `Box<dyn Error>` or `anyhow`, which the caller can't match on and
which can't take an allocator. The gate holds this by crate, from the text, until blaze checks
its own crates with `blaze::untyped_error`: each crate's signatures with such an error, and its
type aliases of such a `Result`, equal its row in
`tools/ratchets/untyped-errors.txt`, which only shrinks, and a crate with no row is
held to none; a change over its row is refused with the new sites named
(`scripts/src/bin/untyped.rs`).

blaze depends on no third-party crate in the end: every crate depends only on crates of this
workspace, and a new crate starts at none (`docs/plan/design/bottom.md`, "Also decided on
2026-11-15"). The gate holds the way there by crate: each workspace crate's third-party packages
in its normal and build dependencies, in its dev-dependencies only, and in the closure they reach
through the workspace's manifests and `Cargo.lock` equal its row in
`tools/ratchets/third-party.txt`, which only shrinks, and a crate with no row is held to none. A
fork under `vendor/` counts as third-party unless its manifest says
`[package.metadata.blaze] ours = true`. A change over its row is refused with the new packages and
the manifest lines they came in by (`scripts/src/bin/thirdparty.rs`); `docs/plan/third-party.md`
says what replaces each.

blaze's own code uses no `std` and no `alloc` in the end: a crate is `#![no_std]` on `core`, takes
its collections from blaze-own and blaze-hash, and is passed its allocator (the same decision; rule
nothing-ambient). The gate holds the way there by crate, outside test code: the lines naming
`std` and those naming `alloc` as a path's first segment, 1 when the crate's root lacks
`#![no_std]`, and the lines naming a `std` or `alloc` collection (`Vec`, `Box`, `String`, `Rc`,
`Arc`, the `BTree*`, `VecDeque`, `BinaryHeap`, `HashMap`, `HashSet`) written bare and not imported
from blaze-own, blaze-mem or blaze-hash, or under `std::`/`alloc::`, equal its row in
`tools/ratchets/std-alloc.txt`, which only shrinks; a crate with no row is held to 0 in every
column. It reads the text, resolving no names: a rename, `vec!`, `format!` and a prelude use of
`alloc` with no path are missed, and its usage lists the rest
(`scripts/src/bin/ambient.rs`); blaze's lints are the definition once blaze checks its own crates.

Code may move between crates (splitting a crate that grew too large) under every one of these
per-crate lists. Against the base, a crate's row may rise only by what files moved in whole from
other crates held at the base, and must fall by what files moved out held there; a moved file may
not hold more than it held at the base. A move is what git finds a rename (`git diff -M`), never
declared by hand, so the tree's sum never rises, and a file that is only alike gets no credit. A
crate held at 0 whatever its row stays there. The rule has one
home, `blaze_script::ratchet::Moves`. After a split, run each list's write command; the lists
whose write never raises a row (`heap-write`, `reach-write`, `sansio-write`)
take `base` too (`{"command": "sansio-write", "base": "<rev>"}`), and then hold the receiving
crate at what moved in. A split's new crate
root is a new file, so it must already be `#![no_std]` and pass the per-crate checks, or the list
refuses it.

blaze's machinery stays out of the front end, in crates of its own: the code generator's backends, object and debug-info
writing, the linker, the cargo drop-in, the store and the remote,
the sandbox, and the harnesses. A change there is one ordinary
commit.

New code never adds a path to rustc ([no-rustc.md](no-rustc.md)). blaze compiles
everything itself, so a change does not start rustc, rustdoc or a cargo that compiles, does not
read `RUSTC` or `RUSTDOC`, does not add a reason for a build to go to cargo or a kind of function
to leave to rustc, and does not use rustc's rlibs, objects, symbols or link line for anything
new. Where a feature needs what rustc does, the change builds that piece in blaze, or waits for
it. The paths that remain may be fixed where they are wrong, and are otherwise only removed.

## The toolchain

blaze supports one toolchain, the latest nightly, pinned by date in `tools/pins/toolchain`
(`nightly-2026-10-27`, which says `rustc 1.101.0-nightly (16d1ffac1 2026-10-26)`). Stable
Rust is not a separate target: what a stable release builds, the nightly builds. The pin is written in that
one file; everything else reads it or is written from it:

- `tools/pins/rust.txt` (by `blaze run -q -p scripts --bin toolchain_pins -- '{"write": true}'`): the
  sha256 and size of each file blaze downloads as its own toolchain, the nightly's `rustc -V`
  line and its rust-lang/rust commit. A rustc is taken for the pinned one by that whole line,
  since every nightly of a release has the same number.
- What mirrors rustc, all from that commit: `crates/rustc_lexer`,
  `crates/blaze-proc-macro` (blaze's proc-macro runner, which speaks the pinned
  `library/proc_macro` bridge's protocol by hand and checks it at load), the answers to rustc's
  questions (`tools/pins/answers/rustc.json`), and the code written by hand to agree with rustc:
  the Rust ABI in the code generator, `vtable.rs`, `type_id.rs`, symbol names (v0) in
  `symbols.rs`, the intrinsics and lang items, the test harness's call into libtest.
- Rust reads every pinned fact from `crates/blaze-pins` (constants parsed at compile time from
  `tools/pins/`, [tools/pins/README.md](../tools/pins/README.md)) and `scripts/src/bin/toolchain_pins.rs` writes
  `tools/pins/rust.txt`; no copy of a pinned value is kept anywhere else.
- `Cargo.toml`'s `rust-version`.

### Moving to a newer nightly

Follow [Moving the pin](toolchain.md#moving-the-pin) to update `tools/pins/toolchain`, regenerate
`tools/pins/rust.txt` with `scripts/src/bin/toolchain_pins.rs`, and refresh the library and lint registry.
Then verify the new pin.

1. Refresh `tools/pins/answers/rustc.json` and the CPU table
   (`crates/target-features/src/cpus/table.rs`) for the new nightly and commit both.
2. Run `blaze check .` from the root, fixing what the new ABI and standard library
   ask for, and mirroring by hand what changed in rustc: the Rust ABI, vtables, `TypeId`,
   symbol names, new intrinsics and lang items. The move to `nightly-2026-10-25` needed
   `rustc_abi`'s renamed layout calls, vectors of at most 128 bits passed in registers on
   x86-64 and AArch64, Windows x64's rule for zero-sized types, the `f16b` and `ppcf128`
   layouts, libtest's new entry `test_main_env_args` and the intrinsic `abort_immediate`.
3. Check `tools/pins/rust.txt` with `blaze run -q -p scripts --bin toolchain_pins -- '{}'` and run
   the gate's quick checks on the Mac.
4. The full tier re-measured at the new commit: the crates' own test suites.
5. One commit for the bump, landed like any other change.

A blaze built before the bump refuses the new nightly until it is rebuilt.

## Rules for code

1. **rustc is the reference for Rust editions.** A [Blaze edition](plan/design/edition.md) may differ. On a Rust edition, if
   blaze's program behaves differently from rustc's, blaze is wrong, even where rustc's behaviour looks like an accident. Real crates' own test suites and tests that
   state their expected result prove it ([harness.md](harness.md)).
2. **Never guess.** Input the code generator has no explicit lowering for is refused with a
   reason, not lowered on a best-effort basis. A refusal costs one
   round. A wrong guess is a miscompile that nobody sees.
3. **A refused function is a bug**, to be listed and fixed, not a normal path to design
   around.
4. **General fixes.** A fix that tests for one crate, one function name or one test is not
   a fix. Find what the case is an instance of, so that every program gets it. When a short program is slow, fix the
   library or the optimizer and keep the program as the test ([the goal](philosophy.md#the-goal)).

Style follows rust-analyzer's guide
([style.md](https://github.com/rust-lang/rust-analyzer/blob/master/docs/book/src/contributing/style.md)): no new
dependencies without a reason, small focused changes. Comments say what the code is for and
why, not what was changed. Messages printed to the user say what happened and what blaze
did about it in one line.

When a build is slow, reruns what it should reuse, holds too much memory or a cycle will not
settle, follow the profiling steps in the [compiler skill](../.agents/skills/compiler/SKILL.md).

## What a change needs

- A test that fails before and passes after: the real crate's own tests for a bug found in
  it, a unit test beside the code for one small enough to state, a step in the relevant edit
  harness for an incremental-build bug ([harness.md](harness.md#adding-a-test)).
- For concurrent, durable, crash-recovering, billing or data-deleting code: a deterministic
  simulation test (`blaze_sim::check`) whose oracle checks the invariant, with a planted bug it
  catches ([Tests](#tests)). A review does not stand in for it.
- The checks, on the platform you have. Say which platforms you did not run. In `compiler/`, `zig build quick` is what a
  pull request runs, and `zig build test` is the whole suite, which runs on [all four systems](harness.md#ci) after the merge.
  The labels `ci:windows`, `ci:macos`, `ci:linux` and `ci:all` run it before.
- For a change under `crates/`: `blaze check .` from the root and `blaze test DIR` for each crate you changed. CI runs
  neither these nor the checks in `tools/gate.txt`. Compare failures with `tools/harness/known-failures.toml`
  ([harness.md](harness.md#ci)).
- For anything that changes numbers in [results.md](results.md): the command, the commit
  and the machine, so the entry can be replaced and not just appended to.

When you report what you did, separate what you ran from what you inferred. The reports
under `fed1eb428d:docs/reports/` do this and it is the reason they can be used.

### Checking a change fast

Check code as it is written, one commit at a time and only the packages it touches. An error then comes back while the
change is small. In `compiler/`, `zig build check` typechecks and `zig build test -Dfilter=TOPIC` tests one topic.

Under `crates/`, `scripts/src/bin/changed.rs` names the packages that a change touches and those that depend on them,
each after what it needs, so the first error is the earliest cause:

    blaze check .
    blaze run -q -p scripts --bin changed -- '{"base": "origin/main", "print": "packages"}'

Then run `blaze test DIR` on the folder of each package that it names. `"dependents": false` names only the touched ones, for a first
answer.

### Scripts that run commands

A tool is a command of `dev`, in Zig (`tools/dev/`): every process starts through its `run.zig`, where an exit code
other than 0 is an error that the caller must handle. `zig build check` refuses a new Python or shell file (`dev rules`).
A command that you type into a loop checks every exit code too, and says which step failed.

### Tests

Use `crates/blaze-sim` for property tests and simulations. Never use proptest, quickcheck,
arbitrary or bolero. Follow the
[bstd skill](../.agents/skills/bstd/SKILL.md#simulation-tests) for fault injection,
replay and controls.

An incremental-build bug gets a regression test ([harness.md](harness.md#adding-a-test)): a
test in `crates/blaze-cli/tests/` or `crates/blaze-engine` with the project, the edit and what
must be made again.

## Documents

Except for the generated [index](README.md) and upstream copies, each Markdown file opens
with `status` and a one-line `summary`. Quote a summary containing `: ` or ` #` in double
quotes. A `current` doc describes the live tree. Plans, records and superseded docs require
`date: YYYY-MM-DD`. A superseded doc also names its replacement in `superseded_by` and
drops out of the index.

New plans declare `phase: unstarted`, `partial` or `unwired`. The last two require a nonempty
`built` list and a `## Today` or `## Where it stands` section among the first two level-two
headings. List proposed paths under `unbuilt` and mention them in backticks. In that section
keep them under a `Not built:` or `Unbuilt:` bullet. Move a path out of `unbuilt` once it exists.

`blaze run -q -p scripts --bin docs -- check` checks relative links, current and plan anchors,
repository paths, settings and the index. See `scripts/src/bin/docs.rs` for the exact rules.
Update affected current docs with the change. Regenerate the index with
`blaze run -q -p scripts --bin docs -- write`.

## Working in parallel

Several people and agents change blaze at once. [AGENTS.md](../AGENTS.md) has the rules for who claims, builds, tests and
merges. These protect the others:

- **One task for each branch**, done when its check passes. Take one that nobody else has: `dev claim` lists what is taken.
- **Never `git stash`.** It takes every uncommitted change in the directory, so a pop can take somebody else's.
- **Use a fixed seed and count logical steps**, so that a result does not depend on the machine's load. Report the seed,
  the input and the fuel used. An interrupted run is incomplete. Measure time separately, in benchmarks.
- **Unset `RUST_BACKTRACE` when you run tests.** A panic then prints its message without a backtrace. With the variable set,
  even to `0`, `blaze test` runs every test again.
- **Clean up when done:** scratch directories, processes that still run and the merged branch.

## Landing a change

Commit the work on a branch, write the pull request's text to a file, and run

    export PATH=$PWD/tools/bin:$PATH      # `zig build dev` in compiler/ builds the tools there
    dev land "What the change does" body.md

It merges main in, runs `zig build quick` when `compiler/` or `tools/` changed, pushes, opens the pull
request and squash-merges it. It stops at the first failure and starts over when main moved. All tests
run on main afterwards ([CI](harness.md#ci)), so run those of what you changed yourself.

- Land each fix as soon as it passes. A small branch does not conflict; a batch does.
- The body says what changed, what you ran, and what you did not run.
- A change under `crates/` also needs that crate's tests.

## The build that ships

A release holds the native compiler and a pinned build of the older one: [release.md](release.md).

## LLVM

No crate of the workspace links LLVM (the legacy LLVM tier and vendored `llvm-sys` crate were deleted):
native code comes from blaze's own back end (`crates/blaze-emit`). `tools/pins/llvm.json` pins the
reference LLVM/Clang version (23.1.4) used for CPU-alias metadata (`crates/target-features/llvm_cpus.json`)
and pinned clang tooling.

## Credit

A commit or pull request that carries someone else's idea, diagnosis, workaround or patch
(from an issue, a review, a discussion or another pull request) names them with a
`Co-authored-by:` trailer, one line per person, after a blank line at the end of the
message, so GitHub shows them as an author:

```
Co-authored-by: Name <id+login@users.noreply.github.com>
```

Use the address their own commits use, or GitHub's private one built from
`gh api users/<login> -q .id` and their login. Name the issue or comment the idea came
from in the message too. When a squash or a merge rewrites commits, keep every trailer.

## Licence

blaze is MIT or Apache-2.0, like rust-analyzer. Contributions are accepted under the same
terms.
