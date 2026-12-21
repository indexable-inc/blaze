# blaze

Blaze is a Rust compiler, language and standard library built for AI agents. Existing Rust must
keep working. [The philosophy](docs/philosophy.md) says how to choose between designs. Read it
once. This page is what to do.

## Where things are

| Path | What it is |
|---|---|
| `compiler/` | The native compiler, in Zig 0.17.1. New compiler work goes here. |
| `crates/blaze-std` | `bstd`, the standard library, over the smaller `crates/blaze-*`. |
| `crates/` (rest) | The older Rust compiler and tools still in use. |
| `library/` | Rust's own std, vendored. Regenerate its digest after an edit. |
| `docs/` | [Index](docs/README.md). Each page says whether it is current, a plan or a record. |
| `agents/know.md` | Hard-won facts, each with a check that it still holds. |

Before touching an area, run `blaze know <path or words>`. Load the matching skill from
`.agents/skills/`, starting with [blaze](.agents/skills/blaze/SKILL.md).

## How to work

- **Decide and act.** Pick the best long-term design, say which you chose and why, and build it.
  Breaking our own interfaces is fine if every caller moves in the same change.
- **Finish the switch.** A new path is done when a real command uses it and the old one is gone.
- **Fix the cause.** Prefer a type, then a lint or simulation, then a test. A written rule is last.
- **Search before adding.** Check [tools/homes.txt](tools/homes.txt) for the one home of a concept.
  If a second copy exists, merge them.
- **Work in parallel in one tree.** Give each writer its own files and an exact brief. Writers edit
  without building or running git. One person then builds once and fixes what broke.
- **Land small finished pieces early.** One fix per branch, so a slow piece never holds up a
  finished one. `tools/land.sh "Title" body.md` rebases, tests, pushes and merges in under a
  minute. Never push to `main` directly.
- **Leave others' work alone.** No `git stash` in a shared checkout, and look before you delete.

## Checks

| When | Run in `compiler/` |
|---|---|
| While editing | `zig build check`, then `zig build test -Dfilter=<topic>` |
| Before landing | nothing: `tools/land.sh` runs the full gate once, after the rebase |
| Code generation or kernels changed | also `zig build test-bench` |
| Installing, releasing, or OS or codegen changes | also ReleaseFast and all three systems, once, after the last rebase |

For Rust code use `blaze`, not `cargo`. `rustc` is only for comparing results. The native
`blaze check` cannot decide every function body yet. It exits 2 and counts what it skipped, so
only exit 0 means checked. See [focused runs](.agents/skills/blaze/SKILL.md#focus-a-run).

Every pull request runs the compiler's tests on macOS, Linux and Windows. Open a draft to test a
system you do not have. Compare its failures with those on `main` before merging.

Run at most three heavy builds at once on the Mac, and none on battery: use a draft pull request.
Time lost here has mostly been waiting on full builds nobody needed yet, so run the filtered test
while editing and start other work while a long one runs.

## Code

- **Rust editions keep their meaning.** New features work in every edition. Changes that break
  valid Rust go only in the [blaze edition](docs/plan/design/edition.md).
- **Say what a function needs.** Pass allocators, files, clocks and networks as arguments. New code
  uses `bstd`, with no `std` and no global allocator.
- **Keep decisions apart from I/O.** Write a pure state machine, and a thin driver that runs it.
- **Return typed errors** that name the thing that failed. No panics in production, no swallowed
  errors, no fallback and no stub. Refuse by name instead.
- **Match every case** of a finite enum. No `_ =>`.
- **Check sizes and arithmetic** that come from outside before allocating or indexing.
- **Give `unsafe` a written proof**, and keep it in the few crates meant for it.
- **Do work per item, never per crate.** An edit's cost must not grow with the size of the project.
  Hash bytes once and pass the identity along.
- **Never save "no" from an unfinished search,** and never build a cache key that leaves out an input.
- **Test what can lose data** by simulating crashes and every order of events.
- **Split files by topic** when they stop being about one thing.

## Never

- Run Hypervisor.framework or `hvbox` on the Mac. It crashed the kernel.
- Run user code, build scripts or macros outside the sandbox.
- Point `HOME` at a scratch folder to get past a broken `~/.blaze/store`. Stop and fix the store.
- Use an AWS machine, or put a secret or private code in public output.
- Report a check, benchmark or feature as working when part of it was skipped.

## Replies

Lead with what failed or what is unfinished. Then say what changed and why, in three to six plain
lines. Mark timings 🔅 warm or 🧊 cold, with the core count. Use no other emoji, and leave out
hashes and internal names.
