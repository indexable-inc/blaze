# Native instances

From `compiler/` on Apple silicon macOS with Zig 0.17.1 and the pinned nightly on PATH.

| Command | Scope |
|---|---|
| `zig build test -j2 -Dfilter=rust.mono` | Exercise root discovery, shared and recursive calls, scalar data and the runner boundary. |
| `zig build ladder -j2 -- src/rust/mono --rung=run --jobs=1` | Compare the embedded fixtures with rustc. The JIT worker and both executables have separate five-second deadlines. |
| `zig build ladder -- src/rust/mono --rung=run --only=hello,caught` | The same for the named programs only. |
| `src/ladder/packages/NAME.rs` | A program that uses a published crate, named in its first lines. A new file also goes in the list in `src/ladder/packages.zig`. |
| `zig build ladder -j2 -- DIR --rung=code --jobs=1 --failures` | Compile concrete function roots and their demands without running the results. Each failure includes an example definition and token. |
| `zig build -j2 -Doptimize=ReleaseFast` | Build the native command. |
| `zig-out/bin/blaze mono src/rust/mono/entry.rs -o /tmp/entry` | Emit a Mach-O executable for a single source with an unmangled C entry under `no_main` or a Rust entry with a `start` language item. |
| `zig-out/bin/blaze mono --test source.rs -o /tmp/unit` | Compile collected unit tests and their callees. The entry runs non-ignored tests in collection order. Expected panics and custom harnesses have named faults. |
| `python3 src/rust/mono/bench.py` | Compile trees in fresh processes. Check the exact instance count and depth at each size. |

Native throughput covers in-memory source through machine code before filesystem publication.
The code rung shares the loader and query database with flow. Each concrete root
and transitive demand counts once per target. A failed instance does not stop
independent roots. The score counts instances lowered to SSA, including callees
of roots that later fail.
The native command reuses relocation-free leaf code from the function store.
Depth counts first demands including the root. Multiple roots can shorten the chain.
Discovery and checking are serial. SSA emission uses the selected worker pool.
A panic does what `package/cfg.zig` says for the target: it unwinds on every target of `blaze build` and aborts elsewhere. The tier disables arithmetic overflow checks.

The run rung builds all its programs over the library as one package, with the code of `blaze build`, and rustc
builds the same units. Each program is a module, and `BLAZE_PROGRAM` names the one that a process runs. A program
that does not build is built alone, for its reasons, and costs no other its result. What rustc's program said is kept
in `~/.blaze/corpus/oracle` by the digest of that program, the crates it needs and their commands.

Only embedded programs enter the host runner. A directory can select them by exact file
contents. External tests need a confined Runner. The reduced fixture contains one function
from the pinned source and supplies its own language items.
