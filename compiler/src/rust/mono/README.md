# Native instances

From `compiler/` on Apple silicon macOS with Zig 0.17.1 and the pinned nightly on PATH.

| Command | Scope |
|---|---|
| `zig build test -Dfilter=rust.mono` | Exercise root discovery, shared and recursive calls, scalar data and the runner boundary. |
| `zig build ladder -- src/rust/mono --rung=run --jobs=1` | Compare the embedded fixtures with rustc. The JIT worker and both executables have separate five-second deadlines. |
| `zig build ladder -- DIR --rung=code --jobs=1 --failures` | Compile concrete function roots and their demands without running the results. Pass the corpus directory containing the TSV for dependency planning. |
| `zig build -Doptimize=ReleaseFast` | Build the native command. |
| `zig-out/bin/blaze mono src/rust/mono/entry.rs -o /tmp/entry` | Emit a Mach-O executable for a single source with an unmangled C entry under `no_main`. |
| `python3 src/rust/mono/bench.py` | Compile trees in fresh processes. Check the exact instance count and depth at each size. |

Native throughput covers in-memory source through machine code before filesystem publication.
The ladder includes package loading for the code rung. It counts successful inputs only.
Depth counts first demands including the root. Multiple roots can shorten the chain.
Discovery and checking are serial. SSA emission uses the selected worker pool.
The tier uses aborting panics and disables arithmetic overflow checks.

Only embedded programs enter the host runner. A directory can select them by exact file
contents. External tests need a confined Runner. The reduced fixture contains one function
from the pinned source and supplies its own language items.
