# Choosing a compiler test

Start with the wrong answer you want to catch. Pick the smallest input that
could show it and decide how you will know the right answer independently.

| What could go wrong? | Test | Example in Blaze |
|---|---|---|
| One boundary changes the answer. | Write a table of inputs and expected values. Include the nearest refusal. | [The lexer](src/rust/syntax/lexer.zig) decodes character escapes and expects no value for a surrogate. |
| Many related answers change together. | Snapshot a readable, deterministic rendering. | [The source check](lists.zig) compares sorted test imports with [the checked-in list](src/all_tests.zig). |
| Too many combinations exist to list. | Generate valid inputs and check a property against a simpler model. | [SSA placement](src/ir/ssa/placement.zig) generates control-flow graphs and checks that reads see the last write. |
| The result depends on when work stops. | Simulate the interruption and check the state after recovery. | [The store journal test](src/store/store_tests/cache.zig) damages the second commit slot and expects the first commit to govern. |
| An error can leave partial state live. | Fail each allocation in turn, starting fresh each time, until a run succeeds without injection. | [Dependency tracking](src/rust/types/reads.zig) checks that every frame closes and any allocation failure marks the result broken. |
| A fact can be lost across a boundary. | Pair assertions at the producer and consumer. Return ordinary errors on external input. | [The worker header](src/cli/worker/protocol.zig) validates its fields on construction and [the server](src/cli/worker/server.zig) validates them again on receipt. |
| A verifier could accept everything. | Make mutants of one accepted input. Break one invariant at a time and require rejection. | [The PE tests](src/codegen/pe_coff_tests.zig) verify an image, then flip individual bits in its headers and imports, restoring each bit before the next trial. |

## Review a snapshot

Render the facts a reviewer needs, one per line. Keep meaningful order, sort
unordered sets and omit unstable addresses. Show related cases together so
that a pattern across failures is visible in one diff.

For the source lists, run these commands in `compiler/` after adding a test
file or changing which gaps the Rust front end can report.

```sh
zig run lists.zig -- src --write
git diff -- src/all_tests.zig src/rust/state.zig
zig build check
```

Read every removal. A missing import can silently drop a file's tests.
The update records the observed output. The review decides whether it is
right. The check compares again without writing.

See [TigerBeetle on updating snapshots](https://tigerbeetle.com/blog/2024-05-14-snapshot-testing-for-the-masses/)
and [matklad on using the whole diff to debug](https://matklad.github.io/2025/04/15/underusing-snapshot-testing.html).

## Replay a generated failure

From `compiler/`, `zig build quick` replays the small Smith corpus.
`zig build test --fuzz` lets coverage guide both [typed programs](src/generated.zig)
and [raw syntax](src/rust/generated_errors.zig). The full suite uses
`GITHUB_RUN_ID` to draw 256 more programs on non-Windows CI workers.
Replay a reported decimal seed locally with the same test.

```sh
BLAZE_SWARM_SEED=42 zig build test -Dfilter='generated program campaign'
```

After `test-link`, set `tests` to the linked `all_tests` executable for that
build. Run 256 cases per launch by giving each batch a different decimal
run ID. Leave `BLAZE_SWARM_SEED` unset for batches. Replay one failing seed
with the second command.

```sh
GITHUB_RUN_ID=0 "$tests" --one='generated program campaign'
BLAZE_SWARM_SEED=42 "$tests" --one='generated program campaign'
```

Set `BLAZE_ORACLE=1` on Apple silicon with the pinned toolchain to batch
portable cases through sandboxed rustc. This is the only external comparison.
Blaze returns its checksum directly to the test. The in-process model checks
native results even when the bounded SSA interpreter cannot follow a path
through memory, floats or indirect calls. The interpreter replays executable
entry snapshots against the final callees. It skips scalar rewrite logs until
compaction places hoisted constants in blocks. A pass name identifies the first
**observed** mismatch. Keep the reduced source as a regression in
[programs.zig](src/rust/tests/programs.zig).
