# Test workers

Tests assigned to one worker share globals, background threads, open files and
other process state. Workers claim tests as they finish. Use `--jobs=1` to run
in order in one process. A crash or timeout fails the current test and the next
test starts in a fresh process. An expected panic must unwind through the test
harness. A fault never counts as an expected panic.

The compiler sends one image per worker and then requests tests by table index.
It prints verdicts in test order. Guest writes to inherited stdout and stderr
can interleave. Incremental runs send only cache misses and impure tests.
REPL and environment requests each get a fresh worker with a deny-default
sandbox and bounded output. Native OS tests have the worker's OS access.

From `compiler/`, run `zig build test -Dfilter=main.worker -Dfilter=incremental --summary all` to
check the protocol and recovery. Run
`src/cli/worker/measure.sh PATH_TO_SUITE [BASELINE_BINARY]` to rebuild the CLI
and compare Debug `exec_ms` on a passing suite. The worker measurement includes
image transfer, loading and startup. The JIT test ABI requires AArch64 on macOS
or Linux. The Windows transport reports unsupported execution on that host.
