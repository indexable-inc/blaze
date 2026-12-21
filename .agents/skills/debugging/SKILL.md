---
name: debugging
description: Load when a compiler or generated program crashes, hangs or produces a wrong result.
---

# Isolate the failure

Record the exact executable, source revision, local edits, arguments and exit status.
Reduce to one input or edit. Preserve the failing output before rerunning.
Change one suspected cause and repeat the same observation. If the failure persists, reopen the diagnosis.
Turn the reproducer into a [regression test](../testing/SKILL.md).

## Native compiler

Use the [symptom map](../../../compiler/README.md) to find the earliest stage with a wrong result.
For a bad executable, compare lowered instructions before and after optimization, then inspect emitted code.
For stale results, inspect the [cache keys](../compiler-correctness/SKILL.md#native-cache-changes).
Compare the inputs used for cache keys with the inputs read on a miss.
Follow [store safety](../build-and-test/SKILL.md) before changing any cache state.

## Mac crashes

Read the built-in crash trace or the matching report in `~/Library/Logs/DiagnosticReports/*.ips`.
For a stripped Apple silicon program, use `blaze build <path> -o <output> --function-map` with the native compiler.
Capture stderr and reproduce with that exact binary. Each `fn` row gives a hexadecimal start offset and name.
Subtract the loaded image base and the image-relative start of `__text` from the fault address.
Check the section with `otool -l <output>`. Find the greatest function start at or below the resulting offset.
Regenerate the map on every rebuild. If interactive debugging is necessary, use `timeout 8 lldb`.

For a hang after output, [sample](../perf-and-tracing/SKILL.md) during cleanup as well as execution.
Check whether workers are compiling deferred code or waiting on each other.
