# Compiler

## Build

Run `zig build` here with Zig 0.17.1 to produce `zig-out/bin/blaze`. To locate a fix, [look up the symptom](README.md#where-to-change-things).

For an incremental build bug, include the edit in the regression test and check what Blaze rebuilds.
Run `zig build quick` before submitting. Run `zig build test` for the full suite.
