# Found names

A unique importable name saves a `use` line. When a second definition
becomes visible the author must choose a path. File order or the order of
an edit must never choose one for them.

## Today

[Lookup](found.zig) awaits verification.
Compare the emitted code with an explicit import. Check that
[method selection](/compiler/src/rust/tests/solve.zig) finds only
traits that apply to the receiver and that [incremental checks](/compiler/src/rust/tests/reuse.zig)
agree with a fresh check after a name appears, becomes ambiguous and
disappears. Unrelated names should leave the caller reusable.
