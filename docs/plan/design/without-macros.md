---
status: plan
summary: "Replace the remaining standard macros in blaze-2027 with ordinary calls and checked runners."
date: 2026-12-23
phase: partial
built: [compiler/src/rust/flow/code_param.zig, packages/text/src/interpolation.rs]
---
# Without macros

## Today

The [code argument check](../../../compiler/src/rust/flow/code_param.zig)
in `compiler/src/rust/flow/code_param.zig` and typed interpolation in
`packages/text/src/interpolation.rs` still need verification together. A macro ban
is premature while a library needs special access to print or assert a value.

## Text with holes is a value

Check that a writer can stream borrowed holes without allocating and a query
can bind each hole as a parameter without ever copying it into SQL text.
Measure the formatter separately from the output sink and its error paths.

For `assert(a == b)`, verify that a library can show both operands and their
source without repeating either expression. Method and indirect calls still
need a way to preserve the argument's evaluation order and control flow.

## Order

1. Make collection methods such as `map` borrow the items by default and take
   ownership on `move`. Let whole-number indices retain their own type through
   the bounds check, including the check for a negative index.
2. Let any crate register an entry or test runner. Check the function's
   parameters against the runner's grants. Supply the manifest for an entry
   and the setup and seeds for a test before the call.
3. Refuse standard macros in `blaze-2027` once each has a checked replacement
   the compiler can apply. Keep Rust callers unchanged.
