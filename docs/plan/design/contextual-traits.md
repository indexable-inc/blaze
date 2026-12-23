---
status: plan
summary: "Convert containers safely between named impls and pass capabilities to an impl."
date: 2026-12-21
phase: partial
built: [compiler/src/rust/tests/witness.zig]
---
# Editions and contextual traits

## Today

See `compiler/src/rust/tests/witness.zig`.

Extend [named impls](../../../compiler/src/rust/tests/witness.zig) to
container conversions, derived supertraits and impls that need a capability.

## What an edition may change

A contextual keyword must leave existing identifiers alone. A Rust macro's
expression matcher must keep Rust grammar or an earlier arm could capture
a call that previously fell through. Gate a method that might shadow an
existing trait method by the edition of its use site.

## Converting between `T` and `T via W`

Permit conversion through references, slices, arrays and tuples. Require
structs to opt in per parameter with `#[blaze::converts(T)]`. Layout
equality alone would allow a tree sorted under one order to be searched
under another. Test rejection of that conversion alongside a slice sort.

Let a named order derive equality and partial comparison from its comparison
function unless supplied explicitly. Reusing the original type's equality
could make two values equal under one operation and unequal under another.

## Impls that need a capability

A Blaze callee can receive an impl's capability as an implicit argument
visible in the caller's signature. A Rust callee could store the value or
send it to another thread. Pass the capability in a pair with the value
so ordinary lifetime and thread checks apply.
