---
status: plan
summary: "In blaze-2027 a missing name can stand for the one item in reach that has that name."
date: 2026-12-23
phase: partial
built: [compiler/src/rust/names/found.zig, compiler/src/rust/names/crate.zig, compiler/src/rust/body/check/calls.zig, compiler/src/cli/sig_lookup.zig]
---
# Found names

Write `HashMap::new()`. If only `std::collections::HashMap` fits, a `use` line would
repeat what the compiler knows. If `crate::tables::HashMap` fits too, write the path
you mean. An existing local definition or import still wins.

## Today

The [native front end](../../../compiler/src/rust/extensions.md) searches on a
miss. [Name and method tests](../../../compiler/src/rust/tests/solve.zig) and
[incremental checks](../../../compiler/src/rust/tests/reuse.zig) await a compiler build.
The rules below apply only to
[`blaze-2027`](edition.md). Rust editions and `blaze-2026.11` keep their meaning.

## Which item fits

Try ordinary lookup first, including locals, items, imports, globs and the prelude.
Only a missing name starts a search. An ambiguity in scope stays an error. A lone
identifier that would bind a pattern still binds it.

Match the exact name in the requested namespace. A type and a function can share a
name. Look for types, traits, functions, constants and named macros. For the first
segment of a longer path, also consider modules, as in `fs::read`. Resolve the rest
normally. A later segment cannot break a tie.

Search every module in this crate for items importable here, and public paths in
direct dependencies and `std`. Count `core` and `alloc` items through their `std`
paths. Skip private paths in other crates, deprecated and `#[doc(hidden)]` items
and unstable items whose feature is off. Count a definition once across re-exports.

If ordinary method lookup fails, consider importable traits with that method.
Keep only those that would supply the method for this receiver if imported.

One match has the same meaning and generates the same code as an explicit import.
Show its full path in `blaze sig PATH` and diagnostics. With no match keep the
original error. With several, keep the error code (E0412, E0425 or E0433 for
missing names) and list a full path for each choice in stable order. Adding a
second match must cause an error regardless of file order.

## After an edit

Build the name index once per crate on the first miss. Record which name each
body asked for, including empty and ambiguous answers. Adding a second
`HashMap` must invalidate the body above. Removing it must restore the original
answer. A body that asked only for `HashSet` can keep its result.
