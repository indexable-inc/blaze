# Packages

A package may have its own `AGENTS.md`. Read it as well.

## Shape

- **Write functions, not programs.** Capabilities and typed values in, a value out: no flag parser, no printed result, no `main` except for what a system starts. [Why and how](/compiler/design/call-any-function.md).
- Use our packages, never std or the global allocator. Pass the allocator, files, clock and network. Files are a relative `Path` under a supplied `Dir`. There is no current directory. [bstd](bstd/AGENTS.md) shows the forms.
- Keep a pure state machine behind thin input and output. Where data can be lost, simulate crashes and every order of events.
- A session answers with data. [Text is made by a view, one for each reader](session/session-layers.md).
- Give each concept one home and one unique name that a model would guess. Check [homes](/compiler/tools/dev/homes.txt) first.
- New code is `blaze-2027`, the last Blaze edition ([then there is one Blaze](/compiler/design/one-blaze.md)): omit `use`, qualify ambiguous names. Frozen Rust editions match rustc. Break things only in the [Blaze edition](/compiler/design/edition.md), and move all our callers together.

## Errors and limits

- Reject at compile time where you can. Else return a typed error that names the failure. No production panic, swallowed error, fallback, stub or wildcard over a finite enum.
- Give each error its fix, tried by the compiler. One right answer: apply it and say so. Several: list what each leads to. Never offer what only silences the error.
- Check external sizes and arithmetic before you allocate or index.
- Key a cache on every input. Never cache "no" from an incomplete search.

## `unsafe`

In this order: write it safe and teach the compiler the fact it lacks. Else state what must hold as a contract that the compiler checks. Else keep it in a designated crate, test it under the [checks for undefined behavior](/compiler/src/rust/unsafe.md) and call it unproved. A comment is not a proof.

## Speed

Compare the shortest idiomatic program with the best known version on the same input. Read the emitted code. [Design hot code](/compiler/AGENTS.md#design-hot-code).
