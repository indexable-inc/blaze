# Packages

A package may have its own `AGENTS.md`. Read it as well.

## Shape

- **Write functions, not programs.** Capabilities and typed values in, a value out: no flag parser, no printed result, no `main` except for what a system starts. [Why and how](/compiler/design/call-any-function.md).
- Use our packages, never std or the global allocator. Pass the allocator, files, clock and network. Files are a relative `Path` under a supplied `Dir`. There is no current directory. [file-system](/packages/file-system/AGENTS.md) and [entry](/packages/entry/AGENTS.md) show the forms.
- Keep a pure state machine behind thin input and output. Where data can be lost, simulate crashes and every order of events.
- A session answers with data. [Text is made by a view, one for each reader](session/session-layers.md).
- Give each concept one home and one unique name that a model would guess. Check [homes](/compiler/tools/dev/homes.txt) first.
- New code is `blaze-2027`, the last Blaze edition ([then there is one Blaze](/compiler/design/one-blaze.md)): omit `use` and write `http::Server` for what another package owns. Frozen Rust editions match rustc. Break things only in the [Blaze edition](/compiler/design/edition.md), and move all our callers together.
- Format `.bl` files with our own formatter, which has one style and no options: `blaze build packages/fmt --opt speed`, then `packages/fmt/target/blaze/blaze-fmt PATH...`. A directory ends in `/`. It leaves a file alone when the result would say something else. Run `blaze check` afterwards.

## Errors and limits

- Reject at compile time where you can. Else return a typed error that names the failure. No production panic, swallowed error, fallback, stub or wildcard over a finite enum.
- Give each error its fix, tried by the compiler. One right answer: apply it and say so. Several: list what each leads to. Never offer what only silences the error.
- Check external sizes and arithmetic before you allocate or index.
- Key a cache on every input. Never cache "no" from an incomplete search.

## `unsafe`

In this order: write it safe and teach the compiler the fact it lacks. Else state what must hold as a contract that the compiler checks. Else keep it in a designated crate, test it under the [checks for undefined behavior](/compiler/src/rust/unsafe.md) and call it unproved. A comment is not a proof.

## Speed

Compare the shortest idiomatic program with the best known version on the same input. Read the emitted code. [Design hot code](/compiler/AGENTS.md#design-hot-code).

## Small packages

What is decided but not done yet: [where the packages are going](/packages/where-we-are-going.md). Read it before you start something big, and keep it true.

A package is one idea that others can use. Unused code costs a program nothing, and packages find each other by name, so there is no price for a small one.

- **Search first.** Before you write a helper, look for it by what it does, in the session or with `rg`. If a second package needs it, move it to a package of its own or to the one whose idea it is. Do not copy it.
- **Split by idea, not by size.** A part gets its own package when somebody can use it without the rest: the hex digits of `git`, the join of a query engine. Two halves that always change together stay one package.
- **The core takes no side.** It does no input or output, takes its allocator, and knows nothing of its first user. The part that talks to files or the network is another package.
- **One engine for one job.** If two packages solve the same problem, make one good enough for both and delete the other in the same change.
- **A folder groups, a name identifies.** Packages move to `packages/AREA/NAME` ([areas](/packages/where-we-are-going.md#areas)). The name is unique in the whole repository and never contains the area. Code says `http`, never `net/http`, so a move breaks nobody.
- **Test cryptography before it lands.** Everything else may land first and be corrected after. A change that reaches `tls`, a cipher, a hash, a signature or a random source passes the tests of those packages first, even if it only moves code. Nobody outside has reviewed them: say so where a program relies on them.
- **No `util`, `common` or `helpers`.** If you cannot name the idea, it is not a package yet.

## Write or adopt, never depend

Blaze is self-contained. For every crates.io dependency, tests included, take the first option that fits.

1. Remove it if nothing needs it.
2. Use an existing package and add what it lacks.
3. Write the small part we need as a tested package in `packages/NAME`.
4. Adopt larger work in `packages/NAME` with its licence and origin. Keep only what we use and maintain it here.
