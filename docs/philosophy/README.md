---
status: current
summary: "The articles behind docs/philosophy.md: what each one argues, what Blaze takes from it, where Blaze differs, and how to query them by principle and by stance."
---
# The articles behind the philosophy

Each file here is one article: what it argues, what Blaze takes from it and where that shows, and
where Blaze differs. The numbers are the sections of [philosophy.md](../philosophy.md). The
[goal](../philosophy.md#the-goal) stands above them and has no number: the fewest bits of intent in, the
best machine code out. A line under a heading below says so where its articles bear on the goal.

## Ask

```sh
rg -l '^principles:.*\b5\b' docs/philosophy    # every article that bears on section 5
rg -l '^stance: disagree' docs/philosophy      # agree, partly or disagree
rg -N '^summary:' docs/philosophy              # one line for each article
```

An article often bears on several sections. The list below names it once, under the main one, so the
first command finds more.

## Add one

1. Open the article and read it. Do not write from memory.
2. Copy the front matter of a file here into `<author>-<short-slug>.md`. For a page with no date,
   `year` is the year it was read.
3. Write at most 12 lines: what it argues in your own words, what Blaze takes with a link to a place
   that exists, and where Blaze differs and why. Quote no more than a dozen words.
4. Add one line below with at most eight words.

An article earns its place by changing a decision or by arguing against one. Remove one that does not.

## [The goal](../philosophy.md#the-goal)

One article for each half. Wickham shows a short program that says only what is wanted, because the
library reads its code. matklad says how far to trust an optimizer, and what it leaves to the author.
Valim, under 3, argues that short syntax is the wrong thing to offer agents. The goal agrees that
characters do not matter: it counts tokens until the program is right.

- [Advanced R: Evaluation](wickham-tidy-evaluation.md): short queries, and names that become ambiguous
- [Can You Trust a Compiler to Optimize Your Code?](matklad-trust-a-compiler-to-optimize.md): what an optimizer can and cannot do

## [1. Choose the design you would want in twenty years](../philosophy.md#1-choose-the-design-you-would-want-in-twenty-years)

Gabriel, McKinley and Hyrum's Law argue against large replacements; TigerBeetle argues for doing it
right once.

- [TigerStyle](tigerbeetle-tiger-style.md): do it right once, with limits everywhere
- [Next Rust Compiler](matklad-next-rust-compiler.md): what a new Rust compiler should drop
- [Inverse Triangle Inequality](matklad-inverse-triangle-inequality.md): many small changes beat one large one
- [Zig And Rust](matklad-zig-and-rust.md): Rust for strangers' code, Zig for one team
- [The Rise of Worse is Better](gabriel-worse-is-better.md): simple and early beats right and late (disagrees)
- [Choose Boring Technology](mckinley-choose-boring-technology.md): spend novelty on only a few things (disagrees)
- [Hyrum's Law](wright-hyrums-law.md): users depend on whatever you happen to do

## [2. Rust always works, and Blaze is its own language](../philosophy.md#2-rust-always-works-and-blaze-is-its-own-language)

Hoare, Borretti, Vale and Mojo each drop a different part of Rust's borrowing. Griffith and Ronacher
doubt that a new language can work at all; Snyder wants one. For the goal, Griffith's is the serious
objection: a form that models have not read costs retries.

- [The Rust I Wanted Had No Future](hoare-rust-i-wanted.md): the simpler Rust its designer had in mind
- [Revisiting a 'smaller Rust'](boats-revisiting-smaller-rust.md): plain data should copy, resources should move
- [The borrow checker within](matsakis-borrow-checker-within.md): four changes to accept more correct programs
- [How Dada enables internal references](matsakis-dada-internal-references.md): name the borrowed place, not a lifetime
- [Second-Class References](borretti-second-class-references.md): what is lost when references cannot be stored
- [Introduction to ownership](mojo-ownership.md): ownership written in the argument convention
- [What Vale Taught Me About Linear Types, Borrowing, and Memory Safety](ovadia-linear-types.md): memory safety without a borrow checker
- [Value Oriented Programming Needs Implicits?](matklad-value-oriented-programming-implicits.md): data by index, so traits need context
- [Fight fire with pedantry](snyder-fight-fire-with-pedantry.md): agents tolerate a much stricter Rust
- [The Last Programming Language, and the End of (A Bit Of) History](griffith-last-programming-language.md): no corpus, so no more new languages (disagrees)
- [A Language For Nobody](ronacher-language-for-nobody.md): languages by agents may have no people (disagrees)

## [3. Write for a reader who can see only this function](../philosophy.md#3-write-for-a-reader-who-can-see-only-this-function)

The open dispute is inference: Ronacher and Valim want types and effects written out, while Koka and
Blaze let them be left out and asked for. For the goal this is a question of count: whether asking
costs fewer tokens than writing and reading the fact each time. It should be measured on real tasks.

- [Not Explicit](boats-not-explicit.md): five meanings hidden in the word "explicit"
- [References are like jumps](boats-references-are-like-jumps.md): shared mutation breaks local reasoning
- [View types for Rust](matsakis-view-types.md): a method names the fields it touches
- [Newtype Index Pattern In Zig](matklad-newtype-index.md): a separate index type for each table
- [Rust's Ugly Syntax](matklad-rusts-ugly-syntax.md): the noise is mostly meaning
- [Zig's Lovely Syntax](matklad-zigs-lovely-syntax.md): syntax that is easy to search
- [Things Zig comptime Won't Do](matklad-things-zig-comptime-wont-do.md): what compile-time code should not do
- [What Color is Your Function?](nystrom-what-color.md): async splits functions into two kinds
- [The Koka Programming Language](koka-effect-types.md): effects inferred and shown in types
- [A Language For Agents](ronacher-language-for-agents.md): what agents need from a language
- [Evolving programming languages in the AI era](valim-evolving-languages.md): written signatures and stronger guarantees

## [4. One standard library that people enjoy](../philosophy.md#4-one-standard-library-that-people-enjoy)

matklad argues in one article for keeping files and sockets out of the standard library, and in
another that its size is the wrong question. The goal gives Blaze its reason for a large one: work that
the library holds is work that no program has to write again.

- [STD Doesn't Have to Abstract OS IO](matklad-std-io.md): keep IO out of the standard library (disagrees)
- [Better Batteries](matklad-better-batteries.md): who maintains it matters more than size
- [How to Test](matklad-how-to-test.md): keep IO out, and tests stay fast
- [Zig's New Async I/O](cro-zig-new-async-io.md): IO as a value the caller passes

## [5. Speed is part of being correct](../philosophy.md#5-speed-is-part-of-being-correct)

matklad prefers a language that needs little incremental work; Zig and Blaze track what each
function read. Most of these are about the speed of the compiler, which serves the goal by making each
check cheap. Kelley's is about the speed of the program.

- [Against Query Based Compilers](matklad-against-query-based-compilers.md): design the language, then queries matter less
- [Three Architectures for a Responsive IDE](matklad-three-architectures.md): laziness first, incrementality when forced
- [Zig Language Server And Cancellation](matklad-zig-language-server-cancellation.md): accept edits at once, answer from snapshots
- [Static Allocation For Compilers](matklad-static-allocation-compilers.md): a compiler with constant scratch memory
- [Inside Zig's Incremental Compilation](lugg-incremental-compilation.md): recompile one function, patch the binary
- [A Practical Guide to Applying Data-Oriented Design](kelley-practical-dod.md): shrink the struct you have most of

## [6. Make the bug impossible, then prove what is left](../philosophy.md#6-make-the-bug-impossible-then-prove-what-is-left)

King would make every bad state impossible to write; Wayne shows where that costs more than a stated
rule.

- [Parse, don't validate](king-parse-dont-validate.md): a check should return a narrower type
- [Constructive vs Predicative Data](wayne-constructive-data.md): when a rule beats a clever shape
- [Must move types](matsakis-must-move-types.md): cleanup that cannot be forgotten
- [Memory Safety's Hardest Problem](matklad-memory-safetys-hardest-problem.md): the pointer that outlives a variant
- [seL4: Formal Verification of an Operating-System Kernel](klein-sel4-cost.md): what a full proof really cost
- [Simulation and Testing](foundationdb-simulation.md): a whole cluster in one repeatable run
- [Finding Bugs](matklad-finding-bugs.md): small random inputs and a second implementation

## [7. Fail loudly and tell the truth](../philosophy.md#7-fail-loudly-and-tell-the-truth)

They agree on separating bugs from expected failures, and disagree on whether an error's exact type
belongs in the signature.

- [The Error Model](duffy-error-model.md): bugs end the process, errors are typed
- [The Second Great Error Model Convergence](matklad-error-model-convergence.md): what Go, Rust, Swift and Zig share
- [Diagnostics Factory](matklad-diagnostics-factory.md): build every error through a named function

## [8. Give code no power it was not handed](../philosophy.md#8-give-code-no-power-it-was-not-handed)

All agree that code should get no power by default; they differ on whether a library is enough or the
language must remove the old way.

- [Objects as Secure Capabilities](duffy-objects-as-capabilities.md): an operating system without ambient power
- [Capability Myths Demolished](miller-capability-myths.md): capabilities can be confined and revoked
- [How Capabilities Work in Austral](borretti-capabilities-in-austral.md): linear types make capabilities cheap
- [cap-std](capstd-readme.md): a library alone, for code that opts in
- [Hermeticity](bazel-hermeticity.md): declared inputs make builds repeatable

## [9. Design for many agents at once](../philosophy.md#9-design-for-many-agents-at-once)

matklad would write one short map and accept some drift; Blaze would have a check fail instead. The
articles on languages for agents are under 2 and 3. Czaplicki's bears on the goal: an error that says
what to write saves a retry.

- [Of Rats and Ratchets](matklad-rats-and-ratchets.md): stop new cases, then shorten the list
- [ARCHITECTURE.md](matklad-architecture-md.md): one short map of the code
- [Vibecoding #2](matklad-vibecoding-2.md): people choose the structure, models fill it
- [Compilers as Assistants](czaplicki-compilers-as-assistants.md): errors that show what matters
