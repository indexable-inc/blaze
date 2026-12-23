---
status: current
summary: "What blaze is for and what it believes: the goal of least intent in and best machine code out, how to choose between designs, what the language and libraries should feel like, how Rust compatibility works, and what fast and correct mean here."
---
# Philosophy

Agents now write most code. They type for free, read at a cost, forget everything between
sessions, and make mistakes that look right. Rust, its libraries and its tools were shaped by
other limits: human typing speed, C linkers, and promises made years ago. Blaze asks what the
whole stack looks like without those limits, then builds it so that existing Rust still runs.

This page says how to decide. [AGENTS.md](/AGENTS.md) has the working rules, and the
design pages in `compiler/design/` say what is built and what is only planned. The
[articles behind it](README.md) say where these ideas came from and who disagrees.

## The goal

**The fewest bits of intent in, the best machine code out, for any program.**

A program should say only what makes it different from every other program. How to sort, how to
lay out a row, which of two checks to run first: the library, the language and the compiler know
that already, or can work it out. Whatever they still ask a model to write, it can get wrong.

Three parts carry the rest, and each pays once for something that every program then uses:

- **The library** holds what somebody already worked out: the algorithm, its limits, its proof and
  its tuning. The next program names it in a word.
- **The language** lets a program say what it wants without saying how, and keeps what is known. Who
  owns a value, how large it can be and what a call can do must all reach the optimizer. An order or
  a layout that nobody asked for must not bind it.
- **The optimizer** turns plain composition into the code an expert would write by hand. Where a
  library knows more than the compiler, the library brings the rewrite, as a query over files does
  with its [filters](/compiler/src/rust/flow/quoted-code.md).

**Design the three as one.** The normal way to write something must also be the way that compiles
best. So a language feature is designed with the optimization that it makes possible, and an
optimization with the code that people and models already write:

- `.where(.size > 10k)` hands over code that the library can read. That is what lets a cheap check run
  first and a file go unopened.
- A signature that says what a call can do lets the compiler move the call, or drop it.
- `usize is 1..` lets the compiler drop the check that the caller has made already.
- A loop over a whole collection promises less about order than one that counts an index, so more of it
  can run at once.

A feature that hides a fact from the optimizer is not finished. Neither is an optimization that works
only on code nobody would write. If the fast version looks different from the normal one, that is a bug
in one of the three, and never advice to give to the person writing the program.

**Bits of intent are not characters.** Count every token a model spends until the program is right:
what it reads, what it writes, each error and each retry. A short form that is guessed wrong is the
expensive one. Never leave out what changes the answer, the safety or a limit on resources.

**The best is something to measure, not to claim.** No compiler can find the best code for every
program. So compare with the best known version of the same work, on the same input, and say how far
away we are. A change to the language, packages or the optimizer should bring one of the two numbers
down, tokens or distance, and leave the other alone.

**When a program is too long or too slow, do not patch the program.** Find the part that let it
down: a call that the library lacks, a fact that the language lost, a rewrite that nobody wrote. Fix
it there, once, and keep the short program as the test.

The sections below say how to get there. When two of them seem to disagree, this goal decides.

## 1. Choose the design you would want in twenty years

Start from what physics, information theory and mathematics allow. Then find the shortest real
path there from today's hardware. A design is not wrong for being strange. It is wrong if it is
slower, less safe or harder to use correctly.

- When the foundation is wrong, replace it. Do not tune it.
- Break any of our own interfaces to get a better one, and move every caller in the same change.
- Own the stack from top to bottom. With agents, one team can hold and change all of its code, so
  `pub` is no promise to strangers and a better design is reason enough to break it. The compiler
  finds every caller, and an agent fixes them. The real boundary is what you cannot change in the
  same commit: stored data, a network protocol, a foreign ABI, or Rust that others wrote.
- Finish what you start. A new path is done when real commands use it and the old one is deleted.

*Rules out:* compatibility layers for our own code, "temporary" second versions, and copying a
design because rustc, LLVM or POSIX has it.

## 2. Rust always works, and Blaze is its own language

The ending of a file says its language: `.rs` is Rust, `.bl` is Blaze. They have opposite duties.

- **A Rust edition is frozen.** On 2015, 2018, 2021 or 2024, if rustc accepts a crate, blaze must
  give it the same behavior. A difference is a bug in blaze.
- **Blaze is the best language we know how to design.** It owes nothing to Rust's syntax,
  defaults or habits. Keep what Rust got right because it is right, never because it is Rust's.
  Valid Rust may be an error there, or mean something else.
- **There is one Blaze, and it is not frozen.** When a better design turns up, change the language,
  and bring the rewrite that moves all code to it, in the same commit. A project names a release,
  not an edition. [One Blaze, without editions](/compiler/design/one-blaze.md) has the rules. The
  names `blaze-2026.11` and `blaze-2027` stay only until our packages have moved.
- **The two mix freely.** Either kind of crate can depend on the other, with one type system
  underneath. That boundary is the one thing a Blaze edition must keep.
- **Do not split a feature without a reason.** One that cannot change valid Rust may work in every
  edition. One that is only good as a default, or needs syntax Rust has taken, belongs to Blaze.

In [`blaze-2027`](/compiler/design/look-change-keep.md), `add(mut cart, move item)` lets
`add` change the cart and keep the item. A Rust caller writes `add(&mut cart, item)`.
Both calls have the same effect. A crate on `blaze-2026.11` keeps the Rust spelling.

*Rules out:* "Rust does it this way" as a reason inside a Blaze edition, and a change to a Rust
edition's meaning because the new meaning is nicer.

## 3. Write for a reader who can see only this function

Judge a language feature by the mistakes it prevents and by how much else must be read to trust
the code, then by the tokens it takes. Do not judge it by the number of characters.

- **A signature tells the truth.** If a function allocates, reads a file or checks the clock, it
  takes that power as an argument. If it can panic or block, its signature says so, written or shown on request.
- The compiler may infer types and effects in both public and private functions.
  Show what it inferred in the editor and with [`blaze sig PATH`](/compiler/design/look-change-keep.md#7-blaze-sig).
  The command should show the effects and the full Rust signature, including references,
  lifetimes and bounds.
- **Types carry the facts.** Prefer `ByteLen` to `u64`, a named choice to a `bool`, and
  `usize is 1..` to a comment saying "never zero".
- **Obligations cannot be forgotten.** A value that must be closed, committed or freed is an
  error if it is dropped without that.
- **One way to say each thing.** Two spellings mean the reader must learn whether they differ.
- **Few primitives that combine.** Add a general one that removes several special cases. If a
  library can do it, leave the compiler alone.
- **The standard library gets no privilege.** Whatever it needs that a user's library cannot do is a
  primitive we have not found yet. `println!` needs text whose holes are typed, and code as an argument.
  With [those two](/compiler/design/without-macros.md) it is an ordinary function, and so is everyone's `sql(..)`.
- **A ban is right when what replaces it is better.** If we keep an exception to our own ban, either
  the ban is wrong or a primitive is missing. Find out which before you add the exception.

A good primitive passes four tests. It replaces at least three things that look unrelated. It has one
meaning that does not depend on where it stands. It combines with the others without a rule for each
pair. A library can build on it something that its designer did not think of.

*Rules out:* ambient globals, silent defaults, an inferred fact that no command can print,
shorter syntax that hides something the reader cannot ask for, and names the compiler treats specially
because they are in our library.

## 4. One standard library that people enjoy

Blaze packages should be the only libraries most programs need: large, consistent, and small in the parts
you use. The test is whether someone can guess the right call, and gets a useful error when the
guess is wrong.

- One type for each idea, in one place, with one name.
- The easy call is the safe and fast one. There is no hidden slow path to learn about later.
- What many programs write by hand belongs here. Work out the best way once, with its limits, and
  give it a name that a model would guess.
- Protocols and formats are pure state machines. The same code runs in a test, a server or a kernel.
- Use the best call each system has. Where systems truly differ, show the difference in the type.
  Do not reduce every platform to what they all share.

*Rules out:* a second container for one more allocator, wrappers over C libraries, and a portable
interface that hides a feature people need.

## 5. Speed is part of being correct

This holds for the program and for the compiler. The shortest way to write a program must also be a
fast one, or people will write the long way. And an edit should show its result before you notice
waiting. That changes how people and agents work, because they check every step instead of batching
guesses.

- **Do no work twice.** An edit to one function costs one function, whatever the size of the
  crate, and a restart loses nothing.
- **Know the floor.** Work out what the hardware allows, measure how far away you are, and report
  both. "Faster than the alternative" is not the goal.
- **Promise only what was asked for.** Each order, layout or panic that a program did not mean to
  fix is one the optimizer must keep.
- **Cost can be asked for and refused.** One query shows what a call will do, as `.explain()` does
  for a file query, and a contract such as `#[blaze::limit(alloc)]` fails the build when it does more.
- **Overlap instead of waiting.** Start each piece when its own inputs are ready.
- **Measure, then change.** Profile before saying why something is slow. State the cores, the
  machine load and whether the caches were warm.

*Rules out:* caches keyed by a whole crate, waiting for a batch to finish, and a speed claim for a
run that skipped part of the work.

## 6. Make the bug impossible, then prove what is left

Take the first of these that works:

1. A type that cannot hold the bad state.
2. A contract the compiler proves.
3. A model checked over every order of events.
4. A test.

Proofs belong next to the code and are checked with it, so they cannot go stale. An optimizer's
output is checked rather than trusted. `unsafe` marks a proof that is
still missing, not a place where rules end. The aim is that the compiler finds it, or checks the one
that is written next to the code. Until then the code counts as unproved, whatever its comment says.

*Rules out:* a comment where a type would do, and a review as the only guard against a kind of bug
seen before.

## 7. Fail loudly and tell the truth

Blaze does a thing properly or refuses, naming what it cannot do and where. A check that skipped
function bodies must not print that the check passed. The same holds for documents: mark a plan as
a plan, and prefer facts a machine can check, such as those in [`compiler/know.md`](/compiler/know.md).

*Rules out:* stubs, fallbacks, swallowed errors, and "done" for code no real command has run.

## 8. Give code no power it was not handed

Dependencies are written by strangers and by models. By default one gets nothing: no files, no
network, no clock. Build scripts and macros run in a sandbox. This is also what makes results
repeatable and safe to share, since code that cannot reach outside always gives the same answer.

*Rules out:* a global allocator or file system in new code, and trust based on a package's name.

## 9. Design for many agents at once

Many agents will work on one program at the same time, each with a small and temporary memory.

- Prefer a typed answer to a question over text to search through.
- Every error should carry the evidence and, where possible, a fix a tool can apply.
- Split work so that pieces do not touch the same files, combine finished pieces early, and check
  the whole once.
- If the same mistake could happen again, change the tool or the type so that it cannot. A written
  rule is the last choice, because someone has to remember to read it.

## 10. Design the language for models

Models write and read almost all Blaze code. A person's comfort at a keyboard, how code looks and
what an editor can complete are no arguments for a design. These are, the strongest first:

1. **Wrong code does not compile.** A model's mistakes look right, so reading does not find them.
2. **It is spelled the way models already write.** They have read a great deal of Rust and Python.
   A new spelling costs an error now and then, for ever, so it must earn more than that.
3. **There is one way to say a thing.** A choice that means nothing still has to be made each time,
   and then read as if it meant something.
4. **It can be written forward.** A model writes from left to right and does not go back. What
   decides the meaning comes first: the value before the method, as in `ls("src").where(..)`.
5. **What is left out can be asked for.** Infer it, and let one short query print it in full.
6. **One run tells all.** Every error at once, each with its place and the exact edit that fixes
   it. A round trip costs more than a longer answer.
7. **What is common is short.** Count tokens, not characters, and count those of the retries.

*Rules out:* two spellings for one meaning, punctuation that needs the rest of the line to be
understood, and an error that says what is wrong but not what to write.

## 11. A project is a database

An editor for people knows every use of a name, offers the missing import and renames in one step. A
model gets files and line numbers. So it searches, edits, compiles, reads an error and starts again.
The compiler already holds the answers, so let the model ask it.

- **Ask, do not search.** Items, uses, errors, tests and effects are rows with the same `.where(..)`.
- **Change by meaning.** A change names an item, not a line. It is checked before it is written, and
  all of it is written or none.
- **An error brings its fix, already tried.** With one right answer, apply it and say so. With
  several, show what each leads to, and let one short call accept. A question that has one answer
  wastes a turn.
- **Never offer what only silences an error.** A clone, an unwrap or a wrapping sum hides the mistake.
- **Text stays the truth.** Files in git hold the program and the database is a view of them, so
  review, history and every other tool go on working.

*Rules out:* a tool that prints text for a model to parse, an error that knows the fix and does not
give it, and a private format that only our tools can read. The plan is in
[a project is a database](/packages/session/code-is-data.md).

## When these conflict

Correct comes before fast, and fast before short. A simpler design beats a faster one only
when you have measured that the difference does not matter. When unsure, choose what would be
hardest to change later, and get that part right first.
