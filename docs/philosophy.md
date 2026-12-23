---
status: current
summary: "What blaze believes and why: how to choose between designs, what the language and libraries should feel like, how Rust compatibility works, and what fast and correct mean here."
---
# Philosophy

Agents now write most code. They type for free, read at a cost, forget everything between
sessions, and make mistakes that look right. Rust, its libraries and its tools were shaped by
other limits: human typing speed, C linkers, and promises made years ago. Blaze asks what the
whole stack looks like without those limits, then builds it so that existing Rust still runs.

This page says how to decide. [AGENTS.md](../AGENTS.md) has the working rules, and the
[design docs](README.md) say what is built and what is only planned. The
[articles behind it](philosophy/README.md) say where these ideas came from and who disagrees.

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

A crate's edition picks the language it is written in. There are two kinds, with opposite duties.

- **A Rust edition is frozen.** On 2015, 2018, 2021 or 2024, if rustc accepts a crate, blaze must
  give it the same behavior. A difference is a bug in blaze.
- **A Blaze edition is the best language we know how to design.** It owes nothing to Rust's syntax,
  defaults or habits. Keep what Rust got right because it is right, never because it is Rust's.
  Valid Rust may be an error there, or mean something else.
- **A Blaze edition is not frozen either.** When a better design turns up, change the edition and
  move our code in the same commit. A new edition name is for code that we cannot move ourselves.
- **The two mix freely.** Either kind of crate can depend on the other, with one type system
  underneath. That boundary is the one thing a Blaze edition must keep.
- **Do not split a feature without a reason.** One that cannot change valid Rust may work in every
  edition. One that is only good as a default, or needs syntax Rust has taken, belongs to Blaze.

In [`blaze-2027`](plan/design/look-change-keep.md), `add(mut cart, move item)` lets
`add` change the cart and keep the item. A Rust caller writes `add(&mut cart, item)`.
Both calls have the same effect. A crate on `blaze-2026.11` keeps the Rust spelling.

*Rules out:* "Rust does it this way" as a reason inside a Blaze edition, and a change to a Rust
edition's meaning because the new meaning is nicer.

## 3. Write for a reader who can see only this function

Judge a language feature by the mistakes it prevents and by how much else must be read to trust
the code. Do not judge it by the number of characters.

- **A signature tells the truth.** If a function allocates, reads a file or checks the clock, it
  takes that power as an argument. If it can panic or block, its signature says so, written or shown on request.
- The compiler may infer types and effects in both public and private functions.
  Show what it inferred in the editor and with [`blaze sig PATH`](plan/design/look-change-keep.md#7-blaze-sig).
  The command should show the effects and the full Rust signature, including references,
  lifetimes and bounds.
- **Types carry the facts.** Prefer `ByteLen` to `u64`, a named choice to a `bool`, and
  `usize is 1..` to a comment saying "never zero".
- **Obligations cannot be forgotten.** A value that must be closed, committed or freed is an
  error if it is dropped without that.
- **One way to say each thing.** Two spellings mean the reader must learn whether they differ.
- **Few features that combine.** Add a general one that removes several special cases. If a
  library can do it, leave the compiler alone.

*Rules out:* ambient globals, silent defaults, an inferred fact that no command can print, and
shorter syntax that hides something the reader cannot ask for.

## 4. One standard library that people enjoy

`bstd` should be the only library most programs need: large, consistent, and small in the parts
you use. The test is whether someone can guess the right call, and gets a useful error when the
guess is wrong.

- One type for each idea, in one place, with one name.
- The easy call is the safe and fast one. There is no hidden slow path to learn about later.
- Protocols and formats are pure state machines. The same code runs in a test, a server or a kernel.
- Use the best call each system has. Where systems truly differ, show the difference in the type.
  Do not reduce every platform to what they all share.

*Rules out:* a second container for one more allocator, wrappers over C libraries, and a portable
interface that hides a feature people need.

## 5. Speed is part of being correct

An edit should show its result before you notice waiting. That changes how people and agents
work, because they check every step instead of batching guesses.

- **Do no work twice.** An edit to one function costs one function, whatever the size of the
  crate, and a restart loses nothing.
- **Know the floor.** Work out what the hardware allows, measure how far away you are, and report
  both. "Faster than the alternative" is not the goal.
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
output is checked rather than trusted. `unsafe` is a proof somebody still owes.

*Rules out:* a comment where a type would do, and a review as the only guard against a kind of bug
seen before.

## 7. Fail loudly and tell the truth

Blaze does a thing properly or refuses, naming what it cannot do and where. A check that skipped
function bodies must not print that the check passed. The same holds for documents: mark a plan as
a plan, and prefer facts a machine can check, such as those in [`.agents/know.md`](../.agents/know.md).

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

## When these conflict

Correct comes before fast, and fast before convenient. A simpler design beats a faster one only
when you have measured that the difference does not matter. When unsure, choose what would be
hardest to change later, and get that part right first.
