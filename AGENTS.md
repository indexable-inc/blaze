# Blaze

Before you change a folder, read its `AGENTS.md` too. Some agents load it by themselves, others do not.

| Work on | Read |
|---|---|
| The compiler or its tools | [compiler/AGENTS.md](compiler/AGENTS.md): checks, determinism, speed |
| Any package, API or example | [packages/AGENTS.md](packages/AGENTS.md): shape of an API, errors, `unsafe` |
| The language | [philosophy](packages/site-web/philosophy/philosophy.md), then the page in [compiler/design](compiler/design) |
| Issues, pull requests, credit, a release | [CONTRIBUTING.md](.github/CONTRIBUTING.md) |
| Any `AGENTS.md` | [How to write one](packages/site-web/guides/agents-md.md) |

Before you search files: `blaze know <path|words>` for checked [facts](compiler/know.md), `dev docs --summary WORD...` for pages.

## Ideal

**The fewest bits of intent in, the best machine code out, for any program.**

- Count every token that a model spends until the program is right: reading, writing, each error, each retry. Never leave out what changes the answer, the safety or a resource limit.
- Everything else belongs in a shared layer. Our **packages** hold known algorithms, tuned and verified, under names that a model would guess. The **language** says what, not how, and keeps facts (ownership, bounds) for the optimizer. The **optimizer** turns plain composition into expert code.
- Design the three as one. The idiomatic form is the form that compiles best. A new feature or call says which fact it hands to the optimizer or which freedom it leaves, and has a test on the emitted code. Never add an uglier spelling because it is faster: teach the optimizer the normal one.
- **If the best machine code cannot be reached from short, safe Blaze, that is a bug in Blaze**, never a reason for `unsafe`, assembly or an uglier form. Name it as one of three: the language cannot say a fact, the optimizer does not use it, or a package is missing. [Where it is not true yet](/compiler/design/fastest-from-safe.md).
- When a program is too long or too slow, find the missing call, fact or rewrite and fix that once. Keep the short program as the test.
- What is true for everything is said once, at the top, and everything below follows it. A copy is an exception and needs a reason.
- Look for the primitive behind a request. Before you add a feature, name three unrelated things that it replaces.
- Design for a model without habits. "Models know this from Rust, Python or JSON" is no reason for a form: what a model has read changes each year, and the language stays. Judge a form by what holds for any reader: fewest tokens, one meaning without looking ahead, a small edit stays a small edit, and a mistake is an error that names its fix. Habit decides only between two forms that are equal in all of that. Meet it with a fix: the old spelling is an error that rewrites itself.
- Models read and maintain everything here. Judge a language, API or tool by the model that uses it, not by typing comfort or looks. One way to do each thing, no options for taste.

## Never

- **Never special-case.** The compiler knows no library type, function or crate by name, and no rule has a list of exceptions for our own code. What ours can do, a user's can do in the same way. Test a language feature with a type that the test declares. If you need an exception, find the missing primitive and build it.
- Never depend on crates.io, tests included. [Write or adopt](/packages/AGENTS.md#write-or-adopt-never-depend).
- Never use AWS. Never start Hypervisor.framework or `hvbox` on a Mac: the kernel panics.
- Never run user code, build scripts or macros outside the sandbox. Ask before you widen or save a grant.
- Never put secrets or private code in public output.
- Never run cargo. Run rustc only to compare with it (`dev rustc`).
- Never write `..` in a path or a link. A package is reached by its name, a file from the root of its package, a page from the root of the repository (`/compiler/AGENTS.md`).
- Never stash others' work, or delete a file that you have not read. Never push main.
- Never say that a skipped check passed.

## Work

- `git fetch`, and merge main before you start and before you land. One fix, one branch. `dev claim CAUSE` before the first edit, so that no two agents fix the same cause.
- When a change is hard, first make it easy in a separate commit with the same behavior.
- Prevent a repeat with the first that works: a type, a lint or simulation, a test, a written rule.
- When you repeat a lookup, workaround or command, improve the tool now, document it beside the code and delete the old path.
- **The REPL is the product.** A feature is a typed call that returns values to filter, join and act on. A command exists only where git, CI, an editor or a script has to start something: it calls the same function and prints its rows.
- Use `blaze eval` or `blaze repl` for bulk edits and checks. `dev rules` rejects Python and shell files.
- Treat the project as a [database](packages/session/code-is-data.md): ask it for items, uses and errors, and change code through it where a call exists.
- Delegate independent work with its own checkout, files, invariants and check. Review each diff.
- `manual-review` on an issue or PR means stop before closure or merge. Label related PRs too. Only a human maintainer clears the label.
- Land with `dev land "Title" body.md`. The body says what changed, what ran on which system, and what did not run.

## Decide without asking

The user should have to say a thing once. An instruction that differs from the way you were going shows that a rule was missing here.

- **Find the rule behind it.** Ask why they said it, and what else the same reason decides. "Never `../`" is about one path. "Everything has one name that works from everywhere" also decides links, imports and configuration. Take the most general form that you would still defend in a case that they did not mention.
- **Write it where the next agent will meet it**, in the same change: this file if it holds everywhere, else the `AGENTS.md` of the folder. A type or a lint is better than a sentence. Sharpen or replace a rule that is there, and do not add a second one or a list of cases.
- **Apply it everywhere now**, not only at the place that they named.
- **Then decide such things yourself.** Choose what is best in the long term, do it, and say what you chose.
- **Speak up when the instruction is not the best way to its goal**: it fixes a detail that should stay open, treats a symptom, or costs more than it gives. Say so in a sentence, with what you would do instead. Go on with the part that both ways share.
- **Ask first only for what cannot be taken back or is not yours to decide**: deleting work that nobody has looked at, money, licences, access, anything that leaves this repository for the outside.

## Check

`zig build dev` in `compiler/`, then put `compiler/tools/bin` on PATH.

- Rust: `blaze check .` from the root (exit 0 complete, 1 errors, 2 incomplete), `blaze test DIR` for each package you changed.
- Zig, in `compiler/`: `zig build check`, then one topic with `dev fast test FILTER` on a Mac or `zig build test -Dfilter=topic`.
- Start with a small test that states the expected answer and fails before the fix.
- Compare failures with main's: `dev ci [--wait] [branch|run|job] [regex]`. Fix a red main before new work.

## Map

- `compiler/`: the native compiler, in Zig 0.17.1. Its tools are in `compiler/tools/`.
- `packages/NAME/`: every package, as source or as a `package.bl` that pins a tool outside. `packages/grant` defines capabilities a program can request and `packages/entry` starts it. `packages/sim-test` runs simulation tests. Name each package you use directly.
- The root holds only these two. Rules stand in module headers, longer designs beside their code, designs of the whole language in `compiler/design/`, user guides with the website.
- std is ours: official source plus [`compiler/library.patch`](compiler/src/store/pins.zig). Its public API stays Rust's.

## Reply

- Answer the question in the first sentence. If the user is right about the main point, say so first.
- Then failures and unfinished work, then what changed and why, by what the user sees.
- Keep it short and in whole sentences. No internal names, hashes or history unless asked.
- Mark timings 🔅 warm or 🧊 cold, with cores. No other emoji.
