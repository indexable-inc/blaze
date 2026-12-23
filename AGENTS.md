# Blaze

Start each task with the [blaze skill](.agents/skills/blaze/SKILL.md). Read [philosophy](packages/site-web/philosophy/philosophy.md) once.
Before searching code, ask `blaze know <path|words>` for facts and `dev docs WORD...` for Markdown and `//!` headers.

## Ideal

**The fewest bits of intent in, the best machine code out, for any program.**

- Count every token a model spends until the program is right: reading, writing, each error, each retry.
- Never leave out what changes the answer, the safety or a resource limit.
- Put everything else in a shared layer. **bstd** holds known algorithms, tuned and verified, under names a model would guess. The **language** says what, not how, and keeps facts (ownership, bounds) for the optimizer. The **optimizer** turns plain composition into expert code.
- Design language, bstd and optimizer as one. The idiomatic form must be the form that the optimizer compiles best. A new feature or call says which fact it hands to the optimizer or which freedom it leaves (order, layout, evaluation), has a test on the emitted code, and costs nothing over the hand-written version. Never add a second, uglier spelling that is faster: teach the optimizer the normal one.
- Judge a change by two numbers: tokens, and distance from the best known version of the same work on the same input. Lower one without raising the other.
- Look for the primitive behind a request. Before you add a feature, name three unrelated things that it replaces. If you find one, look for the more general form.
- When a program is too long or too slow, do not patch it. Fix the missing call, lost fact or missing rewrite once, and keep the short program as the test.

## Audience

Models read and maintain everything internal. Spend the fewest tokens to find, change and verify it.

- **Be highly opinionated.** One way to do each thing, one format, no style options or config files for taste. Choose the best default and delete the knob. Drop what only served human habit (editor and vendor folders, badges, alternative spellings). Keep a setting only where the correct answer differs between users.
- Keep agent files vendor-neutral: `AGENTS.md` and `.agents/`. No folder for one vendor's agent.
- Give each concept one home and one unique, searchable name. Check [homes](compiler/tools/dev/homes.txt) before you add one.
- Comment only why, invariants and traps.
- Before you write docs, instructions, tool output or a report, read the [writing skill](.agents/skills/writing/SKILL.md).
- Judge a language, API or tool design by the model that writes and reads it, in replies too. Typing comfort, looks and editor completion are no argument.
- Keep rules in module headers, longer designs beside the code they change, language-wide designs in `compiler/design/` and user guides with the website.
- Write plain prose for people only where people read the README, user guides, diagnostics, issues, PRs and replies.

## Never

- **Never special-case.** The compiler does not know a library type, function or crate by name (`String`, `Vec`, `Result`, bstd), and no rule, ban or check has a list of exceptions for our own code. What ours can do, a user's can do in the same way, through an attribute, a trait or a general rule. Test each language feature with a type that the test declares. If it works only for ours, it is not done. If you need an exception, find the missing primitive and build it. Where you meet an old special case, replace it or report it.
- Never use AWS.
- Never start Hypervisor.framework or `hvbox` on a Mac. The kernel panics.
- Never run user code, build scripts or macros outside the sandbox.
- Never put secrets or private code in public output.
- Never run cargo. Run rustc only as an oracle (`dev rustc`).
- Never work around a broken `~/.blaze/store` with a scratch HOME. Fix it.
- Never stash others' work. Never delete a file you have not read.
- Never push main.
- Never skip a check, or say that a skipped one passed.

## Work

- Put one fix on one branch. Name steps by result. After one hour on a step, split it or ask.
- Run `dev claim CAUSE` before the first edit, so that no two agents fix the same cause. `dev claim --plan OUT/plan` shows which are FREE.
- Delegate independent tasks in parallel to built-in subagents (default model), with disjoint files. Review each diff. Never start an agent CLI. First read [coordinate workers](.agents/skills/landing/SKILL.md#coordinate-workers).
- As a worker: read the failures, fix causes, run `zig build check` and one filtered test, commit. Never amend, rebase, score everything, or run the gate or full suite.
- Spend 90% of the time or more writing code. Measure queue, build, run and retries. Narrow to the stage, crate and module. Reuse unchanged results. Check before you test, build debug before optimized. Batch edits, and work while builds run.
- Test what you changed, then land with `dev land "Title" body.md`. Run all tests first (`dev gate`) if the change is risky.
- Fix a red main before new work: `dev ci RUN`.
- In a PR, explain the change, which checks ran on each system and what remains untested. Contributions use the project's MIT or Apache-2.0 terms.

## Credit

When a commit or PR uses someone's idea, diagnosis, workaround or patch, cite the source issue or comment. After a blank line at the end of the message, add one `Co-authored-by: Name <email>` per contributor. Use their commit address or `id+login@users.noreply.github.com` with the ID from `gh api users/<login> -q .id`. Keep every trailer through squashes and merges.

## Code

- Do throwaway work (bulk edits, counting, checking) with `blaze eval 'ls("src").where(.size > 10k)'` or `blaze repl` before Python or shell. Writes need `--grant fs=rw:PATH`. If the installed `blaze` refuses `eval`, run `zig build` in `compiler/` and use `zig-out/bin/blaze`. Where Blaze is the worse choice, the missing call is a bug in bstd: fix it.
- A session answers with data, never with text for a reader. [Text is made by a view, one for each reader](docs/plan/design/session-layers.md).
- **The REPL is the product. The command line is not first class.** A feature is a typed call in the REPL that returns values to filter, join and act on: `project.check()`, `project.diff("main")`, `project.merge("main")`. It is done when it works there, through `blaze repl`, `blaze eval` and `blaze mcp` alike.
  A command exists only where a program that is not a model has to start something: git, CI, an editor, a shell script. It is a thin wrapper that calls the same function and prints its rows. It has no logic, option or output of its own. Never design, document or test the command first.
- Treat the project as a [database](docs/plan/design/code-is-data.md), not as text. Ask the REPL for items, uses and errors before you search files. Change code through it where a call exists, and add the call where you keep editing by hand.
- Give each error the fix, tried by the compiler. One right answer: apply it and say so. Several: list them with what each leads to, accepted by one short call. Never offer what only silences the error.
- Match rustc on frozen Rust editions. Break things only in the [Blaze edition](docs/plan/design/edition.md), and move all internal callers together.
- Use bstd in new Rust, never std or the global allocator. Pass allocator, files, clock and network explicitly. Keep a pure state machine behind thin I/O.
- Before you write a new API, example, prototype or library idea, in replies too, read how [bstd](.agents/skills/bstd/SKILL.md) shapes that thing. Files are a relative `Path` under a handed-in `Dir`. There is no current directory.
- Reject at compile time where you can. Else return a typed error that names the failure. No production panic, swallowed error, fallback, stub or wildcard over a finite enum.
- Check external sizes and arithmetic before you allocate or index.
- Prove `unsafe`, in this order: write it safe and teach the compiler the fact it lacks; else state what must hold as a contract that the compiler checks; else keep it in a designated crate, test it under the [checks for undefined behavior](docs/plan/design/unsafe.md) that exist, and call it unproved. A comment is not a proof.
- Where data can be lost, simulate crashes and every order of events.
- Key a cache on every input. Never cache "no" from an incomplete search. Hash once, pass the identity.

## Determinism (mandatory)

- Give the same behavior and verdict for the same inputs and seed, whatever the clock, load, worker count or completion order. Keep any order the contract promises. Inject clocks and randomness.
- Bound work by input size or explicit fuel per logical step. Test exhaustion.
- Never let elapsed time, a sleep or a race winner decide what is correct. Measure speed separately.
- Report cancelled work as incomplete, never as a rejection. Never cache it.

## Fast

- Aim for the hardware limit. Read [design hot code](.agents/skills/compiler/SKILL.md#design-hot-code) first: it orders what to try.
- Pay per item and pipeline. No barrier per crate, no heap allocation per node.
- Compare the shortest idiomatic program with the best known version. Read the emitted code. Report instructions, cycles, peak memory and an unchanged answer count.
- Compare kernels with Blood on Apple silicon: `dev pkgbench [--strict] PATH/TO/BLOOD/pkg [BLOOD_EXE BLAZE_EXE [NAME]]` lists coverage or times pairs. Record both revisions and claim only the named workload. Strict fails on ties, losses or uncovered packages in scope.
- Drop complexity that gains nothing.

## Evolve

- When a change is hard, first make it easy in a separate commit: same behavior, only what this change needs. Hard means one list edited in many places, a function with several jobs, or a rule without one home.
- Prevent a repeat with the first that works: type, lint or simulation, test, written rule.
- When you repeat a lookup, workaround, command or costly retry, improve the tool now. Test it, name it in the skill for that task (here only if every task needs it), delete the old path.
- Write new tools and checks in Zig, under `compiler/tools/dev/` or as build steps. `dev rules` rejects Python and shell files.
- Fix misleading guidance where you find it, or record a checked fact in `.agents/know.md`.
- In the code you touch, split mixed concerns and remove dead, duplicate and special-case paths. `dev jank [--all] [DIR...]` ranks clones and nested decisions in Zig and Rust. Default Zig compiler, `--rust` for crates, `--production` excludes test and generated paths, `--history` adds frequently co-edited files, `--unused` flags Rust private functions named once in scope. Review `operator?` at both lines. Review differences before merging copies. `dev reach` finds unimported files.
- Call code done only when a real command uses it.
- Replace a wrong requirement openly: say why, define the new behavior, move callers, tests and docs together. Keep promised compatibility or provide a migration.

## Check

First `export PATH=<checkout>/compiler/tools/bin:$PATH`. `zig build dev` in `compiler/` puts `dev` there, and a `zig` that queues heavy builds machine-wide. `dev` lists commands, `dev COMMAND --help` explains one.

- Rust, from the root: `blaze check .`. Exit 0 complete, 1 errors, 2 incomplete. Run `blaze test DIR` for each changed package.
- Zig, in `compiler/`: `zig build check`, also on battery.
- One topic: on a Mac `dev fast test FILTER...` (first, once: `dev zig-fast`). Elsewhere and for aarch64 codegen `zig build test -Dfilter=topic`. [Focused runs](.agents/skills/blaze/SKILL.md#focus-a-run).
- After codegen or kernel changes add `zig build test-bench`. After OS, install or release changes also test with `-Doptimize=fast`.
- Real crates (ladder): [score the front end](.agents/skills/compiler/SKILL.md#score-the-front-end).
- A PR runs only `zig build quick`, main runs all tests on four systems. If you cannot test a system, [label the PR](.agents/skills/landing/SKILL.md#verify-the-tree).
- Compare failures with main's: `dev ci [--wait] [branch|run|job] [regex]`.
- On a Mac run one heavy process per worker. Heavy tools wait for mains power and 24 GB of free memory. On battery leave heavy work to CI.
- In a pipe, read the final FAIL line and the exit code.
- Low disk: `dev trim DIR 60` (`du` counts shared blocks twice).

What counts as evidence:

- Start with a small test that states the expected answer and fails before the fix. For a bug in a real project, run that project's tests with Blaze.
- When recording a known failure, name its owner and cause. Remove the entry when the test passes.
- Test observable behavior and invariants. Require identical bytes only where the contract does (wire format, digest, reproducible build). Ignore incidental layout, order and wording.
- Claim language support only after Blaze compiled a minimal example in that edition. Mark planned or unverified cases pending.
- For a verification claim, name the checked representation and trusted steps. Separate proved, compiler-derived, tested and unknown.

## Map

- `compiler/`: native compiler, Zig 0.17.1. Its tools are in `compiler/tools/`. [Rust front end](compiler/src/rust/README.md) for check and ladder.
- `packages/NAME/`: every package, one folder each: source kept here, or a `package.bl` that pins a tool outside ([Blazepkgs](.agents/skills/blazepkgs/SKILL.md)). The folder has no `blaze-` prefix; the crate inside still does.
- Keep the root to `compiler` and `packages`. A new tool goes to `compiler/tools/` if it serves the compiler, else it is a package.
- `packages/bstd` is going away: add new code to a package of its own, never to bstd ([plan](docs/plan/design/packages.md)).
- std is ours: official Rust source plus [`compiler/library.patch`](.agents/skills/blaze/SKILL.md#rebuild-librarypatch-offline). The checkout holds only the patch. Its public API stays Rust's. What is inside is ours to change.

## Reply

- Answer a question in the first sentence, plainly (yes, no, the fact), then only what it needs.
- If the user is right about the main point, say so first. Do not open with an exception or a detail.
- Put failures and unfinished work first, then what changed and why.
- Write 3–6 plain lines. Explain by what the user sees, not by how it is built.
- No table, code or history unless asked or shorter than words. No hashes or internal names.
- Mark timings 🔅 warm or 🧊 cold, with cores. No other emoji.
