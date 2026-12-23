# Write a good AGENTS.md

`AGENTS.md` is what a model reads before it works in a folder. Every line costs attention in every task, also where it does not matter. So a line has to earn its place.

## What goes in

Ask two questions about each line. Could the model find this by reading the code? Would it look? If both are yes, leave it out.

What is left is short:

- **The goal**, because it decides the cases that no rule covers.
- **What must never happen**, each with the reason in a few words. "Never start `hvbox` on a Mac: the kernel panics" also covers the command that you did not think of.
- **How to check the work**: the exact commands, and how to run one test.
- **Where the code misleads**: the old pattern that new code must not copy, the folder that is going away.
- **Decisions that the code cannot show**, and the rule behind each correction, in its [most general form](/AGENTS.md#decide-without-asking).
- **A map** in a few lines, and where to read more.

## What stays out

- Layout, conventions and names that the code shows.
- Good advice that is true everywhere: "write clean code", "be thorough".
- History, plans, and the story behind a rule.
- Steps for a rare job, such as a release. Give them a page and link it.
- Capitals and "IMPORTANT". If a rule is missed, the file is too long or the rule needs a tool.

## Load it in layers

1. **The root file** holds what every task needs. Aim for one screen or two, and never more than 200 lines.
2. **A file in a folder** holds what matters only there. Start the root file with a table: the kind of work, the file to read, and what is in it. Some agents load a folder's file when they open something in it. Others read only from the root down to where they started, so the table has to send them.
3. **A page or a module header** holds the detail. The line that links it says when to read it.

Say each thing in one place. Two files that disagree are worse than none, because the model picks one of them.

## Rules that must hold

A sentence is followed nearly always. When "nearly" is not enough, use what cannot be talked past: a type, a lint, a test, a sandbox, a protected branch. Then delete the sentence, or keep it only to save the failed attempt.

## Write it so that it can be checked

| Instead of | Write |
|---|---|
| Test your changes | `blaze test DIR` for each package you changed |
| Handle errors properly | Return a typed error that names the failure |
| Keep functions pure where possible | Keep a pure state machine behind thin input and output |

Use whole, plain sentences. A rule cut down to fragments costs more to understand than it saves.

## Keep it true

- Change it in the same commit as the code that it describes.
- Add a line after the second time that something went wrong, not the first.
- When you add a line, look for one to remove.
- Now and then, take a line out and see whether anything gets worse. If not, leave it out.

Blaze's own: [the root file](/AGENTS.md), [the compiler](/compiler/AGENTS.md), [packages](/packages/AGENTS.md). Further reading: Anthropic's [best practices for Claude Code](https://code.claude.com/docs/en/best-practices) and [how instruction files load](https://code.claude.com/docs/en/memory).
