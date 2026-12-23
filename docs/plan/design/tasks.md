---
status: plan
summary: "Group agents by the task they share and tell the user which task needs a decision."
date: 2026-11-09
phase: unstarted
---
# Tasks in the agent app

## The model

A **task** is one piece of work a person would name: "T5: no-op build under 5 ms", "review PR 812".
It is an object in the daemon beside sessions, kept in the same SQLite table (`objects`, kind
`task`), so it survives restarts and every client sees the same list.

| field | meaning |
|---|---|
| `id`, `title` | the title is what the sidebar shows; a decision id leads it when there is one |
| `outcome`, `check` | one line each: what done is, and what decides it |
| `state` | `running`, `needs you`, `blocked`, `done`, `failed`, `dropped` |
| `steps` | a short ordered list, each `todo`, `doing` or `done`; the agent keeps it current |
| `branch`, `pr` | where the work is, set when the agent makes them |
| `cost_usd`, `started`, `ended` | summed over the task's agents |
| `result` | one line when it ends: what the check printed, or what blocks it |

Every session has exactly one task (including sessions opened by a person):

- a spawn that names a task joins it;
- a spawn from an agent with no `task` joins the parent's;
- a session a person opens with no task gets a new one, titled from its first message.

So no agent is ever without a task, and nothing an agent already does breaks.

`state` is derived where it can be, set where it cannot. `needs you` is derived: some agent of the
task is waiting on a permission prompt, a question, or has ended its turn with the task not done.
`running` is derived: some agent is busy. `done`, `failed`, `blocked` and `dropped` are set, by
the agent (`task.finish({state, result})`) or by a person.

## What agents call

Three calls on the existing socket API, beside spawn:

- `task.create({title, outcome, check})`: returns an id; used by a coordinator before it starts
  workers.
- `task.update({steps?, branch?, pr?})`: the agent's plan and where its work is. This is the
  agent's todo list, and it is the person's progress bar.
- `task.finish({state, result})`.

## The sidebar

Tasks are the top-level rows; agents are indented under their task and collapsed by default when
the task has one agent. Order: `needs you` first, then `running`, then `blocked`, then ended, each
newest first. A task row shows, in one line: a state mark, the title, the current step
(`3/7 port callers`), the time since it started, and the cost. A second, dim line shows the branch
and the pull request when there are any. Selecting a task with one agent opens that agent's chat;
with several, the agent list.

A task that enters `needs you` raises one system notification with its title and what it waits
for. An ended task stays in the list with its result until a person archives it; nothing is
archived on its own.

Nothing moves: rows appear and change in place, with no animation.
