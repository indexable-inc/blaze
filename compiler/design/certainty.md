# Certainty is what is scarce

Think of a writer far better than any person, and many of it. Writing code costs it nothing. It forgets nothing it has read, and it
needs no help with style. What stays scarce for it?

| It cares about | So the language |
|---|---|
| **Knowing that something is true**, without running it again and without trusting who wrote it | says of each statement how it is known |
| **No wall** between what it can show and what it may write | turns each refusal into a statement to show |
| **The machine**, all of it | takes a better version of a function from anybody who shows that it does the same |
| **Trying things** by the thousand | makes a branch, a run and a rerun nearly free, and every run repeatable |
| **Few rules without exceptions**, because it reasons from them | is a small core, and everything else is a library that anybody could have written |
| **Unfinished work** as a normal state | checks, runs and answers questions around a hole |
| **Meaning, not text** | stores definitions with an identity. Text is one view |
| **What it costs**: steps, memory, energy | counts them in the types of claims |

It does not care about shorter words, warnings about style, or defaults that guess.

## How a statement is known

| State | Means | May the optimizer use it? |
|---|---|---|
| `proved` | follows from the definitions, checked by a small checker | yes |
| `tried N` | no counterexample among N inputs, named with their seed | no |
| `assumed` | somebody wrote it down, with a reason | yes, and it is on the list |
| `open` | nobody knows yet | no |
| `false` | here is the smallest input that breaks it | the build stops |

A state belongs to a definition and all that it rests on. It changes when one of them does, and at no other time.
`blaze trust NAME` answers the one question that matters before code is used: **what must I believe for this to be right?**
The answer is a list: each `assumed` beneath it, the version of the checker, the model of the machine.

## A refusal is a statement to show

The compiler never says only "no". It says what it would need:

```
bytes[i + 4]      needs  i + 4 < bytes.len()      known  i < bytes.len()
```

There are three ways on: change the code, show the statement, or assume it.

```
show i + 4 < bytes.len() by header_fits(bytes, i)
assume aligned(p, 16) because "the allocator rounds up to a page"
```

`unsafe` is then no kind of code. It is an assumption that nobody has shown yet, about one named statement. Each one can be replaced by a
proof later, and no caller notices.

## What to mark

Mark what a reader could get wrong **without being told**. Leave out what the compiler reports when somebody gets it wrong.

A parameter answers two questions: is there a value before the call, and is there one after it?

| | Same value after | New value after | None after |
|---|---|---|---|
| **Value before** | `x: T` | `mut x: T` | `move x: T` |
| **None before** | | `out x: T` | |

The signature always says which. At the call:

- `f(mut x)` is marked. Whoever misses that `x` changed goes on with a wrong value, and nothing reports it.
- `f(x)` is enough when `f` takes `x` for good. Whoever misses it and uses `x` again gets an error with the place.

There is no `uniq`: `mut` already means that nobody else looks. A value that is shared and still changes has a type that says so.
A reference is a value that is stored or returned, never a way to pass something.

This also makes proofs short. `mut x: T` is a function from the old value to the new one, written in place, so a statement about it
needs no memory, no addresses and no question about who else might point there.

## A better version of a function

```
fn sum(xs: [u64]) -> u64 { xs.fold(0, wrapping_add) }

faster sum on avx512 as sum_wide by same_sum
```

The first is what it means. The second is how, on one machine, with a proof that both give the same for every input. The optimizer picks by
measured cost. So the best known code for a task is a package and not a change to the compiler, and whoever finds it does not have to be trusted.

## The core

Every form of the language reduces to a small core, and the core has one definition that runs. A form that needs a rule of its own there
has to earn it. The definition is the judge: the compiler, the optimizer and each `faster` agree with it or are wrong.
