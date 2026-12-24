# Questions over rows

A question about one table is a chain of calls. A question that joins tables or follows a chain is a function that says whether a
row belongs to the answer. Both give a `Query`, so each continues where the other ends. Neither needs syntax of its own.

## One table: a chain

    ls("src").where(.size > 10k).sort(-.size).take(5)

It reads in the order in which it happens, and each step can be looked at alone. It stays as it is.

## Several tables, or a table that needs itself: a function

    fn reaches(from: Function, to: Function) -> bool {
        calls(from, to) || some(|mid| calls(from, to: mid) && reaches(from: mid, to))
    }

    rows(reaches).where(.to == net::connect).per(.from.package).count()

`reaches(f, g)` asks about one pair. `rows(reaches)` asks for all pairs. It is the same function, and that is the whole idea:

- **A table is a function too**: `calls(from, to)` says whether that row is there. Its parameters are its fields, so a call takes named arguments.
- **`some(|x| ...)`** says that there is a value for which it holds. It is a library function that takes a closure.
- **The same name twice means equal**, as everywhere in the language. That is the join.
- **A function may use itself.** `rows` finds the smallest set that fits, which ends because rows are only made from values that exist.
  Called as a plain function on a circle of calls it would not end, so `diverge` is in its row and the engine answers the single question too.
- `!tests(of: from)` and `size > 10k` are what they always are.
- **A function with a value** has it in the column `value`: `rows(depth).sort(.value)`. With an `Option` the rows are those that have one.
- In a program the tables that a function reads stand behind `using`, so that a call to itself does not repeat them.
- About the entities of a [world](tables.md#patterns) the question is a pattern: `world[Sailor, Does(?job)]`. A pattern has no parameter list that says which
  names are new, so there `?job` marks them, and the same hole twice is the join. `?` alone is a hole whose answer nobody needs, and adds no rows. The answers have the
  named holes as fields. The function is for what no pattern can say.
- Order does not matter to the answer. The planner chooses it from the number of rows.

### What the language needs for it

A library can already [read the typed code of a closure](/compiler/src/rust/flow/quoted-code.md) at compile time, change it and give back a program that the compiler
checks. That is how `.where` moves a condition before a file is opened. Three things are missing, and none knows about queries:

1. The code of a named function, not only of a closure. It includes calls to itself.
2. The code of a closure inside it, so that `some` can be looked into.
3. A record made of a function's parameters, so that `.from` and `.to` exist on the rows.

A body that the engine cannot follow (a loop, an assignment, an effect) is an error at `rows(...)` that points at the place.

## What is refused

Datalog's mistakes are silent: the answer is empty or far too long. A model cannot see that, so each is an error or is told.

| Mistake | What happens |
|---|---|
| A misspelled name | an unknown name, as in any function |
| A parameter that nothing limits, so any value would do | error that names it |
| Two tables that share no name, so every row meets every row | error, `cross` says that it is meant |
| A set that needs that it is itself not so (`not` in a circle) | error that shows the circle |
| A new value made in a circle (`n + 1`), which may never end | error unless a bound is written |
| A table that does not know everything | the answer says so: open is not no |

Counting, sums and order stay outside the function, in the chain. So no rule is needed for what a count means inside a circle.

## What each answer can do

- `q.why(row)`: the rows that it follows from, step by step. For "`f` can reach the network" that is the shortest path of calls.
- `q.why_not(row)`: the first condition that no row fits, for each side of `||`.
- `q.explain()`: the plan with the rows expected and met.
- `q.keep()`: stays up to date under changes, and gives what came and what went.
- `q.at(branch)`, `q.between(a, b)`: the same question about another state, or what differs.

## Why not something else

- **SQL** is what models have read most. Its order is not the order of its meaning, a join repeats every key, `null` makes a third
  truth, and following a chain needs a form that few get right. We would also carry a second set of types and functions.
- **Only chains**: one join is fine, three need names for pairs of pairs. Following a chain needs a function that gets itself.
- **A block of rules, `rows(from, to) { ... }`**: shorter by a few words, but a second meaning for a line and for a name without `let`.
- **Only functions**: worse than a chain for the most frequent question, which has one table.

## Test

The forty questions of `codex/asks` written in both forms. A question belongs to the form in which it has fewer names that exist
only for the form. All of them must type check, and a planted mistake of each kind above must be found.
