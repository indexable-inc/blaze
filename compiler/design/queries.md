# Questions over rows

Two forms, one engine. A question about one table is a chain of calls. A question that joins tables or follows a chain is a set
of patterns. Both give a `Query`, so each continues where the other ends.

## One table: a chain

    ls("src").where(.size > 10k).sort(-.size).take(5)

It reads in the order in which it happens, and each step can be looked at alone. It stays as it is.

## Several tables, or a table that needs itself: patterns

    let reaches = rows(from, to) {
        calls(from, to)
        or
        calls(from, to: mid)
        reaches(from: mid, to)
    }

    reaches.where(.to == net::connect).per(.from.package).count()

- **A line is a pattern over a table**, the same pattern that takes a record apart anywhere else. Fields have names, so
  a table can get a field without breaking a question, and nobody counts positions.
- **The same name twice means equal.** That is the whole join. No `on`, no key given twice.
- **All lines hold together; `or` starts another way** for the row to be there.
- **A set may use itself.** It then holds everything that follows, and always ends, because rows are only added from
  values that exist.
- `not tests(of: from)` says that no such row exists. A line can also be a condition: `size > 10k`.
- Order of lines means nothing. The planner chooses it from the number of rows.

This is Datalog with our records in place of positions. It is one expression and no second language: names, types,
functions and completion are those of the code around it.

## What is refused

Datalog's mistakes are silent: the answer is empty or far too long. A model cannot see that, so each is an error or is told.

| Mistake | What happens |
|---|---|
| A name written once, mostly a typing error | error with the nearest name, `_` says that it is meant |
| Two groups of lines that share no name, so every row meets every row | error, `cross` says that it is meant |
| A set that needs that it is itself not so (`not` in a circle) | error that shows the circle |
| A new value made in a circle (`n + 1`), which may never end | error unless a bound is written |
| A table that does not know everything | the answer says so: open is not no |

Counting, sums and order stay outside the braces, in the chain. So no rule is needed for what a count means inside a circle.

## What each answer can do

- `q.why(row)`: the rows that it follows from, step by step. For "`f` can reach the network" that is the shortest path of calls.
- `q.why_not(row)`: the first line that no row fits, for each way.
- `q.explain()`: the plan with the rows expected and met.
- `q.keep()`: stays up to date under changes, and gives what came and what went.
- `q.at(branch)`, `q.between(a, b)`: the same question about another state, or what differs.

## Why not something else

- **SQL** is what models have read most. Its order is not the order of its meaning, a join repeats every key, `null` makes a third
  truth, and following a chain needs a form that few get right. We would also carry a second set of types and functions.
- **Only chains**: one join is fine, three need names for pairs of pairs. Following a chain needs a function that gets itself.
- **Only patterns**: worse than a chain for the most frequent question, which has one table.

## Test

The [forty questions](/compiler/design/questions.md) written in both forms. A question belongs to the form in which it has fewer names that exist
only for the form. All of them must type check, and a planted mistake of each kind above must be found.
