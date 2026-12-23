---
status: plan
summary: "Check SQL against reflected table types and compose typed fragments without interpolating user data."
date: 2026-11-13
phase: partial
built: [packages/sql, packages/sqlite, packages/pg]
---
# blaze-sql: typed SQL

## Today

See `packages/sql` and `packages/sqlite` and `packages/pg`.

The [checker](../../../packages/sql/src/lib.rs) and drivers for
[SQLite](../../../packages/sqlite) and [Postgres](../../../packages/pg)
need a typed interface. Derive parameters and results with [types from
constants](type-of.md) so a build needs no live database.

```rust
struct Person { id: PersonId, name: String, age: i64, city: Option<String> }
const APP: Schema = schema_of::<(Person, Order)>();          // by reflection, no macro

let db: Db<APP> = Db::open(sqlite::at(dir, "app.db"), cx)?;   // refuses a file whose schema differs
let rows = db.query::<"select name, age from person where age > $min_age and city is $city">(
    { min_age: 18, city }, cx)?;
// rows yields { name: String, age: i64 }; the parameters are { min_age: i64, city: Option<&str> }
let ages = table.col(field_of!(Person, age));                 // Col<i64>, no string, no check
```

- **A query is a const generic string.** Its row type and its parameter record are computed from
  the text and the schema at compile time. A wrong column, a type mismatch, a missing, extra or
  misnamed parameter is a compile error at the call, naming the thing.

Bind values separately. A repeated name binds once. Reject parameters inside
quoted literals, with a fix such as `'%' || {q} || '%'`. Keep the column's
Rust type through each bind, including newtypes. Compare the engine's
description on first prepare and report the column or parameter on mismatch.

## Composition

- **Fragment kinds**: a relation (`Query<Row>`, usable after `from` or `join`), a condition
  (`Cond<Scope>`), an ordering (`Order<Scope>`), a column or expression of one type
  (`Expr<Scope, T>`). A fragment is checked where it is written, against the scope it names,
  and spliced as a tree with its captures; no fragment is ever text.
- **The rule for what may vary at run time**: anything that leaves the row type alone. Which of
  several fragments of one type fills a hole is a run-time value; each alternative is a constant
  checked at compile time, so the texts a program can send are a finite set known when it is
  built. A choice that changes the row type (grouping by different columns of different types)
  is two queries of two types, in this design or any typed one.
- **Cost**: a query whose fragments are all fixed keeps its static statement id. One with a
  run-time choice finds its prepared statement by hashing the ids of the fragments chosen.

Memoize a query check by its text and the descriptions of only the tables
it reads. An unrelated schema edit should leave that result usable.
