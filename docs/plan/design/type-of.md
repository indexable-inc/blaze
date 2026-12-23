---
status: plan
summary: "Compute a type from a constant description and report errors at the path that failed."
date: 2026-11-13
phase: unstarted
---
# `type_of!`: a type from a const value

A [query](sql.md) needs a parameter type and a row type computed from the
schema and the statement. Let any constant expression describe a type.

## The form

```rust
#![feature(blaze_comptime)]
use core::reflect::{type_of, FieldDesc, Prim, TypeDesc};
const ROW: TypeDesc = TypeDesc::Record(&[
    FieldDesc { name: "name", ty: TypeDesc::Arg(0) },
    FieldDesc { name: "age", ty: TypeDesc::Prim(Prim::I64) },
]);
type Row = type_of!(ROW; String);             // Record<"age,name", (i64, String)>
fn bind<'p>(p: type_of!('p, PARAMS; Person)) { .. }
```

## Identity and limits

Use a single associated type over a constant argument. Equal descriptions
with equal arguments must produce the same type across crates. A record
takes its identity from its field names and types. Leave the projection
unresolved while an input still depends on a generic or inference variable.

Bound evaluation by the ordinary constant step limit and the description
walk by the evaluator's value tree limit. Report cycles naming both the
constant and the type. Reject duplicate names, invalid field projections
and out-of-range arguments at the offending path, for example
`Record[2].ty: Arg(3) past 2 types`.

For SQL, map each column to a field of the table argument. Preserve its Rust
type and borrow input parameters for the call's lifetime. Report a query
error at the use with the checker's message.
