# A type from a constant value

A [query](/packages/sql/sql.md) needs a parameter type and a row type computed from
the schema and statement. The same primitive can describe a configuration from a
sample or a register layout from a device specification.

## Form

In Blaze editions a constant block in type position asks for a description.
The expression has the ordinary constant evaluator and the names in scope.

```rust
use blaze_reflect::{FieldDesc, TypeDesc};

const ROW: TypeDesc = TypeDesc::Record(&[
    FieldDesc { name: "name", ty: TypeDesc::of::<String>() },
    FieldDesc { name: "age", ty: TypeDesc::of::<i64>() },
]);
type Row = const { ROW };
fn load(text: str) -> const { ROW } { todo!() }
```

A type alias adds no identity. Wrap the result in `data Person(const { ROW })`
to give it a name and methods. Existing types, including instantiated containers,
are named directly with `TypeDesc::of::<T>()`. Put a borrow around the block
to use a lifetime in scope, for example `&'p const { ROW }`.

## Identity and limits

Use a single associated type over a constant argument. Equal descriptions
with equal arguments must produce the same type across crates. A record
takes its identity from its field names and types. Leave the projection
unresolved while an input still depends on a generic or inference variable.

Bound evaluation by the ordinary constant step limit and the description
walk by the evaluator's value tree limit. Report cycles naming both the
constant and the type. Reject duplicate names, invalid field projections
and out-of-range arguments at the offending path, for example
`Record[2].name: duplicate field age`.

For SQL, map each column to a field of the table argument. Preserve its Rust
type and borrow input parameters for the call's lifetime. Report a query
error at the use with the checker's message.

## Implementation status

The parser, anonymous constant query and evaluator are wired together.
The [reflection package](/packages/reflect/src/lib.rs) defines the description.
An existing type uses the evaluator's reflection identity. A record uses the
same byte-sorted labels and tuple elements as a [written record](records.md).
The checker handles named access, complete literals and complete patterns.
Session type text and graph rows include labels. A producer can return
`TypeDesc::Error(message)`. The tree walk checks cycles, depth and steps.

[Examples](/compiler/src/rust/tests/comptime.zig) cover a small line format,
cross-crate use, type arguments and methods. [Reuse tests](/compiler/src/rust/tests/reuse.zig)
edit an included file and the describing function separately. These examples
have not been run. Generic normalization and reuse in particular need verification.

Open work includes preserving lifetimes inside reflected identities, field
projections, dynamic list and option construction, returning a general
`Result`, and full paths for nested failures and cycles. Anonymous enums
have no structural representation. Record updates, defaults and partial
patterns remain open.

The [JSON inference code](/packages/json/src/shape.rs) accepts an allocator and
a builder. To make `type Config = const { json::shape(include_str!("config.json")) };`
work, a constant function needs an allocator and a way to freeze the reachable
result, for example turning a locally built vector of fields into the shared
slice in `TypeDesc::Record`. Parsing the result also needs a generic producer
that constructs a record from its reflected fields.
