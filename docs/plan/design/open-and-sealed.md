---
status: plan
summary: "In blaze-2027 items are public by default. Seal a type when its module must control changes to its fields."
date: 2026-12-23
phase: partial
built: [compiler/src/rust/body/sealed.zig]
---
# Open and sealed

An unsafe read might trust that `len` fits in `data`. Anyone can use the length.
Only code that keeps the two in step should set it.

```rust
struct User { name: String, age: u32 }
sealed struct Buffer { data: Vec<u8>, len: usize }
```

Anyone can build and change a `User`. Only the defining module and its descendants
can build a `Buffer` (even with `..`), assign a field, borrow it mutably or move it out.
Elsewhere, `&buf.data` and `let Buffer { len, .. } = buf` work because one borrows
and the other copies. Patterns follow the same rules as field access. An error
names methods that change the field when there are any.

Even a shared borrow can change a `Cell`, mutex or atomic. Outside the module tree,
a sealed field must pass the compiler's freeze check to be read or borrowed.
The check looks for `UnsafeCell` through nested values and stops at pointers.

In `blaze-2027`, `sealed` has special meaning only before `struct` (including tuple
structs) or `union`. Enum variants stay open. To protect some fields, group them
in a separate sealed type. `blaze sig` prints `sealed` on the type.

Items, modules, methods, constants and open fields need no `pub`. Existing `pub`
and `pub(..)` marks have no effect on declarations. A plain `use` stays local
to its scope and `pub use` re-exports the name. Rust crates see public Blaze
declarations with private sealed fields. Rust declarations keep Rust visibility
in every caller, including macro expansions.

## Today

The field checks live in `compiler/src/rust/body/sealed.zig`.
[Native verification](../../../compiler/src/rust/extensions.md) is pending.
