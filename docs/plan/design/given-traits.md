---
status: plan
summary: "Which traits follow from fields in Blaze 2027, how to withhold one and what blaze sig reports."
date: 2026-12-23
phase: partial
built: [compiler/src/rust/types/solve/given.zig, compiler/src/rust/mono/callable.zig, compiler/src/cli/sig_facts.zig]
---
# Traits given by fields

Rust asks the author to promise a trait to downstream crates. In
[Blaze 2027](edition.md) we can change a type and its users together. A field
edit can remove a trait. The compiler should then point out every use that
depended on it.

## Today

The implementation has syntax checks only. Keep written derives until the
[native tests](../../../compiler/src/rust/tests/ownership.zig) run against
the rebuilt compiler and the patched library.

The [library](../../../compiler/library.patch) chooses the operation on each
trait. A different trait with the same method shape can request the same
operation. The name of the method comes from the trait.

| Attribute | Core trait | Operation |
| --- | --- | --- |
| `#[blaze::given(duplicate)]` | Clone | Clone the active fields and rebuild the value. |
| `#[blaze::given(compare)]` | PartialEq | Compare with Self. Stop at a different variant or the first unequal field. |
| `#[blaze::given(marker)]` | Eq | Prove the field bounds and supertraits. No method body is needed. |
| `#[blaze::given(format)]` | Debug | Pass the names and active fields to the formatter's record or tuple helper. |
| `#[blaze::given(hash_fields)]` | Hash | Hash the discriminant for a choice of variants, then the fields in order. |

## Selection

The [solver](../../../compiler/src/rust/types/solve/given.zig) first tries
written impls, including explicit derives and blankets. A conditional impl
on the type keeps its conditions. An uncertain candidate delays selection.
Only a struct or enum defined in `blaze-2027` can get an automatic impl.
Sealed types and types with unsafe fields are excluded. A packed field
must be Copy before a method can borrow an aligned copy of it.

Use `#[blaze::no(Debug)]` to withhold a single automatic impl. Repeat the
attribute for a second trait. The name must match a trait with a recipe.
The opt-out leaves a written formatter in force.

Duplication also excludes linear and must_handle types, types with a written
Drop impl, and raw pointers, function pointers or UnsafeCell as fields.
Check the field after substitution, including pointers in tuples and arrays.
A field of type Rc<T> owes the trait on Rc<T>. It adds no separate bound on T.

A request checks every field of every variant. A repeated concrete goal can
close a cycle through a field once the written search has finished. The
other fields must still pass. The [method generator](../../../compiler/src/rust/mono/callable.zig)
builds only the concrete methods that callers use.

## Inspection

`blaze sig Secret` asks for the traits under the declaration's own bounds.
For example, a written Clone impl, field equality and a Debug opt-out give

    traits Clone (impl), PartialEq (fields), Eq (fields), no(Debug)

The JSON field `traits` holds the same text without the label, or null when
the line is absent. A question mark means the proof was inconclusive or
still owes a lifetime check. A particular instantiation may have more traits.

## Pending verification

- Compare clone, equality, formatted text and hash input with explicit derives
  on the same records and variants. Include a custom formatter and map lookup.
- Check the [cross-edition, resource and recursive cases](../../../compiler/src/rust/tests/sealed.zig)
  and [signature output](../../../compiler/src/cli/sig_cmd.zig).
- A failed bound at a call carries one failing field. Reporting every step
  from the outer type to that field remains open.
