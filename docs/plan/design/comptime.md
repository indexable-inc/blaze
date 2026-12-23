---
status: plan
summary: "Extend reflection to filtered fields, construction, function identity and constant calls."
date: 2026-11-09
phase: partial
built: [compiler/src/rust/tests/comptime.zig]
---
# Compile-time reflection

## Today

See `compiler/src/rust/tests/comptime.zig`.

Extend [member iteration](../../../compiler/src/rust/tests/comptime.zig)
to filtered domains, construction and explicitly numbered variants.
Keep the language rules independent of the library that uses them.

## The solver: field-binder clauses

Represent each filter as a chain of required or excluded marker traits.
Resolve every marker as a path so a typo cannot silently include a field.
The solver and loop expansion must use the same domain. A field bound
applies only to members of that domain, never the container. Report a
failed bound at the call with the field name and type.

Build a struct with a generic producer that returns each requested
field's type. A single closure cannot express the different return types.
On failure destroy only fields already built, in the required order.
For an enum, distinguish the token naming a variant from a view into a
value. Compare the declared discriminant at its actual width.

## Function reflection

Accept a borrowed function item or closure, including a non-Copy one.
Expose its name, path, inputs, output and const and unsafe qualifiers.
Compute identity during constant evaluation so callers record reads of
every body that determines it. An unresolved dynamic call or a cycle
through another function's identity must name the obstruction.

## Evaluation

For calls through a function pointer or trait object in a constant,
check the selected target when reached. Report the actual non-const
target. Preserve the static restrictions of frozen Rust editions.

Give each `const static { .. }` block its own evaluation. Let it run
ordinary functions and allocate privately. Only shared, frozen data
reachable from the result can escape. Reject foreign calls, observable
pointer addresses including addresses read through memory as integers,
and mutable references into that heap. Bound steps, depth and live bytes.
Keep those permissions local to the block.
