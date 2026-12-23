---
status: plan
phase: unstarted
summary: "Structural records with named arguments and defaults that invalidate only callers that omit a field."
date: 2026-11-10
---
# Records and named arguments

Let a function take `opts: { create: bool = false, mode: u32 = 0o644 }`.
A caller writes `open(p, { create: true })` or `open(p, { .. })` for all defaults.

## Syntax

Use `{ path: PathBuf, size: u64 }` for a type, `{ path: p, size }` for a value
and `{ path, size: n }` for a pattern. A pattern without `..` names every field.

In an expression, recognize a record by a name followed by a single colon or comma,
or by `{ .. }`. Thus `{ a }` stays a block, `{ a, }` is a record, and `{ ..base }`
stays a range in a block. A required block always wins. In a generic argument,
require the name and colon. Use the edition of the opening brace, including in macros.

## Identity

Sort names by byte for type identity and tuple layout. Match the field types in
that order across crates. Defaults do not affect identity. Reject duplicate fields,
foreign ABI parameters and returns, and inherent impls. Use tuple orphan rules.
Allow an open row `{ name: &str, ..R }` only when `R` lacks the explicit fields.

Evaluate values in written order, then the base in `{ size: 0, ..old }`. Require
an expected type for updates and omitted defaults. Never infer a record from field
access alone.

## Defaults and named arguments

Allow constant defaults on parameters, aliases and struct fields. Fill omissions
in declaration order after the supplied arguments. Name the first missing required
field. Record a dependency on each default only at calls that omit that field.

Take a method's defaults from the trait declaration, including through a trait
object. Reject defaults repeated on an impl. Require all fields when a function
pointer or closure leaves the declaration unknown.
