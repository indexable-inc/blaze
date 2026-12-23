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

## The place gives the type

Where a struct is expected, `{ name: "blaze" }` is that struct. Omitted fields take their defaults and the first
missing one without a default is an error that names it. The type is expected from an annotation, a parameter, a field,
a return type or an element of a list. Without an expected type the value is a plain record.

```
let p: Project = { name: "blaze", uses: { cef: "156.3.0" } }
serve({ port: 443 })
```

A file can be such a value. `project.bl` is one expression whose expected type is `Project`, and any package can read
its own settings in the same way with a type of its own. A file read like this holds literals only, so reading it runs
nothing. Private fields and fields with a stated check cannot be set in this way outside their package.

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
