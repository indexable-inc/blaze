# Records and named arguments

A record is a tuple with names, and the arguments of a call are a record. All three have round brackets. Braces hold
code and nothing else.

```
fn open(path: Path, create: bool = false, mode: u32 = 0o644) -> File
open(p, create: true)

let size = (width: 80, height: 24)     // the type is (width: i32, height: i32)
let (width: w, ..) = size
```

## Syntax

A name and a single colon after `(` or `,` name an element: `(a: 1)`. In a type, a value and a pattern it is the same.
`(a:, b:)` takes the variables `a` and `b`. `(a, b)` stays a tuple, `(a)` stays a grouped expression, and `()` is the
record without fields, so it is also all defaults. Elements without a name come first. No lookahead over an
expression is needed, and an edit that removes a field never turns a record into something else.

## Structs

A struct is a record with a name of its own. It is declared, made and taken apart in one form:

```
struct Project(name: str, license: str = "MIT")

let p = Project(name: "blaze")
let Project(name: n, ..) = p

enum Shape { Circle(radius: f64), Rect(width: f64, height: f64), Empty }
```

- The declaration reads like the parameters of a function, since making the value is a call. So a struct can later
  become a function with that name, or the other way round, and no caller changes.
- There are no longer two kinds, one with names and one without. `struct Meters(f64)` is the same form with one element
  that has no name.
- Braces hold what comes one after the other: statements in a body, declarations in `enum`, `trait` and `impl`.

## The form before

It was `{ a: 1 }` and `S { a: 1 }`. Braces also begin a block, so `{ a }` and `{}` meant something else,
`if x == S { a: 1 } {` needed a rule of its own, and a call had two pairs of brackets: `open(p, { create: true })`.
Those forms go. The upgrade rewrites them.

## The place gives the type

Where a struct is expected, `(name: "blaze")` is that struct. Omitted fields take their defaults and the first
missing one without a default is an error that names it. The type is expected from an annotation, a parameter, a field,
a return type or an element of a list. Without an expected type the value is a plain record.

```
let p: Project = (name: "blaze", uses: (cef: "156.3.0"))
serve(port: 443)
```

A file can be such a value. `project.bl` holds the fields of one `Project`, written as in a call and without the outer brackets, and any package can read
its own settings in the same way with a type of its own. A file read like this holds literals only, so reading it runs
nothing. Private fields and fields with a stated check cannot be set in this way outside their package.

## Identity

Sort names by byte for type identity and tuple layout. Match the field types in
that order across crates. Defaults do not affect identity. Reject duplicate fields,
foreign ABI parameters and returns, and inherent impls. Use tuple orphan rules.
Allow an open row `(name: &str, ..R)` only when `R` lacks the explicit fields.

Evaluate values in written order, then the base in `(size: 0, ..old)`. Require
an expected type for updates and omitted defaults. Never infer a record from field
access alone.

## Defaults and named arguments

Allow constant defaults on parameters, aliases and struct fields. Fill omissions
in declaration order after the supplied arguments. Name the first missing required
field. Record a dependency on each default only at calls that omit that field.

Take a method's defaults from the trait declaration, including through a trait
object. Reject defaults repeated on an impl. Require all fields when a function
pointer or closure leaves the declaration unknown.
