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

## All of these, one of these

A type is made in two ways. Brackets hold parts that are all there. `|` stands between forms of which one is there. No
other declaration of data is needed, so `struct` and `enum` become `type`.

```
type Project(name: str, license: str = "MIT")
type Shape = Circle(radius: f64) | Rect(width: f64, height: f64) | Empty()

let p = Project(name: "blaze")
match shape {
    Circle(radius: r) => PI * r * r,
    Rect(width: w, height: h) => w * h,
    Empty() => 0.0,
}
```

- **A declaration reads like the value and like the pattern.** The parts of a type are the parameters of the call that
  makes it, so a type can become a function with that name and no caller changes.
- **`|` means the same everywhere**: in a type, in a pattern, and in the errors of a function,
  `fn open(p: Path) -> File ! NotFound | Denied`. [Error sets](/compiler/design/error-sets.md) are no feature of their own.
- **Each form is a type.** A function can take only a `Circle`. A `Circle` fits where a `Shape` is expected, and
  `Shape` where `Shape | Text(str)` is.
- **With brackets a name is declared, without them it is used.** `Empty()` is new, `Empty` must exist, so a wrong
  letter is an error and never a new form.
- **Forms are told apart by name.** A type parameter alone is no form: `T | Failed()` is refused, `Found(T) | Failed()` is
  not. So `Option<Option<T>>` keeps both levels.
- Braces hold what comes one after the other: statements in a body, declarations in `trait` and `impl`.

Still to be settled with our own 4668 enums: whether two types with the same forms are one type, where methods
on such a type live, fixed numbers for forms (`A = 1`), and the layout of a form that is used alone and in several types.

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

Resolve the expected type before choosing a constructor. An unresolved inference
variable accepts a structural record. For example, `id((x: 1))` can infer the
record type, while `id::<Point>((x: 1))` checks the fields of `Point`.
A type parameter in a generic body is fixed by its caller. In
`fn make<T>() -> T { (x: 1) }` report the mismatch between the record and
`T`. Guessing a declaration from `x` would make the error depend on imports.

A file can be such a value. `project.bl` holds the fields of one `Project`, written as in a call and without the outer brackets, and any package can read
its own settings in the same way with a type of its own. A file read like this holds literals only, so reading it runs
nothing. Private fields and fields with a stated check cannot be set in this way outside their package.

### Reading a file (planned)

Use one pure `literal::read::<Settings>(bytes)` for included bytes in a constant
and bytes obtained from a supplied directory at runtime. Parse literal tokens
only, with bounded nesting, and report the byte span and field path on failure.
Reject duplicate and unknown keys before applying declaration defaults.

The missing primitive is fallible construction by field. For example,
`try_build::<Settings>(|field| input.read(field))` would require a value of
each field's own type, enforce construction visibility and drop initialized
fields on failure. The same operation can decode a database row or migrate
a saved value. Today `fields_of` lets code project fields of an existing
value. It cannot initialize an arbitrary type with required fields.

[`Project.open`](/compiler/src/rust/package/project.zig) needs the manifest
before it discovers any packages. Build the reader and its Blaze `Project`
declaration into the compiler from a fixed, project-independent input set.
Expose the decoded fields through a generated interface so Zig has no second
schema. Bootstrap must be able to build that input set without opening the
project being read. Until then the Zig reader owns the schema.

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
