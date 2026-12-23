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

<<<<<<< HEAD
Decided for Blaze, after a trial on our own code. Use one word, `type`. Parentheses take all the parts. Braces declare
a closed choice. Keep `=` for an alias, so adding a method never changes type identity.
||||||| 6d96aedf51
A struct is a record with a name of its own. It is declared, made and taken apart in one form:
=======
A type is made in two ways. Brackets hold parts that are all there. `|` stands between forms of which one is there. No
other declaration of data is needed, so `struct` and `enum` become `type`.
>>>>>>> origin/main

```
type Project(name: str, license: str = "MIT")
<<<<<<< HEAD
type Shape { Circle(radius: f64) | Rect(width: f64, height: f64) | Empty }
type Draw = Shape | Text
||||||| 6d96aedf51
struct Project(name: str, license: str = "MIT")
=======
type Shape = Circle(radius: f64) | Rect(width: f64, height: f64) | Empty()
>>>>>>> origin/main

let p = Project(name: "blaze")
<<<<<<< HEAD
let s: Shape = Shape::Circle(radius: 3.0)
match s {
    Circle(radius: r) => PI * r * r,
    Rect(width: w, height: h) => w * h,
    Empty => 0.0,
||||||| 6d96aedf51
let Project(name: n, ..) = p

enum Shape { Circle(radius: f64), Rect(width: f64, height: f64), Empty }
=======
match shape {
    Circle(radius: r) => PI * r * r,
    Rect(width: w, height: h) => w * h,
    Empty() => 0.0,
>>>>>>> origin/main
}
```

<<<<<<< HEAD
- **Scope.** An arm declares a type under its owner. `Empty` also declares
  its unit value. `use Text` admits an existing type. Outside the braces every
  name must resolve. Keep imports and `Self::Empty`. Allow short names with
  one expected owner, otherwise suggest qualified paths. Requiring `()` to
  declare an empty arm was wrong. It taxes the common case and omitting it
  can silently select another type.
- **Identity.** Two choices with identical arms are distinct. Methods and trait
  impls belong to their declared receiver (Shape or Shape::Circle), with no
  inheritance. Flatten plain unions, sort by stable definition identity and
  arguments, remove repeats. Aliases of that set are one type with tuple orphan
  rules and no inherent impls. [Errors](error-sets.md) use `Result<T, A | B>`.
- **Ownership.** Inject by move or ordinary copy, remapping tags. Widen a plain
  subset by value. Shape stays one member of Draw, preserving its destructor.
  Never cast `&Circle` to `&Shape`. Borrow a constructed Shape or accept
  `&Circle | &Rect`. A match can lend its active payload mutably while the
  tag is frozen. Widening `&mut Circle` would permit writing a rectangle.
- **Inference.** Check both branches against an expected type. Otherwise ignore
  divergence, keep equal types and join distinct forms of one owner at that
  owner (Circle and Rect give Shape). Else infer their plain union. Never
  search for a containing type. Ask for missing owner arguments if unconstrained.
- **Coverage.** Substitute arguments and check each constructor's fields
  recursively. Guards add no coverage. `Either<T,T>` still needs Left and
  Right. Report a witness like `Right(_)`. Reject bare parameters in unions
  and distinct members that could unify (`Box<T> | Box<u8>`). Use named arms
  so substitution cannot erase a case.
- **Layout.** A form alone has only its fields. Each choice independently uses
  a spare payload bit pattern (niche) if possible, else a tag and aligned payload.
  Logical numbers start at zero and continue after each explicit constant.
  Parenthesize bitwise OR there. Reject repeats and overflow. Honor `repr`
  width, sign and ABI even for one arm. Check emitted code against hand-written
  tag remapping and require one word for a non-null pointer or empty arm
  without fixed layout.

Take scoped cases from [Scala](https://docs.scala-lang.org/scala3/reference/enums/enums.html),
precise parameter types from [Rust's proposal](https://github.com/rust-lang/rfcs/pull/2593)
and explicit tags from [Zig](https://ziglang.org/documentation/master/#Tagged-union).
Use [Scala-style unions](https://docs.scala-lang.org/scala3/reference/new-types/union-types.html)
for composition. Prefer the closed cases of ordinary OCaml variants to
[open rows](https://ocaml.org/manual/5.3/polyvariant.html) for exhaustive upgrades.
The constructor supplies the discriminant for
[TypeScript-style narrowing](https://www.typescriptlang.org/docs/handbook/2/narrowing.html#discriminated-unions).

### Upgrade by resolved definition

1. Rewrite structs as products (`struct S;` and its uses become `type S()` and
   `S()`). In enums replace separators with `|`, keep unit names and empty
   choices (`type Void {}`). Change named fields to parentheses throughout.
   Preserve order, bounds, visibility, attributes and paths. Edit generators
   and macros at source. Leave Rust alone.
2. Insert the old expected type wherever rechecking changes inference or impl
   selection, including generic calls and unannotated bindings.
3. Try `use Text` for `Text(Text)` only when the resolved member is unique.
   Rewrite `E::Text(x)` to `x` expected as E and its pattern to `x: Text`.
   Keep wrappers if layout, derived behavior or callers change. With all arms
   eligible and no identity or impl to preserve, emit a plain union as in
   `type Walked = Started | Grown`. Keep syntax's Adt owner for its Display impl.

### Trial on packages

Token scan of tracked `.bl` files before expansion. Of 4,668 line hits, nine
were in comments or strings. The 4,659 declarations include 34 macro inputs
and 100 empty enums. The 24,886 forms split into 14,109 empty, 4,585 single
positional, 469 multiple positional and 5,723 named (2,050 with one field).
Of 11,325 structs, 544 were unit, 1,308 positional and 9,473 braced.
548 had no fields and 2,494 had one. Rust outside test data added 10 enums
and 23 structs.

- 988 explicit tags in 128 enums. 134 enums had `repr`, 91 had both.
  781 structs had `repr`.
- 14,434 `Self::` paths. 9,246 matched a form name in an impl for a same-file
  enum. Free names collide in 359 files (1,607 file/name pairs, 3,573 arms).
- 284 literal `X(X)` arms in 141 enums, 22 entirely so. Including qualified
  and generic names gives 579 in 222, 53 entirely so. These are candidates.
- 670 enum names appeared as the second argument of `Result` in their file,
  313 had an Error impl there, 715 met either test. Matching Result across
  the package gives 758. Name matches miss aliases and can conflate scopes.

Hand rewrites, old and new lexical tokens from the keyword through the last
brace. Count words and punctuation separately except `::`. Omit unchanged
prefixes from counts. Rows give package and file stem. The original proposal
with `=` and mandatory `()` took 443 against 441, worst for HeadingLevel
(18 to 28). The version below takes 409. Twenty saved tokens are trailing
commas. The other twelve come from six wrappers. No use sites counted.

```text
30 29  lir/builder           type AsmPiece<'a> { Text(&'a str) | Operand(index: u32, modifier: Option<char>) }
20 19  lir/coroutine_machine type Path<'a> { Step(&'a [u32]) | Cancel }
14 11  lir/coroutine         type Saved { Slot(SlotId) | use Value }
19 18  syntax/util           type Either<L,R> { Left(L) | Right(R) }
19 12  syntax/ast/generated/nodes type Adt { use Enum | use Struct | use Union }

33 32  actors/lib            type ReplyError { AlreadyCompleted(corr_id: u64) | CorrelationMismatch(expected: u64, got: u64) | CallerMismatch(expected: ActorId, got: ActorId) }
17 16  autodiff/lib          type TransformError<E> { Transform(E) | Verify(PureIrError) }
41 38  base64/lib            type DecodeError { NotASymbol(at: usize, byte: u8) | Length(len: usize) | Padding(at: usize) | TrailingBits(at: usize) | use OutputTooSmall }
29 28  bfind/schema          type LocalErr<'a,A: Allocator> { Shape(ShapeError<A>) | Schema(SchemaError<'a>) }
21 18  core/handler          type DriverHandlerError { use LeakedHandles | TableFull(HandleError) | Stalled(tag: Tag) }

21 20  cad-out/stl_read      type State { BeforeSolid | InSolid | InFacet | InLoop(got: u8) | AfterLoop | Done }
22 21  comptime/guest        type GuestState { Ready | Waiting(on: CallKind) | Answered(on: CallKind) | Ended }
26 25  comptime/guest        type Phase { Ready | Queued(Option<Expected>) | Waiting(Expected) | Answered(CallKind) | Ended }
22 21  core/handle           type SlotState<V> { Live(owner: TaskId, value: V) | Vacant | Retired }
35 34  db/pager              type TxState<A: Allocator> { Idle | Active | RollbackOnly(DbError) | Publishing(PreparedPagerCommit<A>) | Published(txg: u64) | ReopenRequired }

18 17  commonmark/lib        type HeadingLevel { H1 = 1 | H2 | H3 | H4 | H5 | H6 }
12 11  core/interrupt        #[repr(u8)] type SignalMode { Command = COMMAND_MODE | ForegroundChild = FOREGROUND_MODE }
12 11  harness/tests         #[repr(i8)] type SignedTag { Low = i8::MIN | Next }
10  9  harness/tests         #[repr(u64)] type WideTag { High = u64::MAX }
20 19  hw/lib                #[repr(u8)] type NvmeOpcode { Flush = 0x00 | Write = 0x01 | Read = 0x02 | DatasetMgmtTrim = 0x09 }
```
||||||| 6d96aedf51
- The declaration reads like the parameters of a function, since making the value is a call. So a struct can later
  become a function with that name, or the other way round, and no caller changes.
- There are no longer two kinds, one with names and one without. `struct Meters(f64)` is the same form with one element
  that has no name.
- Braces hold what comes one after the other: statements in a body, declarations in `enum`, `trait` and `impl`.
=======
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
>>>>>>> origin/main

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
