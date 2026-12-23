# A program is functions that anyone can call

## Local library calls

A public function at a library root needs no attribute. Give the directory
or a name under `packages/`, followed by a dot and the function name.

```sh
blaze run ./packages/live-game/rules.replay --frames 3 --seed 42 --script a.d
blaze run report.demo --caps plain --width 100 --bg dark
blaze eval --session game 'call ./packages/live-game/rules.replay 3 42 a.d'
```

The session form is also a REPL cell. Use quotes around a word with spaces.
A call runs as a separate confined program. The existing program entry remains
available with `blaze run DIR`.

[The compiler](/compiler/src/cli/call.zig) looks up the signature and reflects the
parameter names, types and record fields. It builds a small start with a path
dependency on the library. Argument values travel in argv and do not change
the generated source. The [shared reader](/packages/session/src/arguments.bl) checks
for text readers before decoding data. Implement `FromStr` to give a type
its own spelling, for example `3d` for an interval. Borrowed text can use
`&str`. A whole-type reader takes precedence over reading fields.

For `fn total(pair: Pair, scale: u32)` where `Pair` has public fields
`x: u32` and `y: u32 = 4`, these calls have the same arguments.

```sh
blaze run numbers.total --x 2 --scale 3
blaze run numbers.total --pair.x 2 --pair.y 4 --scale 3
blaze run numbers.total '{x: 2, y: 4}' 3
```

Only declared field defaults fill missing data. A missing reader names the
type and directs the caller to use code. Unknown functions suggest names.
The [shell view](/packages/view/src/call.bl) writes a bounded session sample
as one JSON line. A value exits with 0, a returned Err with 1, and argument or
grant refusal with 2.

A Unix session supplies an empty, unlinked file on the child’s input descriptor.
A read sees EOF. The [entry](/compiler/src/cli/arguments.bl) writes the type
name, a zero byte and one sample through a duplicate of this descriptor.
The session bounds the bytes and decodes only a sample. Bytes on stdout and
stderr stay output, even when they spell a valid sample.

## Checking generated code

The [source builder](/compiler/src/rust/live_source.zig) owns the edition,
manifests and function headers. The tests named `cell edition` cover the
generated file trees and live templates. Eval and calls go through package
checking. Live cells use the same in-memory check as a proposal, stopping
before code generation. The grant branch also has a syntax check.

Signature reflection supplies the concrete types. Constructing an arbitrary
record and calling a function with a heterogeneous argument list still needs
source. A general typed operation such as `apply(total, (pair, scale))`
would let the compiler check those arguments without spelling the call.

## Grants

An entry dependency identifies its capability trait and context by the
`call-grant` and `call-context` paths in `[package.metadata.blaze]`.
The entry package exports the driver’s `Cx` for the context path and the generated startup code.
The compiler asks the trait solver about each concrete parameter.
The [launcher](/packages/entry/src/launch.bl) uses the same
manifest and checked grant construction as the program entry. User types
can implement the same trait.

For a function taking a read-only directory named `source`, start a session
with `blaze repl --grant fs=ro:inputs` and enter `call analysis.count`.
One matching scope is reported and supplied. With several choices, select
one with `call analysis.count --grant source=inputs`. A session checks the
selection against the offers. Missing required grants name the grant.
The equivalent shell call is `blaze run analysis.count --grant fs=ro:inputs`.
Place grants before data. A network permission alone supplies no endpoint.

## Open

- Extend lookup beyond local library exports to nested items, binaries and
  remote packages. Generic, asynchronous and unsafe functions need a concrete
  safe entry. The generated start needs names it can access for every type.
- Support nested record literals and structural reading across dependencies.
  A general primitive for this is construction from reflected fields, including
  defaults, for example `construct::<Pair>([("x", 2)])`.
- Keep the live result in a session slot for later expressions and sampling.
  Calls currently return one sample. Pass the reader's sample budget to the
  child and keep the result available for later requests.
- Support long-running calls with handles for events and cancellation.
- Migrate the remaining flag parsers. The report demo uses explicit terminal
  settings and fixed fixtures. Scripted replay uses fixed rules because the
  interactive host needs to launch the compiler for live edits.
