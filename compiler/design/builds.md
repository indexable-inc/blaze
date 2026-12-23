# A program is a value

Everything we run is written in Blaze and lives in one repository. So there is nothing to package: no recipe, no
build language, no installed version. `packages/` is our nixpkgs.

```
let shell = compile(shell::main, for: here)
let site = site::pages(content)
machine(programs: [shell, bgit::main, search::main], services: [site.serve(on: 443)]).switch(using fs)
```

`compile` takes a function and answers a `Program`. A package is only a place where names live.

## The unit is a function

A recipe takes a folder and gives a folder, so a change to one line builds the folder again and all that stands above
it. Blaze keeps machine code for each function under the digest of its body, what it calls into, the target and the
compiler. A change makes only the functions whose digest changed. That store exists on one machine
(`compiler/src/codegen/native_store.zig`). A folder appears only at the edges: source comes in, an image for a
machine without Blaze goes out.

## One way to work on code

`grad`, `compile`, `optimize` and `vectorize` all take a function. The first gives a function back, the second gives
machine code. They must share one form of the code:

- **Not text or a syntax tree.** Types, calls and effects are not resolved there, so each tool does that again and wrong.
- **Not a form of their own.** Today there are three: the compiler's SSA, `PureIr` in `autodiff` and `ComputeGraph` in
  `gpu-emit`. Each knows a part of the language, and `grad` of a function with a struct or a loop needs a translation first.
- **The compiler's checked form**, as a value: `code(f)` can be read, asked and rewritten. What a rewrite gives back is
  checked again before it can run, so a wrong library is an error and never unsafe code.

```
fn grad(f: fn(f64) -> f64) -> fn(f64) -> f64     // a library, over code(f)
fn compile(f: fn(), for: Target) -> Program      // the compiler, over the same
```

The caller sees functions with types. Only the author of a transform sees `code`.

A build is then two things: transforms of code, and ordinary pure functions whose answers are kept, such as the pages of
a site. Both are kept under the digest of the code and the inputs.

## Compile through a session

A program gets a byte stream to a `blaze session` process. The process owns source access, the native store and
the sandbox. The caller supplies the stream and the file writer. Linking, measuring functions before relocation
and comparing the resulting records need no I/O.

```
let p = session.compile(example::start, for: "aarch64-unknown-linux-gnu")?;
```

Pass a public library function with no parameters, type arguments or return value. Its portable reference
is the fully qualified definition path and the lowercase BLAKE3 digest of the compiler's spelling of the
item tokens, including the body. The client gets the path from the function item type and the digest from
`blaze_function_digest::<F>()`. A pointer or closure lacks this identity. It says how the item is written, not what it
does: that is its [`CodeDigest`](outside.md#the-name-of-code).

The session looks up the package in its project and resolves each public path segment in the target build.
It checks the signature and digest before using the function as the entry, without generating any files.
A changed definition requires a fresh reference. Callees are resolved in the target project and can change
independently. The linked program has its own digest.

Use an idle stream. `Compile` returns `Compiled` or `Problem` rows
with checked edits, then `Ended`, on cell zero. Compare the linked bytes by digest and function rows by name
and digest. `touches` describes possible effects. Only the session's explicit grants apply to `p.run(mut session)`.
Read its output through `next_event`. `p.write(mut session, mut sink)` passes the bytes to a caller's file sink.
A session keeps up to 256 MiB of distinct images until it closes.

## Every program is already there

The index of `packages/` is the one declaration of what exists. Nobody installs or lists anything. A public function of
a package is a command of our shell under the name that code uses, `bgit::status()`, and a package may name one function
that its bare name means. The shell finds it in the index, takes its code from the store or compiles it on first use, and
passes values and not text. A name costs nothing until it is used, so thousands of packages do not slow the start.

A shell that is not ours needs a file on its path. `machine` writes one small launcher for each package that has a main
function. It is made from the index and never by hand.

## One format for what is stored

Data at rest has one form: records with columns, compressed so that one value can be read in place
(`packages/format-core`, `packages/columns`). A store's index, the file list of an image, a table of `db`, a trace and a
recording are all such records. A codec for a whole block, zstd, is only for sending and for cold parts.

A new format needs a reader outside Blaze that asks for it: tar, zip, Parquet, Arrow. `archive` and `column-codec` do what
these two do, and `frame` works on columns of its own. They become one. The compiler's own files under
`compiler/src/store/` move last, since they must open without Blaze code.

## What is missing, in order

1. **`code(f)`**: the checked form as a value, with its check on the way back. `autodiff` moves to it first and `PureIr` goes.
2. Carry concrete type arguments in portable references to generic functions.
3. **The function store between machines**: fetch by digest, with a signature of who made it. No machine compiles what
   another one has.
4. **`store`**: data and images named by their content, in the one format, with roots, and collection of what no root reaches.
5. **`machine`**: programs, files, services and settings as one value. It shows what a switch would change, switches in
   one step and keeps the last ones to go back to.
6. **Images**: a machine as a disk or container image.

## What comes from outside

The kernel, firmware, drivers and Apple's frameworks. They are inputs with a digest or, on a Mac, a version that the
machine states. Zig builds the compiler until Blaze can.

## Questions a session can ask

`why(program)`, `what_changed(a, b)`, `who_needs(f)`, `size(program)` by function. They are rows, since programs,
functions and machines are values.
