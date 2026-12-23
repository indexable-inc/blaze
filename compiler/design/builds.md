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
2. **`compile(f, for)`** that a program can call. `blaze build` becomes one call of it.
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

## Fetching native code

A lookup has two SHA-256 digests. Send the domain once per batch, then one
32-byte key per distinct local miss. Return only hits, each with its key,
a little-endian u32 length and the saved bytes before relocation. The
receiver supplies the addresses. Use the same 64 MiB limit as a local pack.
A lost reply leaves a key pending. Repeat the pending set within a fixed
retry budget, then compile locally. Silence never proves absence.

* The domain covers the format version, the transitive native compiler source
  digest (relative paths and tokens), Zig version, word width, byte order,
  build mode, test mode, target ABI, target instruction mask, unwind
  personality presence, optimization goal and optional optimization round.
  A test can also omit instructions. The encoding uses native words, so
  keep width and byte order even across hosts with the same target.
* A native key covers the optimized SSA function without its display name,
  including inlined bodies, attributes, numbered relocation targets and
  the clobber mask read at each direct call when enabled. Numbering changes
  can cost hits. Embedded machine bodies bypass this cache. Optimization
  packs instead include the layout choice and, for speed, callee attributes.
  Keep those rounds local. Sharing a compiler heap image or checkout
  metadata from the front end is outside this protocol.
* Home and output paths choose local files only. The clock, file times,
  worker count, CPU count, L1 size, host OS and host architecture have no
  separate key fields. Native feature detection still selects instructions.
  Request the same target and ISA on both sides or expect a miss. A path
  or time deliberately compiled as program data remains an input.

For x86 send all keys together. For ARM64 with at least 16 functions and
interprocedural register allocation, fetch leaves first. Restore or compile
them, freeze their masks and fetch callers together. Non-leaves keep the
full ABI mask during that pass. Small serial modules propagate masks more
deeply. Compile any unresolved later waves locally to cap the exchange at
two round trips. These counts assume an established connection, parallel
streams for split batches and no loss. The exchange is a pure interface
in ir/opt/pack.zig. No compiler job contacts a peer.

For N distinct misses in B batches the request is 32(N+B) bytes before
framing. All hits cost 36N plus the saved payload bytes, domain and
authentication. For example 10,000 keys in two batches cost 320,064
request bytes and 360,000 bytes of row headers. At 20 ms per round trip
a serial lookup takes 200 s in latency alone, versus 40 ms batched.
To measure shell, build packages/shell with --bin blaze-shell --opt build
and BLAZE_TIMES=1 against an empty native slot. Read the native-1 line,
which counts functions, distinct misses, key bytes and encoded payload
bytes separately. A kept executable bypasses the store.

Only builders whose public keys the consumer explicitly trusts for the
repository and target may attest code. A mirror may relay an attestation.
Sign the concatenation of the fixed ASCII label blaze.native.v1, domain,
function key, little-endian u32 length and SHA-256 of the entire saved row
(code, patches, frame, unwind and masks included) with Ed25519. Verify
against the requested domain and key, the local allowlist and the bounded
payload before acceptVerified or decoding. Reject revoked keys. A pack
checksum detects damage but grants no authority. Signing, transport and
trust configuration are outside the state machine.
