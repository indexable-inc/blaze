# C in Blaze

## Today

The proposed call is `let posix = c.import("unistd.h", "sys/socket.h", for: target)`.
It needs a compile-time function returning a namespace with type members.
A schema reader could similarly return `events.Message` and `events.decode`.

Use `Request::from_headers` to pass ordered header paths directly to the
[import function](src/import.bl). It drives a declaration provider and
returns a record. `members()` exposes typed rows without rendering source.
The old macro grammar is a request parser. Neither form is wired into name
resolution. [Aro](src/front/aro/mod.bl) preprocesses includes, tracks packing
and parses syntax. It still needs to resolve typedefs, compute target record
and bitfield layouts, bind symbol attributes and lower prototypes and
constant macros into the [declaration model](src/model.bl). The model
provider used in tests starts with those answers.

Supply the target header tree by digest and set the macOS deployment version
on the target when applicable. Both affect the request key before probing
includes. Selecting a target never grants filesystem or network access.
Keep Clang outside the compiler for comparisons on the same inputs.

## The toolchain side

Ship a helper linked to Clang. A command running on the host filesystem
cannot tell us every failed include lookup, and adding a header that was
missing can change the build.

Pin the helper, resource headers, runtime and target libraries together.
Include the SDK digest, target and deployment version in every job key.
Request consent before using a platform SDK that requires it. Report a
missing toolchain by name. Never search the host PATH.

Start the helper in confinement with only its protocol channel. Require
confirmation of confinement before sending a job. Use a virtual filesystem
backed by [granted roots](/packages/roots/src/lib.bl). Clear the
environment and disable implicit config files. Report a path outside the
mounts at the requesting import.

Serve status, open and directory requests over a bounded, versioned wire
protocol. Record misses and directory listings alongside successful reads.
Return diagnostics with guest paths and byte offsets. Reject unexpected
outputs. Keep the object in memory and import its sections, symbols and
relocations into code records.

## Import and compile

Import declarations during checking. Check edited workspace C sources per
translation unit. Compile dependency objects only when reached. Interpret
a build script's compiler or archiver request as a unit with explicit
inputs and reject unknown flags by name.

Use the target layout for records and bitfields. Report every declaration
without a faithful translation. Compile static inline bodies in C. Wrap a
function-like macro only when the import supplies types and evaluating each
argument exactly once preserves its meaning.

## C++

Start with functions and types that cross the ABI directly. For nontrivial
objects, keep construction, moves and destruction in C++ thunks and expose
ownership explicitly. Catch exceptions at the boundary or require a
nonthrowing declaration. Instantiate templates on the C++ side.

Compare layouts and calls against C probes on real headers, including
packed fields, callbacks, static inline functions and macros. Repeat with
a formerly missing header present and with an undeclared read.
