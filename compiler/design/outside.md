# What a program takes from outside

A build may use a file, a library of the system or a kept answer. One rule covers all of them: **what the source names is
an input, and only that.** The compiler sees the name, records the content behind it, and does again exactly what read
it. So nobody passes a flag, writes a stub or hashes the source by hand. Where a project needs one of those three, the
fault is ours.

## Files

A package of the caller's own workspace may name any file of that workspace: `include_str!("../../assets/a.txt")`,
`#[path]`, a module that is a link. The path stands in the source, so it is the declaration and needs no second one. A
flag would have to be repeated by everybody who builds, and would be forgotten.

- Refused, with the reason: a file outside the workspace, a link that leads there, and a hidden name such as `.env` or
  `.git` at any depth. In its own folder a package may name what it likes.
- A package from a registry stays inside its own folder, because nobody of the workspace wrote its paths. One from git stays
  inside the repository that it was fetched with, because all files there come from its author and its packages share them.
- A build script, a macro crate and what they use name such a file as one plain text. They are kept by the content of all that
  they are compiled from, and that is needed before anything is expanded.
- A build script opens files while it runs, so its source does not say which. It declares them: `build-reads`. A `#[path]` in
  it gives it the source of a module and nothing to read while it runs.
- In `.bl` no path goes up. A file is named from the workspace, `asset("terrain/height.png")`, and is a typed value.

## Answers of build scripts

A script's output reaches the code only through expansion: a `cfg` that keeps an item, the text of `env!`, an included file.
After it, the text of each function says all that a check of that function needs. So a kept answer about one body depends on
the expanded function and not on what the script printed. A script that prints another hash at each edit then costs the
function that reads the hash, not the crate.

The keys, by what they find:

- A crate that is read from an image needs equal *input*. `Plan.keys` has all of it, what the script printed too.
- The verdict on a whole crate is found by `verdicts.keys`: `Plan.asked` and the crate after its macros. The key
  also names what is stored about the bodies of a crate below the program. It has what decides about the crate and is
  no text of a token:
  - the configuration, because `cfg` and `cfg_attr` leave the same tokens whatever they decide
  - the names that attributes give, as in `#[lang = env!("NAME")]`
  - what a macro says of its tokens beside their text, such as whose name one is, its place and its edition
  - the kinds of the nodes in the syntax tree, because in Blaze a blank can decide between two
  - the decoded inputs of builtin macros such as `format_args!`
  - the errors of the expansion
  - for a published crate, the names and lines of its files, for its script picks which ones it reads and can write
    some.
- Where an answer follows from where a token stands, such as a constant that reads its own line or quotes source text
  with its spaces, `verdicts.Exact` has the names and lines of the files of any other crate.
- A program that was linked before is found by `Kept.layoutKey`: the names of its files and, if it names the places of
  its calls, their lines, where each macro was called and where each of its tokens came from.
- The answers about single bodies of the program's own crates are found by `Plan.asked`, which leaves out what the script
  printed. `rust/facts.zig` then compares the definitions as they are after expansion. An answer stands while all that it
  read is equal.

The last is right only if no later stage reads the input itself. So an expanded crate has `options`, with what the later
stages may read, each value of it in `Reuse.world`, and `expansion_only`, with the rest. `ExpansionOnly.hash` puts the
configuration in the key of a verdict. A test names the few files that may read `expansion_only`: they expand, link, show
the configuration to a person, or put it in the key of a verdict. A stage that needs one more value gets it in
`Settings`, and then the key has it by itself.

What a macro decided and no token of the item says is in the facts as well: a symbol from `#[export_name = env!(..)]`,
the text of `global_asm!`, and the attribute that a `cfg_attr` gave. Of each token it is whether a macro of another crate
wrote it, because a number that is too large wraps there and is an error elsewhere, and whether a macro older than 2021
took it for a path, where a trait is an object without `dyn`. Under `--rust-version` it is also whether the crate wrote
the name of a method itself, because only then the method can be too new. The spaces of text that a message quotes count
too: a `requires`, an `ensures`, and the argument of a `code` parameter if it is a comparison, or each side of an `&&`
there that is one.

## The name of code

A project that hashes its source files wants to know whether *the code that made this answer* changed. A hash of files is
too wide, since a comment or another module changes it, and a constant is wrong. The compiler knows the exact answer:

```
const TERRAIN: CodeDigest = code_digest(terrain::generate);
```

It covers the function and all that it calls, by meaning: a comment, a new name of a local or a moved file change nothing.
`memo` takes this as the key of a kept answer, so most code never writes it. With it the last use of a script that
hashes sources is gone, which `blaze-2027` needs because it has no scripts.

[`mono/code_digest.zig`](/compiler/src/rust/mono/code_digest.zig) makes it, over the graphs of the checked bodies with
the arguments of the instance. The functions are numbered as they are reached, so functions that call each other need no
rule of their own. A constant counts by its value, a type by what it holds. A function that asks for its own digest gets
one too.

**A pointer or an object is no gap by itself.** Every function whose address is taken and every table that is made is in
the digest, so what a pointer calls is in it as well, whichever it is. Only when one can come from elsewhere is the call
refused with its place: from an argument, a mutable static, a number, a foreign function. Refusing every such call would
refuse all that formats a number.

**It is one number on every target.** The graph is read before anything of the target is put into it. Another number
means other code: a `cfg` chose another body, or a constant such as `usize::MAX / size_of::<T>()` has another value.

What it does not cover:

- What happens after a panic, and what a panic prints.
- The allocator, and the system behind the functions that the standard library calls. Their names count. A foreign
  function that another package calls is refused, since its code is in no graph.
- What a mutable static holds when the function runs, and which of the functions a pointer was set to.
- A function in memory that a union or a cast of the memory around it made. `transmute` of a number is seen.
- The version of the compiler. It is left out on purpose: a new compiler that reads the same source as the same code
  gives the same digest, so a cache lives through an update. One that has another graph for it gives another digest,
  which costs a calculation and no wrong answer. A compiler that generated wrong code before has the same digest, so
  who keeps answers over a fix of such a fault clears them.

## Libraries of the system

C code that a package brings along is compiled with it. A library of the *system* is another thing: ALSA, udev, Wayland and
OpenGL talk to a service or driver of that machine, so it has to be the machine's own. A build needs little of it: the name
that the loader looks for and the oldest version that is promised. Zig does the same for glibc.

- The tool set has a table with one row for each (`fast/system_libraries.zig`): name in `pkg-config`, file for the loader,
  oldest version, how its functions are named. `pkg-config` answers from it, and the program names the file as needed.
- A file is not enough where a library has a function twice. ALSA has 66 of them in an old and a new form, and the loader of
  glibc gives a program that says nothing the *old* one, which returns a value where the new one writes it through a
  pointer. Such a row lists the version that each name means, and the program asks for it, as a linker would.
- So a program for Linux that needs only these builds on any machine, without a development package, and the same way
  everywhere. Of the machine that builds, only C compiled against them reads the headers.
- A library without a row may come from the machine that builds, on Linux and only for a program for that same machine:
  `pkg-config` then answers from the machine's `.pc` files. The script's record holds a digest of each one that it asked
  for, so a change of one runs the script again. Such a program builds only where the library is installed, and links the
  file that the library names itself (`DT_SONAME`).
- When the library is missing where the program runs, `blaze run` and `blaze test` say so by name before the start. A built
  program gets the loader's own message.
- A row has no headers. C that includes them needs the library installed, and otherwise fails with the header and the
  library it belongs to. After an answer from the machine, the C compiler reads the machine's headers, and the script
  never does.
- A library whose name or meaning changes between systems gets no row. It is compiled along or written in Blaze.
- A program of ours that is confined needs the right to the device: `--grant audio`, with sound as an effect of its own.

`--grant audio` is the right to *play*. No program has it without a word, and none gets the microphone with it.

- macOS: the two services `com.apple.audio.audiohald` and `com.apple.audio.AudioComponentRegistrar`. Without `device-microphone`
  the system gives silence to a program that records. The program is started as its own responsible program, so no right of
  the terminal counts for it. It may ask you, under its own name, for the right to hear other programs, and has it only if you
  say yes. macOS may remember the answer for the program's path, where a later build lies too. It may also ask anew for
  folders such as Documents. A macOS that cannot start a program so refuses the grant (`GapAudioResponsibility`).
- Linux: `/etc/alsa` and `/etc/asound.conf`, and in `/dev/snd` the control device and the playing devices of each card that is
  there at the start. The filter names each request: none that reads samples or changes a volume.
- Not the socket of PulseAudio or PipeWire: such a server does more for its clients than play. So a program plays only
  where no other holds the device.
- Windows: refused (`GapAudioGrant`), because nobody has tried what else a container would get.

In the end `packages/audio` speaks to the kernel and to PipeWire itself, and needs no row.

## What a test may write

A test gets folders of its own for everything that is not source: `TMPDIR`, `HOME` and the four XDG folders for a cache,
data, settings and state. They are empty at the start and gone after it, so a cache works in a test, no test sees what
another run left, and none can touch the real ones. On macOS `NSHomeDirectory` and `~` lead to the same home. What macOS
answers for `NSTemporaryDirectory` goes by no variable: it stays the machine's, and a test may not write there.

`CARGO_TARGET_TMPDIR` is one more, for a test in a file of its own. Cargo gives it to `env!`, which is answered as the test
is compiled. So this folder cannot have a new place in each run: it is `target/blaze/tmp/NAME` in the package. It is
emptied before the run and removed after it.

The tests of a Rust package may write in their package, as with Cargo. The tests of a `blaze-2027` package only read it:
otherwise the second run is about other code than the first.

A refused write names the path, the test and what would allow it. A package whose tests must write elsewhere in the workspace says
so once in its manifest, not on each command line:

    [package.metadata.blaze]
    test-writes = ["target/fixtures"]

In `package.bl` it is `test_writes: ["target/fixtures"]`. The names are checked like those of `build-reads`, and what they
name is there already. None may be, hold or lie in what a later build goes by: a manifest, a build script, a package's
source, or what a build made. Otherwise one run of the tests decides what the next build does.
