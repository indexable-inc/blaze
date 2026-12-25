# The native Blaze compiler

This directory is the `blaze` compiler: Rust and Blaze source in, signed machine code out,
with no LLVM, C toolchain or external linker. The packages that programs use are in `packages/`.
How the optimizer gets past LLVM: [the optimizer](/compiler/design/optimizer.md).

## Build and test

Use Zig 0.17.1. The build refuses other versions and says where to look.

| Goal | Command, run in `compiler/` |
|---|---|
| Does it typecheck? | `zig build check` |
| Link the correctness suite without running it | `zig build test-link -Dtarget=x86_64-windows-gnu` |
| Test one topic | `zig build test -Dfilter=<topic> --summary all` |
| Test the optimizer alone, or it and the code generators | `zig build test-ir`, `zig build test-codegen` |
| Reuse a linked `all_tests` binary | Pass `--filter=rust.ownership` to the binary. Repeat for the union of topics, or use `--one=<exact test title>` for a single case. |
| Test one topic on Mac under Rosetta | `tools/bin/dev fast test <topic>` uses this checkout and refuses a `dev` from another worktree. |
| Before a pull request | `zig build quick`; `main` runs `zig build test` afterwards |
| Talk to `blaze mcp` as an agent does, with timings | `zig build test-mcp`, or with `-Dblaze=PATH` to a built program |
| After changing `codegen/` or hardware kernels | `zig build test-bench` |
| Try it on a project | `zig build run -- check <dir>` |
| Compile one file to a program | `zig build run -- mono <file.rs> -o <out>` |
| Score the front end over real crates | `zig build ladder -- <dir> --rung=<rung>` |
| Time a [one-function edit](#one-edit-through-changed-output) | `BLAZE_JOBS=1 zig build ladder -- --edit-output BLAZE NEW_DIR` |
| Files no program or suite imports | `dev reach` |
| Files only the suites import | `dev reach main.zig ladder_main.zig` |

CI runs `quick-native`, `quick-cross` and `quick-tools` in parallel. Together they form
`zig build quick`. The cross checks also exercise the package and scorer target tables.
For a full run, `zig build test` combines `test-suite` (the correctness tests including
the generated corpus) and `test-tools` (MCP and maintainer tools). Only `quick-native`
needs a separate corpus replay. CI builds the suite and tools on separate
runners so the CLI and the test binary can compile at the same time on arm64 Linux.
On Linux and macOS, CI runs `zig build test-suite -Dshard=1/2` and `-Dshard=2/2`
in parallel. Each runner builds for its own CPU. The full test name determines which
part runs it, even if discovery order changes. Omit `-Dshard` to run both parts locally.

`test_runner.zig` reports results in declaration order across parallel workers (`BLAZE_TEST_JOBS`).
Use `BLAZE_TEST_TIMES=1 zig build test` or `dev ci RUN '^TIME '` to see tests that took
at least a second, including the time to start a worker. Timings never decide a verdict.
GitHub Actions skips recording a stack trace for every allocation and free. The allocator
still checks leaks, canaries and writes after free. To get the allocation history, rerun
the failing test locally in debug mode with the same seed and edit fuel.
Tests must be independent. Bound loops by input size or charge fuel for each step. Assert outcomes,
cache hits or work counts. Measure speed in `test-bench`. Native Zig has no instruction meter, so a
deadlock needs external cancellation. An interrupted run has no test verdict.

### What a build checks

`--opt speed` and `--opt size` keep the test that arithmetic fits, for that is what a program means. They leave out
`debug_assert`. Without `--opt`, and in tests, both are there. `[profile.dev]` can only take checks away.

### Reuse samples across executables

For a macOS speed build, generate a map with `blaze build --opt speed --profile-map MAP`.
Collect a report with `sample PID 10 -file REPORT` while the sandboxed program runs.
Run `dev profile MAP REPORT .blaze-samples` in the package directory with a fresh output path.
The converter checks the image UUID. The rows carry the sample count, body digest and symbol.
You can concatenate converted reports. Matching counts add with saturation.

Directory builds with `--opt speed` read that file once and include its digest in the build key.
On Apple silicon, a live session in a package directory also saves its latest 256 samples in
`.blaze/live-samples`. A successful cell contributes at most 256 samples, taken every 10 ms
of user CPU time. Three hits on a body select speed optimization for the next cell containing
that body. Old pointers continue to refer to the images that created them.
On Apple silicon, package tests and unrestricted local package runs that are still
running after 100 ms also request a one-second sample at 10 ms intervals. Size builds
skip sampling. The runner checks the UUID against the executable's `.sample-map`
and saves counts from successful runs in `.blaze/test-samples` or `.blaze/run-samples`.
Each file holds the latest batch that yielded samples. Sampling is best effort.
Speed builds combine these files with the latest session window and imported reports.
Unmatched bodies and zero counts leave the compiler's estimates intact. Use `--profile none`
to ignore project samples or `--profile FILE` to require an exact program match, including
zero counts as cold. Generating a map also ignores project samples.

### Inspect an inline decision

For a relocatable direct call, `ir/opt.zig` exposes `why_inlined(call)`. Pass an
`InlineCall` with the original SSA site, caller and callee, reference count, size limit,
remaining budget, raw clone size and space left in the caller. The speed pass uses this
same query. Inspect `reason`, `cost`, `folded`, `checks`, `direct` and both sample counts
before rewriting changes instruction numbers. The cost is an estimate in SSA operations.

The runner prints each skipped test by name. The randomized edit suites default to 160 edits
with the cache simulation also comparing diagnostics and world records through a re-export.
`zig build quick` runs eight cache edits with seed 5087. Main prints a new seed and runs
1000 edits per suite. Replay the cache case with `BLAZE_SEED=5087 BLAZE_EDIT_FUEL=8 zig build test -Dfilter="rust.world cache simulation"`.
The unchanged replay counts include refused answers. A mismatch prints the reduced edit tape and sources.
Local runs start
with seed 1. Set `BLAZE_EDIT_FUEL` and `BLAZE_SEED` to replay a run. On Mac, `dev fast random 160 1`
runs the reuse suite. Append package directories to attempt that many edits per package.
Random programs test each pass of the optimizer: 400 of them, and those that once came out wrong. On main and with
`ci:all` one Linux job runs 20,000, and on main `BLAZE_SEED` picks new ones for every run. A failure or a crash names the
program: `BLAZE_RANDOM_PROGRAM=604 zig build test-ir -Dfilter="random programs do"` runs it alone and prints it before and
after the pass. Put its number into `again` in `src/ir/ssa/random.zig` when it is repaired.
Use `BLAZE_EDIT_FUEL=1000 zig build test -j3 -Dfilter='rust.mono native edits'` to compare
linked bytes with fresh builds, run each result and check that omitting instructions from
the key causes a mismatch.

A filter that names no test fails the run. The count includes about 30 unnamed import tests. A new file
with tests needs its line in a list: `zig run lists.zig -- src --write` puts it into `src/ir_tests.zig`,
`src/codegen_tests.zig` or `src/all_tests.zig` by its folder, and `zig build structure` fails when it is in none.
Each of the three imports the one before, so `zig build test` still runs every test. A file whose tests only measure goes
into `src/bench_tests.zig`, and the namespace list in `build.zig` must select it.

## One edit through changed output

From `compiler/`, build a trusted compiler and run the fixed fixture in a new directory.

```sh
git rev-parse HEAD
zig build user ladder-dev
work=$(mktemp -d)
BLAZE_JOBS=1 zig-out/bin/blaze-ladder-dev --edit-output "$PWD/zig-out/bin/blaze-user" "$work/project"
```

The [benchmark](src/ladder/commands.zig) writes a two-function Rust program that prints
`answer()`. After checking the initial result of 1000, it runs 11 pairs. Each pair runs
the same source, then changes only the number in `answer` and requires the next number
on stdout. A failed process or stale output invalidates the run. No corpus code runs.

Each sample includes starting `blaze run`, compilation or lookup, running the program
and collecting output through process exit. Edit samples also include rewriting the
file. The directory starts empty. The normal compiler store and OS file cache persist.
The first invocation is reported separately. These are single-user wall times. They
do not measure cache hit rates or predict savings across agents.

[The benchmark guide](/packages/site-web/guides/benchmarks.md) has a dated measurement and the commands that repeat it.

## How source becomes a program

`src/rust/` is the front end. [Its README](src/rust/README.md) has the rules and the stages.

1. **Graph.** `rust/package` reads manifests, the lock file and features, and orders the packages.
2. **Syntax.** `rust/syntax` turns tokens into a tree.
3. **Names.** `rust/names` expands macros and `cfg` and resolves paths. `rust/host` runs build
   scripts and procedural macros in a sandboxed process. When a command, `check` included, needs an
   output that is missing, `project/scripts.zig` makes and runs that program once, and later commands
   read what it left.
4. **Items.** `rust/items` gives definitions their generics, bounds, types and impls.
5. **Bodies.** `rust/body` types every expression. `rust/types` answers "which impl?".
6. **Flow.** `rust/flow` builds the control-flow graph and checks moves and borrows.
7. **Code.** `rust/mono` finds the reachable instances and `rust/code` lowers them to SSA.
8. **Optimize.** `ir/opt` over the columnar SSA in `ir/ssa`.
9. **Emit.** `codegen/aarch64` or `codegen/x86_64`, wrapped by `macho`, `elf64` or `pe_coff`.
   `codegen/jit` loads code into memory.

What the main commands do (`blaze --help` lists all):

- `blaze check [DIR | FILE.rs]` runs steps 1 to 6 on a package or workspace and its dependencies, or on
  one file that needs only the library. It exits 0 when everything was checked, 1 for program errors,
  and 2 when something could not be checked yet, naming each blocker and its place.
  `blaze check --rust-version 1.81` checks standard library imports, type and value paths, dot
  calls and associated functions and constants in expressions in the selected packages or file.
  Named reexports use the release of the spelling you chose. Dependencies and `cfg(version)`
  still use the bundled compiler. The check does not cover language syntax, macro invocations,
  associated type projections or when a function became callable in a constant. A manifest's
  `rust-version` describes a minimum toolchain and leaves this check off.
- `blaze build [DIR | FILE.rs] [--bin NAME] [--target TRIPLE] [-o PATH]` checks the same way, then
  writes each program to `DIR/target/blaze/NAME`. `codegen/executable.zig` lists the targets: macOS on
  Apple silicon, and Linux with glibc on arm64 and x86-64. Any of them can be built on any machine. When
  `main` reaches functions that cannot be compiled yet, it lists them by cause and exits 2.
- `blaze release --stage DIR [TARGET ...]` builds into a new local store directory without publishing.
  See [release snapshots](/packages/release/README.md) for the tree layout, tag workflow and trust limits.
- `blaze run` builds one program and runs it confined (`project/confined.zig`). The program can read and
  write its package (a single file has none, so only itself) and a temporary folder of its own, uses the
  network, and starts nothing else.
- `blaze run github:OWNER/REPO[@BRANCH, TAG or COMMIT][/FOLDER]` asks GitHub which commit that is each
  time and fetches a commit once. Such a program only reads its package and the folder it is started in,
  and has no network. `--grant net`, `--grant audio`, `--grant fs=ro:PATH`, `--grant fs=rw:PATH` and `--grant env=NAME` before `--` give more.
- `blaze eval EXPR` (or `-` for stdin) prints a value. A cell can read the working directory; `--grant` gives it more.
  [`blaze repl`](/packages/site-web/guides/repl.md) evaluates one cell after another.
- `blaze mono` runs every step on one file without std.
- `blaze gpu emit --target=wgsl FILE` prints a WebGPU compute shader. The file supplies
  a straight-line `fn kernel(tid: u32) -> u32` or an elementwise function with one or
  more `f32` arguments and an `f32` result. For example, `pub fn kernel(x: f32, y: f32) -> f32 { x * x + y * y }`
  reads two arrays at bindings 0 and 1 of group 0 and writes the squared distance at
  binding 2. Each invocation uses the same index in all arrays. Float maps support
  constants, negation and `+`, `-`, `*`, `/`. Bind the arrays as read-write storage
  with one 32-bit word per value. The shader bitcasts the words so a `Float32Array`
  needs no conversion. For float maps, bind equal-length arrays and dispatch
  `blaze_map` in groups of 64 along X, rounding the group count up. Invocations
  past the output length return before reading inputs. [WGSL floating-point rules](https://www.w3.org/TR/WGSL/#reassociation-and-fusion)
  allow devices to reorder or fuse arithmetic, so results may differ from the CPU.
  Integer maps need only the output at binding 0, sized for all dispatched threads.
- `blaze mcp` serves the REPL to an [agent](/packages/site-web/guides/repl.md#give-it-to-an-agent). `cli/mcp.zig` is the protocol
  without I/O, and `cli/mcp_cmd.zig` runs each cell in a process of its own.
- `climb` is refused by name.

Confinement needs macOS, or Linux 6.2 with Landlock. Other systems are refused by name. Tests have no
network.

A test program gets an empty TMPDIR, HOME and XDG folder of each kind, and a test in a file of its own the folder of
CARGO_TARGET_TMPDIR (`project/test_folders.zig`). They are gone when it has ended. A write elsewhere is refused, with the path,
the test and the line for the manifest that would allow it: `test-writes` ([design](design/outside.md#what-a-test-may-write)).
A write by C code, or by a program that the test starts, is refused with the system's error alone.

A write grant is the right to change all that lies below its directory: what a file holds, its mode, owner, times and
`user.*` attributes. The same rule holds for `blaze run`, `blaze test`, build scripts and macros. On Linux Landlock covers
only the bytes and names, so Blaze itself makes the other changes (`rust/host/linux_answers.zig`): it opens the file,
judges the path that the kernel gives for what it opened, and changes that file. A file elsewhere keeps its mode, whether the
program names it by a path, a link or an open file. No program can give a file to another user, or make one setuid or
setgid. On Linux `openat2` is therefore answered as by an old kernel: its mode lies where the filter cannot see it. A script made
executable still does not start: that is a separate right, which only the package's own programs have, in tests.

`ladder/` runs the stages over many crates and scores them. Its run rung calls the same function as
`blaze run`.

`store/` caches results by content. `fast/` holds system calls, the thread pool and in-memory emitters.
`layers.zig` has the order of all parts, and `zig build check` refuses an import that goes up. It also has the doors: other
parts may import only `ir/ssa/mod.zig` from the SSA and only `ir/opt.zig` from the optimizer.

## Where to change things

| Symptom or task | Start in |
|---|---|
| Valid syntax is rejected | `src/rust/syntax/` |
| A macro or `cfg` expands wrongly | `src/rust/names/` |
| A build script or procedural macro fails | `src/rust/host/` |
| A crate, feature or module is not found | `src/rust/package/`, `src/rust/names/modules.zig` |
| A name or import does not resolve | `src/rust/names/imports.zig` |
| The wrong impl or method is chosen | `src/rust/types/`, `src/rust/items/` |
| A type is inferred wrongly | `src/rust/body/` |
| A move or borrow is judged wrongly | `src/rust/flow/` |
| A call, place or constant lowers wrongly | `src/rust/code/` |
| It compiles, but the program misbehaves | `src/ir/opt`, then `src/codegen/` |
| A cached result is stale | `src/store/artifact_cache.zig`, `src/codegen/native_store.zig`, `src/project/test_image.zig` |
| A command or its output is wrong | `src/main.zig`, `src/project/`, `src/cli/` |

Prefer making the general path handle a case over adding a special case for one std method.

## What a Windows target needs

`x86_64-pc-windows-msvc` builds from every system, without a linker or a library of Microsoft: `codegen/pe_coff.zig`
writes the program and names each DLL that std's declarations name (`raw-dylib`). CI runs such programs. What is missing:

1. Build scripts and macros. `host/windows_box.zig` could hold them. They also need the shims for `rustc` and a C
   compiler, their limits, and a library that the program of a macro opens.
2. Crates that link an import library, as `windows-sys` does before `raw-dylib`. `linked.zig` refuses the name; the DLL's
   name would have to come from the library's file.
3. Unwinding. `personality` in `src/rust/mono/mod.zig` refuses win64 by name until all of this exists, and
   `package/cfg.zig` says that Windows aborts. Remove both together with `no_runtime` in `src/rust/tests/unwinding.zig`.
   - Tables: `.pdata` and `.xdata` for each function that calls, and data directory 3 of the PE header, which
     `verifyLinked` must accept. `codegen/unwind_tables.zig` writes the DWARF form only. Code and constants move by
     different distances from memory to file, so relative addresses between them change.
   - A table's save offsets count up from the frame base, which lies at most 240 bytes below rbp. The prologue in
     `codegen/x86_64.zig` saves registers further below, and win64 also keeps rsi, rdi and xmm6 to xmm15.
   - Landing pads can stay as they are, with no funclets: a handler with the exception table of the other systems
     finds the pad and calls `RtlUnwindEx`; the code after a cleanup goes on with `RtlUnwindEx` again.
   - The pads run on the stack of the code that threw. `panic_unwind/src/seh.rs` keeps the exception there, so the
     library needs its own version that puts it on the heap.
   - `codegen/jit.zig` refuses landing pads, and would need `RtlAddFunctionTable`.

The unwinding part is a design from reading the code and Windows' rules. None of it was tried.

## Trying real projects safely

A compiler bug on a large project can consume all memory on the machine in under a minute.
Cap memory and time on the first run of any new project.

Before a new experiment, search the recorded facts and dead ends: `blaze know <topic>`.

Set `BLAZE_TIMES=1 BLAZE_JOBS=3` on `blaze world` or `blaze test` to print microseconds to stderr.
Package parse and names are part of read. World includes the outline, facts and digests inside check.
Read and parse lines are per file and can overlap. Types and flow sum worker times.
Lower includes preparation, monomorphization, saving and test footprints. The mono lines
split discovery, effect checks, data, emission and slices. The instance counts separate
new bodies from those made by an earlier program of the same build. Footprint lines
split indexing, walks from tests and grouping. Subtract native hits from the function
count to get functions compiled. Native time includes optimization, opening the store
and generation with call signature checks. Register proof time sums workers. Link
includes signing. Write counts executable bytes only. Main excludes startup and teardown.

The function store checks the generator sources, target, CPU, build mode, unwind policy,
SSA after optimization and Arm callee register masks. A hit still goes through relocation.
For a test program, `mono 0` with `kept NAME` means Blaze reused the executable and test
footprints before lowering. Its instance reads, declarations and reached bodies must
still match. If the program embeds caller locations from the package, Blaze also
checks source positions. The receipt binds the read graph, target, build goal,
compiler, footprints and executable bytes. Blaze still checks which tests must run.
Without a complete graph, `native hits` ending in `kept NAME` means Blaze lowered the
program and matched the whole module, names, entry and executable before linking.

For compiler integration tests on macOS, use the same unpacked library as CI.
Run this from `compiler` in the checkout under test. Without it a test can skip.

```sh
digest=$(sed -n 's/^pub const library_digest = "\([a-f0-9]*\)";/\1/p' src/store/pins.zig)
export BLAZE_STD="$HOME/.blaze/library/$digest/library"
unset RUST_BACKTRACE RUST_LIB_BACKTRACE RUST_TEST_THREADS
test -f "$BLAZE_STD/core/src/lib.rs" &&
  zig build test-suite -j2 -Dfilter='project.world a function'
```

### Audit subscript checks

Set `BLAZE_COUNT_BOUNDS=1` on a fresh check to count builtin subscripts entering flow and
how many disappear there. Counts include dependencies that run flow, exclude cached bodies,
and count a body again if it is rebuilt. Discard totals from incomplete or failed checks.
For a differential build use `zig build -Dkeep-bounds`. It keeps proven bounds assertions
in flow and disables the dedicated SSA bounds folds. Other optimizations can still simplify
branches. Compare emitted code separately. The two builds use distinct store keys.
