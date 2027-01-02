# Native host

Run `dev host` on an AC-powered Mac. The `host-fixture` build step supplies the same command shim and macro library that ship with Blaze. The test builds the
supervisor and two private Rust libraries, runs the filtered tests with
`BLAZE_HOST_FIXTURE`, measures first-byte latency and wire throughput, and cross-compiles the Linux
worker. The supervised fixture skips without the temporary tree.
Only the coordinator scores real packages. [Time a tiny script and macro with the shipped compiler](measure.md).

## Entrypoints

The compiler chooses the absolute trusted worker binary. Bind it to
`mono.Runner.confined` with `host.Confined(worker).run` for libraries exporting
`int blaze_entry(void)`. Pass the library, immutable source directory and
fresh private output directory. The supervisor spawns itself with a clean
environment. The child confines itself before loading the library, including
its initializers. Commands and arbitrary executables have no grant.

The trusted runtime selects one executable profile before launching a worker. A build script uses
ordinary `Command::new` and file APIs. Its source cannot select the backend or grant access.
`Program.script` with no tools denies child commands. With pinned tools it permits the shims,
programs built below OUT_DIR, and programs shipped in immutable build-dependency directories (`Image.exec_reads`).
`Program.macro_library` opens one library and grants no commands.
The workers reject combined profiles. The OS enforces the sandbox even when a shim answers locally.
See "Programs that a script starts" for the command implementations.

Memory,
processes and processor time count the script with every process it started, and all of them end with it. The
supervisor knows them by a name in their profile, which nothing can leave (`ours` in `worker.c`); a process group can
be left. It samples, so processor time misses a process that lives under 2 ms. The driver gives every limit (`Limits`), and
no key holds one. A run that reaches a limit reports its name and size and is never stored. The worker adds up idle
time, including intervals when a busy machine gives the program little processor time. It ends the run when idle
time reaches `Limits.wall_s` or total elapsed time reaches `Limits.all_s`.

Before a run starts, its worker waits up to a minute for the smallest of the run's memory limit,
`Limits.awaited_bytes_max` and an eighth of the machine. Other programs get a reserve of up to 4 GiB, also capped
at an eighth of the machine. Together the two shares take at most a quarter of the machine (`Limits.bounds`).
If that is not ready within the minute, the run is refused with `HostMachineBusy`. While it runs, the worker keeps
measuring it. Past its limit it ends with `HostMemoryExceeded`. Past what it waited for, it ends with `HostMachineBusy`
once nothing is ready beside the reserve. Tools that start together do not see what the others will take, so together
they can use the reserve up.

Only use these workers with compiler fixtures pending platform validation.
On Windows nothing here runs yet: `Runner` says `UnsupportedHostProgram`. `windows_box.zig` confines what `blaze run` and
`blaze test` start there (`windows_acts.zig` tries it), and is the home for scripts and macros too.
Mac monitors resident memory by sampling. It has no hard address-space cap.

`blaze build --script-inputs DIR` writes one JSON object to stdout for native builds.
Require exit 0, `schema == "blaze.script-inputs/1"` and `complete == true`.
`build` binds the workspace plan, options and script configurations. It is not an executable digest.
Each workspace script names its consumers and whether it ran, was reused or was unavailable.
Paths are workspace-relative. `omitted_scripts` counts scripts outside that scope.
`subjects` gives opaque answers for cache inputs, not a trace of file opens.
`tree` covers a whole granted directory, including additions and removals.
Explicit watches distinguish files, directories, missing paths and non-directory parents.
`rerun-if-changed` grants no access. Capture and replay reopen each component under the package root.
A symlink in a watch path prevents narrow reuse. Other permitted directories keep their own full tree keys.
`evidence` is `partial` when a path was withheld or `unavailable` without observations.

Call `Plan.prepareHost` before the first target unit with images
indexed by unit. It visits only scripts required by the plan, including
metadata sources and build dependencies. Give each script its own immutable
dependency grants in `Image.reads`, and the subset of immutable build-dependency package directories whose programs a
`+tools` script may execute in `Image.exec_reads`. Macro calls use `Runner.reads`. Keep cache storage and the outputs alive together. A cold
miss needs a fresh output directory. Cache reuse rechecks the entire granted
tree, environment, worker, library and output. Explicit rerun declarations
remain available in order. Set `Cache.store` to an open private directory
outside every guest grant to enable cross-process reuse. The compiler
publishes checksummed transcripts with atomic replacement. A fresh cache
checks the record and the original output tree before reusing either script
or macro results. Never reuse a scratch directory for a different key.
Compute each image's module_id with `host.modules.Planner.next` during
compilation, using earlier units' keys and the digest
of any completed script output. The executor rechecks package contents
and the transitive dependency keys before accepting that image. An edit
requires recompilation even when the old binary is still present.

`Runner.expand` writes a bounded request packet into a fresh scratch directory and the worker answers
on stdout. `batch.Reading` checks every record against the spans that were sent. The worker entry
point loads the packet and calls `batch.serve` with its own client registry. Each answer pairs a token frame with a validated preorder diagnostic tree. Tracked
paths are restricted to the caller and declared read roots. Tracked variables must match the granted
environment.

The pinned client ABI lives in the guest. The fixture links oracle.zig into
the Rust library and compares the returned punctuation, identifier, literal,
spans and diagnostic tree. Only wire bytes cross the process boundary.
`expansion.tokens` checks frame boundaries and remaps span handles for names.
Nested groups carry subtree lengths instead of process-local handles.
The conversion preserves joint operators, lifetimes and literal spellings.
Forced keywords still return a named fault.

## Macros of ordinary crates

`names/proc.zig` collects the calls that are ready, and `expander.zig` answers them. The driver and the
ladder share it through `Package.open`. Each round starts one confined process per macro crate, and
each answer is stored alone in `HOME/records`. Its key holds the macro crate, the tokens, the
environment, Cargo.toml, and what the crate's build script gave. Positions and the other files of the
package join the key only for a call that asks for the first or fails without the second. A batch
that crashes or hits a limit is halved, so only the guilty call is a gap. `--scripts` compiles the
programs; a crate whose macros have none says `MacroProgramNotCompiled`. A macro that remembers calls, as
`#[enum_dispatch]` does, sees all earlier ones that changed its statics (`statics.zig`); state in a thread-local is
not seen, and calls that a macro wrote come a round later than with rustc. An
attribute takes its item once every `cfg` on it holds, and its answer replaces the item. An item whose
attribute nothing defines waits until no import or call can bring one. Derives in front of an attribute macro
run on the item as it stood there (`names/replaced.zig`). `Span::def_site()` is still refused by name.

## What a script reads

Its package, what the package declares of its workspace, local build dependencies, its dependencies' OUT_DIRs, and the package of each direct dependency whose `links` metadata it
gets (`Image.published`): cxx-build links the headers that `DEP_CXXBRIDGE1_HEADER` names. That last grant is only for
packages of the registry. `corpus.intact` holds the directory against the archive before the script starts, and refuses
one with a file more, less or other than the checksum covers. The checksum is in `modules.run`.
A link in OUT_DIR to anything else is refused with its name, before the first C command and each time their number
doubles, not only after the whole build.

A package declares more in its Cargo.toml, by names in the workspace's directory:

    [package.metadata.blaze]
    build-reads = ["docs", "Cargo.lock"]

The script then finds them where they lie, such as `../../docs`. All of them are in the key of its run, so an edit in
`docs` runs it again. A directory comes with all below it, hidden files too, so name the smallest one. Refused with a reason:
the whole workspace, `..`, an absolute path, a hidden name such as `.git` or `.env`, a symlink, and what is not there. A package
that you copied into the workspace, such as `vendor/x`, can declare too if it is a member: read its Cargo.toml first. The
declaration of a package that is not of the caller's workspace has no effect: its script would need the word of the caller, and
there is no way to give it yet.

A script, a macro crate and what they use are *compiled* from more: files elsewhere in the workspace that their sources name, if
their package is a member (`package/reach.zig` says which files those can be). `foreseen.zig` looks for them before the
key is made, so they are named by their content too. It finds plain texts only. The compiler refuses any other with its place, since the
key would not have it. A script may not read such a file while it runs: declare it for that.

## Programs that a script starts

`tool_broker.zig`. A script finds only our shims by name (`rustc`, `pkg-config`, `cc`, `c++`, `clang`, `gcc`, `ar`,
`ranlib`), and can start nothing of the machine's own. A shim writes its command line to the script's
private directory and waits, and the script's clock stands still meanwhile.

`rustc`: the shim sends the source too, and the driver answers with the library it already holds
(`project/prober.zig`), or from `HOME/probes` where any crate asked the same before (`probes.zig`). A
question it cannot answer fails the script with `UnansweredCompilerProbe`, because a script reads a failed
status as "feature missing". The records name what each script asked. A new compiler answers those
questions again, and only a script whose answers changed runs again.

Below OUT_DIR and build dependencies: a script with the shims may start a program that it compiled below OUT_DIR (a
configure script's probes) or a program shipped inside an immutable build-dependency package (`Image.exec_reads`, such
as a vendored tool crate). That is native code of its own either way, so it gains nothing:
- the sandbox asks about the resolved path. A symlink or `..` that leads out (including into a plain read-only
  `build-reads` directory) is refused, and so is a hard link.
- dependency directories stay read-only and immutable: no write, create, truncate, mode or metadata change is granted.
- workspace `build-reads` paths, `published` dependency directories, non-`+tools` scripts and proc macros never receive
  execute grants.
- the program keeps the profile: no network, the same files, no other program of the machine.
- a setuid or setgid file is refused.
- a run without shims has no such grant. Proc macros never have shims.
Each of these is a case of the test "a script starts programs below its OUT_DIR" on macOS, and of `linux_acts.zig` on Linux.

Random bytes: the output of a script may hold them, so two runs of one script may differ. `getentropy` answers in every
profile. A script with the shims may also read `/dev/urandom` and `/dev/random`, by exact name and never to write, because
libsodium aborts without them. No other device but `/dev/null`. The test "only a script with tools reads the random
devices" holds each of these on macOS, `linux_acts.zig` on Linux.

The base set (`src/base/`, D192, `compiler/src/base/base-tools.md`): `sh`, `make`, `m4`, `sed`, `awk`, `grep`, `cp`, `patch` and
the others in `base/names.zig` are one program of ours, the shim itself. They run in the script's own sandbox and ask
the driver nothing:
- a run that fails leaves `<out>.log` in the program's directory: every compiler command, what it said, and the script's
  own words.
- what one of them does not do fails the script with `UnsupportedBaseProgram` and the words for it. It is never a
  status, because a configure script takes that for an answer.
- `uname`, `hostname`, `date` and the order of a directory are the same on every machine.
- their tests hold what the Mac's own programs gave: `base/recorded.zig` for single programs, `base/cases` for scripts.
- `bash` is the same shell with the version, `echo` and variables of the Mac's bash 3.2, and without its arrays.
- a file that starts with `#!/bin/sh` or names bash runs in our shell also when the script starts it directly (`parents.c`).
- not there: cmake, perl, python. A script then hears of a missing program, as on a machine without it.

The C toolchain: the driver checks the command (`native_tool.zig`) and runs the pinned Zig as a second guest:
- its standard input is `/dev/null` by default (with none at all, Zig cannot become clang, so bare `cc -E` and `cc -MM` fail). When a C or C++ command passes a standalone `-` input operand, the shim forwards bounded standard input (1 MiB) and the broker stages it read-only inside the tool cache (`+stdin`) for the confined guest; `-o -` is also permitted when preprocessing (`-E` without `-c`/`-S`)
- a list of dependencies (`-MD`, `-M`) leaves out the system headers, as `-MMD` does: the script cannot read them
- it reads what the script reads and Zig's library, and writes OUT_DIR and a cache
  that is deleted with the script. No network, and no program but itself.
- it has its own limits (`Limits.tool` in `bounds.zig`).
- On Linux the broker runs the two jobs of `cc -c file.S -o file.o` separately under the same confinement.
  The preprocessor writes dependencies for the object and assembly in the tool cache. The assembler runs only
  after success. Clang then needs no child processes. The installed archive test covers both Linux targets.
- a flag that `native_tool.zig` does not list, a target Zig has no headers for, and a limit that is hit
  fail the script by name. A compile error is an answer, and the script sees it.
- the Apple SDK (`apple_sdk.zig`, D192): this machine's, because it cannot be redistributed. Only a compile for macOS
  whose files name a header or framework that Zig's library lacks and the SDK has reads it, and only its own
  directory. The rule reads the text of the sources, so nothing is tried first. The script never reads the SDK. Its
  version and build are in the script's `.asked` record, so another SDK runs it again. Without one: `MissingAppleSdk`.
The digest of Zig and its library is part of the tool set and of each script's inputs.
Trap: clang stats the files behind its stdout and stderr, so give a guest pipes. A file outside its
grants fails every compile without a message.

`pkg-config` (`libraries.zig`) knows the libraries of the tool set first. For a glibc target those are the rows of
`fast/system_libraries.zig`: the program names the file, and nothing of the library is on the machine that builds.
`PKG_CONFIG_ALLOW_CROSS` is set for another target, since that answer does not depend on the machine.
What has no row, Linux then asks of the machine: the driver reads the `.pc` files of pkg-config's default search path,
never `PKG_CONFIG_PATH`. The script's `.asked` record holds the digest of each `.pc` that it asked for, also of one that
was not there, so installing, removing or updating a library runs it again. After such an answer, the C compiler (not
the script) may read the answer's `-I` directories below `/usr/` and `/opt/`, each by its own path, and, after Zig's own
headers, `/usr/include` (`-idirafter`, as with the Apple SDK). Names of libraries must be file names, in the script's
question and in a `Requires`. The record does not hold the headers: a header that changes while its `.pc` stays the same
does not run the script again. A program links what the script names by its `DT_SONAME` (`project/sonames.zig`). Without a
`.pc`, there are no headers, so C that includes one fails with the header and its library by name.
A script that fails after it heard that one is missing is refused with `MissingSystemLibrary` and its name; that
refusal is not stored, because the library can be installed.
If the script reads `DOCS_RS`, it first gets a second run with that variable, and `Cache.output` keeps what
it says as an output for checking only: `Output.without` names the libraries, also in every script above.
- it is never the script's own output. That has another key, and it comes first when the library is there.
- a cfg or variable that only the script can decide leaves no output: nobody knows the answer.
- `names.without` collects the names over the whole graph. `check` prints them once and exits with 2, `build`
  and `run` refuse, the score counts such crates in a column of their own. What the second run did not make
  (`include!`, `env!`) is the fault `missing_library`.
- it cannot tell whether an installed library is new enough for the features that the crate asks for.

## What refuses it on Linux

No namespaces: Ubuntu since 23.10 keeps them from a program without an AppArmor profile, so they
would work in CI and fail on a person's machine. Landlock (version 3, Linux 6.2) and seccomp need no
right. A system without Landlock 3 runs no script: `GapLandlock`, from the worker. `linux_acts.zig` tries each row for
real, once free and once confined, and `zig build test` runs it on both Linux machines of CI.

| rule | by |
|---|---|
| read only sources, `OUT_DIR`, per-run `HOME` and grants; also through links, `..` and `/proc` | Landlock |
| write, truncate, make, move, link and remove only below `OUT_DIR` and per-run `HOME` (non-executable, deleted after the run) | Landlock |
| start only programs that a grant names | Landlock; the loader is one, so libraries are granted by file |
| learn nothing about other files (`stat`, `statx`, `access`, `readlink`, `chdir`) | seccomp asks the supervisor |
| no file opened as a mere place (`O_PATH`), which Landlock does not judge | seccomp |
| modes and times change only below `OUT_DIR`, never to setuid or setgid | seccomp asks the supervisor |
| no signal outside the run | seccomp asks the supervisor, which is the reaper of the run |
| no network, and no socket of any kind | seccomp |
| no trace, foreign limits, namespace, mount, file in memory or `io_uring` | seccomp |

The supervisor (`linux_answers.zig`) opens the named file itself and asks the system about what it
opened, so a path that the guest changes meanwhile changes nothing. A directory above a granted one
has the same answer on every machine, as on macOS.

## Corpus outputs

`zig build host-scripts && zig-out/bin/blaze-ladder --scripts ~/.blaze/corpus` compiles and runs
the scripts of the top 300 (`--all`: 5,000) into `<corpus>/host/`; the ladder then replays them and
never runs one. It also compiles the program of each macro crate that a root needs. A script it cannot run is refused by name and its crate keeps `gap: build outputs`.
The scripts of all roots are collected first (`ladder/script_queue.zig`). Each distinct program compiles
once, by this compiler, in one of four processes, the one that most roots wait for first. A crash, or a compile that passes `longest` (`ladder/scripts.zig`), costs its
own script. A run that stops goes on from there when it is started again.
Checkouts share the store. A run writes beside what is there and moves readers to its outputs by
replacing one file, `ready-<scheme>`, never to fewer outputs than they had. The scheme is computed from
the keys this source makes, so a checkout with other keys has its own file.
Host units see `panic="unwind"` whatever the target has, so a target's cfg reruns scripts without
compiling them.
The compiler never loads a macro crate. Each becomes a program (`macros.zig`, `macro_program.rs`) that
runs confined and opens one library, our bridge server (`src/macro_host_main.zig`, step `host-macros`).
A macro reads the manifest first and, if that fails, the package that calls it and its build output, nothing else.
On macOS `macro_parents.c` then answers `realpath` as `parents.c` does for scripts, and a panic names the path that was refused.
The program only opens the library, so a change of how macros run compiles none of them again.
`bridge-<hash>` in the store names a library and a worker, with which each checkout of that hash runs macros. The hash
is of the bridge's text and of what a worker reads (`protocol` in `bounds.zig`). The scheme has neither, so a checkout
that changes one finds all outputs of a populated corpus. If either file is missing, a reader brings
`blaze-host-worker` and the library from its own directory. The library is `libblaze-macro-host.so` on Linux
and `libblaze-macro-host.dylib` on macOS. Both `zig build host-macros` and `ladder-score` put them in `zig-out/bin`.
For `dev fast blaze`, run `zig build host-macros --prefix-exe-dir "$PWD/.zig-cache/fast"` in `compiler/`.
For a custom output, use the absolute path of its directory. Use the `host-scripts` step for the complete tool set.
`MissingMacroLibrary`, `MissingMacroWorker`: that file is not in its directory. `MacroLibraryOfAnotherBridge`,
`MacroWorkerOfAnotherBlaze`: that file is there, but it is from an older build. A script that runs gets this worker too.
If the one among the tools is another, the next command installs an ordinary store again, whose scripts then run again
once. A populated corpus keeps its tools until a script has to run. Then the new ones are installed beside them, and the
scripts of that plan run again. While Zig is missing, both are read as they are, unless one is broken.
`MissingScriptTools`: a script or a macro crate has to be made, but not all tools for it are beside `blaze`, nor in the
store. `ladder --scripts` takes only those beside it. `NoPinnedZig`: blaze has no Zig for this platform.
A script's key has the digest of what its macros gave (`Cache.asks`, `Cache.with`), not of the library that ran them:
the same answers start no script. `HOST/<asks>/answers` holds that digest. `asks` has `macros.answers`, not the
library: raise it when the library could have given a wrong answer.
`HOST/<id>/refused-<makers>` says why a script has no output or a macro crate no program. `--ready` and a score count
only what lacks without one, and do not start while there is any.

A probe answer that is wrong selects the wrong flag without a message. After a change to `probe.zig`,
`names/gates.zig` or `names/stability.zig`, run `zig build ladder -- --probes`: it gives each source of `probes.rs` to the probe and to rustc. `gap` is a
refusal by name. `WRONG` is a defect. After a `--scripts` run, `--probes-stored` asks rustc everything
that the scripts asked and compares it with the stored answers.
