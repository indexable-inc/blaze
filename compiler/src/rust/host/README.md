# Native host

From compiler/ run `src/rust/host/verify.sh` on an AC-powered Mac. This builds the
supervisor and two private Rust libraries, runs the filtered tests with
`BLAZE_HOST_FIXTURE`, measures first-byte latency and wire throughput, and cross-compiles the Linux
and Windows workers. The supervised fixture skips without the temporary tree.
Only the coordinator scores real packages. Run
`python3 -I src/rust/host/inventory.py cc` for the read-only dependency inventory.
A declared dependency does not establish an actual tool invocation.

## Entrypoints

The compiler chooses the absolute trusted worker binary. Bind it to
`mono.Runner.confined` with `host.Confined(worker).run` for libraries exporting
`int blaze_entry(void)`. Pass the library, immutable source directory and
fresh private output directory. The supervisor spawns itself with a clean
environment. The child confines itself before loading the library, including
its initializers. Commands and arbitrary executables have no grant.

`Image.program` marks an image that is an executable with `main` instead of a
library. macOS only. The worker applies the same profile, then replaces itself
with exactly that image. `Program.rustc` is the one other executable the script
may start, and `Program.library` the one library it may open. Use the binary of `zig build host-rustc`: it inherits the sandbox and
answers version, target-feature and status-only requests with this front end. When it cannot
answer, it leaves the reason in the output directory and the run fails with
`UnansweredCompilerProbe`, because a script reads a failed status as "feature
missing". The memory limit samples the script process, not its probes. A child
that leaves the process group can outlive the script, still confined, until its
CPU limit.

Only use these workers with compiler fixtures pending platform validation.
Windows requires a private copy and does not accept extra read roots.
Mac monitors resident memory by sampling. It has no hard address-space cap.

Call `Session.Plan.prepareHost` before the first target unit with images
indexed by unit. It visits only scripts required by the plan, including
metadata sources and build dependencies. Give each script its own immutable
dependency grants in `Image.reads`. Macro calls use `Runner.reads`. Keep cache storage and the outputs alive together. A cold
miss needs a fresh output directory. Cache reuse rechecks the entire granted
tree, environment, worker, library and output. Explicit rerun declarations
remain available in order. Set `Cache.store` to an open private directory
outside every guest grant to enable cross-process reuse. The compiler
publishes checksummed transcripts with atomic replacement. A fresh cache
checks the record and the original output tree before reusing either script
or macro results. Never reuse a scratch directory for a different key.
Compute each image's module_id with `host.modules.Planner.next` during
compilation, using the compiler digest, earlier units' keys and the digest
of any completed script output. The executor rechecks package contents
and the transitive dependency keys before accepting that image. An edit
requires recompilation even when the old binary is still present.

`Runner.expand` writes a bounded request packet into a fresh scratch directory and the worker answers
on stdout. `batch.Reading` checks every record against the spans that were sent. The worker entry
point loads the packet and calls `batch.serve` with its own client registry. Windows has no batch
transport yet. Each answer pairs a token frame with a validated preorder diagnostic tree. Tracked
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
programs; a crate whose macros have none says `MacroProgramNotCompiled`. An
attribute takes its item once every `cfg` on it holds, and its answer replaces the item. An item whose
attribute nothing defines waits until no import or call can bring one. Derives in front of an attribute macro
run on the item as it stood there (`names/replaced.zig`). `Span::def_site()` is still refused by name.

## Tool grants

`probe.run` checks status-only requests using an explicit restricted reader.
`native_tool.Grant` requires matching expected and measured tool tree digests.
The pin covers Zig, libraries, sysroot and the two driver proxies. Target
selection comes from the compiler. The driver owns linker selection.
A broker must validate requested paths against immutable grants, give Zig
private scratch and cache directories, run the driver under separate
confinement and collect the object and dependency file. Normalize header
keys only after verifying access. Include the pin, target, ordered arguments,
source and header content in artifact identity. The native tool has no live subprocess broker.

## Corpus outputs

`zig build host-scripts && zig-out/bin/blaze-ladder-dev --scripts ~/.blaze/corpus` compiles and runs
the scripts of the top 300 (`--all`: 5,000) into `<corpus>/host/`; the ladder then replays them and
never runs one. It also compiles the program of each macro crate that a root needs. A script it cannot run is refused by name and its crate keeps `gap: build outputs`.
Each distinct script compiles once, two at a time, first what most crates wait for; a script whose
dependencies need other outputs waits for a later wave. Scripts that cannot see their own package
share one package identity, so the older compiler does not prove the library again (30 s) for each.
Rerun after the compiler changes: probe answers belong to one compiler digest.
Checkouts share the store. A run writes beside what is there and moves readers to its outputs by
replacing one file, `ready-<scheme>`, never to fewer outputs than they had. The scheme is computed from
the keys this source makes, so a checkout with other keys has its own file.
Host units see `panic="unwind"` whatever the target has, so a target's cfg reruns scripts without
compiling them.
A library whose own script ran is compiled with the flags, variables and files that script gave. One
whose script linked something is refused.
The older compiler never gets a macro crate, because it would load some into its own process. Each
becomes a program (`macros.zig`, `macro_program.rs`) that runs confined and opens one library, our
bridge server (`src/macro_host_main.zig`, step `host-macros`). It runs before the script compiles, and
its answer replaces the call. Only `name::macro!(..)` as an expression or statement of a script with
one file works. Any other mention of the crate, hygienic names in the answer, and a library dependency
that uses macros are refused by name.

A probe answer that is wrong selects the wrong flag without a message. After a change to `probe.zig`,
`names/gates.zig` or `names/stability.zig`, run `zig build host-rustc && python3 -I
src/rust/host/probes.py`: it gives each source of `probes.rs` to the probe and to rustc. `gap` is a
refusal by name. `WRONG` is a defect.
