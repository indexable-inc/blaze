---
name: runtime-code
description: "How code inside blaze is written: no fallbacks or unbuilt trap stubs (refused by default everywhere), zero-LCD hardware-floor `bstd` (0-cost native Linux/macOS/Windows/bare-metal primitives, typed native escape hatches, explicit 2040 LLM-first types), the one standard data structure per need (locks, maps, queues, channels, waits), functional-first 85/15 sans-IO cores (pure transforms over Soa+Idx with mutation confined to stateful seams and thin drivers), 3 orthogonal direct-style actor primitives in `bstd::actors` — (1) straight-line `.do` in parameterless `fn main() using ...` (exclusive `TenantMemorySlice` & `BlockVolume` flat slabs), (2) share-nothing `actors.spawn` + `tcp.rebind` (zero TOML/threads/`Arc<Mutex>`/shared global `BTreeMap` hot caches), (3) `Inbox<M>` + passive non-cancelling `wait_any` (NEVER destructive future-cancelling `select!`) + loop-top `#[blaze::hot_loop]` safepoints — <T> layout/comptime generics vs using/&dyn runtime capabilities, all OS syscalls and kernel FFI in blaze-sys, named and bounded waits, hangs turned into typed failures by the watchdog, errors that name the thing, panics that fail one job, nothing thread-bound across a `Need` park. Allocation by lifetime, what is persisted and why no state lives between requests are the `memory-and-data` skill. Load before writing or reviewing Rust in blaze's crates, especially OS/syscall FFI, `bstd`, actors/services, the scheduler, the request loop, a build's helper process, the store or anything concurrent."
---

# Writing blaze's runtime code

## no-fallback (rule 3)

No fallback, no legacy module, no silent trap stub, ever — across the entire codebase, compiler
backends, libraries, tools, and scripts alike. Keep strictly one best path; breaking changes are
explicitly welcome whenever they delete a worse path. **Stubs are NEVER allowed:** unbuilt
functions, missing lowerings, or unsupported constructs are always refused loudly by default
everywhere — zero silent trap stubs (`brk`/`ud2`/unreachable placeholders that defer compilation
errors into runtime crashes) and NO `--deny-stubs` opt-in flag (refusing stubs is unconditional,
never a toggle). When blaze can't do something it stops with an error naming what and where, never
quietly takes another path (rustc, a silent trap stub, a full link or rebuild instead of a patch, a
slower backend, an older cached result, a legacy shim, a default guessed for a missing value). A
fallback that only logs its reason is still a fallback. A change that touches an existing fallback,
trap stub, or legacy module deletes it or turns it into an error, and a bench or test that hits one
fails instead of timing the slow path. The same holds for the quieter forms, in blaze, its tools and
its scripts alike: a setting that is accepted and then does nothing (a profile's `strip` the linker
never honours) is refused or said, by name, every build; a command that cannot answer says why
instead of printing an empty table (a view that defaults to a build with no rows, a failed build
with no error row); a step that failed stops the script instead of letting the next step run on
stale output; a check that could not run is reported as not run, never as passed; a retry or a
default is written down where it happens with what it replaced. A loud error is the good outcome: it
names the one broken step, costs minutes and gets fixed; the quiet path costs days and is found by
accident. When you meet a quiet failure, make it loud in the same change (`guard-the-cause`). The
same goes for trying again: a step that failed is not run a second time in the hope it passes, a
missing cache entry that was promised a moment ago is an error naming the key rather than a silent
recompute, a second slower route to the same result is not taken when the first cannot be (make the
first work, or stop and name the case), and a check that disagreed is not rerun until it agrees.
What is not a fallback or a retry: a choice made once, up front, from stated facts and reported
(which way outputs are placed on this file system, decided when the store opens); a bounded protocol
that is the design itself and says so (a fetch that asks another source for a range after one sent
bytes that failed their hash, with the failure counted and shown); a deliberate second run that IS
the check (running a macro again from a fresh state to learn whether it is deterministic), whose
negative result is said to the user by name. When in doubt, fail: the person can act on an error;
they cannot act on a build that was silently slow or silently different. **Mechanically trip-wire
unavoidable bootstrap stopgaps (zero calcified workarounds):** if a one-release bootstrap stopgap is
truly unavoidable (across CI/release scripts, compiler/toolchain flags, runtime/protocol pins, or
migrations), it MUST be mechanically gated on the exact broken version, pin, or condition (`if pin
!= "<broken>" { fail("delete stopgap") }`) so bumping the pin or landing the fix forces immediate
loud deletion — never leave an undated or unbounded workaround behind.

## standard-structures (rule 12)

One choice per need, never a hand-rolled or std stand-in: for concurrent services and application
state, default to share-nothing `bstd::actors` (`ActorRef<M>`, `Inbox<M>`, exclusive
`TenantMemorySlice`/`BlockVolume`, Rule 98) and zero-LCD hardware-floor `bstd` primitives (Rule 99).
Reserve shared-memory synchronization strictly for low-level compiler/runtime internals where actor
sharding cannot partition the work: a lock is `blaze_core::lock::{Lock, ReadLock}` (with `Signal`
for a driver thread's condition), named where it is made (`Lock::new("store.packs", v)`), held only
for a field update and never across a query call, IO or a global allocation
(`blaze::lock_held_across_slow`); raw `std::sync` and `parking_lot` locks are banned in
`.clippy.toml` outside `crates/blaze-core/src/lock.rs`, and a contended wait records who waited
behind whom into the profile's `lock_waits` (`blaze debug locks` ranks them and says what to use
instead: actor ownership, arc-swap/RCU for reads, papaya for a shared map, an atomic for an integer,
a channel for a queue); a shared runtime map is `papaya::HashMap`; single-owner collections in ADTs
use **one canonical 0-byte-stored-allocator container per family** taking `using alloc: Alloc<'_>`
with `region`/`T in r` and automatic `DropWith<Alloc<'_>>` (`Vec`, `String`, `Soa`, `Map`, `Set`,
`OrderMap`, `OrderSet`, `Buckets`, `Lists`, `BitCol`/`SmallTagCol`, `Box`,
`VecDeque`/`FlatMap`/`BTreeMap`; never add new `Unmanaged*`, `Frame*`, `A*`/`B*`, or `<..., A:
Allocator>` duplicates — migrate existing ones toward unified `using alloc` types and delete
duplicates, see `docs/plan/design/using-alloc-unification.md`; hash tables use
`FixedState`/`KeyHasher`/`Blake3Hasher`); parallel same-length columns are `Soa<C>` (+ `soa!` +
`BrandedIdx<'len>` / `with_soa_branded`), fixed-`K` same-type partitions are `Buckets` (1 allocation
instead of `K` vectors), ragged rows are `Lists` (CSR, never `Vec<Vec<T>>`), dense
booleans/tags/flags are `BitCol` / `SmallTagCol` / `bstd::packed_flags!`, and heterogeneous enum
tables are `archetypal!`; results of parallel items come back from `blaze_graph::par` in order,
never pushed into a `Mutex<Vec>`; low-level runtime queues/channels use
`crossbeam::queue::{SegQueue, ArrayQueue}` / `crossbeam-channel`; a counter or flag is an atomic.
How a thread or fiber waits is `bounded-progress`. `BTreeMap` only where iteration order is part of
the output.

## sans-io-cores (rule 14)

**Functional-first 85/15 core idiom:** prefer pure functional data transforms (~85% of core logic:
`using {}` / `using out: Alloc`, `Soa`+`Idx` pipelines, `map`/`filter`/`reduce`/`tabulate`, linear
FBIP, `bstd::automaton`/Datalog) inside `#![blaze::sans_io]` cores, confining explicit mutation
(`&self.{mut a}`, `region`, `x.do`) to the ~15% inherently stateful seams (hash tables, rings,
WAL/CAS, OS drivers). Every core (a scheduler decision, a protocol, a retry or backoff policy, a
lease, a maintainer's plan) is a synchronous state machine that reads time only from an injected
clock (`advance_clock(now)`), owns no socket, file, thread, timer or sleep, and hands back decisions
and deadlines (`take_decisions`, `next_deadline`). Drivers do the IO and stay thin. A test replays a
transcript with no real clock, and a deterministic simulation test drives the core through
`blaze_core::sim::Sim` (`testing` skill): a core that does its own IO cannot be simulated, so it
cannot be proven. Protocol code is a core too: an HTTP client or server, TLS (through rustls's own
byte-in/byte-out `Connection`, never `tokio-rustls`), the client's wire protocol to a build's helper
process, a shared-cache or registry client. Its interface is bytes in, bytes and events out, so any
IO backend can drive it by writing one thin driver, with no change to the core. A dependency that
ties protocol logic to one runtime (hyper's connectors, hyper-util, reqwest, tokio-rustls) is
replaced by a core and a driver, not wrapped. Persisted state is a core too: a writer of files that
must survive a crash (a manifest, a journal, a history, a store) asks for each write, sync, rename,
delete and lock as a blaze-core `Effect` and takes `Completion`s, so `Sim` sees every one and can
tear what was not synced; its durability is the order of the effects it emits, never a direct
`fsync`, `F_FULLFSYNC` or `flock`. Each core module carries `#![blaze::sans_io]` and
`#![deny(blaze::sans_io_core)]`: the lint walks every call the module makes, through workspace
functions, and refuses the clock, `std::fs`, `std::thread`, `std::net`, `std::process`, `std::env`,
OS randomness and `libc`/`rustix`/`nix`. What a core needs of its process beyond IO (its pid,
whether another process lives, symbols to name a stack) comes through a trait the driver implements,
passed via `using` / `&dyn` or a strategy parameter: calls through it are the driver's, not the
core's. Drivers are separate, unmarked modules, so the exemption is by module, never by an allow on
a line. A core's errors carry the path the driver will report, and a step that waits on no effect is
a typed error (`bounded-progress`). There is no part of blaze this does not cover: the request loop
(one command's process), a build's helper process (no `watch`: nothing builds unless asked), the
build plan and the scheduler, the file watcher, the store, the linker's writes, the launcher, the
client, the hub. Logic that does its own IO (reads a file, the clock or the environment, starts a
thread or a process, opens a socket, sleeps) is not finished work, whoever wrote it and however long
it has been there. When you meet such code in what you are changing, cut the seam in the same change
without being asked: the decisions go into a core, the IO into a driver that only performs effects
and returns completions; when it is too large for the change, record a fact/gotcha in
`agents/kb/facts.jsonl` via `scripts/src/bin/kb.rs` naming the file and what blocks it, and record a
decision row if it needs one. One implementation, the real one: the code that ships is the code the
simulation runs. A fake, mock, stub, test double or second model written because the real code could
not run in a test (a simulated request loop beside the real one, a toy scheduler in a test, a
hand-written in-memory store with its own logic) is a duplicate (`one-concept-one-home`) that proves
nothing about what ships: make the real code sans-IO, drive it with `Sim`, and delete the fake in
the same change. What stays outside the cores is only the drivers, and a driver holds no decision:
no branch on state, no retry, no ordering choice; if a driver needs a test of its logic, that logic
belongs in the core. The same unifying goes for two cores that decide the same thing: merge them and
ban the removed name.

## every-wait-says-what (rule 15)

Merged into rule 18, `bounded-progress` (`runtime-code` skill).

## bounded-progress (rule 18)

Bounded by construction: every resource and every wait has a bound written in the code, not hoped
for. A bound on each loop is not a bound on the work: bounded loops nested in each other multiply.
So anything on the answer path that searches (a solver, a prover, a fixpoint) charges one budget
that is a function of its input's size, counted in steps and never in time (the result is then the
same on every machine and run, `deterministic-output`), and ends in a typed outcome when the budget
runs out; a test holds the work used to that bound and to near-linear growth (work at twice the size
within a stated factor). Memory is workers times a small frame (`one-memory-measure`); a wait has a
deadline and a name (below); a retry, where a protocol allows one at all (`no-fallback`), has a
count; a table, queue or cache has a cap, with what happens at the cap stated; an agent's command
has a timeout (`every-command-has-a-timeout`). How: when you add a loop, a collection that grows
with input, or a wait, write its bound in the same line and a test that reaching it gives the typed
outcome. Every loop that waits for progress (a solver, a fixpoint, a readiness probe, a retry, a
build's rounds) has a bound (fuel, depth or a deadline from the injected clock) and ends in a typed
outcome: done, or a failure naming what it was doing, the goal or key, and how far it got. Never an
open loop whose only exit is success, and never a spin with no cap. What no bound in the code
catches, the watchdog does (a sans-IO core; the daemon's went with the profile crate on 2026-11-27,
end-state.md D178, so a new one is owed): a task that has not moved for the bound of what it waits
on, a cycle of waits, and a task started again and again for the same work with no input changed
(`again`). Each is a hang, and a hang is a bug: the watchdog fails the build with a typed error that
names the task, what it waits on or repeats, how long and how often, writes it to the command's
profile and prints its path, so the person sees one line and a file to read, never a build that just
runs on. A new kind of wait or a new loop over rounds feeds the watchdog in the same change, with a
test that a planted hang of that kind is reported. A hang found by hand (a person or an agent saw it
hang) is two bugs: the hang, and the watchdog not catching it; fix both. How an agent's own commands
are bounded is `every-command-has-a-timeout`. Every blocking wait names what it waits for: it opens
a span naming the awaited key, lock, channel, IO or child, and its owner when known; a wait with no
name, and worker time covered by no span, are bugs the profile test fails on. A thread blocks in the
kernel only through `blaze_core::wait`, which takes an absolute `Deadline` on the injected clock (a
driver's `now()`), recomputes the time left from that clock before every system call, treats an
interrupted (EINTR) or spurious return as a retry, and ends in a typed outcome (`Waited::Ready` or
`Waited::Deadline`), with fuel for a clock that does not move. `Driver::poll` takes that `Deadline`,
never a relative timeout, so no layer restarts one. The kernel's waits (`poll`, `ppoll`, `select`,
`epoll_wait`, `kevent`, `nanosleep`, `usleep`, `sleep`, ...) are banned in `.clippy.toml` outside
`crates/blaze-core/src/wait*`, each with its `blaze_core::wait` replacement; io_uring waits pass a
signal mask that blocks every asynchronous signal but the stop signals. Only IO driver threads and
the pool's idle park block in the kernel: a fiber that waits, with a deadline or without, parks on
the scheduler (a key, a counter, a job, a timer on the driver's wheel), never a `Condvar`, a channel
receive, `thread::sleep` or a raw `spin_loop`; elsewhere a spin is the one bounded spin-then-park
helper. Nothing sends a signal to a pool or driver thread: the sampler reads the kernel's samples
(Linux `perf_event_open`) or stops the thread (macOS `thread_suspend`). The DST in
`crates/blaze-core/src/wait/tests.rs` interrupts every wait and checks that it ends by its deadline,
with a planted relative-timeout retry it must catch.

See [docs/plan/design/deadline-waits.md](../../../docs/plan/design/deadline-waits.md).

## errors-name-the-thing (rule 19)

An error names the item it is about (the function or instance with its path, the crate, the key, and
the file and line, worked out from the item-relative position when it is printed:
`item-relative-positions`) and the rule that refused it, in the message itself. "a template made
against 6 references is given 7" is unfinished until it says which function and which template.
**Lossless union errors (`ErrA | ErrB`):** never swallow underlying causes via lossy `map_err(|_|
Generic)` — preserve causal provenance with structural union errors (`ErrA | ErrB` /
`bstd::define_union!`) or attached causes (`own-the-language`, `one-concept-one-home`).

## panics-fail-one-job (rule 20)

A panic inside a job (a query, a codegen unit, a proc-macro evaluation) fails that job's units with
a typed error naming the panic and the job; keep-going (the default; `--fail-fast` opts out) keeps
building the rest, the command still writes the records of what succeeded and exits with the errors,
and a build's helper process keeps serving. Formatting an error must not panic: render what needs
the database while the database is attached.

## no-wait-across-thread-locals (rule 27)

A fiber can resume on another thread after any wait, so nothing held across a wait may be tied to a
thread: no thread-local borrow, lock guard or `Rc`. Mark regions that must not wait with `NoWait`;
read thread-locals in `#[inline(never)]` functions that end before any wait.

## deadline-waits (rule 44)

Merged into rule 18, `bounded-progress` (`runtime-code` skill).

## macos-private-apis (rule 45)

On macOS, use any private or undocumented interface (Mach calls, libsystem and libdispatch
internals, `__ulock_wait2`, `kevent_qos`/`kevent_id` workloops, `sandbox_init_with_parameters`,
kperf, `thread_selfcounts`, `proc_info`, ...) where it is more efficient or more capable than the
public one, and the public one where it is the better (`os_sync_wait_on_address_with_deadline`'s
absolute deadline over `__ulock_wait2`'s relative one). Each use carries a comment naming the symbol
and why it wins, and a test that resolves the symbol at run time and fails naming it if it is gone,
so an OS update that removes it fails loudly in CI. There is no public-API fallback (`no-fallback`):
a missing symbol is an error naming it. Which are in use and which are next is in
docs/plan/design/deadline-waits.md.

See [docs/plan/design/deadline-waits.md#macos-private-apis-rule-macos-private-apis](../../../docs/plan/design/deadline-waits.md#macos-private-apis-rule-macos-private-apis).

## type-then-lint-then-rule (rule 73)

When you see suboptimal, WET, drifted, slow, or error-prone code (yours, a lane's, or existing in
the tree), diagnose **why** it was written that way and make the old/slow way impossible along this
strict ladder, deleting old paths in one whole-port (`whole-ports`), then sweep the whole class and
land it agentically (PR + smoke + admin-merge). (1) **Language/`#[comptime]` or `bstd` primitive ->
closed/proof type** so the wrong, slow, copying, or duplicated code cannot even be written: `using`
explicit capabilities, `machine` protocol/state-machine types, `#[blaze::linear]` obligations,
`#[repr(wire)]` zero-copy wire layouts, `#[repr(soa)]` cache-line-packed layouts, unified `using
alloc` `bstd` containers (`Soa`, `Buckets`, `Lists`, `BitCol`), `#[comptime]` reflection
(`bstd::reflect::Enum`), an allocator parameter with no default, a position type that is
item-relative, a lock that cannot be made without a name, a key type built only from all its inputs,
one home for a closed vocabulary, a tool whose only mode is the right one. Embrace the newtype: when
a number, a string or a `bool` means something (an id, an index into one table, a byte offset, a
line, a length, a count, a tick, a size in bytes, a percentage, a name of one kind), wrap it, even
for one use, and when in doubt, wrap; it costs nothing at run time. A key, a digest or an id is its
own type per kind (a digest per record kind, a dense id per table), never raw bytes, a `u64` or a
`usize`; a length, an offset or a count has checked arithmetic; item-relative and absolute positions
are two types (`item-relative-positions`); a state is an enum or a typestate, not a flag beside the
data; a unit (bytes, pages, nanoseconds) is in the type. A value that must be handed over or
consumed (a lease, a reservation, a write to commit or abort) is linear (`#[blaze::linear]`):
dropping it is an error. What was checked is a proof type only its checker can make (`verify-once`).
At function and capability boundaries, a bare `bool` flag is a two-variant enum or a
`#[blaze::args]` options struct (`options-struct`), adjacent parameters of one primitive type are
avoided (`blaze::bool_param`, `blaze::swappable_parameters`, `blaze::primitive_meaning`), a result
is a named struct, never an anonymous tuple like `(Option<T>, bool)` or `Option<(A, B, C)>`
(`blaze::anon_tuple_return`), and capabilities narrow monotonically (`Dir<ReadOnly, Flat>`, `Leaf`,
`Budget`). Where the language cannot state the type, extend the language (`own-the-language`). (2)
Where no type can hold it, make it loud: the wrong thing fails at once, naming itself. (3)
**Deny-by-default compiler lint or ambient ratchet** — a `blaze-lint` with a MachineApplicable fix,
a `.clippy.toml` ban with a `replacement` (`edit-rust-by-syntax`), an `ambient` ratchet
(`scripts/src/bin/ambient.rs`), a gate check, or a simulation invariant — deny by default and sweep
the whole tree in the same change. (4) **Instruction/skill/rule last:** only last, a line in
`AGENTS.md`, a skill, or a how-to, because prose relies on its reader and is the
weakest guard. Design every API so the obvious call is the correct one: the safe form is the short
one, and the risky form is longer and named for its risk. Before adding a lint, list the lints that
already cover the same mistake (`.clippy.toml`'s bans, clippy's own lints) and extend the one that
covers it, or say in the change why none does.

## nothing-ambient (rule 75)

Nothing a computation depends on is ambient. The allocator (`bump-allocate`), the clock (an injected
clock: `sans-io-cores`), the environment (variables, the working directory, the host's settings:
read once by a driver and passed in as a typed value), randomness (a seed passed in and printed with
a failure), a hasher's domain and seed (`blaze_hash`'s named hashers and `SipKey`, never
`RandomState` or a default), and the authority to do IO (a driver or a capability parameter, never a
free call to `std::fs`, `std::env`, `std::net` or `std::process` from logic) are each passed in and
named where they are used. A default that hides the choice (`Vec::new`, `Instant::now()`,
`env::var`, `thread_rng`, `HashMap::new`) is the bug even when it is right today: the reader cannot
see it, the simulation cannot replace it, and a key cannot cover it (`keys-cover-every-input`). How:
take the thing as a parameter or a type parameter; read each ambient source in exactly one driver
and pass the value on; ban the ambient form in `.clippy.toml` with the explicit replacement
(`edit-rust-by-syntax`); an item that must keep one says why with `#[expect(.., reason = "..")]`.

## strategy-is-a-type-parameter (rule 78)

**Generics vs capabilities (`<T>` vs `using`/`&dyn`):** use `<T>` generics for data layout,
constructors, value types, `comptime`, and static strategy/oracle seams (planted-bug controls,
equality-tested pairs); use `using` / `&dyn` for runtime capabilities, IO drivers, and dynamic seams
(`Optimizer` CHA/PIC devirtualizes hot sites, avoiding monomorphization bloat without paying
indirect-call overhead on hot paths). Where blaze can do one thing several ways (keep results
resident or not, run a task here or on a remote worker, how outputs are placed, or a planted-bug
control), put the choice behind one seam so code on either side does not know which implementation
runs, choose once up front from stated facts and report it (`no-fallback`, never switch mid-run,
never a `cfg` split that leaves one side uncompiled), and test every implementation observationally
equal under simulation: the same requests give byte-identical records and answers (`Resident`
refines `RecordsOnly`), with a planted divergence the test catches. How: name the trait for the
decision or capability, not for an implementation, and put the equality test beside it.

## options-struct (rule 83)

A type made from more than one input, or with any tunable, has ONE constructor, `T::new(opts)`
(`T::try_new` when making it can fail), which takes one plain struct of named public fields,
`<Type>Opts`: never a family of names (`new_in`, `with_capacity_in`, `with_hasher_in`,
`with_capacity_and_hasher_in`, `from_iter_in`), a builder, or positional flags. A field WITHOUT a
default is a decision the caller must write: every capability (the allocator, the clock, randomness,
a grant), every strategy (the hasher, an ordering) and any input with no value that is right
everywhere. An input that changes what the reader should expect of cost or behaviour is written too,
even when its usual value is nothing: a table's `capacity: Option<usize>` has no default, and most
calls say `capacity: None`. A field WITH a default (`pub shards: usize = 64`: nightly's
`default_field_values`, named in the crate's features, and on unasked in a blaze edition) is only a
tunable almost no caller should think about, its default safe and stated in its doc. The call names
what it sets and takes any such rest by `..`: `Map::new(MapOpts { hasher: FixedState, alloc: frame,
capacity: None })`. An options struct is a call's named arguments and nothing else: it is marked
`#[blaze::args]`, and a value of it is only ever written as a struct literal directly in the call
that takes it, never bound by a `let`, kept in a `const` or `static`, held in a field or returned
from a helper (lint `args-inline`), so every choice is read at the call. The same holds for a
function with a flag, an optional input, two parameters of one type or more than three parameters:
it takes one struct of named fields. A conversion from one value (`from`, `as_*`) and a hot leaf
with one or two distinct inputs stay positional. Length at the call is not a cost: models write and
read this code, and a name at the use is where a mistake is seen. bstd's API follows this wherever a
thing is made, and blaze's own crates use it (`blaze-uses-its-extensions`). blaze builds it: a
struct expression with `..` and no base takes each unset field's default, a constant of the field's
type.

## syscalls-in-blaze-sys (rule 87)

`crates/blaze-sys` is the one home for all OS syscalls, Mach/libproc/sysctl/POSIX/Win32 kernel FFI,
and raw kernel struct layouts (`one-concept-one-home`; Linux via raw syscalls with no libc, macOS
via `libSystem`, Windows x86_64 & arm64 via `raw-dylib` Win32/ntdll exports). Every operation in
`blaze-sys` is `#![no_std]`, zero-alloc, and typed per operation (`#[blaze::noalloc]`,
`#[blaze::nopanic]`, returning `Result<T, Errno>` or `Result<T, WinError>`), never a raw passthrough
or implicit retry. App, runtime, and driver crates MUST NOT declare inline `extern "C"`
kernel/libc/libproc/sysctl/Mach/POSIX/Win32 bindings or duplicate raw OS struct layouts
(`#[repr(C)]` `kinfo_proc`, `proc_taskinfo`, `rusage`, `stat`, `kevent`, etc.); when a driver needs
a syscall or kernel query that `blaze-sys` does not yet expose, add the typed operation to
`crates/blaze-sys` first (`own-the-language`). On macOS, any new `libSystem` import must also be
recorded with its reason in `tools/ratchets/blaze-sys-libsystem.txt` (checked by
`scripts/src/bin/sys_imports.rs`; private symbols also follow `macos-private-apis`). Higher-level OS
framework bindings that are not kernel syscalls (UI/GPU/AppKit/Metal/IOKit/CoreGraphics) stay in
their thin host driver crate rather than `blaze-sys`.

See [docs/plan/design/sys.md](../../../docs/plan/design/sys.md).

## flag-jank-or-monumentous-in-all-caps (rule 89)

Never quietly slip in a hacky workaround or partial stopgap, or silently sink into a monumental
multi-day undertaking. If you cannot solve something the proper way (you are considering a hacky
workaround just to get it working) or you find the proper fix is a multi-day task whose scope the
user may not yet realize, flag it clearly upfront in plain English (no ALL CAPS shouting): (1) what
is a workaround or multi-day effort, (2) why the proper fix is huge or blocked, and (3) the options.
Then carry on with the long-term design (`sota-first`, `own-the-language`) without waiting for an
answer; an interim form is marked and listed as `own-the-language` says. Stop and wait only when the
next step cannot be undone (deleting data, a published interface, a change of direction).

## narrow-collection-views (rule 91)

Do not pass bare `&mut Vec<T>` across trait or API boundaries when the callee only needs one narrow
role — consuming a batch (`Driver::submit`), appending outputs (`Driver::poll`,
event/decision/diagnostic sinks), or iterating. Bare `&mut Vec<T>` grants over-broad authority
(pushing into a consume-only queue, clearing/mutating an append-only output, or returning a
mismatched count) and hard-wires `Vec` and its allocator into the signature. Wrap the caller's
reusable buffer in a minimal-capability newtype view (drain-only / `IntoIterator` for consumers,
push-only `Sink` tracking count for producers) so callers keep zero-alloc buffer reuse while backing
storage can move freely to `blaze_own::Vec`, `Soa`, or archetypal per-variant storage without
touching callers.

## rename-surprising-methods (rule 92)

Whenever you encounter a method, function, type, or flag and mispredict what it does — its side
effects, ordering, durability, allocation/time complexity, or error behavior — before reading its
implementation, treat the misprediction as a defect in the name itself. Immediately rename it to an
unambiguous name that makes the real behavior obvious at the call site (e.g. `unordered_iter`,
`drain_by_variant`, `insert_shift`, `remove_swap`, `write_unsynced`) and port all callers in one
batch (`whole-ports`). Never leave a misleading name behind with a doc comment hoping the next
reader checks the body.

## no-manual-enum-from (rule 93)

Never hand-write repetitive `impl From<Inner> for Enum` boilerplate (or manual tag/variant dispatch
tables) for enum variants. Use `bstd::define_union!` for concrete error/value union enums (which
generates `From<Member>`, `Display`, `Error`, `narrow`, and `widen_into` in one declaration),
`bstd::enum_from!` (`bstd::comptime`) for generic/lifetime/mixed enums, `bstd::enum_tags!` for dense
variant tags/names, or Blaze's `#[comptime]` reflection (`inline for` over variants). For
`#![no_std]` leaf crates below `bstd`, define a tiny local declarative `macro_rules!` helper rather
than repeating `impl From<T> for E` blocks by hand.

## refactor-friction-by-construction (rule 96)

After every research pass or code change, pause and ask two questions: (1) What took extra reading
or cross-file archaeology to understand (oversized god-files, sprawling multi-argument functions,
duplicated setup, unclear ownership or lifecycle boundaries)? (2) Which invariants were fragile or
enforced only by convention/call order (a value that looks usable before a setup step ran, a
snapshot that goes stale across a mutation, a second call that silently overwrites an earlier
write)? Do not leave a mental note or a doc comment hoping the next reader catches it: fix the
friction by construction — split oversized files into cohesive phase submodules, collapse repeated
parameter bags into one context/session struct, and replace implicit call-order invariants with
proof/typestate types (`type-then-lint-then-rule`, `verify-once`, `rename-surprising-methods`) — so
every future reader understands the module in a fraction of the time and cannot express the wrong
order.

## direct-style-actors (rule 98)

**Generic Rust `std` vs `bstd` `.do` actors (never confuse the two):** Generic Rust `std` compiled
with base-relative offset-addressed AArch64 SFI (`x26` base + in-slice shadow stack + `x23`
`std::sys::pal::ix` hostcalls) IS already sandboxed, deterministic, and 100%
relocatable/live-migratable across nodes at native speed without WASM. `bstd` `.do` actors build on
top of that to add **zero-disconnect V1->V2 live code hot-reload**, **10-100x smaller slices**, and
**compile-time `using` capabilities**. Write concurrent, networked, and serverless services
(game/world shards, RPC gateways, stateful workers) with **share-nothing ownership** over Blaze's
**3 minimal, orthogonal PL primitives** in `bstd::actors` — explicitly **forbidding destructive
future-cancelling `select!`**: (1) **Straight-line `.do` for linear phases (free typestate):** write
parameterless `fn main() using ...` (`using tcp: TcpListen<25565>, actors: Actors`, zero `state:
&mut S`, zero TOML actor wiring, zero callback-trait boilerplate) so normal locals (`let mut world =
World::new();`) hoist automatically into `main`'s `.do` coroutine frame and pack into an exclusive
relocatable `TenantMemorySlice` alongside an exclusive `BlockVolume` of flat bounded slabs/arrays.
(2) **`actors.spawn` for independent concurrent lifecycles (share-nothing zero-sharing):** never
reach for `Arc<Mutex<...>>`, raw OS threads, or shared global `BTreeMap` caches on hot paths;
communicate across actors solely via typed `ActorRef<M>` messages or lock-free rings, transfer live
TCP sockets via `tcp.rebind(conn, actor)`, and move entities linearly across shards with zero
duplicates and zero disconnects. (3) **`Inbox<M>` + passive non-cancelling `wait_any`
(`wait_any2`/`wait_any3`) + loop-top `#[blaze::hot_loop]` / `hot_safepoint()`:** for non-linear
multi-input actors, match exhaustively on `inbox.recv().do` or wait passively on `Waitable` handles
(`TcpListen<PORT>`, `ConnHandle`, `Inbox<M>`, `Timer`) without ever starting or cancelling an
in-flight computation (eliminating Tokio cancellation-safety bugs and keeping linear `io_uring`
buffers, `blaze-sim` DST, and zero-disconnect live machine-code hot-reload 100% sound). Reserve pure
data-parallel `par_map` / `GpuDispatch` only for rare un-splittable compute hotspots where actor
sharding cannot partition the work.

## hardware-floor-bstd (rule 99)

**2040 LLM-First, Zero-LCD, Hardware-Floor `bstd` Philosophy:** Never design `bstd` around a
Lowest-Common-Denominator (LCD) POSIX/portable ceiling. (1) **Zero-LCD Hardware Floor per Target:**
Every platform compiles to its optimal native primitives — **Linux** (`io_uring`
`URING_CMD`/`SEND_ZC`/`RECV_MULTISHOT`/`PBUF_RING`/`IOPOLL`/`RWF_ATOMIC`, `AF_XDP`, Mellanox
`uverbs` RDMA, `FICLONE`, `FALLOC_FL_PUNCH_HOLE`, `getdents64`, KVM), **macOS** (`kqueue`,
`clonefile`, `F_BARRIERFSYNC`, `F_PUNCHHOLE`, `getattrlistbulk`, `F_NOCACHE`, `Hypervisor.framework`
anonymous-only, Metal unified memory), **Windows** (`IOCP`, Winsock `RIO`, `ReFS` extents,
`FSCTL_SET_ZERO_DATA`, `NtQueryDirectoryFile`, `WaitOnAddress`, Job Objects/AppContainer, `WHPX`),
and **Bare Metal / Unikernels** (direct pure-Rust NVMe 64B SQE/16B CQE, NIC rings, MMIO/interrupts).
(2) **Zero-Cost vs Optimal Raw Syscalls:** Build thin static abstractions (`comptime`, probed
`FsCaps`/`MachineCaps`, `using` capabilities — zero vtables, zero heap, zero hidden copies) that
emit identical instructions and syscalls to optimal hand-written platform code. (3) **First-Class
Native Escape Hatches:** Where no lossless portable abstraction exists, expose the platform-specific
primitive directly as a typed capability (`bstd::os::{linux,macos,windows,baremetal}` / `blaze-sys`)
instead of a leaky lowest-common-denominator wrapper. (4) **2040 LLM-First Explicitness:** Favor
strict, verbose, self-documenting types — policy enums (`CopyPolicy`, `BypassPolicy`, `FuaMode`),
strong domain newtypes (`Lba`, `MrKey`, `NumaNode`, `ByteLen`), `#[blaze::linear]` proof/obligation
types, and explicit `using (...)` capabilities — over terse `bool` flags, bare integers, or silent
fallbacks. LLMs handle platform specialization and explicit types effortlessly; ambiguity and silent
degradation are what cause bugs.

See [docs/plan/design/std.md](../../../docs/plan/design/std.md).

## pipeline-dont-barrier (rule 100)

**Open your third eye to barriers — speed-of-light streaming (`Max(stages)`, never `Sum(stages)`):**
Eliminate stop-the-world barriers (`for level in levels`, fixed-size batch wavefronts,
fetch-all-then-run, compile-all-then-link, finish-all-then-upload, sequential probes, multi-RTT
handshakes) across network, disk, CPU, build phases, and agent coordination so idle cores and
blocking RTTs converge to zero whenever dependencies exist only at item, key, or edge granularity.
Apply this across every pipeline domain: (1) **Remote CAS, CI & network protocols (rethink
clean-slate to the silicon & speed-of-light floor):** never default to generic TCP/HTTP, legacy
cache tarballs, sequential probes, or multi-RTT handshakes when the hardware can do better; exploit
kernel-bypass NIC rings (`io_uring` `SEND_ZC`/GSO, `AF_XDP`, Mellanox `mlx5` Direct Verbs /
`BlueFlame` MMIO / 1-sided RDMA on lossy switches), custom 0-RTT UDP + FEC, pre-registered zero-copy
DMA/NVMe, overlapped prefetch while scanning/parsing locally, single-flight framed streams,
content-addressed Bloom/batch deltas, speculative multi-source racing with proactive cancellation,
cooperative BDP work-stealing, and in-flight CAS/index delta pushes as items finish (under bounded
concurrency) instead of uploading only after the whole build or test suite completes. (2)
**Compiler, LTO & parallel DAG phases — beware of stragglers (no fixed batch barriers + LPT
heaviest-first):** Fixed-size batches (such as 4096-item wavefronts) and lock-step topological level
barriers stall every other core waiting on the slowest straggler. Always schedule multi-item
front-end, typeck, codegen, bottom-up SCC LTO, and parallel batch work with continuous Kahn
in-degree ready queues and forward-wake notifications (zero batch barriers: each item wakes its
immediate dependents the moment `in_degree == 0`) **AND** dispatch the heaviest/largest items first
(**LPT — Longest-Processing-Time-first**, ordered by size, IR/AST weight, or prior profile cost) so
tiny items fill the tail gaps instead of one giant straggler hanging off the tail. (3) **Build
scripts, subprocesses, OS IO & agent coordination:** drive independent `build.rs`/macro runs,
directory walks, file reads, `io_uring`/`kqueue`/`IOCP` submissions, and disjoint parallel agent
task DAGs through non-blocking FIFO/LPT queues and readiness rings so CPUs and lanes stay busy while
kernel/disk/socket/peer operations are in flight. (4) **Type-level streaming interfaces (mechanism
over prose):** expose streaming contracts (`Need` parks, `machine` state machines, `#[repr(wire)]`
zero-copy frames, push-only `Sink`/drain-only queue views, per-item callbacks or ready-item
channels) rather than stop-the-world batch signatures (`fn phase(all: Vec<A>) -> Vec<B>`) so callers
cannot accidentally materialize a phase barrier. Synchronize only on a true semantic dependency (an
item's exact inputs, an atomic commit/generation flip, or a user-requested final summary), and
confirm in `.blaze/profile.txt` spans that IO/network waits overlap CPU busy time and tail
utilization stays high instead of stalling behind one straggler.

## failing-e2e-first (rule 102)

**No Unit-Tested Islands & Red-to-Green Vertical E2E Gate (all domains — compiler passes, runtime
subsystems, transports, CLI, UI):** Building isolated passes, drivers, handlers, or endpoints whose
crate-local unit tests pass while the live production seam stays unwired (or routing a demo through
a legacy macro/path to get green output) is a **false completion**. Enforce four structural
invariants across every domain — (1) language/compiler passes (`parser -> body-build/typeck -> lower
-> IR -> backend`), (2) runtime subsystems, transports, caching/incremental/remote-CAS/protocol
handlers, and (3) `bstd`/CLI/UI/GPU drivers and apps: (a) **Live non-test caller required
(`blaze::test_only`):** every new production pass, driver, or handler MUST have a live non-test
caller wired into its real production entry point — never leave production code reachable only from
`#[cfg(test)]` (enforce via `blaze::test_only`); (b) **Never silently discard decision/session
values (`#[blaze::linear]` / `#[must_use]`):** decision structs, session guards, handles, and plan
outputs returned by cores or builders must be linear/must-use and actually consumed by the caller —
never dropped unread or replaced with no-op placeholders; (c) **Zero hardcoded stub callbacks
(`no-fallback`):** never ship production wiring backed by stub closures or placeholder probes (such
as always-`NotFound` lookups, empty fetchers, or constant-`false` gates) that make tests compile
while bypassing real behavior; (d) **Trace live callers & write a failing E2E acceptance test
FIRST:** before writing implementation code or fanning out parallel lanes on any user-facing or
cross-layer feature/fix, grep/inspect from the real production entry point down to the backend to
verify every middle seam, write one minimal failing E2E acceptance test exercising the exact
capability through the real production entry point with zero legacy/macro shortcuts, and observe it
failing on the missing seam before implementing. Crate-local unit tests are inner-loop diagnostics,
not completion — a task is NEVER done (and you NEVER stop after a partial "Wave 1" PR) until the E2E
test passes end-to-end through the real new path and any replaced legacy path is deleted
(`whole-ports`).

## author-lints-vs-optimizer (rule 103)

**3-Layer "Author/Lints vs Optimizer" Contract:** Keep strict ownership boundaries between source
authoring/checking, deterministic abstraction erasure, and silicon lowering: (1) **Author +
types/lints own layout, effects, and algorithms:** express data layout (`#[repr(soa)]`, `Soa<C>`,
`Buckets`, `Lists`, `BitCol`), purity and effects (`#[blaze::pure]`, explicit `using` capabilities,
`#![blaze::sans_io]`), explicit allocation (`using alloc: Alloc<'_>`, `region`), and algorithmic
complexity directly in source and types. Never ask the optimizer to guess data layout or rescue bad
imperative code — enforce layout, effect, allocation, and algorithmic discipline at check time via
types and deny-by-default lints (`type-then-lint-then-rule`), and surface hot optimization blockers
via PGO-guided diagnostics (`blaze-lint::pgo`, `pgo-by-default`) instead of adding slow, brittle
heuristic heroics to the optimizer. (2) **Write high-level functional composition; the optimizer
guarantees zero cost:** prefer pure, high-level expressions (`.iter().map`/`.filter`/`.fold`,
`zip_exact`, associative `reduce`, `machine`, `#[repr(wire)]`, `Soa`+`Idx` transforms;
`sans-io-cores`) whose abstraction the optimizer deterministically erases — `defunc`, inlining,
SROA, `PURE` hoisting, `stream_fusion`, `bce_hoist`, and TCO — down to the same tight IR as
hand-lowered scalar code. When high-level functional code fails to erase cleanly, fix the
deterministic erasure pass in the optimizer rather than regressing first-party code to brittle
hand-unrolled imperative loops (`own-the-language`). (3) **Optimizer alone owns silicon lowering:**
register allocation, SIMD/GPU vector width (`NEON`/`SVE`/`SME2`/`AVX`), loop unrolling, and
instruction scheduling belong in the compiler (`blaze-lir` / `blaze-emit`), not hand-tuned in user
code (outside isolated hardware-floor `bstd`/driver escape hatches where no portable abstraction
exists, `hardware-floor-bstd`). Keep automatic layout/allocation rescue passes (auto-SoA,
heap-to-stack) cheap and bounded strictly as a safety net for third-party `crates.io` code — never
as a crutch for first-party code.

