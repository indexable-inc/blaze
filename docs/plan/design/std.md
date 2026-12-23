---
status: plan
summary: "blaze's own standard library, written from scratch on core alone (`no_std` without `alloc`; no global allocator is reachable, D173). No ambient authority (main names each capability it uses and every function touches only what it is handed), sans-IO underneath (one Io over io_uring, kqueue, IOCP and the simulation), records read in place with the page cache as the only cache, and every blaze crate moves onto it. Built so far: blaze-core's drivers and bstd's S1 interface; the efficiency pieces, the file model and the rest are marked built or to build where they are described."
date: 2026-11-10
---
# bstd: blaze's standard library

bstd is the library part of [the goal](../../philosophy.md#the-goal): an algorithm, its limits and its
tuning are worked out once, and a program names them in one call. The cost is what a call must still
say: its allocator, its authority, how durable a write is. Those change the answer, the safety or a
limit on resources, so bstd never leaves them out.

bstd targets every blaze crate and eventually the blaze edition’s `std`.
`crates/blaze-core` implements drivers and `crates/blaze-std` the S1 interface.
[std-bstd-bridge.md](std-bstd-bridge.md) covers incremental Rust-edition adoption via a shared
`#![no_std]` core.

- Use `core` alone without `alloc`, global allocator or Rust `std` (D173).
- `main` requests individual capabilities (D104). Signatures bound authority.
- Effects go to one driver. Each task’s `Cx` carries deadline, cancellation, span and scratch.
- One canonical lock, map, channel, clock, wait and error shape.

```rust
// Each grant is named in the signature (D104): the folder `data`, the variables `env`, the
// network `api` and the clock; `blaze run` refuses to start it without the grants it lacks.
fn main(cx: &Cx, data: Dir<ReadWrite>, env: Env, api: Net, clock: Clock) -> Result<(), Error> {
    let cfg: Dir<ReadOnly> = data.read_only();               // narrow
    let key = StripeKey::from_env(&env.only(&[var!("STRIPE_KEY")]))?;
    let api = api.connect_only(host!("api.stripe.com:443"));   // one host
    let cx = cx.until(clock.after(Duration::from_secs(5)));   // a deadline only shrinks
    charge(&cx, &key, &api, &cfg)
}

// charge cannot open files outside cfg, write, read other variables, dial other hosts,
// run past its deadline, or allocate anywhere but its task's memory.
fn charge(cx: &Cx, key: &StripeKey, api: &Net, cfg: &Dir<ReadOnly>) -> Result<(), Error> {
    with alloc = cx.frame() {
        let mut body = std::cap::Vec::new();
        ..
    }
}
```

## End state: efficiency

Targets below. “Pieces” tracks implementation. Verify untested platform claims (rule 45).

**(a) Files.** Keep ops out, events in. Costs come from the queue, world lock (4–6 acquisitions per call,
held across blocking poll, ~1 effect in flight) and two macOS thread hops. Backend match costs ~1 ns.

- One `Files` seam, two instantiations (rule 78), driver equality tests. Simulation keeps its queue.
  macOS runs stat/open/pread/close/getattrlistbulk inline on pool workers. Linux uses one io_uring
  per worker (Threads 7), linked `OPENAT` to a fixed slot, `READ`, `CLOSE` (uring/files.rs).
  Clock reads avoid locks. Pass caller buffers and thread-local path text or a `Names` column.
- Small files use `openat(dirfd, leaf)`, `pread` stamp size + 1, `close`. Three calls, zero copies
  (today six calls, two trips). One Linux submission per batch. Spread macOS batches over workers,
  verify `F_RDADVISE` before cold batches. Never set `F_NOCACHE` (rule 51).
- Replace recursive `Dir::list` with one-level `Dir::entries` columns (1.13× one `getattrlistbulk` pass).
- Repeat reads without a journal need one `Effect::Stamp` via `Dir::looks`, 0.77 µs/name
  (blaze-core `examples/stat_cost.rs`). For macOS FSEvents since stored ID, stat named paths only
  if volume UUID matches, history reaches that ID, IDs never regress and no `MustScanSubDirs`,
  `UserDropped`, `KernelDropped` or `RootChanged`. Otherwise sweep. Verify ID persistence across
  reboot and UUID change on history loss. Linux uses one `STATX` batch unless an expiring helper
  keeps inotify history across processes. Missing history or `IN_Q_OVERFLOW` requires a full sweep.
- Write records once. `pread` small records into the task frame. Map plain arrays above ~64 KiB
  read-only via `Dir::map_read` (`crates/blaze-std/src/fs/map_read.rs`). Keep mapped through exit
  to avoid TLB shootdown across 128 cores. Page cache only (D117).

**(b) Memory.** [Frame scratch](memory.md), [cap growth](using-alloc-unification.md), checked
indices across reallocation. Prove stable addresses separately. Typed refusal (parallel.md 6–7,
blaze-own `try_`). Use u32 columns in blaze-own `Soa`, `Segs`, blaze-mem `Column`, core
`Listing`, `Names`. Paths are request-local u32 IDs joined only at syscall. No `format!`,
`Arc<str>` or path copies. Writes borrow bytes to completion.

**(c) Tasks.** Extend parallel.md “End state”. Outside joiners run injected work and steal after
acquiring worker IDs. Receive in completion order, merge by index. Wake once per batch, no task
mutex. Reset worker frames per item. Target <200 ns spawn to visible result.

**(d) Hashing.** BLAKE3 alone for persisted keys, content IDs, visible names and fetch/boot
verification (rule 30). In-process maps use measured scalar foldhash over blaze-swiss.
Outline `hash_many` uses 8 baseline lanes, 16 AVX-512. Compose parent digests from child digests.
Skip unchanged stamps and hash each byte once.

**(e) Records.** `crates/blaze-cas/src/plain` ([store-next](store-next.md)) uses O(1) puts in per-worker
lanes, one key-ordered commit, many items per crate record. Search key columns in place. Verify
segments once per boot, reject torn segments, no command-path sync. Place outputs via `clonefile`
or `FICLONE`, ext4 via `copy_file_range` (bottom.md §10). Use per-record u32 text IDs,
u8 kinds and item-relative u32 spans. Restrict zstd to cold network fetches since it forces a copy.

| System | What blaze matches, or does better by design |
|---|---|
| io_uring (TigerBeetle, glommio, Seastar) | a ring per core, fixed files, linked ops; blaze also stats a column in one op |
| LMDB, git packs; Cap'n Proto, rkyv | immutable sorted segments, read in place (small by `pread`, large mapped); verified once, with a proof |
| bumpalo, Zig `MultiArrayList`, mimalloc; rayon, Chase-Lev, Tokio | frames, `Soa`, a heap per tag, a growing table that never copies; the joiner helps |
| BLAKE3 `hash_many`, Swiss, F14; Bazel, Buck2, Nix; APFS clones | digests of digests; keys at item grain; outputs cloned |

Floor (estimate, rule 67): a repeat with nothing changed is two `pread`s, a journal query and
mapped packs: under 10 ms on tempo (D168; 27.9 to 37 ms today) and on blaze (120 ms). A one-body
edit on tempo: a floor of about 30 ms with a live helper, about 130 ms with none (D168), a budget
of 100 ms (D188).

### Pieces

Built:
1. The pool's join: a joiner that is not a worker runs injected tasks of its class, and a batch
   join merges by index (`crates/blaze-std/src/task/help.rs`, `Pool::lend`).
2. The frame's growing table (`crates/blaze-mem/src/frame/table.rs`, `crates/blaze-mem/src/frame/grow.rs`).
3. Puts in O(1): the plain store's lanes (e).
4. `Dir::looks`: a read list stamped in one `Effect::Stamp` (`crates/blaze-std/src/fs/looks.rs`); the
   sweep proves by looks (`crates/blaze-cli/src/sweep.rs`).
5. `Dir::read_sized`: one `Read` of len+1, a file that grew refused by name
   (`crates/blaze-std/src/fs/read_sized.rs`).
6. `Io::now` reads the native clock beside the world's lock (bstd io.rs).
7. Inline blocking file calls: `perform_now` (`crates/blaze-core/src/threads/inline.rs`).
8. Records read in place and the index searched in place: the plain store (e).
11. Writes that borrow: the `Pending` form (`File::write_from`).
15. The pool as one batch: a joiner outside the pool takes a seat and steals; a ring per scope
    replaces the count's sweep (`crates/blaze-std/src/task/seat.rs`, `crates/blaze-std/src/task/ring.rs`).

To build:
9. **`Dir::list` gone**: blobs.rs (through kv.rs `list`) and the other callers move to `entries`
   with a work list; then a `.clippy.toml` ban. Test: kv's simulation tests unchanged.
10. **The journal on a repeat** (sweep.rs, macOS): `Effect::Journal` since the stored cursor, and
    every distrust condition in (a) is a full `looks`. Test: the simulation drops a planted
    event, and the repeat must still see the change.
12. **Paths as ids** (cross-crate, one batch): `FileName` out of the hot effects.
13. **Compact expansions**: per-record text tables and u8 kinds (today 22 columns of about 400 B
    a call: 321 MB over 128,546 calls).
14. **The outline's digest split**: profile first (74 ms against a 25 ms floor).

Open: on Linux, a helper with an expiry keeps the journal. Recommended: later, after piece 4
on io_uring.

## The one rule

Without capabilities a function can only compute from its arguments. No I/O, time, environment,
devices, processes, waiting, implicit heap or state between calls.

## The second rule

Decided 2026-11-10 from the file design. Expose caller-controlled costs and guarantees in
types first, then required arguments. See “What each API makes explicit”.

- Only `Flushed` offers `clone_to`. A nonempty `Buffered`
  writer cannot be dropped. Require `Durable`, frame size and `Wire` where applicable.
- Split policies that change static effects (blocking, allocation, panic). Only `publish_synced`
  waits for the device. `publish(.., durable)` matches it against `publish_unsynced` and carries
  the larger effect.
- Distinguish costs by name (`clone_to`, `copy_to`) or result (`Published::how`,
  `Pushed::{Held, Wrote}`). Copies use `copy_of`, `to_owned_in(alloc)`, views use `as_*`.
  Growth declares `using alloc: Alloc<'_>`.
- `send_all`, `write_all` complete or fail. Partial operations return counts. No silent truncation
  or saturation. Return reasons via `Result`, reserve `None` for absence.
- Library bounds (drop wait, stalled-driver polls) are `pub const` values in the typed outcome.
  Callers supply other bounds.
- Until [edition](edition.md) change 4, require parameters or structs without `Default`.
  Records keep costs and guarantees required. Only conveniences get defaults.

## Layers

Each layer uses only the ones below it.

| layer | module | what it is |
|---|---|---|
| 4 | `bstd::{fs, net, env, clock, rng, task, process, out}` | the capability types a program is handed |
| 3 | `bstd::io` | `Io`: one handle to the process's driver; turns a call into an effect and parks the caller until its completion |
| 2 | `bstd::driver` | `Effect`, `Completion`, `Driver`, and the drivers: `Uring`, `Kqueue`, `Sim` (today's `blaze-core`); Windows's later |
| 1 | `bstd::sys` | raw system calls per target, the only home of `unsafe`; Linux by syscall number with no libc, macOS through libSystem, Windows through ntdll and kernel32 ([sys](sys.md); today the crate `crates/blaze-sys`) |
| 0 | `core` | the language's own library, unchanged; no `alloc` (D173) |

## Two builders

blaze builds, checks and tests bstd. CI still runs `cargo check` and `cargo test` on dependent
crates with rustc. Andrew decided on 2026-11-15 to maintain a shared Rust base and add extensions
under `cfg(blaze)`. Until blaze sets it on every crate, both builders compile the base.

1. Prefer shared syntax such as tool attributes, `cfg_attr(blaze, ..)` or nightly equivalents.
2. Otherwise pair `#[cfg(blaze)]` and `#[cfg(not(blaze))]` items of the same name. Put syntax
   rustc cannot parse in a separate module file.
3. Retain instance `const` assertions or runtime checks for blaze proofs. Document what each enforces.

| part | base (rustc and blaze) | blaze only, and its plain form |
|---|---|---|
| tool attributes (`pure`, `noalloc`, `linear`, `consumes`, `memo`, `policy`, `sans_io`, ...) | read by blaze, ignored by rustc | — |
| contracts (`budget`, `clock`, `kv`, `fs`) | `postcondition!`, run under `contract_checks` | native `requires`/`ensures`: after the switch |
| `own`'s walk (`reach`, `raw`) | nightly's `type_info` and `#[rustc_comptime]` | `raw::name` (`core::reflect::name_of`); plain: a fixed word, so a refusal names fields, not types |
| `Acyclic`, `NoCapability` | the traits, the questions, `none` | the `where const` impls (`own/extended.rs`); plain: a blanket impl, with the walk asserted in a `const` where `Shared::holding` and `Shares::new` make a handle |
| `Flat` | the trait, `Address`, the question `AnyAddress`, `is_flat` | the `where const` impl (`flat/extended.rs`); plain: a blanket impl, with `is_flat::<T>()` asserted in a `const` where `chan::bounded` makes a channel |
| `Shares` | the type, `Deref`, `Send`/`Sync`, `Owns` | `where const` and `{ N + M }` (`own/shares/extended.rs`); plain (`plain.rs`): the same conditions as `const` assertions, `join` with the sum as a parameter `S` |
| `eval` | `Eval`, `Point`, keys, providers | `MemoPoint` and `code_id_of` (`core::reflect`); plain: every type is a point, and its identity is its `TypeId`'s, for one process |
| linear types (`Scope`, `Pending`, `File`, `Conn`, ...) | the types and their abandonment path in `Drop`, `#[must_use]` | leaving one unfinished is a compile error under blaze only |
| features `blaze_comptime`, `blaze_const_exprs`, `blaze_verify` | — | `cfg_attr(blaze, feature(..))` |

**What a new crate may depend on today**: bstd by its plain form, `core` (no `alloc`, D173),
and blaze's piece crates bstd re-exports. Not Rust's `std` (only
`bstd::rt` names it, the driver boundary), and no extension outside a form both builders read.

## What is in it

bstd re-exports independently buildable crates under one namespace. A lint bans direct piece
imports outside bstd. Include widely needed or rule-mandated functionality that preserves
explicit memory and capability limits. The cargo graph, store and codegen stay outside.

| module | what | from |
|---|---|---|
| `mem` | allocators by lifetime: frames, arenas, pools, caches | `blaze-mem` |
| `bytes`, `text` | held bytes and UTF-8 text, lent and never copied | `blaze-bytes` |
| `map`, `set`, `hash` | the one hash map and set (fixed seed), the identity hasher | `blaze-hash` |
| `id` | content ids (BLAKE3), dense `u32` indices, and the one interner | `blaze-ids`, `intern`, `blaze-hashcons` merged |
| `sync`, `cell` | named locks, `Shared`, `Atomic`, token cells, the bounded spin, reclamation at task ends | `blaze_core::lock`, `blaze-spin`, `blaze-reclaim` |
| `chan` | the one queue and the one channel | the crossbeam types rule `standard-structures` names |
| `sort`, `phf` | the stable radix sort; perfect hashes of fixed name sets | `blaze-radix`, `blaze-phf` |
| `digest` | BLAKE3 and SHA-256 | `blaze-ids`' `b3`, `blaze-sha256` |
| `rng` | the seeded generator behind the `Rng` capability | `blaze-rng` |
| `path`, `time` | relative paths; durations and instants | `paths` (replaced), new |
| `data` | serialization by compile-time reflection (below) | new, replacing `blaze-serde` in blaze's crates |
| `record` | zero-copy records: bytes in memory are the bytes on disk | `blaze-format` |
| `report` | the `Report`: what a program says to a person or an agent, as data | `blaze-report` |
| `quic` | QUIC as a sans-IO core: datagrams and time in, datagrams and stream events out; the driver is a `Net` datagram socket and the `Clock` | `blaze-http`'s QUIC core ([http3-sans-io](http3-sans-io.md)) |
| `http` | sans-IO HTTP/1.1 over a `Conn`, and HTTP/3 and WebTransport over `quic` | `blaze-http` |
| `trace` | spans and events through `Cx` | `blaze-trace` (end-state D178) |
| `gpu` | the device behind the `Gpu` capability: buffers, launches, render targets | new, with [gpu](../../future/gpu/plan.md) |
| `video`, `image` | codecs as sans-IO cores; image decode and encode as functions | `harness-video`'s encoder, moved; `png` |
| `test` | the simulation, property tests, the model checker for lock-free code, allocation counting | `blaze_core::sim`, `blaze-sim`, `blaze-check`, `blaze-alloc-count` |
| `io`, `fs`, `net`, ... | the capabilities of the sections below | new, on `blaze-core` |

`stdx` (leftover helpers) is dissolved into the modules above or deleted. Each merge follows rule
`one-concept-one-home`: one type per concept, and the removed name banned.

### What a program pays for at start

dyld loads dependencies before `main`. CoreFoundation and CoreServices alone cost ~1.0 ms
and 11 M instructions in a tiny Rust program (2026-11-16).

- Default to CLI essentials. Opt into `image` and `video` (VideoToolbox, CoreMedia, CoreVideo,
  libobjc, Foundation) in the manifest.
- For optional paths, `dlopen` the framework binary at first use, `dlsym` each symbol once into a
  typed `OnceLock` table. Users hold its `&'static`. Name missing frameworks/symbols in errors.
  Test every symbol on target. First used by blaze-core FSEvents (`fsevents.rs`, `Frameworks`).
  Checks without watches load neither framework.
- `Args` and `Env` view `bstd::rt::block` in place. macOS uses libSystem `crt_externs.h`
  `_NSGetArgv`/`_NSGetArgc`/`_NSGetEnviron`. Linux uses glibc `(argc, argv, envp)` in `.init_array`.
  Reject the first non-UTF-8 argument. Keep unsorted environment pointers, scan on demand,
  treat invalid UTF-8 variables as unset. Simulated and specified worlds use owned text.
  Ordinary `RunSpec` omits arguments, environment and directory. Resolve native root `.` only
  when absolute paths are required (watch, sandbox scratch).
- macOS blaze-cli `build.rs` passes `-dead_strip_dylibs`. `tests/links.rs` permits only libSystem.

### `bstd::data`: serialization by reflection

Field policies opt into typed `Encode` and `Decode` via [comptime](comptime.md), avoiding
derive macros, token generation and sandboxed wasm. Formats include deterministic CBOR for agents,
JSON and zero-copy `record`. Decoders require an allocator and size limit. Union tags identify
members. Reject `Decode` at any capability or `Secret` field. Bytes may describe `Path` or
`VarName`, only a holder can narrow authority. Reuse field walks for tracing and redaction.
After reflection lands, reserve `blaze-serde` for crates.io compatibility.

`bstd::rt` builds `Io`, enters `main(io)` in the original runtime sketch, handles panic and unwinding (`library/unwind`),
allocation, thread-local storage and process start data.

## Io

One concrete `Io` selects the target’s native driver or `Io::sim(seed)` at construction.
Simulation covers an in-memory tree, virtual time, seeded randomness, scripted peers,
faults and crashes. The same synchronous API submits an effect, parks a task and resumes on
completion. No `<I: Io>` or `async`. Cores take no `Io` (rule `sans-io-cores`).

## The boundary: ops out, events in

Flatten blaze-core `Effect`/`Completion` into two batched rings using the wasm-host guest ABI
(`ix-abi`, `ix-worker`). Hosts include io_uring, kqueue, simulation, wasm, later Windows.

- Ops (open, read, send, connect, timer) carry tokens echoed by events (opened, data, sent,
  accepted, datagram, fired). Fixed-layout words across targets allow shared memory and one
  crossing per batch. Dense slab IDs use generations to reject stale handles.
- Event bytes borrow host buffers for the event. `retain` takes pool ownership, drop queues
  release. Op bodies use static, owned or pool memory. Zero-copy receives.
- A wasm host can terminate TLS, HTTP/1.1, 2 and 3, WebSocket and WebTransport framing
  and deliver protocol-neutral requests.

### Three kinds of code on it

| kind | takes | is |
|---|---|---|
| a **core** | nothing: no `Cx`, no capability | a state machine. Inputs (bytes, events, the time) go in, outputs (bytes, ops, the next deadline) come out. `quic`, `http`, TLS, a journal, the build graph. Testable with no host at all |
| a **driver** | a `Cx` and the capabilities it needs | a thin loop: feed the core what the capability delivers, do what the core asks. A few dozen lines per core per capability |
| **straight-line code** | a `Cx` and capabilities | ordinary functions that wait. The runtime turns each wait into an op and a park, and its event into a wake-up |

Under `Frames`, the compiler lowers straight-line code to a state machine. Handwrite cores
for host-free tests or reuse across drivers. Hot paths and wasm guests can implement
`impl Worker { fn event(&mut self, cx, ev) }` once per batch without a runtime.

### Every reach goes through the driver

`Io` uses `io.rs`’s `Backend` for native, simulated and hosted runs (run.md “The hosted world”).
This supports recording, replay, fakes, dry runs and asking. `tests/reach.rs` bans system names
outside `rt.rs`, `rt/`, `native.rs` and native driver construction in `io.rs`. Text matching
misses aliases, macro-built paths, other crates and inline assembly.

Inventory as built 2026-11-16. Replay must supply varying answers.

| capability | how it reaches the system | varies |
|---|---|---|
| arguments (`need_args`) | given to the world by the launcher when the driver is opened (native: a view of the kernel's start block; spec: the spec's; hosted: the table's `arg`), held, read in place | yes |
| environment (`need_env`) | as arguments (hosted: none yet) | yes |
| standard input | no capability yet | (yes) |
| output and error (`need_out`, `need_err`) | `Backend::write_out`, one call per flush of an `Out`'s buffer, made on the calling thread: native through `rt::write_out`, simulated into `SimHost`, hosted the table's `write`. Not an `Effect`: the native driver performs one on a thread per stream, which `hello` cannot pay for | no |
| files (`need_fs`) | `Effect`s through `Io::submit` and `Io::poll` | yes |
| monotonic clock (`need_clock`, `Clock::now`) | `Backend::now`, a reading through the driver per call (hosted: the table's `clock`). Not an `Effect`: a reading per call as an effect costs a wait per `now` | yes |
| wall clock (`Clock::wall`) | `Backend::wall_ns`, as above | yes |
| since process start (`Clock::since_process_start`) | the host facts' `born`, read once at open (`native.rs`) | yes |
| sleeping (`Clock::sleep`) | `Effect::Timer` | yes |
| randomness (`need_rng`) | one `Effect::Random` of 8 bytes at the first ask, kept as the seed; every number after is SplitMix64's from it, so the seed replays them all | yes |
| host facts (`need_host`: pid, cores, name, build id) | read once at open by the native backend (`native.rs`), kept in the world | yes |
| memory (`need_mem`) | inside the process (frames, arenas); nothing reaches out | no |
| network (`need_net`) | `Effect`s | yes |
| child processes (`Procs`) | simulation only (`SimHost`); no native provider | (yes) |
| terminal, keys, roots, locale, user, code, windows, automation, opener, power, sound, devices, http and streams by the host | simulation only (`SimHost`); a native world withholds them | (yes) |
| exit (`Host::exit`, end of `main`) | direct by design: flush, then `rt::exit` (hosted: the table's `exit`) | no |
| the entry's last words (`rt::error_line`) and the manifest a launcher prints | direct, in `rt`, before or after any world | no |
| the scheduler's clock and the machine's topology (`rt::pool`, `rt::machine`) | direct, in `rt`: they decide where work runs, never what a program sees | no |

Bypasses counted before this change: three. The host facts were read in `Io::native` (cores,
process age, pid, build id): now in `native.rs`, the native backend. Output was written by
`Io::write_out` calling `rt::write_out` itself: now `Backend::write_out`. The generator's seed was
std's `RandomState`, then `std::random` in `Io::rng`: now one `Effect::Random`.

### When a capability is missing

The host supplies its manifest before `main`. Reject missing required grants by name.
Expose optional ones as `Option` (`io.net()` returns `Option<Net>`). Choose providers at
entry so downstream code simply takes `&Http`.

  ```rust
  let http = match (io.http(), io.net()) {
      (Some(host), _) => host,                              // the host makes requests for us
      (None, Some(net)) => Http::over(&net, &clock, &roots), // we do, over its sockets
      (None, None) => return Err(Missing("http")),
  };
  ```

  `Http::best(&io)` is that match, for the common case.

Both providers inhabit one `Http` struct, compiled once. Target constant `bstd::host::OFFERS`
excludes impossible provider variants, folds impossible calls to `None` and rejects impossible
requirements at compile time. Only narrower parent grants and supplied test handlers vary at runtime.

## Cx: the task's context

`main` receives the root context. Waiting and scratch allocation require `cx: &Cx` first.
No thread-local lookup. Without other capabilities `&Cx` permits just those two operations.
Sans-IO cores take neither `Cx` nor `Io`.

- `cx.until(deadline)` takes the earlier deadline on the task’s `Clock`.
- Failed or dropped scopes cancel tasks. Waits return `Stopped::Cancelled`. Long computations
  call `cx.check()?`.
- `cx.span("what")` names child spans and waits (rule `every-wait-says-what`).
- `cx.frame()` bumps memory reclaimed at task end.

## Capabilities

| type | made from | narrowing | gives |
|---|---|---|---|
| `Fs` | `io.fs()` | `open_dir(path)` | directories |
| `Dir<P>` | `Fs`, a `Dir` | `subdir`, `read_only` | files beneath it, by relative path only |
| `File<P>` | `Dir` | `read_only` | positional reads and writes, each saying its durability; `flush`; pinning |
| `Net` | `io.net()` | `connect_only(host)`, `listen_only(addr)` | `Conn`, `Listener`, `Datagrams` (UDP), name lookup |
| `Env` | `io.env()` | `only(names)` | environment variables |
| `Args` | `io.args()` | | the command line |
| `Host` | `io.host()` | | the process id, core count, host name, signals, and exiting with a status |
| `Clock` | `io.clock()` | | `Instant`, wall time, `Deadline` |
| `Rng` | `io.rng()` | `fork()` | random bytes; seeded in the simulation |
| `Sandboxes` | `io.sandboxes()` | a smaller budget | `OsSandbox`, `Vm`, `WasmSandbox`, and the `Runner` each makes (below) |
| `Out` | `io.out()` | | standard output (built); standard input (S5e). Standard error is the entry's, not a capability |
| `Mem` | `io.mem()` | | named arenas and caches against the memory budget |
| `AudioOut`, `AudioIn` | `io.audio()` | a device | playing and recording sound (below) |
| `Gpu` | `io.gpu()` | `only(kernels)`, a memory budget | a device: buffers, kernel launches, offscreen render targets (below) |

Private fields restrict creation to launcher grants and narrowing. Cloning preserves authority.
`read_only()` reopens with fewer OS rights even for trusted `unsafe`. Permission `P` is
`ReadOnly`, `ReadWrite` or `ReadWriteExec`, with methods gated by `P: CanWrite`. `Path` rejects roots
and `..`. Open beneath `Dir` via `openat2` with `RESOLVE_BENEATH` or equivalent. No current directory.

All external access (including replacements for `std::env::var`) and allocation descend from grants and `Cx`. `ambient` rejects static or
thread-local capabilities. `global_state` excludes `static mut`, interior-mutable statics and
thread-locals. Pass shared state explicitly. `cx.span(..)` and `cx.event(..)` reach the root
recorder. Only a panic is ambient and fails its task.

### What replaces a thread-local

Blaze tasks may migrate after waits (rule `no-wait-across-thread-locals`). Assign owners instead.

| used for | instead |
|---|---|
| the "current" something (span, deadline, database, runtime) | `Cx`, or a `with` context |
| scratch buffers reused across calls | `cx.frame()` |
| state that belongs to one task | a local the task owns, passed down |
| per-thread caches and counters that avoid contention (allocator caches, statistics, shards of an interner) | `PerWorker<T>` |

`PerWorker::new_in(workers, alloc, |worker| ..)` gives `PerWorker<T, A>` one cache-line-padded
slot per worker. `slots.with(cx, |slot| ..)` lends `&mut T` for `Here::Worker(i)`, otherwise
`NotAWorker` (entry thread, `Inline`). The closure receives no `Cx` but can capture one and wait.
A per-slot entered flag therefore rejects reentry by task panic in every build for soundness.

- After join, `iter(&mut self)`, `into_iter(self)` or `take_all(&mut self)` yield exact totals.
- During work, `fold(&self, cx, init, visit, merge)` queues pinned visits between tasks or
  while helping at waits, outside `with`. Apply the scope deadline. Merge in worker order.
- For statistics, `new_racy_in` requires `T: Racy` (unsafe marker for atomics, arrays and tuples).
  `snapshot_racy(&self, f)` reads on the caller without visits or waits.

**Secrets.** `#[derive(bstd::Secret)]` gives a type no `Debug`, `Display` or `Clone`, zeroes it on
drop, and hands its bytes only to functions of its own module.

### Capabilities are layered, and each has providers

`Http` grants requests to specific origins through any provider.

| provider | how it answers a request |
|---|---|
| `Http::over(&net, &clock, &roots)` | bstd's sans-IO HTTP core over connections from that `Net`; never reaches further than the `Net` does |
| `io.http()` | the host does it: `fetch` in a wasm worker, where there are no sockets at all |
| `Http::handler(f)` | a function you pass: a fake for a test, a cache, a proxy |

`fn sync(cx: &Cx, http: &Http)` compiles once. Construction selects a driver field.
`http.only(origin)` narrows any provider. Protocol logic stays in the sans-IO core.

Ask for the highest capability that suffices. Narrow `Net` to `Http`,
`Datagrams` to `Streams` (WebTransport via native `quic` or browser), `Dir` to key-value store.
Native hosts offer `net`, `fs`, `process`. Wasm workers offer `http` and `streams` without sockets.

## Tasks and waiting

Locks, channels, sleeps and I/O share one synchronous `Cx` wait yielding `Ready`, `Stopped::Deadline`
or `Stopped::Cancelled` (rules `bounded-progress`, `deadline-waits`). Capabilities crates avoid
`async` and `.await`. Existing nightly Rust bridges a `Future` by polling, parking on pending
and resuming via its waker.

`cx.scope(|s| s.may_overlap("name", scratch, |cx| ..))` borrows the parent and scope like
`std::thread::scope`. No detached tasks or `io.tasks()`. Spawns are eager. Tasks observe
cancellation at their next wait, never via dropping a future. A panic returns a typed failure
to the scope (rule `panics-fail-one-job`). Close, flush and join linear values explicitly
with `cx`. `Drop` waits only on panic. Launch programs through a sandbox.

Choose at spawn as in Zig `std.Io`’s `async` and `concurrent`.

- `scope.may_overlap(..)` allows sequential or concurrent progress. Run inline to completion
  when workers are busy. Single-worker simulation/tests run in spawn order. Used by `par`.
- `scope.must_overlap(..)` requires concurrent progress, e.g. a bounded channel’s producer
  and consumer. `Scope::workers` reflects layout and `narrow_workers` budget. Insufficient
  workers return `NoParallelism { needed, have, .. }` before starting or waiting. The scope
  remains usable. Plain `Inline` always refuses. Blaze rejects one-worker layouts at compile time.

### Layouts

Layout controls storage for waiting tasks. Preserve outputs and cancellation, drop and panic order.

| layout | a task is | a wait |
|---|---|---|
| `Inline` | run to completion at `spawn` | nothing else runs; no runtime at all |
| `Threads` | a job on a worker of a thread-per-core pool, stolen only before it starts | blocks the worker's thread |
| `Frames` | a bump slab holding the frames of its functions that can wait, each made on call and freed on return; code that cannot wait runs on the worker's stack | returns to the scheduler |

Under planned `Frames`, callees allocate immovable frames supporting recursion and `dyn` without
per-task stacks or `Pin`. A second return path at may-suspend calls unwinds slab frames.
Later fuse known nonrecursive callees. `Io::sim(seed)` selects a runtime scheduler and world
under any layout.

Placement follows [bottom](bottom.md), “Fibers and `Send`”.

- With rustc, spawn anywhere (`Scope::may_overlap`, `par`), resume on the same worker and OS
  thread to protect `!Send` values such as `Rc`, `LocalLock` and guards. Debug `Cx::resumed`
  names misplaced tasks. `tests/placement.rs` plants migration in simulation.
  `LocalShared`, `LocalLock`, `LocalOnce` and `LocalLazy` check drop thread in debug.
- Blaze plans to reject live `!Send` across waits, allow migration and remove
  resume checks. No bstd thread-locals.

Blaze picks one layout per build with concrete `Cx` and capability types. Avoid generic
`cx: &impl Tasks` and duplicate compilation. Differential tests build twice. Plain `Layout`
is a root value, so one binary tests both. `Io::cx` gives simulation/tests an `Inline` root.
`bstd::entry::run` builds a topology-aware `Threads` pool for `main`. Every spawn requires `Send`.

### `Threads`: the runtime of every bstd program

`Threads` runs bstd programs including the compiler driver. Size one implementation for
128-core EPYC/Graviton first, mixed-core Macs second. See `crates/blaze-std/src/task/threads.rs`,
`task/deque.rs`, `task/idle.rs` and `rt.rs`.

1. **Thread per core (built).** Steal only unstarted tasks. The spawner reserves the frame,
   the worker first touches its pages for NUMA placement and creates its lock-order token and
   `Placed` (`Rc`). Pool atomics occur only between tasks (take, spawn, finish).
   Worker-local timers, I/O and trace producers remain designed (7).
2. **Queues (built).** Each worker owns a 256-task Chase-Lev deque and one hot LIFO slot.
   Spawn displaces the previous slot into the deque. Check the deque after `LIFO_RUN` (3)
   consecutive slot takes to prevent starvation. External spawns use group-local 1,024-task
   injection queues split by foreground/background.
   - Owner writes slot then publishes `bottom` Release. A thief loads `top` Acquire, fences
     SeqCst, loads `bottom` Acquire, reads the published slot and claims `top` via SeqCst CAS.
   - Owner pops by storing `bottom - 1`, fencing SeqCst and loading `top` (Dekker pair with
     thief’s bottom load). Only the last task needs the competing CAS. `crates/blaze-check`
     under `cfg(blaze_check)` catches a steal omitting the top recheck.
3. **Topology (built).** `rt.rs` supplies `Topology` by last-level cache, level (performance,
   efficiency, uniform) and pinnable CPUs (rule nothing-ambient). Linux reads
   `/sys/devices/system/cpu/cpu*/cache/index3/shared_cpu_list` (EPYC 8-core CCX, one group
   without listed L3 as on one Graviton node). macOS reads `hw.nperflevels`,
   `hw.perflevel{N}.logicalcpu` and `.cpusperl2`. Search from the local neighbour through
   the group, then other groups. Steal half via individual claims, run one and enqueue the rest.
4. **Idle and wake (built).** Search at most half the workers. Spin `SPIN_ROUNDS` (64) checks,
   then park for at most one second via `blaze_core::wait::Parker` (Linux futex, macOS
   `os_sync_wait_on_address_with_deadline`, rule deadline-waits). Spawn wakes one only when
   nobody searches. The last searcher finding work wakes one more (Go/Tokio).
   - Sleeper publishes `Parked` and leaves search (SeqCst), fences SeqCst and rechecks all
     queues. Spawner publishes via Release or injection lock, fences SeqCst and reads search
     count and states. Fence order ensures one sees the other. CAS `Parked -> Searching`
     then unpark with a token valid even before park.
   - Lazy `Pool::begin` CAS makes racing first spawns start each worker once and lose neither
     task. Release `--cfg blaze_check` on 2026-11-16, snapshot 6f08c0ba7e recorded `model_lazy_start`
     2 passed, `model_idle` 2 passed, `model_deque` 3 passed. Controls caught missing CAS,
     missing fence and missing top recheck.
   - `task/claim.rs` distinguishes open tasks from reserved mailbox work. A joiner cannot
     claim `must_overlap` even before lazy start. Previously timing enforced this.
     `model_claim` raced joiner against worker on 2026-11-16, snapshot b4bf3a4528.
     Both passed, including the planted joiner claim.
5. **Placement (built).** Linux pins via `sched_setaffinity`. macOS uses public Darwin-only
   `pthread_set_qos_class_self_np` (existence tested, rule macos-private-apis) with
   user-initiated QoS for performance and utility for efficiency. `Scope::narrow_workers(most, class)`
   with `Class::Background` uses only background queues. Efficiency workers prefer them,
   foreground workers exhaust visible foreground work first.
6. **Fine-grain loops (designed).** Today `par` creates one task per caller-sized chunk.
   Instead run serially and offer half the remainder when the deque empties or heartbeat H
   expires (100 µs, sampled every few thousand items). Creation cost c ≈1 µs for frame reserve
   and push. Target overhead ≤ `c / H` = 1%, splitting paced by idle workers.
7. **Worker I/O (designed).** Today `World` in `crates/blaze-std/src/io.rs` serializes polls
   under one lock. Give each worker an io_uring or kqueue, its own request slots and wheel.
   Share read-only file table and root directory handle. Submit effects at the turn’s next
   wait. `Cx::wait` polls only its ring without cross-worker locking. Tag completions with
   the ring. Return off-ring listings and kqueue file-thread work via eventfd or `EVFILT_USER`
   to wake only originating workers. Requires per-thread `Uring` and `Kqueue` in blaze-core.
8. **Backpressure (pool queues built).** Bound inter-worker queues to flat values or fixed
   handles (2). Full deque runs `may_overlap` inline. Full `chan` waits under sender deadline.
   Pace producers at the link limit (bounded-progress, one-memory-measure).
9. **False sharing (built).** Pad worker state, searching/parked counts and injection queues.
   Assert padding alignment against `LINE` (128 bytes Apple silicon, 64 elsewhere).
10. **Simulation reference (partial).** Queue, victim and wake choices depend solely on pool
    state and worker index, replayed from event order. Compare `Inline` with `Threads` at
    1, 2 and 8 workers. Deque and idle are model-checked. The original task-cell `SAFETY`
    claim (worker or joiner, never both) had stress coverage alone. See 4 for later evidence.

**Spawn and join.** `may_overlap` reserves a frame, traces opening, creates a context `Seed`
and one task cell (`blaze_own::Arc` in `Global`, one allocation). Use LIFO or external injection.
Run inline at one worker or full queue. `Task::join` claims and executes unstarted open tasks,
otherwise parks on the scope’s `Parker`. `must_overlap` CAS-reserves a searching or parked
worker (`Reserved`), whose mailbox takes priority. Refuse immediately with `NoParallelism`
at one worker or without idle workers.

**Thread boundary.** `Cx` is `!Send` (unlocked bump frame, placement, lock-order token).
`Seed` (cx.rs) transports deadline, atomic cancellation flag and outer chain in an `Arc`,
task and parent names, reserved `Send` frame untouched thereafter by spawner, `Send + Sync`
`Io`, plant, pool and class. Worker constructs `Cx` locally. All rustc layouts require `Send`
closures and results. Convert closure errors to task messages on the executing thread.
Scope and handles stay on the creating thread. Lowest failing spawn index wins as in `Inline`.

**Shutdown.** Borrowed frames must outlive all children. Join until deadline, cancel, allow
`Limits::abandon_wait`, then stop the process naming scope and hung task. `TaskWhy::Panicked` leaves workers usable. At entry exit,
stop and join workers by deadline. `Hung` names worker and running task and fails the program.

### What the compiler checks

- Infer may-suspend transitively from waits, including hidden capabilities. Mark `dyn` methods
  and function-pointer fields `#[blaze::may_suspend]` for the `Frames` calling convention.
- In all layouts reject live `!Send` or `#[must_not_suspend]` across such calls. Name value,
  call and path to wait. Reload ordinary crates’ thread-local addresses after each such call.
- Reject unsupported `Frames` paths (e.g. live foreign C frame across wait) with call path
  (rule `no-fallback`).
- Reject single-worker `must_overlap` (runtime `NoParallelism` until implemented). Require
  parallel progress otherwise. Child `cx` lifetime bounds task to scope.

### Proof

Deterministic simulation tests of the scheduler, scopes and cancellation with an oracle and a
planted bug; a differential test that runs the same programs under `Threads` and `Frames` and
compares outputs and the order of cancellations, drops and panics; and a UI test for each error
above.

### Files: whether bytes reached the disk is in the type

S1 `bstd::fs`, decided 2026-11-10. A 162 MB executable delayed a build four seconds.
Cloning unsynced page-cache bytes forced 1.3 s of writeback versus a 29 ms write and 1 ms
flushed clone.

Every file or name mutation (publish, append, offset write, cut, rename, remove, close,
`Kv`/`Blobs` put and delete) requires durability. `Durable::No` permits loss or tears of
regenerable data, `Started` begins writeback, `Yes` waits. No implicit atomicity or sync.

  | form | takes | waits for the device |
  |---|---|---|
  | `x_unsynced(.., Unsynced)` | `Unsynced::{No, Started}` | never |
  | `x_synced(..)` | nothing more | yes: the file's bytes, then its directory's names |
  | `x(.., Durable)` | the policy as a value | when it is `Yes` |

Nonblocking code calls `_unsynced` and gets `Written`. Only `written.flush(cx)` or
`_synced` waits for the device and yields `Flushed`.

- Only `Flushed` supports `clone_to`. `Io` tracks the last mutating effect number as file
  generation. Stale clones return `FsKind::Stale` naming the file. Flush again to clone.
  External changes become visible when effects report inode and change time. Both states
  support chunked `copy_to`. Neither operation replaces existing files.
- `dir.publish(path, content, durable)` atomically renames a sibling temporary over the path.
  Readers see old or new contents even across crashes. Return and trace `Published::how`.
  `Content::bytes` → `Written`, `Content::file` (flushed) → `Cloned`,
  `Content::copy_of(&file, chunk)` → `Copied`, `Content::patch_of(&base, ranges)` → `Derived`
  (flushed clone plus writes). Used for store output placement. Unsupported cloning names
  both volumes and fails. Automatic linking for immutable files, cross-filesystem copies
  or deriving small changes need volume and difference size absent from blaze-core effects.
- Returned synced publish/remove survives exactly. Unsynced changes can revert to last
  sync or tear. Append survives once `flush` returns.
- `file.buffered(frame, capacity)` returns linear `Buffered`. Push reports `Pushed::Held`
  until full or `Pushed::Wrote(n)`. End with `finish(cx)`. `append` retains no bytes.
- Simulated `io.disk()` counts bytes read/written, flushes, device waits, clones and
  `forced_writeback` bytes. Edit tests require zero forced writeback and zero unsynced
  waits. Crash rolls back a suffix of name changes missing directory sync.

The table tracks current blaze-core refusals and gaps.

| wanted | today | needs |
|---|---|---|
| `Durable::Started` | built: the change is made, then `Effect::WriteBack` (all-1110's effect: `sync_file_range` on Linux, `fsync` without `F_FULLFSYNC` on Apple's) is handed over and not waited for; a name change also begins its directory's `Effect::SyncDir` | nothing; `F_BARRIERFSYNC` on macOS comes with blaze-sys's macOS layer |
| a name made durable after a remove, a create or `sync_names` on a real disk | built: `Effect::SyncDir` (`fsync` of the directory), waited for, the driver's root included (`DirName::Root`); refused on Windows, naming it | the Windows call |
| an unsynced rename or publish that costs no sync on a real disk | built: an `_unsynced` call renames by `Effect::RenameUnsynced`; only a `_synced` one by the syncing `Effect::Rename`. The unsynced rename takes the caller's `Unsynced`, the synced one gives the proof `sync_names` takes; `tests/syncs.rs` asserts each call's effects, with a plant for each mistake | |
| a read that does not copy | `Done::Read` hands back a buffer the driver made, copied into the caller's `Bytes` | a small read `pread` into the caller's frame; a large plain array is mapped instead (`Dir::map_read`) |
| a write that does not copy | each write's bytes are copied once into the effect, which owns them | registered buffers (`WriteFrom`), with S4 |

- **Ancestors (built).** `fs.ancestors(cx)` in `crates/blaze-std/src/fs/ancestors.rs`
  (blaze-core `Above`) yields read-only `Dir`s nearest first to granted top. Commands reach
  filesystem root. Launched programs require explicit extra levels. Name ancestors with
  leading `..` only. Reject descent back into start. Keys stay relative.
- **Listings (built).** All drivers use `ListingBuilder` for `Effect::Entries`.
  `Listing` in `crates/blaze-core/src/listing.rs` stores byte-sorted names in one buffer
  with u32 ends, `Stamp` and `Kind` columns. Invalid, non-UTF-8 or duplicate names and
  limits (2^20 entries, 64 MiB names) yield typed errors naming the folder.
  `Dir::entries` and `Dir::own_entries` consume it. On APFS 10,000 entries cost 1.13× one
  getattrlistbulk pass (`crates/blaze-core/src/fs/bulk.rs`, `listing_cost`).
  Recursive `Effect::List` remains.
- **Confinement (built).** `crates/blaze-core/src/fs/beneath.rs` resolves from root descriptor.
  Linux uses `openat2` with `RESOLVE_BENEATH`, others per-component `openat` with `O_NOFOLLOW`.
  Resolve in-root links only.
- **Durability.** Sync file for bytes and directory for create/rename/unlink
  (macOS `F_FULLFSYNC`, Linux `fsync` each descriptor). Simulation and
  `blaze_core::world::disk` model sector tears (`Torn::Sectors`) for unsynced bytes.

With records, `publish(path, content, { durable: Durable::No, .. })` still requires `durable`.

## Values that must be finished

Pass [linear](linear.md) `#[blaze::linear]` values by value. They cannot be dropped or forgotten.
Rust std’s generics lack this constraint.

- `let s = cx.scope(); s.spawn(..); s.join(cx)?;` requires join on every exit, preventing
  borrowed data escaping via leaked guards. GPU launch scopes follow suit. Closure forms remain.
- `file.read_into(cx, &mut buf)` is zero-copy. `Pending<'buf>` keeps the buffer borrowed until
  `wait` or `cancel` (which waits), even after the kernel call returns.
- Unsynced files, buffered bytes, unsent connections, sandboxes and transactions require
  explicit fallible completion (`file.close_synced(cx)?`, `conn.finish(cx)?`, `vm.stop(cx)?`).
  `Task<T>` requires taking the outcome via `join`.
- Panic alone invokes [abandonment](linear.md) via rollback, cancellation with wait or unsynced close.
- In rustc debug builds, finishing disarms `crate::unfinished::Unfinished`. Dropping unfinished outside
  unwind stops the program naming type, constructor site (`#[track_caller]`) and remedy.
  Release rustc silently abandons and may lose data. Guards cover `Pending`, `local::End`,
  `term::RawMode`, `net::Listener`, `net::Conn`, `streams::Stream`, `task::Scope`, `task::Task`,
  `power::Awake`, `requests::Exchange`, `fs::Buffered` and `fs::File<ReadWrite>` via `ReadWrite`.
  Unguarded linear `own::Shares` leaks memory alone.
- Linear elements make `Vec`, `Option`, `Result` and maps linear. `Shared` and `LocalShared`
  require shape-derived `Acyclic` ([ownership](ownership.md)). `Shares` always accepts them.
  No `forget`.

## Eval: who decides how a pure function is computed

Pass `Eval` to choose how to obtain pure results and record their provenance.

```rust
#[blaze::memo]                      // a pure function chosen as a point the evaluator sees
fn layout(points: &mut Nested, ty: &Type) -> Layout { .. }

#[blaze::memo]
fn size_of(points: &mut Nested, s: &Struct) -> u64 {
    s.fields.iter().map(|f| points.call(layout, &f.ty).size).sum()   // a nested point
}

fn main(cx: &Cx, mem: Mem) -> Result<(), Error> {
    let eval = Eval::memo(&mem, limit)?;    // or direct(), stored(..), handler(..)
    let size = eval.call(cx, size_of, &my_struct);
    ..
}
```

Mark pure points `#[blaze::memo]`. Their first argument `&mut Nested` tracks child calls
without holding the evaluator. `eval.call(f, args)` passes a computation and a key derived
from code identity and arguments ([reflect](reflect.md) 1, 5). Body changes invalidate the
key. Direct calls like `layout(..)` run normally. Only marked calls pay for evaluation.

  | provider | does |
  |---|---|
  | `Eval::direct()` | calls the body; with this one the marks compile to plain calls |
  | `Eval::memo(mem)` | remembers results in a cache of the memory budget |
  | `Eval::stored(mem, store)` | the above, kept in the store and the remote cache: the engine blaze builds with ([end-state.md](end-state.md), D157, D159) |
  | `Eval::handler(h)` | yours |

`h.run(point, args, next)` can wrap providers for timing, counts, provenance or remote
execution while preserving pure results. Keep the nested call graph for `blaze why`-style
provenance. Libraries take `&Eval` where needed. Use `Eval::direct()` for ordinary execution.
Like `Io` hosts and `Http::handler`, evaluators compose as replaceable values.

## Sandboxes: the one way to run a program

Declare isolation before launch. Three sandbox types restrict valid specs and operations.

| type | made with | the program is | besides running, it can |
|---|---|---|---|
| `OsSandbox` | `Dir`s at chosen paths, an `Env`, a net policy, limits | a host process behind the OS's sandbox (Landlock, seccomp and namespaces; a sandbox profile on macOS; AppContainer on Windows, later) | signal a process, see its resource use |
| `Vm` | an image or a view of the file tree, cores and memory from the host's menu, a lifetime, a net policy | a guest in a micro VM | stop, resume, snapshot, fork |
| `WasmSandbox` | a module, `Dir`s as preopens, an `Env`, fuel and memory limits | a WASI module in the runtime | call an export, meter fuel |

```rust
let sb: OsSandbox = io.sandboxes().open(cx, &OsSpec {
    dirs: &[(path!("src"), &src.read_only()), (path!("out"), &out)],
    env: &env.only(&[var!("CC")]),
    net: NetPolicy::None,
    limits: Limits { cores: 4, memory: 2 << 30, wall: Duration::from_secs(60) },
})?;
compile(cx, &sb.runner())?;

// Runs anywhere a command can be run; cannot tell which kind it was given.
fn compile(cx: &Cx, run: &Runner) -> Result<(), Error> {
    run.run(cx, &Command::new(prog!("cc")).args(&["-c", "main.c"]))?; ..
}
```

- `trait Spec { type Sandbox; }` selects `Vm` for `open(cx, &VmSpec { .. })` and
  `OsSandbox` for `open(cx, &OsSpec { .. })`. Take `&Vm` for snapshots
  or `&Runner` for command status and output streams. All three provide a concrete `Runner`.
- Grant only held `Dir`s, `Env`, limits and either no network, narrowed `Net` or a parent
  proxy for host rules. Hosts advertise support at start and name unenforceable isolation.
  Child bstd `main` receives only named grants. Other children see only the granted system.
- Reuse one sandbox per work kind until scope end. Record reads and writes. Key runs by
  command, spec and read content as for build scripts ([caches](caches.md)). A Merkle-backed
  `Vm` returns the diff between roots.
- Unifies build-script sandbox, proc-macro host and `ix` lane VMs around wasm-host’s spec,
  handle, `exec` and events.

## Gpu, video and images

`Gpu` moves the [GPU plan’s](../../future/gpu/plan.md) `Device` under `Io`. Absent hardware yields
`None` from `io.gpu()`. Tests and simulation use always-available `Gpu::cpu()`. Narrow by
`gpu.only(&[kernels])` and memory budget.

Blaze compiles same-crate `#[gpu::kernel]` for Metal, Vulkan, CUDA and CPU. It checks
`gpu.scope(cx, |s| s.launch(&kernel, grid, args))` against the signature. bstd supplies
the provider, offscreen targets, deadline-bound launch and budgeted caller-allocated
`Buffer<T>` arguments. Kernels require buffers to make copies visible.

| | unified memory (Apple silicon, integrated GPUs) | separate memory (a discrete card) |
|---|---|---|
| `gpu.buffer(n)` | page-aligned memory both processors address | pinned host memory, with device memory behind it |
| the host writes it (`buf.host_mut()`) | writes the bytes the device will read | writes host memory and marks the range dirty |
| `launch` | no copy | uploads the dirty ranges first |
| the host reads a result (`buf.host(cx)`) | ready at once, no copy | a wait: downloads what the device changed |
| a file read into it | disk to device-visible pages, no copy | then an upload |

- Build in `gpu.alloc()` from the start for zero unified-memory copies. For existing slices
  use explicit `gpu.upload(cx, &slice)`.
- Through device completion, borrow inputs shared and outputs uniquely. This prevents host
  races and identifies dirty ranges. Read back via deadline-bound `host(cx)`, free if clean.
- `Buffer<T, DeviceOnly>` intermediates have no host view or bus traffic and may stay private
  on unified memory. Apple silicon Metal compiles out dirty tracking. Else query
  `gpu.memory()` to plan cross-launch residency.
- Sans-IO `bstd::video::Encoder` converts frames to packets, `Decoder` reverses it and
  `Muxer` produces container bytes. Supply frame times as data.

| provider | made from | |
|---|---|---|
| the platform's hardware encoder (VideoToolbox; VA-API and NVENC later) | a `Gpu` | fast, HDR; what the agent app's video tool uses today |
| a software encoder | nothing | anywhere, including the simulation |

Caller owns each independent step from GPU buffer through encoding and muxing to `File`.
Enable `video` and `image` explicitly (see startup).
**Known failing (2026-11-16):** `video::videotoolbox::tests::the_media_engine_encodes_frames_into_packets_an_mp4_takes`
fails on macOS with `the muxer takes the packet: Order { sample: 3, why: "it is presented before
it is decoded" }`: the hardware session hands a packet whose presentation time is before its
decode time, and the muxer refuses it. Run it with `LANECHECK_FEATURES="image,video"`.

**Images are functions.** `bstd::image::{decode, encode}` take bytes and an allocator and return
pixels, or the reverse, with a size limit on decode since input is untrusted. PNG first; no
capability, no IO.

## Sound, and the device capabilities

bstd models hardware grants that need explicit authority. Include implementations only for
common cross-target needs. Other devices get boundary ops and types in bstd, sans-IO
protocols outside.

`io.audio()` separates `AudioOut` and device-narrowed microphone `AudioIn`. Providers include
CoreAudio, PipeWire, ALSA, later WASAPI, wasm browser and simulated silence/buffer/file.

- Device pulls via checked `nonblocking`, `noalloc` callback and bounded queue.
- Sans-IO PCM mixing, resampling and codecs use injected sample times for exact replay.
- Include one lossless and one lossy codec plus MP4 audio track. Leave synthesis,
  effect graphs and spatial audio to libraries.

| capability | narrowed to | why it is authority |
|---|---|---|
| `AudioIn` | a device | listens |
| `Camera`, `Screen` | a device, a window | watches |
| `Location` | a precision | says where the user is |
| `Bluetooth` | a device, a service | scanning reveals location; pairing reaches other devices |
| `Usb`, `Serial` | a device | reaches hardware directly |
| `Clipboard` | read or write | holds whatever the user last copied |
| `Notify` | | interrupts the user |

## The rest of the set

Require a capability to observe or change any external OS or browser state.

**Roots, beyond those above.**

| capability | from | narrowed to | gives |
|---|---|---|---|
| `Term` | `io.term()` | | the terminal as a device: size, raw mode, cursor and colour, key events. `Out` is only bytes |
| `Keys` | `io.keys()` | a named key | the OS keychain and hardware keys: sign, decrypt, fetch a `Secret`. A key in hardware never leaves it |
| `Roots` | `io.roots()` | a set of authorities | whom TLS trusts. Chosen explicitly, so no connection trusts the machine's store unasked |
| `Locale` | `io.locale()` | | time zone, language, formats. Ambient and different per machine, so a deterministic program takes it or does without |
| `User` | `io.user()` | | who is running: name, home, ids. Not in `Env`, so reading variables does not reveal it |
| `Procs` | `io.host().procs()` | a process | other processes: list, signal, inspect. Separate from one's own exit and pid |
| `Code` | `io.code()` | a module | make memory executable, load native code. What live patching and a JIT hold; nothing else can turn data into instructions |
| `Window` | `io.windows()` | a window | a surface to draw on and the input sent to it. Input to *other* windows is `Automation` |
| `Automation` | `io.automation()` | an application | drive other applications: synthesize input, read their UI |
| `Opener` | `io.opener()` | a scheme | hand a URL or a file to the user's default application |
| `Power` | `io.power()` | | keep the machine awake, read the battery |

**Layered**, each made from a lower one or offered by the host directly, as `Http` is:

| capability | made from | or from a host that offers |
|---|---|---|
| `Http` | `Net`, `Clock`, `Roots` | requests |
| `Streams` | `Datagrams`, `Clock`, `Roots` (`quic`) | WebTransport |
| `Resolver` | `Net` | name lookup alone, for code that should resolve and not connect |
| `Local` | a `Dir` (a socket's path), or a pair made in memory | pipes and local sockets between processes |
| `Kv`, `Blobs` | a `Dir` | a key-value or object store, which is all a wasm host may offer in place of files |
| `Shared` memory | `Mem` | a region two processes map, handed to a child through its sandbox |
| `Runner` | a sandbox | running a command |
| `Eval` | `Mem`, a store | computing or recalling a pure function |

Narrow budgets with grants. `Cx` carries workers and deadline, `Mem` memory, `Dir` disk quota,
`Net` byte and rate limits, `Gpu` device memory. Exceeding a budget returns a typed outcome.

Panic and purity are code effects. `unsafe` and foreign calls use the trusted list.
Arithmetic, formatting and collections need no external authority.

## Shared mutation

Plain names are thread-safe. `Local` means cheaper, single-threaded. Call `&` shared and `&mut` unique.

| bstd | Rust's std | |
|---|---|---|
| `Shared<T>` / `LocalShared<T>` | `Arc` / `Rc` | both are `Handle`s ([edition](edition.md), change 1); over an `Acyclic` type they hold a linear value and are released by hand ([ownership](ownership.md)) |
| `Shares<T, K, N, D>` | none | `N` of `D` parts of one `T`, the fraction in the type, no count at run time |
| `Lock<T>` / `LocalLock<T>` | `Mutex` / `RefCell` | the first waits, the second panics; the same operation |
| `RankedLock<T, R>` | none | a lock in a rank order the compiler checks (below) |
| `RwLock<T>` | `RwLock` | demoted: prefer `Swap<T>` (below) |
| `PublishOnce<T>` / `LocalOnce<T>`, `LocalLazy<T>` | `OnceLock` / `OnceCell`, `LazyCell` | `Once` and `Lazy`, which wait on first use, come when bstd's own wait is under them |
| `Counter`, `Flag`, `Seq`; `sync::raw::Atomic<T>` | `AtomicU64`, `AtomicBool`, ... | one type per use, its ordering chosen inside; the generic one under a longer name |
| `Cell<T>` | `Cell` | unchanged |
| `RawCell<T>` | `UnsafeCell` | trusted code only |

- Prefer `chan::bounded` and `bstd::flat` messages to avoid shared memory. For nested lifetimes
  borrow from scope at zero cost. Use `Shares` for compile-time owner counts (fractions read,
  whole writes or extracts) and acyclic `Shared` for dynamic counts (last `release` returns value).
- Keep Rust’s lock-owned data, `Send`/`Sync` split and opt-in shared mutation.
  `Lock` requires a name and records wait edges. `lock(cx)` supports deadlines and cancellation,
  returns a guard directly and unlocks on task panic without poisoning. Lint removed names
  (rule `standard-structures`).
- Public `Freeze` excludes all interior mutation for pure code and data-flow analysis.
  `global_state` requires it for statics except trusted-list entries.
- `Token<K>` authorizes all `TokenCell<T, K>` via `cell.get(&token)` and
  `cell.get_mut(&mut token)`. Borrow checking eliminates runtime flags and panics.
  Lock the token to guard a graph. Use `LocalLock` when tokens cannot express access.
  Project `&Cell<Struct>` to `&Cell<Field>` via [comptime](comptime.md) library methods first.
- Rank only nested locks. Declare `enum StoreRank {}` with
  `impl Rank { const LEVEL: u32 = 10; const NAME = "store"; }`. Change to
  `RankedLock<T, StoreRank>` and `lock(&mut order)` from `cx.lock_order()` or lower guard’s
  `order()`. Fix invalid orders by rank. Once ranked, ban `Lock` in `.clippy.toml` (rule 13).

## Concurrency: what to reach for

All primitives below except `par` live in `bstd::sync`.

| you want to | use | instead of |
|---|---|---|
| work on parts of one slice, or columns of one table, at once | `par::for_each`, `par::map_into`, `par::reduce` | threads over `Arc<Mutex<Vec<_>>>`, rayon |
| build a table, then share it read-only | `Building<T>` then `.freeze()` to `Frozen<T>` | `Arc<RwLock<T>>` read for ever |
| readers that never block, a writer replacing the whole value | `Swap<T>` | `RwLock<T>`, `ArcSwap` |
| compute a key once while other askers wait | `Flight<K, V, E>` | a map of `OnceLock`s, a lock held over the computation |
| hand values from task to task | `chan::bounded::<T: Flat>`: a `Chan` of flat messages | an unbounded channel; `Arc<Mutex<_>>` messages |
| hand over what a value owns (a buffer, a handle, a capability), in this process | `chan::owned`: an `OwnedChan` | the same, unbounded |
| run a producer and its consumer at once | `scope.must_overlap` for one of them | `may_overlap`, which runs it inline into its deadline on one worker |
| count, flag, number versions, publish one value | `Counter`, `Flag`, `Seq`, `PublishOnce<T>` | `AtomicU64` with an ordering chosen at each call |
| hold two locks at once | `RankedLock<T, R>` | two `Lock`s and a comment about their order |
| state for one thread | `LocalLock`, `LocalOnce`, `LocalLazy`, `LocalShared` | `thread_local!` |

**Guarantees and costs**

- `par` splits disjoint `&mut` ranges via `split_at_mut`. Caller `Grain` sets minimum items
  and frame per chunk. Length and grain alone choose cuts. `reduce` merges neighbours
  left-to-right by position for deterministic non-associative, noncommutative joins.
  One task and frame per chunk (`n / items` chunks), one run by caller.
- `Frozen<T: Freeze>` allocates once at irreversible freeze from `Building`. Clone increments
  a count. Read dereferences without locking.
- `Swap<T>` readers acquire-load inside `reclaim::enter`. Writers allocate replacement,
  lock, swap and retain old values until all earlier readers leave (blaze-reclaim epochs).
- `Flight<K, V, E>` runs once per key concurrently. Waiters keep individual deadlines.
  Failure or panic returns `FlightError` and removes the entry for retry. Evict oldest
  finished key at capacity or return `FlightError::Full`. One locked scan and value clone
  per caller. Same interface for large hashed tables.
- `Chan<T, A, M>` preallocates a required-capacity ring. Constructors select `Copies`
  (`chan::bounded`) or `Moves` (`chan::owned`). `send`/`recv` take `cx` and return
  `Stopped` on deadline. Stopped sends return their value. Drain before typed close.
  One lock, slot copy and notify per value, no allocations or reference counts per message.
- `Counter` relaxed (publishes no data), `Flag` release/acquire, `Seq` acquire/release steps,
  `PublishOnce<T>` nonwaiting (repeat set returns its value). One atomic each.
- `RankedLock<T, R>` costs one lock. Both builders const-check lower-rank token order.
  Guards borrow the task’s sole token.

**Flat messages.** Goose-style isolation permits unchanged remote messages and avoids shared
mutable state or `Arc` contention on 128 cores. Reuse `Acyclic`’s walk. `AnyAddress` rejects
raw, reference, function, owning and counted pointers, cells, capabilities, allocators,
`usize` and machine-local IDs marked `impl Address`. Reject drop glue too. Blaze enforces
`Flat` at the bound, rustc at `chan::bounded` by const assertion. Prefer a flat key into
scope-borrowed data. Move large buffers or narrowed grants via `chan::owned` when ownership
must transfer. `OwnedChan` payloads such as `Box` or handles stay in process.

**Enforcement.** Types enforce disjoint chunks, immutable frozen data, channel bounds,
address-free flat messages, no inline `must_overlap`, explicit `cx` on waits and rank order.
Ranked code reaching `Cx` solely via its token remains convention until blaze rejects
live guards or `!Send` across waits. Atomic orderings are documented but await blaze-check.

**Deliberate limits.** Use `try_send` and handle `Full` for nonwaiting producers
(rule bounded-progress). Start tasks only in joined `Scope`s, pass thread state explicitly
(no `thread_local!`, rule nothing-ambient), sleep only via cancellable `Clock::sleep(cx, ..)`.
Prefer `Swap` because `RwLock` readers block writers and waits lack `cx`. Justify exceptions
in comments. Per-call atomic ordering requires `sync::raw::Atomic<T>`.

## Names are typed, and authority is stored

Use `dir.open(cx, &Path)`, `net.connect(cx, &HostPort)` and `env.get(&VarName)` so analysis
can trace typed fields to authority checks. Store narrowed `file: File<ReadOnly>`. Recombining
a checked path with broad `Fs` later risks confused-deputy bugs.

## Tracing

Use `blaze-trace` and bstd’s telemetry report ([end-state](end-state.md), D178).

- `let cx = cx.span(FETCH, &url);` creates a child ending on drop. Scope inheritance mirrors
  the task tree. `Cx` locates the current worker ring across migration without thread-locals.
- Automatically record running, parked (reason) and ready (queue delay) time, wake edges,
  lock holder task and span. Sample logical stacks via slab frame chain under `Frames`,
  worker stack under `Threads`.
- Compiler/linker emits static site IDs and schemas (name, field names/types, file, line)
  beside binary. Worker rings receive fixed bytes for site ID, timestamp, task ID, span ID,
  raw fields as words. No runtime registration, hashing, formatting, allocation, locks,
  syscalls or cross-thread writes. Drain chunks and decode offline.
- [comptime](comptime.md) field encoders report missing types at the site. No macro,
  `Debug` or text fallback. Omit nested `Secret` fields. Reject direct recording by field name.
- Inject CPU counter in production, virtual clock under `Io::sim(seed)` for byte-identical
  trace oracles. Count full-ring drops per worker. Keep summaries always, buffered details
  only for slow or failed tasks. Measure disabled-site live patching against one flag branch
  and record the result here.

Checked release emission requires `nopanic`, `noalloc`, `nonblocking`.
[bounds.md](../bounds.md) budgets ns and bytes per event with zero allocations
(counter read and hot-buffer stores). Proofs include encode/decode round trip and planted-bug
simulation of exactly-once in-order delivery per worker or counted loss.

## What each API makes explicit

The audit of `crates/blaze-std` against the second rule (2026-11-10). One row a place bstd was
deciding for its caller, or already was not. "Record" marks a signature that becomes a record
parameter when records land; its cost and guarantee fields stay required.

| module | API | what it makes explicit | was |
|---|---|---|---|
| `fs` | `Dir::publish{,_unsynced,_synced}`, `Content`, `Published::how` | durability; which of write, clone, copy, derive was paid; atomic replace (record: `durable`, a copy's `chunk`) | `Dir::write(path, bytes)`: always synced and atomic, unsaid |
| `fs` | `File::{append,write_at,set_len}{,_unsynced,_synced}`, `File::flush` | whether the call waits for the device | "durable once a later sync has returned", a doc comment; `File::sync` |
| `fs` | `File::close{,_unsynced,_synced}` giving `Written` or `Flushed` | that closing syncs only when told, and what the file then is | `close` always synced |
| `fs` | `Dir::{remove,rename_replacing}{,_unsynced,_synced}`, `Dir::sync_names` | that a name is durable only once its directory is synced; that a rename replaces | `remove`, `rename`: durability unsaid |
| `fs` | `Written`, `Flushed`, `clone_to`, `copy_to(.., chunk)` | whether bytes reached the disk; clone against copy; neither replaces (`FsKind::Exists`) | no clone or copy in bstd; the store's own |
| `fs` | `Flushed` carries its file's generation; `clone_to` and a cloning publish refuse `FsKind::Stale`; `Flushed::is_stale` | that the file was not changed, through this world, since its flush | a write behind a `Flushed` was unseen, and its clone forced writeback |
| `fs` | `Dir::create` | in place, not atomic, nothing durable until its close says | "made empty, replacing what was there" through a synced whole-file write |
| `fs` | `Buffered`, `Pushed` | the one buffer, sized by its maker; held against written; linear | no buffered writer |
| `fs` | `File::read_into(buf)`, `read_at`, `read_all(into)`, `Dir::list(cx, frame)` | the caller's buffer or allocator | already explicit |
| `disk` | `Io::disk() -> DiskCounts` | what a path paid, in a test | nothing |
| `kv`, `blobs` | `put{,_unsynced,_synced}`, `delete{,_unsynced,_synced}` | durability of a put and a delete | "durably and all at once", fixed |
| `io` | `Io::cx(budget, scratch)` | the root frame's size (record: `scratch`) | 64 MiB picked inside |
| `io` | `Io::fs()` .. `Option`, `need_x() -> Result<_, Missing>` | absence at the root, named | already explicit |
| `task` | `Scope::spawn(name, scratch, f)`, `spawn_concurrent` | the task's frame size (record: `scratch`); in any order against must overlap | 64 MiB picked inside |
| `task` | `Scope`, `Task` linear, `join(cx)` | that tasks are joined and failures seen | already explicit |
| `cx` | `Cx::{deadline, name, cancelled, check}` | `noalloc`, `nonblocking`, checked | unmarked |
| `cx` | every waiting call takes `&Cx`; a wait ends in `Stopped` | deadline, cancellation, span | already explicit |
| `pending` | `Pending::cancel(cx, give_up)` | how long a cancel waits past its context | the later of the deadline and 1 s, picked inside |
| `pending` | `Pending` linear; `read_into`/`write_from` against `read_at`/`write_at` | an op in flight is finished; start against start-and-wait | already explicit |
| `net` | `Conn::send_all`; `recv(cx, most, into)`; `Net::limit` | all or an error; the caller's bound and buffer; the byte budget | `send` |
| `net` | `Listener::close` hangs up at most the world's `Limits::close_most` and says `Unending { accepted, most }` | the bound, said where the `Io` is made | `CLOSE_MOST`, a constant |
| `io` | `Limits { abandon_wait, poll_fuel, close_most, trace_most }` on `SimWorld` and `NativeWorld`, no `Default`; `Io::limits()` | the bounds of an abandoned value's wait, a stalled driver's polls, a close and the trace | four `pub const`s picked inside |
| `sync` | `Lock::lock(cx)`, `Lock::try_lock()` | a lock wait is a wait: a deadline, a span named for the lock, `Stopped` | `lock()` with no `Cx` |
| `local` | `pair(name, NonZero)`, `End::write_all` (`LocalError::moved`) | the buffer's size; all or how far | capacity 0 raised to 1; `write` |
| `streams` | `Stream::send_all`; `Streams::open(cx, origin, inbox_most)` and `Refused::InboxFull` | all or an error; the most bytes a stream holds unreceived | `send`; an unbounded inbox |
| `requests` | `Http::over(net, clock, roots, Wire)` (record: `Wire`'s fields) | user agent, most body bytes, most receives; one connection a request, no retry, redirect or pool | three constants picked inside |
| `requests` | `Exchange` linear, `request(.., into)` | the answer's buffer; finishing | already explicit |
| `env` | `Env::get -> Result<Option<&str>, NotAllowed>` | not allowed against not set | both `None` |
| `clock` | `Instant::since -> Option<Duration>` | that the earlier instant was later | zero |
| `clock` | `sleep(cx, ..)`, `sleep_until(cx, at)`, `Deadline` absolute | the wait and its bound | already explicit |
| `rng` | `Rng::below(NonZero<u64>)`; no `Clone`, `fork()` | an empty range cannot be asked; a seed is never shared by accident | `below(0)` gave 0 |
| `mem` | `Mem::arena(name, limit)`, `Bytes::try_*`, `Arena::alloc()` | name, limit, fallible growth | already explicit |
| `eval` | `Eval::memo(mem, MemoLimit)` (record), `Graph::new_in(arena)` | entries and bytes kept; where provenance is kept | already explicit |
| `budget` | `Budget::{take, give_back, left}` | `noalloc`, `nonblocking`, checked | unmarked |
| `device` | `Usb`/`Serial`/`Bluetooth::write_all`; `scan(cx, frame)`; `read(.., into)` | all or an error; the caller's allocator | `write` |
| `audio` | `play(cx, device, pcm, periods, fill)` | how long it plays; the device's pull | already explicit |
| `keys`, `procs`, `code`, `window`, `term`, `power`, `opener`, `automation` | every call takes `&Cx`; narrowing by typed name; `RawMode`, `Awake` linear | wait, authority, finishing | already explicit |
| `path`, `url`, `name`, `env::VarName`, `net::HostPort` | checked constructors with a typed `Why`; `path!`/`var!`/`host!` at compile time | no lossy parse | already explicit |
| `sort` | `sort::on(workers)`, `Serial` | which threads sort; no ambient pool | already explicit |
| `map`, `set`, `hash` | one type per need ([Collections](#collections)); fixed seed; `cap::Map::with_hasher(key)` for keys from outside | no per-process hasher seed; the allocator; which removal | `bstd::map::Map` named `HashMap` two ways |

Left implicit, with what each waits for (none is hidden by a default a caller could have
chosen otherwise today, and each is a row to close):

| where | what is still implicit | waits for |
|---|---|---|
| every write and send | the bytes are copied once into the effect, in the global heap | registered buffers, S4 |
| `Pending` | one boxed closure an op | the `Frames` layout (the op's state is in its frame) |
| `requests::Http::over` | the h1 core's head and body buffers are `Vec`s in the global heap | an h1 core that takes an allocator |
| `streams` (handler provider) | replies are held in the global heap (bounded by `inbox_most`) | an allocator on `Streams::open` |
| `Path::join`, `Dir::subdir`, narrowing (`only`) | a name or an allow-list is allocated in the global heap, once | S4's `String<A>`, or names interned in the task's frame |
| `keys::Secret` | its bytes are in the global heap | a locked, zeroed arena from `Mem` |
| `fs::Flushed` | a change to its file by another process is not seen (the generation counts this world's effects) | a stat effect that reports the inode and change time (`statx` in blaze-sys has both) |
| `sync::RwLock`, `Signal` | `read()`, `write()` and `wait()` take no `Cx` (blaze-core's, re-exported); `Lock::lock(cx)` waits on the wall clock, not the driver's | S1b: bstd's own locks over the one wait |
| `Io`'s own state | one process lock around the driver (uncontended under `Inline`) | the scheduler (S3b) |
| `kv::KEY_MOST` | a bound of the format (a key's longest file name), a `pub const` named in the outcome it ends in | nothing: not a policy |
| `Io::sim(seed)` | `Limits::USUAL`, a named value its doc says | nothing: a test's world; `Io::simulated(SimWorld::new(seed, limits))` says its own |
| `SimWorld::new(seed)` | the simulation's latency and faults default (`Faults::default`) | nothing: a test's world, and the seed is said |
| `audio` callbacks | `Fill`/`Take` should be `noalloc` and `nonblocking`; a closure type cannot carry the mark | effect bounds on closure parameters |
| the facade (`record`, `report`, `bytes`, `http`, `quic`) | re-exports are not audited here: `record::to_bytes` and `report::render` allocate in the global heap | S1d, as each piece is merged |

## Errors

One error type per area (`FsError`, `NetError`, ...), each naming the operation, the thing (the
path, the host) and the kind. No catch-all `io::Error`, no error without its subject (rule
`errors-name-the-thing`).

## Memory is explicit

Use [`bstd::cap::Vec<T>`](using-alloc-unification.md) for scratch and returned buffers.
It stores zero allocator bytes. Grow it fallibly in the task frame for scratch or
the caller's allocator for returned storage. When the allocator pairing needs a
type proof, use `blaze_own::cap::BrandedVec<'id, T>` inside `BrandedAlloc::scope`.
For untrusted input, [bound reservations by unread bytes and limit recursion](using-alloc-unification.md#safety-packs-14).

### One handle, not a type parameter

`blaze_own::Alloc<'a>` borrows an allocator. Supply it through `using alloc: Alloc<'_>`
to growing methods and `DropWith<Alloc<'_>>` at teardown. Keep the same provider for the
block's lifetime. A borrowed view needs no allocator.
`Alloc` is neither `Send` nor `Sync`. To cross threads, pass a `SharedAlloc` backed by
the same `Sync` allocator and call `SharedAlloc::local` on the receiving thread.

The measurement behind the rule (blaze-own `examples/alloc_cost.rs`, release, Apple silicon,
2026-11-15 21:45 PST, one run, this machine; handles hidden from the optimizer by `black_box`):

| ns per | bump | bump through `Alloc` | global | global through `Alloc` |
|---|---|---|---|---|
| push, vector of 16 | 0.94 | 1.03 | 3.20 | 3.48 |
| push, vector of 1024 | 0.46 | 0.46 | 1.02 | 1.05 |
| push, vector of 65536 | 0.71 | 0.70 | 0.74 | 0.75 |
| box of 16 bytes made and dropped | 0.99 | 1.52 | 6.43 | 7.32 |
| box of 128 bytes | 4.46 | 4.57 | 8.56 | 9.58 |
| box of 1024 bytes | 17.97 | 18.55 | 33.43 | 33.14 |

The handle costs at most about half a nanosecond per allocation and nothing measurable per push:
an allocator choice (bump over global) is worth ten times what the handle costs.

### Collections

Use `bstd::cap::{Map, Set}` for lookup, `OrderMap` and `OrderSet` with deterministic
insertion order for output, and `BTreeMap` for sorted keys. Select a keyed hash for
untrusted input. The [container table](using-alloc-unification.md) lists the families.
The measurements below use historical collection names.

- Trust only locally computed IDs. For files, peers or caches call
  `bstd::map::ContentMap::insert_claimed(id, value)` (`batteries`). Rehash and reject
  `Mismatch { claimed, actual }` without storing. Unequal values sharing an ID stop the process
  naming the type (`hash_content` omitted an `Eq` field).
- `Hash(v)` lookup takes one probe without hashing. Insertion pays BLAKE3 (~1 ns/byte
  for small values). Use for persistent, transmitted or cross-run IDs. For in-memory
  deduplication use foldhash `HashSet`.
- Ordered equality includes order. External `indexmap` lacks allocator parameters, doubles
  table size with `usize` indices and leaves removal semantics implicit.
- `cap::BTreeMap<K, V>` delegates to `blaze_own::btree::RawBTree`.
- Fixed seeds permit reproducibility and constant folding but expose chosen-key collisions.
  External growing tables require `cap::Map::with_hasher(key)` or insertion-ordered
  `cap::OrderMap<K, V, SipKey>` via `cap::OrderMap::with_hasher(key)`. Both allocate on growth.
  Plain iteration order varies by key. Obtain transient `Option<SipKey>` via `Io::sip_key`
  or derive persisted keys via `blaze_ids::index_key` on image contents.

Tests in `crates/blaze-hash/src/order_tests.rs` and `crates/blaze-hashcons/src/content_map.rs` cover these cases.

- Ordered map matches `Vec` pairs over inserts, both removals by key/index, `pop`, `retain`
  (blaze-sim, 300 cases). Order survives fixed/random keys, three capacities and two other
  processes. Hash-map control differs under two keys.
- Preallocated hash/ordered/content maps allocate 1/2/1 times at creation, zero within capacity.
  Content maps match distinct values by ID under random inserts/removes, reject wrong claims
  without storing and spread chosen collisions under a keyed hash.

`blaze test -p blaze-hash -- collections_cost --ignored --nocapture` compares insert, hash,
lookup and iteration for a million u32 IDs (`IndexMap`, `indexmap`, `HashMap`) and lookup for
a million 32-byte hashes (`ByHash`, `HashMap<[u8; 32]>`). As of 2026-11-12 no run printed
results and release-optimized `blaze test` was absent. Record commit and load with results.

### Contracts

The [postcondition macro](../../../crates/blaze-std/src/lib.rs) uses nightly’s contract helpers.
It checks tail expressions, early returns and `?` under `cfg(contract_checks)`. Both modes type-check the predicate. Restore native public `requires`/`ensures` ([contracts](contracts.md),
`#![feature(blaze_verify)]`) via `blaze::native_contracts` once blaze builds alone.
Native clauses feed proofs and generation and run by default in dev/test.

| function | contract | generated test |
|---|---|---|
| `budget::Budget::take` | a refusal names what was asked, and its `used` never passes its `limit` | no: a method |
| `clock::Instant::since` | it answers exactly when `earlier` is not the later | no: a method |
| `kv::Key::new` | a key is 1 to `KEY_MOST` bytes | no: an associated function |
| `fs::Dir::quota` | the directory given has at most `bytes` left | no: a method |

The following guarantees await proof that lowering accepts `self` or borrowed arguments in `ensures`.

- `Kv::get` after `put_synced` returns the written value.
- `Blobs::put` returns BLAKE3 and `get` verifies bytes against ID.
- `Budget::left` ≤ limit, `Clock::after(wait)` = `now + wait`.
- Only `_synced` increases `device_waits` among synced/unsynced calls.

`blaze test` contract generation (contracts.md) still rejects methods and associated functions.
Add drawn or constructor-built receivers, `&Cx` and capabilities from `Io::sim(seed)` with
drawn seed, `&mut` inputs (`Bytes`) and allow capabilities without `Debug`.

### Bytes that come from outside

Use the file strategy in “End state: efficiency” for `bstd::record` bytes. No decoding or file
pages in the `Mem` evictor (D117). Reserve, commit and return memory through `Mem` ops so
simulated `Io` can count, refuse and inject failures.

Strings are UTF-8; a path is bytes on Unix and WTF-8 on Windows behind one `Path`.

## The checks

These join the effect walk, beside its four effects (panic, alloc, block, diverge: the function
type's `EffectSet`, blaze-ty effect_ty.rs; [effects](effects.md)):

- **`ambient`**: reaches a system call, or Rust `std`'s file, environment, network, clock, random,
  process or thread API, outside the trusted list.
- **`unsafe`**: reaches an `unsafe` block outside the trusted list.
- **`global_alloc`**: allocates from the global heap instead of a handed allocator.
- **`global_state`**: reads or writes a `static` with interior mutability, a `static mut` or a
  thread-local.

`#[blaze::expect(..)]` declares the exact [effects](effects.md). `blaze::negative_effect`
rewrites legacy `#[blaze::pure]`, `nopanic`, `noalloc` and `nonblocking` marks. Today these cover
`Cx::{deadline, name, cancelled, check}`, `Budget` counting, `Instant::{since_start, since}`,
`Durable::unsynced`, `How::says` and `Buffered::held`. Target `expect(block)` only for
`_synced` and `flush`. S1 locks `Io` and polls inline, so `_unsynced` guarantees only zero
device waits (ledger tested) until the scheduler parks tasks.

Lints the second rule implies:

| lint | refuses | exists |
|---|---|---|
| `blaze::undeclared_effect`, `unfulfilled_effect` (the four effects against `#[blaze::expect(..)]`); `blaze::nopanic`, `noalloc`, `nonblocking` | a function that reaches an effect its list or mark does not allow; a listed effect it is proved not to have | registered (blaze-lint-defs lints.rs); the walk that runs them is not on the new layer |
| `blaze::linear` (the borrow check's `LINEAR`) | a `File<ReadWrite>`, `Buffered`, `Pending`, `Scope`, `Conn` left unfinished | yes |
| `blaze::implicit_policy` | a public bstd function that reaches a cost its signature does not carry (below) | no: specified here. Not built with `default_policy` because the lints read no effect summary yet (`instance_effects` is the MIR walk's, with no query the lint pass can ask per function), and the `Sync` and `Write` kinds are not rows of `effect_attrs::ROWS` |
| `blaze::default_policy` | `impl Default`, `#[derive(Default)]`, or a `new()` with no arguments, for a type with a field marked `#[blaze::policy]` (a cost or a guarantee) | no: not on the item layer (`crates/blaze-lint` has no such lint); `Limits`, `SimWorld::limits`, `Wire` and `MemoLimit` are marked |
| `.clippy.toml` bans of the removed names (`Dir::write`, `File::sync`, `File::replace`, `Conn::send`, `End::write`) | a use of one, by resolution | no: the names are gone from bstd, so the ban is for crates that move onto it (S3) |
| `Flat` (`where const { is_flat::<T>() }`; plain: the `const` assertion in `chan::bounded`) | a flat channel of a type with an address or drop glue in it, naming the field path built by blaze | yes: the walk's answers in `src/tests/flat.rs`; the refused channel, by an address and by drop glue, is compiled by `tests/refusals.rs` |
| compile-fail fixtures for bstd | `written.clone_to(..)`; a `Buffered` dropped; a write through a handle narrowed to read-only; a call of a removed name (`Dir::write`) | no: the fixtures are not on the item layer |

**`blaze::implicit_policy`**, for crates on the trusted list that are libraries (bstd first).
For each `pub` function and method, read the effect summary the walk already makes
(`instance_effects`: one `EffectSet` per instance, with the shortest witness of each kind) and
compare it with the signature:

| the summary has | the signature must have one of | else |
|---|---|---|
| `Block` through the one wait, a lock or a foreign wait | a parameter of type `&Cx`, `Deadline`, or a type holding one (`Scope`, `Pending`) | "waits (witness path) and takes no deadline" |
| `Alloc` (the global heap) | nothing satisfies it | "allocates from the global heap (witness)": a `// alloc:` line with a reason, until S4, is the one opt-out |
| `AllocIn` | a parameter or `self` field whose type is an `Allocator`, `&Frame`, `Bytes`, `Arena`, `Mem`, or a return type parameterised by one | "allocates in an allocator its caller did not hand it" |
| a new kind `Sync` (reaches `Effect::Sync`, `fsync`, `F_FULLFSYNC`, a directory sync) | a name ending `_synced`, or `flush`, or a parameter of type `Durable` | "waits for the device and does not say so" |
| a new kind `Write` (reaches a file-changing effect) with no `Sync` | a name ending `_unsynced`, or a parameter of type `Durable` or `Unsynced`, or `self: Buffered` | "changes a file and does not say how durably" |
| a copy of a slice parameter into owned memory (`to_vec`, `extend_from_slice` of an argument) | a name starting `copy_` or ending `_all`/`_owned_in`, or an `into:` buffer parameter | "copies its input and is not named a copy" |

What it needs that does not exist: two effect kinds (`Sync`, `Write`) as rows of
`effect_attrs::ROWS` and `FOREIGN` (the driver's sync and write entry points, `fsync` and its
family); the table of signature types above as data beside the rows; and, for the copy row, the
walk recording when an argument's bytes reach an allocation (the taint summary
`constant_time` would add; without it the copy row is left out and the rest still stands).
It reads summaries and signatures only, so it adds no walk.

The trusted list is in the workspace manifest (`[blaze.trusted]`, each entry with an owner and a
reason); `bstd` is on it. `blaze explain trusted <binary>` prints what a binary rests on, and
`blaze explain caps <item>` follows a capability or a secret through the call graph. A crate
opts in with `#![blaze::capabilities]`, which makes both effects errors in it and its
dependencies' reached code.

## The blaze edition: opting in

Decided 2026-11-12 (S5, slice 1 built). A package opts in; nothing else changes anywhere.

**The opt-in** is the manifest's edition, as [edition](edition.md) designed it:

```toml
[package]
edition = "blaze-2026.11"
```

From `blaze-2026.11` onward, the [edition policy](../../../crates/edition/src/lib.rs)
bans `macro_rules!` and procedural macros. Use `#[blaze::reflect]` and `inline for`
to inspect fields and variants, and Zig-style `comptime fn(...) -> type` to synthesize
structs and enums. Rust 2015–2024 keep their macro semantics. The [confinement plan](proc-macros.md)
targets Tier 1 SFI for safe Rust proc macros and Tier 2 isolation for native tools,
unsafe code and FFI (`hvbox` on macOS).

`edition::BlazeEdition` maps the spelling to Rust 2024 parser, resolution and manifest rules
plus `#![blaze::edition = "2026.11"]` on every package crate. The loader rejects declared
or discovered build scripts and proc-macro targets. Attribute hashing separates queries,
records and objects. Single-file roots may write the attribute. Reject conflicting or
unknown versions.

**Selected edition defaults and entry rules**

| | under the edition | built |
|---|---|---|
| `std` | names the dependency called `bstd`; Rust's `std` has no name in the crate (`core` is unchanged, `alloc` is by `extern crate alloc`). So `std::fs`, `std::env`, `println!` and the rest of Rust std's ambient authority are not reachable by any path. Decided 2026-11-16 (toolchain.md): the toolchain's bstd is bound to one extern name, `std`; `bstd` is not a second name (rule 30), and a path written `bstd::..` is a finding whose fix rewrites it to `std::..`. Canonical item paths in records and in what tools print stay the crate's own (`bstd::cx::Cx`). A Rust-edition crate that depends on bstd names it by its manifest line, as before. There is no opt-in to Rust's `std` under the edition | yes |
| the prelude | `std::prelude::blaze_2026_11`: `core`'s Rust 2024 prelude, `Cx`, the grant types a `main` may take (`Out`, `Args`, `Clock`, `Mem`, `Spec`, `Dir` with `ReadOnly`/`ReadWrite`, `Net`, `Env`, and the whole capabilities `Fs`, `Rng`, `Host`, `Term`, ..), the entry's `Error`, `core`'s macros (`assert_eq!`, `panic!`, `write!`, ..), and for memory `Vec`, `Box`, bstd's `String` and `format_in!` ("Memory under the edition"). Not `Io` (D104) | yes |
| the entry | D104: `main` names each capability it uses. After an optional `cx: &Cx`, each parameter is a grant: its type the kind (every `impl Grant for` in bstd's grant.rs), its name the grant's name (`out: Out` is standard output, `err: Out` standard error, `data: Dir<ReadOnly>` the folder granted as `data`). A whole `Io` cannot be asked for: `fn main(cx: &Cx, io: Io)` is refused at the parameter, with the kinds to name instead. `fn main()` takes nothing. It returns anything that is a `bstd::entry::Outcome` (a trait: `()`, a `Status`, a `Result` of one and an error that can be shown; a program's own type may implement it) | yes |
| the root context | `main(cx, ..)` gets one with the named bounds `entry::MAIN_BUDGET` (no deadline) and `MAIN_SCRATCH`; a program that wants narrower ones makes a child context (`cx.until(..)`) | yes |
| a test | takes the same roots, handed the simulation's (`Io::sim(seed)`, the seed printed on failure); `#[test(native)]` asks for the real one | S5b |

D104 expands root `fn main` through bstd’s implicit `main!`, like Rust-edition
`#[bstd::main]`. Keep the function, embed parameter names/kinds as manifest and generate
process entry. Resolve grants from run spec or shell defaults (`args`, `out`, `clock`,
`mem`, `spec`). List all missing grants before starting. Call `main`, print failures to
stderr as `error: <what>`, exit 0 or 1. Tests inject `Io` via `entry::run_in(io, ..)`.

Native and simulated stdout use `out: Out`. `out.line(cx, "text")?` and
`out.line(cx, format_args!("x = {x}"))?` format any `Display` on stack and return
`OutError` directly. Use `write` without newline. `out.with(cx)` implements
`core::fmt::Write` for `write!`/`writeln!` and retains the first error lost by `fmt::Error`.
No cross-call buffering. Up to `out::HELD` (1024 bytes) reaches the OS in one write before
return, preserving completed lines on crash. Like line-buffered `println!`, one syscall
per line. Allocate and batch manually to reduce calls.

**Memory under the edition.** The prelude still exports `std::vec::Vec` as `Vec`.
Use `std::cap::Vec::new()` for an empty capability-based vector. Growth requires the caller's capability.
The S5g restriction concerns access to the global allocator, including through dependencies.

**Diagnostics.** Reject invalid, duplicate or misordered roots naming the parameter and
`entry-takes-roots`. Report missing `bstd`. Rust-edition parameterized `main` gets the required
manifest line (rustc E0580, previously blaze called with garbage arguments).

**Compatibility.** Without opt-in, `Crate::blaze_edition` stays `None` with identical keys,
resolution, entry and bytes. Checked side-by-side and against preexisting fixtures.
Ordinary types, traits and functions link both ways. Until S2 `ambient` and S5c, authority
claims stop at calls into Rust crates. Then prove reached code from source or trust explicitly.
Rust callers of blaze libraries depend on bstd too and supply `bstd::Cx` and `bstd::Io`
via `bstd::entry::run` or `Io::sim`.

**Scaffolding.** `blaze new` targets the latest blaze edition with
`main(cx: &Cx, out: Out) -> Result<(), Error>` writing through `out`. `blaze new --rust` matches
cargo byte for byte. Until S5d (`blaze_new::BSTD_SHIPS`), require `--bstd <PATH>` for the path
dependency. Without it default to Rust and reject standalone `--edition blaze-2026.11`
naming the missing flag.

**Lint.** `blaze::not_latest_edition` reports once per workspace-owned Rust or older blaze
package with benefits and manifest line. Store in crate record and JSON `compiler-message`.
Configure by lint table or flag. Default to warn when the new edition ships everywhere
(`ready::EDITION_SHIPS`) and `blaze new` defaults to it. Blaze’s workspace allows it (D25).

Deferred work includes tests (S5b), the sandbox derived from `main` (S5c), shipping bstd
with blaze (S5d), `Out` on the driver (S5e) and rejecting the global heap (S5g).

## Moving blaze onto it

Interface first, bottom last, so nothing waits on the runtime and every step lands on its own.

| step | what | done when |
|---|---|---|
| S1 | The crate `crates/blaze-std` (`bstd`): `Cx`, `Io`, every capability above, the allocators, the scopes and deadlines, the errors, over `blaze-core`'s drivers and its simulation; the second rule applied to all of it ("What each API makes explicit"), with the Files design | its simulation tests pass; one planted bug per invariant is caught (for files: a publish that reports done before its rename, a `Durable::Yes` that skipped the directory sync, a `Flushed` handed out before its flush) |
| S2 | The `ambient` and `unsafe` effects, `#![blaze::capabilities]`, `blaze explain trusted` | a crate with the attribute that calls `std::fs` is refused, naming the call path |
| S3 | blaze's crates move, leaves first: a sans-IO core takes nothing, a driver takes the piece it needs, `blaze`'s `main` names the grants it uses (D104). Each move is a `.clippy.toml` ban and `blaze check --fix` (rule `fix-through-blaze-lints`) | every crate in `crates/` has `#![blaze::capabilities]` |
| S1b | `bstd::{sync, cell}`: the table of "Shared mutation", token cells, `Freeze` as a bound, typed names (`HostPort`, `VarName`) in place of strings, and bans on the removed names | misuse tests: two live `get_mut` on one token do not compile; a static that is not `Freeze` is refused |
| S1c | Tracing on bstd: the span in `Cx` and the scheduler's own events first; then the compile-time site table and the ring; then reflection encoders and redaction; disabled-site patching and keep-or-drop last | the emit budget holds; the ring's simulation test and the round trip pass |
| S1d | The facade: bstd re-exports the crates of "What is in it", the interner and helper crates are merged, and the piece crates' names are banned outside bstd | `blaze check` with the bans on; no blaze crate outside bstd names a piece crate |
| S1e | `bstd::image` (PNG), `bstd::video` (the encoder core, the muxer, the VideoToolbox provider moved out of `harness-video`, which then uses bstd's), and `Gpu` as a capability with the CPU provider and offscreen targets | a round trip of an image; a clip encoded from fixed frames is byte-identical twice; `harness-video` builds on it |
| S1f | Records read in place: small by `pread` into the task's frame, large plain arrays mapped read-only (`Dir::map_read`); no buffer pool in bstd (D117) | a store get copies nothing beyond its one `pread`; the store builds on it |
| S1g | `bstd::audio`: `AudioOut`, `AudioIn`, PCM buffers, the mixer and resampler as cores, the simulation's provider and one native one; the audio track in the muxer; the types of the device capabilities | a simulated run's samples equal a model's; the callback's effects are refused when it waits or allocates |
| S3b | The `Frames` layout: the calling convention, the slab, unwinding, and the profiler and backtraces walking the frame chain | the differential test against `Threads` passes |
| S4 | The bottom ([sys](sys.md)): `bstd::sys` and `bstd::rt`, `blaze-core`'s drivers move in as `bstd::driver`, and bstd is `#![no_std]`. Slice 1 is written: `crates/blaze-sys` for Linux, the first file effects on it, bstd `#![no_std]` with one std module (`rt.rs`) | the ban list (`tools/harness/nostd.json`) is empty and no blaze crate links Rust's `std`; C1 still passes |
| S5 | The edition, slice 1 ("The blaze edition: opting in"): `edition = "blaze-2026.11"` makes `std` name bstd and its prelude the crate's, `main` takes the roots the runtime makes (`entry-takes-roots`), `bstd::entry::run` makes them, `Out` is standard output, `blaze new` writes it where bstd is named, and `blaze::not_latest_edition` | built: a new-edition hello world builds, prints its line through `Out` and exits 0, and one returning `Err` prints the error and exits 1; the same program on Rust 2024 is unchanged; each direction of the boundary links; a bad `main` gets the named error (`crates/blaze-unit-graph/src/implicit.rs`, `the_blaze_edition_names_bstd_std_and_rust_std_nothing`, for the naming) |
| S5b | Tests of the edition: a `#[test]` takes the roots `main` may, handed `Io::sim(seed)`; `#[test(native)]` the real one; a harness that names no Rust `std` | `blaze test` of an edition package runs its tests on the simulation and prints the seed of a failure; today it stops naming this row |
| S5c | The OS sandbox of a program derived from what `main` hands out | a program of the edition that never opens the network cannot, checked by the sandbox |
| S5d | bstd ships with blaze and is given to every crate of the edition as `std` is given (`attach_std`), so the manifest's `bstd` line goes; `blaze_new::BSTD_SHIPS` and `ready::EDITION_SHIPS` turn on | `blaze new` then `blaze run` prints its line on a machine with no checkout of blaze; the release's install check uses it |
| S5e | `Out` (and standard input) as effects of the drivers, with the context's deadline | `rt::write_out` is gone from S4's ban list |
| S5g | No global heap in the edition, at build time: the `global_alloc` effect (S2) is an error in a crate of the edition over what it reaches, old-edition dependencies proved or trusted with their heap as one named arena | diagnose the call path reaching the global allocator and accept capability-backed growth |
| S5f | Reject declared or discovered build scripts and proc-macro targets in Blaze edition manifests | The [manifest loader](../../../crates/blaze-manifest/src/layout/mod.rs) reports the package and declaration. |
| S6 | C dependencies as wasm, the registry, the migration (`blaze fix --edition`, which rewrites `main`, `std::` paths the table of `blaze::std_use` covers, and the manifest) | each has its own row when S5c is met |

S1 and S2 do not depend on each other. S3 is the long one: about 270 files name `std::fs`, 280
`std::env`, 200 `std::process`, 200 `std::thread`, 160 the clock, and 410 `std::sync`.

S3 tracks `blaze::std_use` by resolved item once per function. A replacement table covers
ambient authority, hidden cost, global allocation and renames. `blaze check --fix` handles
renames alone (e.g. `Arc` → `bstd::sync::Shared`). Change capability signatures manually.
Allow until `#![blaze::capabilities]`. Blaze workspace warns when S1 compiles on stage-1 blaze
and `BSTD_IN_TREE` in `crates/blaze-lint-defs/src/ready.rs` enables S3.

A planned workspace script will group findings by crate, kind and item. Count fixes and functions
changing signature. Batch independent layers leaves first. Finish when every crate has the
attribute and findings reach zero. Prove ordinary-edition dependencies’ reached code from
source, otherwise report the call path or trust with a reason.

## Decided

- Replacement library on drivers to remove ambient calls, unbounded blocking and std locks/maps.
  Pass concrete `Io` explicitly (Zig `std.Io` inspiration, no signature vtable or generics).
- Structured deadline scopes (Trio), explicit context (Go `context`, Zig allocator),
  slab `Frames` without async/fibers, build-selected layout. OOM fails one task. No global heap.
- Manifest `edition` becomes a crate attribute. D104 requires individual grants,
  e.g. `fn main(cx: &Cx, out: Out, data: Dir<ReadOnly>)`. Never grant a whole `Io`.
- `out: Out` and `err: Out` are distinct by name. Reversed 2026-11-12 because stderr also
  communicates with the launcher.
- Defer revocation until needed. Expose costs and guarantees, split effect-changing policies.

## What Rust's std got wrong, and what bstd does

Andrew, 2026-11-15 20:54: "anything rust or rust stdlib got wrong? maybe try to fix these in our
own std library (also consider things LLMs do that are explicit that could make non
traditional code that can be optimized a lot)". std cannot change these: it is one library
for every edition. bstd can. Status is as of that evening.

| std's choice | what it costs | bstd | status |
|---|---|---|---|
| Ambient authority: any code opens files, sockets, the clock, the environment | nothing can be sandboxed, simulated or audited | capabilities handed to `main` | built |
| A hidden global heap; `String` and most collections take no allocator | every byte unowned; no task memory | the allocator is named at every allocation | built for the new crates |
| Allocation failure aborts the process | one big build kills the tool | `try_` forms; a failure fails one task | written; `every_failure` tests |
| `Drop` cannot fail, take an argument, or be required | an unflushed writer loses data silently | values that must be finished | linear under blaze; a debug stop under rustc |
| `Clone` is one word for a bit copy, a count bump and a deep copy | hidden allocation; 3,347 `// clone:` comments in this tree | `share()`, `clone_in(alloc)` | being added |
| `as` converts silently; overflow wraps in release and stops in debug | 16,104 bare casts here | named conversions (`blaze-int`); checks by crate | written; ratchet |
| Thread-locals are statics; `Mutex` poisons | hidden per-thread state, 233 `thread_local!` here | `PerWorker<T>`, a value; ranked locks | being built with the threaded layout |
| `async`: `Pin`, wakers, cancellation by drop | cancel-safety bugs; no structure | tasks in scopes with deadlines | one thread built; many being built |
| `fmt`: every `{}` goes through `fmt::Arguments` and `dyn Write`; `format!` allocates | slow, large, opaque to the optimizer | typed writers straight into a string (`push_u64`, `push_hex`, `Show`) | to build |
| `Hash` feeds a `Hasher` field by field; SipHash with a random seed | slow hashing; map order differs per run | fixed seed (built); one hash of a flat value's bytes | to build |
| `FromStr` cannot borrow from its input; `?` converts errors through `From` unseen | forced copies; hidden code at every `?` | `Parse<'a>`; conversions written out | to build |
| `usize` for every index and length; any `usize` indexes any slice | twice the index memory; wrong-table bugs | typed 32-bit ids (built); an index type per table | partly |
| Closures have no name | a task cannot be stored, keyed, sent to another machine or cached | a job is a function and a flat value of arguments (`Eval`) | designed |
| Iterator adaptors are free only after heavy inlining | slow in a fast tier that does not inline | whole-slice and batch methods first; plain loops in hot code | to do |
| Everything generic by default | each use compiles again | a concrete core under a thin generic shell; the allocator as a value, not a type parameter ("One handle, not a type parameter") | the allocator decided 2026-11-15 and being built; the rest to decide |
| `println!` locks and flushes per line | slow tools | `Out` with a buffer the caller owns | built |
| `Path`, `OsString`, `CStr`: one idea, six types | conversions and lossy fallbacks | typed names | built |

### What an author that does not tire can write

Expose facts the optimizer can exploit.

- Prove `requires i < len`, checked indices and `Verified` views once. Later uses need
  neither checks nor `unsafe` (rule 74).
- Mark `pure` (127 already), `nonblocking`, `nopanic`, `noalloc`. Pure calls permit caching
  by code identity, reordering and parallelism. `nopanic` removes unwind tables.
- Precount and batch columns with 32-bit IDs. Write replayable state machines, per-function
  error sets and specialized hot paths or key tables when worthwhile.
- Planned rule 81 findings combine runtime call counts, sizes and types with compiler
  generic instance counts and remaining bounds checks to guide agents.

### SIMD

On 2026-11-15 Andrew said “we love simd” and “there is some simd stuff in rust’s, you should be using simd properly”. Use pinned `core::simd` (`#![feature(portable_simd)]`)
for NEON, SSE2, AVX2, AVX-512 and scalar targets. Use `Simd<u8, N>`, masks,
`to_bitmask`/`first_set`, `swizzle_dyn` byte tables and `simd_eq`.

1. Start portable for byte/word scans, classification, multi-key comparison, bit unpacking
   and digit conversion.
2. Reserve `core::arch` under `cfg(target_arch)` for missing operations (carry-less multiply,
   CRC, AES or unsupported shuffles). Test against the portable reference.
3. Select wider `#[target_feature]` routines once from caller-supplied `Cpu` (rule 75).
4. Test each routine against its scalar twin on random inputs at every alignment.
5. Quote measured cost-example speedups on the target.

Users include crates/blaze-memchr (search), blaze-swiss (group probes), blaze-lex
(lexing, body skipping, UTF-8), blaze-solve (candidate fingerprints), blaze-text (digits),
blaze-columns (bit unpacking) and blaze-blake3 (rule 2 intrinsics).

### What std makes easy to get slow, and bstd's form

Cost audit as of 2026-11-15.

| what std makes easy | what it costs | bstd's form | state |
|---|---|---|---|
| `Vec<Vec<T>>`, `Vec<String>`, `HashMap<K, Vec<V>>` | an allocation and a pointer a row; rows scattered over the heap | `Lists<T>`: one array of items and one of row ends; `Texts`: one byte buffer and its offsets; a multimap as sorted pairs | built in blaze-own (`Lists::from_pairs_in` is the multimap). At 1e6 rows: `Lists` bytes 1.00x the floor sized, 1.78x grown, against `Vec<Vec>` 2.32x; build 6.74 ns a row against a 5.52 floor; `Texts` 1.04x the floor against `Vec<String>` 4.31x |
| `map.entry(key.to_string())` | the key is allocated on every hit | `get_or_insert_with(&key, make)`: the owned key is made only on a miss | built on blaze-own's `SortedMap` and `BTreeMap`; the hash maps are the foundation lane's |
| `v.remove(i)`, `v.insert(0, x)`, `v.contains(&x)`, `s.chars().nth(i)` | linear work behind a short name; quadratic in a loop | the name says the cost: `remove_shift`, `remove_swap`, `insert_shift`, `scan_for`; text has no `nth` | built on `Vec`, `VecDeque`, `Soa`, `FixedVec`; old names deprecated, callers to move by tool |
| one `Vec` grown to a gigabyte | each doubling copies everything and holds old and new at once | `Segs<T>`: append-only segments, nothing moves, an index is two shifts; `SharedSegs` for one appender and many readers | built. 1e8 `u64`: append 1.07 ns against `Vec` 1.20; random reads 4.71 against a slice 4.10. Peak memory equal (802 against 804 MB): macOS remaps a large realloc, so `Vec` holds no old-plus-new physically there; the gain is no copy and stable references |
| `Arc::clone` in a hot path on many cores | every clone writes one shared cache line | a value many workers share is borrowed from a scope, or cloned once per worker at spawn; a clone of a shared handle inside a per-item loop is a defect; `share()` makes each one visible | measured 2026-11-15 on 18 threads (Mac, `alloc_cost arc`), ns a clone and drop: one shared `Arc` 215.6, a value per thread 4.16, a scope borrow 0.52. No biased count: the owner's plain count leaves the other 17 threads on the shared atomic, the case measured |
| `read_dir`, then `metadata` on each entry | a system call a file | the names and stamps of a directory in one call | being built |
| `File::open(path)` from the root each time, then `read_to_end` | a path walk a component, an `fstat`, a buffer filled with zeros first | open relative to a `Dir`; the size from the stamp; read into unfilled capacity; a small file in one open, read, close | partly there |
| `sync_all` by habit; a rename that syncs | about 5 ms a file on macOS | durability is in the type; derived data is unsynced by default | a bstd bug of exactly this kind was found on 2026-11-15 (unsynced publishes renamed through the syncing rename); fixed, and asserted per call by `tests/syncs.rs` |
| `println!`, `eprintln!` | a lock and a write a call; stderr is unbuffered | one buffer a command, flushed when full, at the end, or a line at a time only to a terminal | to build |
| dropping everything before exit | freeing memory the kernel frees faster | a command prints its answer and exits; frames are not unwound at exit | to check on the exit path |
| `available_parallelism()`, `Instant::now()`, `RandomState::new()` in hot code | files read, a clock call or a seed drawn, each call | the topology, the clock and the seed are values made once and passed (rule 75) | there |
| a 300-byte struct moved by value through layers | a copy a hop | built in place (`make`); the nightly `large_assignments` lint with a limit | lint to turn on |
| a `String` for every short text | 24 bytes and a heap block each; equality follows a pointer | interned ids for names; for columns of text a 16-byte string (length, a 4-byte prefix, inline up to 12 bytes) | to build with the query engine |
| fresh memory for each task | a page fault every 16 KiB | a worker's frame is reset, not returned; large pages for big tables on Linux | to measure on Linux |
| per-thread counters side by side | false sharing | `PerWorker<T>` padded to the target's cache line (128 bytes on Apple silicon) | to check |

## The fast path is chosen by the type

Andrew, 2026-11-15: "add specialization EVERYWHERE for optimization, i.e. sort should =
sort_unstable if plain old data, and stuff like that". Specialize only when unobservable.
A plain `(key, payload)` ordered solely by key still needs stability. Unstable sorting
is equivalent when equal elements are identical. `blaze_sort::RadixKey` covers integers,
`bool`, `char`, floats under `total_cmp`, arrays and tuples thereof. Structs opt in via
`radix_key!`.

- For caller-transparent dispatch use `#[rustc_specialization_trait]` under
  `min_specialization`. `RadixKey` orders by image, blaze-hash `PlainKey` compares bytes,
  core `TrivialClone` copies and core `TrustedLen` supplies exact length.
- For known bounds branch in `const { .. }` on `size_of`, `align_of`, `needs_drop` or an
  associated constant to eliminate the dead kernel.
- Reserve `core::mem::type_info` for shape properties. Shape cannot tell whether `Ord`
  was derived. Tuple reflection panics the pinned compiler (crates/blaze-std/src/own/raw.rs).

Test random equivalence to the general path and time both in the owner’s (“who”) cost example.

| operation | where | there now | missing | unobservable because | who |
|---|---|---|---|---|---|
| sort, sort by key, search, `==`, `cmp`, `is_sorted`, `dedup`, `min` | crates/blaze-sort | radix sorts for `RadixKey`, a stable radix sort by key for any `T`, branch-free search, vector `position`/`==`/`cmp` for `PlainKey`; measured in its crate notes | `RadixKey` for blaze-kit's `NonMax` and `id!` types | equal keys are one value; `==` is byte equality | blaze-sort (done) |
| radix sort, twice | crates/blaze-radix and crates/blaze-sort | two LSD sorts: blaze-radix on std, parallel past 100,000 keys, used by blaze-core and blaze-graph; blaze-sort `no_std`, serial, with the in-place sort and the specialized front doors | one home (rule 30): blaze-sort's kernels with blaze-radix's parallel passes and CSR; then ban the other name | same algorithm, same output | blaze-sort and blaze-radix lanes |
| `RawTable::clone` (every hash map and set) | blaze-hash/src/raw.rs:506 | each live slot cloned and its control word set one by one | control words and slots as two block copies when `T: TrivialClone` | `TrivialClone`; same slots, so same iteration order | blaze-hash |
| fill: `resize`, `vec_in![x; n]` | blaze-own/src/vec.rs:463, :85 | a clone and a write each | a fill with no per-value count for `TrivialClone`; `allocate_zeroed` when the value's bytes are all zero and the vector is new | the bytes written are the same | blaze-own |
| zeroed tables | blaze-kit/src/sparse.rs:94; blaze-swiss/src/lib.rs:286; blaze-own/src/lists.rs:84; blaze-kit/src/table.rs:509 | `resize(n, 0)`, `resize_with(n, empty)` | the fill row's `allocate_zeroed`: fresh pages are zero already | 0 (or `None` of a niche id, or an empty control word) is all-zero bytes | blaze-kit, blaze-swiss, blaze-own |
| `Dict` hashing | blaze-kit/src/dict.rs:58 | `FixedState.hash_one`, through `Hash` | `hash_plain` for `K: PlainKey` | `==` is byte equality; codes follow push order, so slots are never seen | blaze-kit |
| ids as keys | blaze-kit/src/id.rs:44, :113 | `NonMax` and `id!` types hash through `write_u32`; no `PlainKey`, no `RadixKey`, no `SearchKey` | the three impls in `id!` (one line each) | the stored complement is one-to-one, and the order is the index's | blaze-kit |
| `SortedMap`/`SortedSet` `Extend`; `BTreeMap` `Extend`, `append` | blaze-own/src/sorted.rs:416, :709; btree.rs:1504, :1226 | one `insert` an item: `O(n)` moves each in the sorted vector | append, sort (stable, by key), keep the last of equal keys; a tree built bottom-up | the same later-wins map | blaze-own |
| `SortedSet::from_vec`, `Soa::sort_by_key`, `OrderMap::sort_keys` | blaze-own/src/sorted.rs:597; soa.rs:808; blaze-hash/src/order.rs:370 | comparison sorts (`sort_unstable`, pairs with a row tie-break) | `blaze_sort::sort` for `RadixKey` keys; `sort_by_key_in`, stable, so no tie-break | a set's equal keys are one value; the by-key sort is stable by construction | blaze-own, blaze-hash |
| search in sorted vectors and B-tree nodes | blaze-own/src/sorted.rs:84, :618; btree.rs:231, :247 | `binary_search_by`; a linear scan with an early exit per node | `blaze_sort::lower_bound` for `RadixKey` keys; a branch-free count of keys below in a node (as `StaticSearch` does) | the order is the image's | blaze-own |
| `SortedMap::try_clone_in` | blaze-own/src/sorted.rs:436 | one `try_clone_in` a key and a value; spec.rs's table says it takes the `Copy` block copy, and it does not | delegate to the entries' `try_clone_in`, which does | `(K, V): Copy` | blaze-own |
| `BTreeMap` clone | blaze-own/src/btree.rs:818, :1447 | a closure call an entry | a node's key and value columns as block copies | `TrivialClone` | blaze-own |
| `VecDeque` `==`, `cmp` | blaze-own/src/deque.rs:726-740 | `iter().eq`, `iter().cmp` | compare the two `as_slices` halves, so core's `memcmp` (or `blaze_sort::cmp`) applies | byte equality (`PlainKey`) | blaze-own |
| `BTreeMap` `==`, `cmp` | blaze-own/src/btree.rs:1462, :1476 | entry iterators | leaf by leaf over slices when the shapes match | byte equality | blaze-own |
| `contains`, `position` | blaze-own/src/spec.rs:120 (`Find`) | blaze-memchr for `u8`, `i8`, `bool` | 2-, 4- and 8-byte plain keys by vector compare: `blaze_sort::position` has it | `==` is byte equality | blaze-own |
| decimal text of `u8`, `u16`, `u32` | blaze-text/src/int.rs:46, :168 | every width through the `u64` writer into a 40-byte buffer zeroed each call | a buffer and digit count by width (3, 5, 10 digits), not zeroed | the same digits | blaze-text |
| hex and binary text | blaze-text/src/int.rs:101; write.rs:75-111 | `u128` arithmetic for every width | a `u32`/`u64` loop by width | the same digits | blaze-text |
| `SortedTexts` | blaze-own/src/texts.rs:210 | indices sorted by comparing their strings, then deduplicated | an MSD radix sort on the bytes | equal strings are merged anyway | blaze-own |
| `RawTable::allocate` | blaze-hash/src/raw.rs:600 | `write_bytes` over the control words | `allocate_zeroed` for the block | 0 is empty | blaze-hash |
| drop of values with no drop glue | blaze-kit/src/inline_vec.rs:542; blaze-hash/src/raw.rs:554 | skipped by `needs_drop` | nothing | no code runs either way | there |
| slice `==` and hashing in the collections | `Vec`, `FixedVec`, `InlineVec`, `Lists`, `Texts`, `SortedMap` | through slices: core's `memcmp` for same-width integers; `hash_slice` | nothing beyond `blaze_sort::eq` for arrays and newtypes core does not mark | byte equality | there |

The five worth most, in order: the hash table clone (every map copy); zeroed allocation for
fills (sparse sets, swiss tables, lists); bulk `Extend` of the sorted and B-tree maps
(quadratic today); `PlainKey` and `RadixKey` for blaze-kit's ids, with `Dict` hashing by bytes;
and the sorts and searches of blaze-own's sorted collections moved onto blaze-sort, with
blaze-radix merged into it.

## Prior art

cap-std and WASI preopens (directories with no ambient authority), Zig's `std.Io` (IO passed
explicitly, swappable for tests), Trio and Kotlin (structured concurrency, cancel scopes),
TigerBeetle and FoundationDB (one IO interface, deterministic simulation), quinn-proto and wasm-host's guest ABI (protocols and programs as explicit state machines over ops and events), Austral and Pony
(capabilities in the language), E and Fuchsia (narrowing, handles with rights), Capsicum and
Landlock (the OS side).

## Nightly features blaze's own code uses

The owner, 2026-11-15: use any nightly feature that makes blaze better. Each row below was
probed at the pin, `nightly-2026-10-27` (rustc 1.101.0-nightly 16d1ffac1), on an M-series
Mac, with a small program of the kind blaze writes, one file each in
/Volumes/Projects/blaze-int-1112-notes/nightly-probes/ (`run.sh <file>` builds with
`-O -C target-cpu=native`, runs it and keeps the log in `out/`). Times are the best of 5 to 9
runs, one machine, one day. The noise band matters: two functions that compiled to the same
instructions measured 0.84 to 1.04 of each other (hints.rs), so a ratio inside 0.90 to 1.10
is no effect until a profile says otherwise.

Already used in the new crates, not probed again: allocator_api, portable_simd,
min_specialization, trivial_clone, type_info, thread_local, rustc_attrs, dropck_eyepatch,
coerce_unsized and unsize, fn_traits, const_trait_impl, register_tool, custom_inner_attributes.
Also already on in live crates: decl_macro (hir-def), macro_attr (blaze-cli, blaze-std),
contracts (blaze-std; see its row), fn_delegation (blaze-fmt).

### Speed

| feature | at the pin | what it buys | where | verdict | the probe's number |
|---|---|---|---|---|---|
| `loop_match` | incomplete | a state machine whose transitions are direct jumps: `loop { match }` goes back through a compare tree on the state every byte | blaze-lex's lexer, blaze-deflate's inflate loop, blaze-json, blaze-cbor, blaze-h1's parser | try behind a measured twin (incomplete: `#![allow(incomplete_features)]` with the reason) | a byte-class tokenizer over 64 MB: 38.8 ms against 112.1 ms (0.346, 1730 against 598 MB/s); no jump table in either, the plain one re-tests the state at its loop head (loop_match.rs) |
| `explicit_tail_calls` with `extern "rust-preserve-none"` | incomplete; plain unstable | a threaded interpreter: each handler ends in `become` to the next, compiled to `br x0` with no frame on the hot path, the interpreter's state in callee-saved registers | any bytecode or MIR interpreter (const eval, the tier-0 runner) | try behind a measured twin | 0.280 against 0.475 ns an instruction (0.590), 350M instructions (tail_calls.rs) |
| `core_intrinsics` `prefetch_read_data` | internal | the next lookups' lines requested before they are needed | a chain of dependent lookups whose addresses are known a batch ahead (a store index walk, a probe sequence) | try behind a measured twin; not for independent lookups | dependent chain into 256 MB: 117.36 to 4.15 ns a lookup (0.035); independent lookups: 3.66 against 3.68 (out-of-order execution already overlaps them) (prefetch.rs) |
| `StaticSearch` with prefetch (blaze-kit) | as above | tried in the crate, reverted | blaze-kit | not yet | prefetching all 17 children each level: 1.5 to 2.7 times slower; a batched `lower_bounds` of 8 with the next node prefetched: 42.58 to 37.57 ns at 63.5M keys (0.88) but 2.04 to 3.87 at 1,000 and slower at every size below 4M in the crate's example (static_search.rs; the probe's own baseline was `#[inline(never)]` and overstated the gain) |
| `core::hint::select_unpredictable` | stable | a select where LLVM would branch | only where the assembly shows a branch | use when the assembly asks | binary search: the plain `if` already compiles to `csel`, the two functions are the same instructions (hints.rs) |
| `core::hint::cold_path`, `likely`/`unlikely` | stable; `likely_unlikely` unstable | block layout of the rare arm | rare arms in hot loops | no measured effect; use only with a twin | probe loop with tombstones: 0.913 to 1.033 (cold_path), 0.935 to 0.966 (unlikely); blaze-text's float specials and escape controls: f64 Display 28.8 to 28.1 ns, Debug 35.1 to 34.7, under the 5% bar, reverted (cold_error.rs, hints.rs, blaze-text cost) |
| `extern "rust-cold"` (`rust_cold_cc`) | plain unstable | an error path the caller calls and then goes on from: the callee saves everything, so the caller spills less | a lexer or parser that records an error and continues | try behind a measured twin | the recovering loop: 66 to 58 instructions, 15 to 7 stack saves and loads; time 0.962 (noise); an error path that returns is a tail branch already, no change (cold_error.rs) |
| `#[optimize(size)]` | stable | smaller cold code | cold constructors | use on cold code for size, not speed | 0.947 and 1.029 (noise) (cold_error.rs) |
| `gen_blocks` | plain unstable | an iterator written as a loop with `yield` | set-bit walks (blaze-kit's `ChunkedBitSet`), worklists, tree walks | use now where the iterator's size does not matter | 64M bits: 24.79 against 24.97 ms (0.993); the state is 64 bytes against the hand-written 32 (gen_blocks.rs) |
| `fn_align`, `static_align` | plain unstable | `#[rustc_align(64)]` on a function, `#[rustc_align_static(64)]` on a static: a hot loop or table on its own line, so benchmarks stop moving with unrelated code | hot loops measured by cost examples; lookup tables | use now on measured hot code | the aligned function and static sit at 0 mod 64; the plain static at 32 (align.rs) |
| `vec_push_within_capacity` | plain unstable | a push that refuses instead of growing | std `Vec` callers that sized ahead (blaze-own's vectors have their own `try_`) | use now | 0.251 against 0.250 ns a push (1.005) (library.rs) |
| `unix_file_vectored_at` | plain unstable | `pwritev`/`preadv` from std | the store's record writes and reads | use now | wrote and read 9 bytes in two slices at an offset (library.rs) |

### Language

| feature | at the pin | what it buys | where | verdict | the probe's result |
|---|---|---|---|---|---|
| `macro_derive`, `macro_attr`, `macro_metavar_expr`, `macro_metavar_expr_concat` | plain unstable | derives and attributes in `macro_rules!` | Rust-edition compatibility | use reflection in Blaze crates | a struct's 3 fields and names, `get_<field>` getters by `${concat}`, `${index()}`, an enum's 3 variant names, a `#[traced("kit")]` attribute: all right (macros.rs) |
| `decl_macro` (`pub macro`) | plain unstable | a macro named by path, private by default | Rust-edition compatibility | use reflection in Blaze crates | under `#![blaze::sans_io]`: `crate::macros::value!` from another module and from another crate both compile; the `#[macro_export]` twin is refused with the recorded error (decl_macro_root.rs, decl_macro_lib.rs, macro_export_root.rs) |
| `fn_delegation` | plain unstable | `reuse Trait::{a, b} { self.0 }` forwards a trait through a newtype | newtype ids and wrappers in blaze-kit and blaze-own | use now | three methods forwarded, right answers (ergonomics.rs) |
| `default_field_values` | plain unstable | `Opts { x: 1, .. }` with defaults at the field | options whose defaults are decisions; not bounds the caller must choose (`Limits` stays without) | use now | right (ergonomics.rs) |
| `deref_patterns` | plain unstable | match through an interned handle | the front end's interned types | use now; the type needs `unsafe impl DerefPure` (`deref_pure_trait`), an obligation to state | right through a user `Deref` (ergonomics.rs) |
| `arbitrary_self_types` | plain unstable | methods on a handle (`self: Handle<'_, Node>`) through `Receiver` | arena and table handles | use now | right (ergonomics.rs) |
| `super_let`, `try_blocks`, `impl_trait_in_assoc_type` | plain unstable | a borrowed temporary from a block; `?` without a closure; an unboxed iterator type in a trait | wherever they save a closure, a box or a name | use now | right (ergonomics.rs) |
| `const_closures` | plain unstable | closures called at compile time | `const` tables built by a function | use now; the bound needs `[const] Destruct` (`const_destruct`) | right (ergonomics.rs) |
| `step_trait` | plain unstable | `a..b` of typed ids iterates ids | blaze-kit's `id!` types | use now (five methods to write, `forward_overflowing` and `backward_overflowing` among them) | `ItemId(3)..ItemId(7)` gives four ids (ids.rs) |
| `pattern_types` | internal | a niche without a transform | ids | not yet: no gain | `Option` of a `u32 is 0..=0xFFFF_FFFE` is 4 bytes and sums 16M at 0.998 of blaze-kit's complement `NonMax`; `#[rustc_layout_scalar_valid_range_end]` is gone at the pin ("cannot find attribute") (ids.rs) |
| `unsafe_fields` | incomplete | a field whose every write is an `unsafe` block: an obligation the type states (rule 76) | lengths and counts that memory safety rests on (blaze-own, blaze-kit's `InlineVec`) | try in one crate | right (incomplete.rs) |
| `generic_const_items`, `sized_hierarchy` | incomplete; plain unstable | `const SLOTS<T>`; a `MetaSized` bound | per-type constants; size-of-value bounds | try where it saves repeating a constant or a bound | right (incomplete.rs) |
| `ergonomic_clones` | incomplete | `.use` and `use ||` | none | not yet: blaze keeps each clone explicit with its reason | right (incomplete.rs) |
| `coroutines` | plain unstable | resumable functions | none | not yet: blaze writes sans-IO machines by hand (rule 14), `gen` covers iterators | right (incomplete.rs) |
| `guard_patterns` | incomplete | a guard inside an or-pattern | none | **never at this pin: wrong code** | `(b'"' if !in_string) \| b'\''` matched every byte (`'7'` and `'x'` too) and the guard's variable was reported unused, with and without `-O`; the arm-guard twin is right (guard_patterns_bug.rs) |
| `contracts` | incomplete | `requires`/`ensures` on a function | invariants stated once (rule 53) | not yet: off by default (a broken `ensures` returned unchecked); with `-Zcontract-checks=yes` a broken one is a non-unwinding panic that aborts the process (rule 20 wants one job failed); an `ensures` closure may not borrow an argument ("requires that `'1` must outlive `'static`"); blaze-std turns it on: check what it relies on | cost on a hot call 0.979 to 0.985 (noise) (contracts.rs) |
| `custom_test_frameworks` | plain unstable | `#[test_case]` items handed to a runner of ours | gathering `blaze_sim::check` cases | not now: the cases are functions already | the runner got both cases (test_frameworks.rs) |

### Library

| feature | verdict | the probe's result (library.rs) |
|---|---|---|
| `iter_array_chunks` | use now on iterators (slices have the stable `as_chunks`) | right |
| `maybe_uninit_fill` | use now | right |
| `ascii_char` | use in blaze-text for ASCII-only buffers | right |
| `uint_gather_scatter_bits` (`extract_bits`, `deposit_bits`) | try for packed keys; cost on arm64 not measured | a 12-bit field out and back, right |
| `nonpoison_mutex` | not used: blaze's locks are its own (rule 12); note it is not `RefUnwindSafe` | the value after a panic under the lock is kept |
| `sync_unsafe_cell` | use now for statics with their own synchronization | right |
| `thread_spawn_hook` | not yet: an ambient hook (rule 75) | the hook ran for the named child |
| `ptr_metadata` | use now | a slice pointer's length round-trips |
| `const_heap` | try for compile-time tables | a 4-element table allocated in `const` |

### Two more

| feature | at the pin | what it buys | where | verdict | the probe's result |
|---|---|---|---|---|---|
| `large_assignments` with `#![move_size_limit = "N"]` | plain unstable | a warning at every move of a value over N bytes, after monomorphization | a ratchet over the whole tree, a limit per crate | use now at 256 as a finding, not a deny: it names real copies | a 300-byte struct through three functions: at 128 and 256, 7 warnings in a debug build (each of the three passes, the construction, the request's 496-byte profile made and returned) and 4 at `-O` (the passes inside the `#[inline(never)]` functions are gone); none at 1024; none without the attribute. Mirrors of blaze-drive's `Profile` (496 bytes, `Copy`, returned by value from the request) and `Request` (520) pass both 128 and 256; its `Condition` (66 bytes) passes neither; by `-Zprint-type-sizes`, 3 of the probe's 65 types are over 128 bytes, 3 over 256, none over 1024 (large_moves.rs) |
| `read_buf`, `core_io_borrowed_buf` (`Read::read_buf` into a `BorrowedBuf` of `Vec::spare_capacity_mut`) | plain unstable | reading into capacity without zeroing it first | the store's record reads into a frame | use now where the caller sizes the buffer itself; `read_to_end` already reads unzeroed | 64 MB from the page cache: 2.73 ms, `read_to_end` 2.80 (1.022), zero then `read_exact` 3.04 (1.112) (read_buf.rs) |

No probe panicked the compiler; no `rustc-ice-*.txt` was left.

### Round 2 (2026-11-16)

Same pin, an Apple M5 Max. Logs are under /Volumes/Projects/blaze-int-1112-notes/nightly-probes/:
`flags/` for the binary, `out/` for the probes.

#### The `blaze` binary's own build

Each variant was built by `flagbuild.sh` from blaze-cli's green snapshot b3c8abd52b into its own
target directory (the build line and time: `flags/<name>.txt`). `flags/measure.py` ran each binary
on copies of two inputs: the hello package, and core's module tree as one package without
dependencies (267 files; `mod.rs` files renamed to the sibling form and `io`, `panic`, `f16` to
`f64` left out, since this blaze stops on `#[path]` and on `x/mod.rs`). Instructions retired and
footprint are the median of 5 runs under `/usr/bin/time -l`; wall time is the best of 50 runs,
the variants alternated. Instructions are the column to trust: wall times of one binary moved by
several percent between rounds. Results: `flags/round-a.txt` (and `.json`).

| variant | build (s) | size (bytes) | imports | no command | hello repeat | cold | repeat | edit | cold wall (ms) | edit wall (ms) |
|---|---|---|---|---|---|---|---|---|---|---|
| release as it is (incremental, 16 units) | 22 cold, 14 rebuild | 5,255,856 | 187 | 23.88M | 27.07M | 1,970.9M | 47.26M | 1,796.7M | 128.8 | 119.0 |
| incremental off, 1 unit | 31 | 4,499,920 | 187 | 23.88M | 26.91M | 1,909.6M | 47.01M | 1,754.5M | 126.9 | 115.7 |
| + thin LTO (`dist` as it is) | 29 | 4,490,208 | 187 | 23.78M | 27.05M | 1,798.7M | 46.91M | 1,640.5M | 120.6 | 112.4 |
| + fat LTO | 40 cold, 34 rebuild | 4,061,472 | 187 | 23.72M | 26.73M | 1,798.9M | 47.05M | 1,634.5M | 121.1 | 111.9 |
| fat + `target-cpu=apple-m1` | 41 | 4,061,472 | 187 | 23.75M | 26.81M | 1,803.4M | 46.77M | 1,627.0M | 121.1 | 111.2 |
| fat + `target-cpu=native` (apple-m5) | 40 | 4,028,752 | 187 | 23.79M | 26.78M | 1,795.3M | 46.87M | 1,624.5M | 124.0 | 112.1 |
| fat + `panic=abort` | 39 | 3,492,336 | 185 | 23.55M | 26.57M | 1,783.5M | 46.56M | 1,616.0M | 124.1 | 112.7 |
| + `-Zlocation-detail=none -Zfmt-debug=none` | 36 | 3,245,104 | 185 | 23.36M | 26.43M | 1,783.1M | 46.36M | 1,615.8M | 123.5 | 109.0 |
| fat + `-Zbuild-std=std,panic_unwind` | 45 | 4,055,520 | 187 | 23.71M | 26.75M | 1,793.7M | 46.65M | 1,632.6M | 123.0 | 110.1 |
| previous row's flags + std built `optimize_for_size`, `panic=immediate-abort` | 38 | 2,522,464 | 168 | 22.22M | 25.17M | 1,796.7M | 45.46M | 1,637.0M | 123.8 | 112.1 |

Profile-guided, a fair pair at the later snapshot f1c9352cc3 (`flags/round-b.txt`): fat 1,800.9M
cold, 1,631.8M edit; fat with `-Cprofile-use` 1,800.7M and 1,628.0M (0.998 on the edit); the release
profile as it is 1,948.9M and 1,780.9M. The profile came from 390 runs of the workloads
(`flags/train.sh`); the instrumented build took 89 s.

What the columns are. "cold" is a check of the large package with an empty `.blaze` (267 runs);
"repeat" a check with nothing changed (the certificate stands); "edit" a check after a comment is
appended to `src/lib.rs`, from a fresh store each time: it reruns 266 of the 267 files, so it is a
near-cold check, not an incremental one. Footprint was 65 to 66 MB for cold and edit and 2.9 to
3.1 MB for repeat in every variant. "no command" prints the usage line: 23.9M instructions and
2.4 ms, against 15.8M for a Rust program that prints one line and exits and 9.0M for
`/usr/bin/true` (`flags/startup.txt`); no build setting moves it.

What it says:
- Thin LTO with one unit is where the work goes down: 8.7% fewer instructions cold and 8.7% on the
  edit than the release profile, 6% less wall. Fat LTO does the same work as thin, in a binary 9.5%
  smaller, for 11 s more build. Nothing else moves the work by more than 1%.
- `target-cpu`: `apple-m1` is already the target's default; `native` saves 0.2%. Neither is worth it,
  and `native` would refuse older Macs.
- `panic=abort` saves 0.9% of the work and 14% of the size. blaze-std's task runner catches each
  task's panic (crates/blaze-std/src/task.rs, `catch_unwind` at lines 506 and 576) so one job
  fails and the build goes on (rule 20): abort breaks that. Never. `immediate-abort` and
  `optimize_for_size` take the binary to 2.52 MB (48% of the release profile's) but need abort too.
- `-Zlocation-detail=none` and `-Zfmt-debug=none` take 7% more off the size and nothing off the
  work, and take the file and line out of every panic message (rule 19). Not for blaze.
- Rebuilding std inside the LTO: 0.3% cold, 0.1% edit. Not worth a build of std.
- Profile-guided: 0.2% on the edit at 2 builds and a training run. Not now; the `dist` comment's
  PGO buys nothing on these workloads today.
- `-Zshare-generics`, `-Zcross-crate-inline-threshold`, `-Zmir-opt-level=3`: not built. Fat LTO
  did no less work than thin, so whole-program inlining had nothing left to give; these three
  act on what LTO already sees.

Recommended `dist`: `incremental = false`, `codegen-units = 1`, `lto = "fat"`, unwinding kept,
no `target-cpu`, no `-Z` flags. Against the release profile it buys 8.7% cold, 9.0% edit, 6%
wall, and 1.19 MB (23%) of size; against `dist` as it is (thin), 0.43 MB of size for 11 s of build.
The everyday release profile stays as it is: its rebuild after this snapshot change was 14 s
against fat LTO's 34 s, and the 9% is not worth 2.4 times the rebuild in the edit loop.

Found on the way, for the owning lanes: in this blaze an edit of any file but the root, or a
second edit in one store, stops with "a part's edition byte is no edition"; a cold check of the
large package reports no findings, the edit check of the same text reports 5 (parse errors in
`future/async_drop.rs` and `iter/traits/iterator.rs`); at f1c9352cc3 a repeat check sometimes
misses its certificate ("3 store reads (2 found), certificate missed"). For profile-guided builds:
Xcode's `llvm-profdata` (Apple LLVM 21) refuses this pin's raw format ("version = 11; expected
version = 10"); the llvm-tools of nightly-2026-10-25 (LLVM 23.1.4) merge it. `-Cprofile-generate`
in `RUSTFLAGS` is passed on by cc 1.4.3 to Apple clang for zstd, blake3's NEON part and ring,
whose format-10 counters make the runtime write empty profiles ("Runtime and instrumentation
version mismatch"); `CARGO_PROFILE_RELEASE_RUSTFLAGS` with `-Zprofile-rustflags` keeps it to Rust
(`flags/findings.txt`, `flags/pgogen2.txt`).

#### Features, round 2

Probes are one file each, built by `run.sh` (`-O -C target-cpu=native`) unless the row says
otherwise; times are best of 5 to 15, the noise band as above (0.90 to 1.10 is no effect).
Instruction counts and folded functions are read from the `.s` files in `out/round2_asm.log`.

| feature | the probe's result (log) | verdict | where |
|---|---|---|---|
| `link_llvm_intrinsics` | `llvm.prefetch.p0` write/keep on a scatter into 256 MB: 3.52 against 3.46 ns (1.017); read/no-locality (`pldl1strm`) 4.90 (1.416, worse); `llvm.expect.with.probability` at 0.999: same instructions, LLVM folded the two functions into one (llvm_intrinsics.log) | never: `core::intrinsics::prefetch_*` emit the same instructions | none |
| `hint::assert_unchecked` | a gather by ids into a 64K table: the bounds check and its panic call go, the loop unrolls (21 to 46 instructions), 0.359 to 0.343 ns (0.955) (intrinsics2.log) | behind a measured twin, where the assembly shows a check | typed-id table lookups |
| `raw_eq`, `compare_bytes`, `carrying_mul_add`, `disjoint_bitor` | each compiled to the same instructions as `==`, `Ord`, the `u128` form and `\|`: 0.995, 1.001, 1.003, and one `orr` (intrinsics2.log) | never: no gain on arm64 | none |
| `three_way_compare`, `typed_swap_nonoverlapping`, `unchecked_add` | right answers (intrinsics2.log) | use where they replace several lines | |
| `const_eval_select` | a byte count with a `while` loop in `const` and a 16-lane `portable_simd` path at run time: 3 in a `const`, 143 at run time, both right (intrinsics2.log) | use now for `const fn`s with a vector path | blaze-text, blaze-hash |
| `adt_const_params` | a `SizeClass { bytes, align }` as a pool's const parameter, 30 classes: right; compile 0.248 against 0.238 s for the `u32, u32` twin (const_params_time.log) | use now | blaze-own's size classes |
| `generic_const_exprs` | `[u64; (W * N).div_ceil(64)]` columns: right and exactly sized, but the crate falls back from the next trait solver: "`generic_const_exprs` is not supported with the next-generation trait solver ... reverted the setting to `-Znext-solver=coherence`" (const_params.log) | not yet | |
| `asm_goto_with_outputs` | `adds` then `b.cs` to a label: the same loop as `checked_add` (`adds`, `b.hs`), 1.009 (asm_goto.log) | never for arithmetic; only for a sequence no intrinsic gives | |
| CRC-32C by instruction (stable) | `crc32cx` 5.85 ms over 64 MB (11.47 GB/s) against slicing-by-8 29.27 ms (2.29 GB/s) and a byte table 131.66 ms: 0.200 of slicing-by-8 (aarch64.log) | use now, with the table as its twin | the store's record checksums |
| carry-less multiply fold (stable `vmull_p64`) | a dependent 64-bit hash fold: 3.453 ns against 1.260 for `mul` + `umulh` (2.741 slower) (aarch64.log) | never for a scalar fold | |
| unstable AArch64 families | at the pin unstable: SVE (5,562 intrinsics), SM4, RNG (`__rndr`), MTE, `_prefetch`, f16, FCMA, I8MM, LUT, RCPC3, FAMINMAX, FP8; detecting `sme`, `lut`, `rcpc3`, `faminmax`, `fp8` needs `stdarch_aarch64_feature_detection`; no pointer-authentication intrinsics. CRC, AES/PMULL, SHA3 are stable. All the unstable ones compiled (aarch64_unstable.log). This CPU has CRC, AES, SHA3, SME, MTE, PAuth, BTI, I8MM, FCMA; not SVE outside streaming mode, SM4, RNG, LUT (aarch64.log) | not yet: nothing blaze needs is unstable | |
| `naked_functions_rustic_abi` | `#[unsafe(naked)] extern "Rust"`: `add x0, x0, #1; ret` called right; a trampoline template `ldr x16, 8; br x16; .quad` read back as bytes equals the hand encoding `0x58000050 0xd61f0200` (naked.log) | use now: the assembler encodes stubs, their bytes copied from the template | blaze-launch-rt's arch.rs |
| `effective_target_features` | `#[unsafe(force_target_feature(enable = "crc"))]` on a safe trait method, built with `-Ctarget-feature=-crc`: right CRC; without it E0133 (effective_tf_nocrc.log) | try where a trait implementation needs a feature its `Cpu` was checked for | the `Cpu`-chosen implementations (lane rule 7) |
| `used_with_arg` | entries in a `__DATA,__blzreg` section walked by `section$start`/`section$end`, no initialiser: the 2 `#[used(linker)]` entries survive `-dead_strip`, the `#[used(compiler)]` one is dropped (linkage_U.log) | use now, `used(linker)` only | link-time tables (rules, commands) |
| `linkage = "extern_weak"` | on Mach-O the link fails, "Undefined symbols", unless `-Wl,-U,_name`; then the address is null (linkage.log, linkage_U.log) | not yet | |
| `fn_align`, `-Zmin-function-alignment` | a byte-class loop at 4, 16, 32 and 0 mod 64: 0.998 to 1.022 against the `#[rustc_align(64)]` copy; the local `__text` moved under 1 KB (align2.log) | `fn_align` stays as round 1 says; the flag: no | |
| `-Zrandomize-layout` | a `repr(Rust)` header read at byte 12 and a size assumed to be 8: both hold without it; under 8 seeds the offset assumption broke 8 times and the size one 5 (16 bytes became 24) (randomize.log) | use now in a test build | the flag list above |
| `-Zprint-type-sizes` | mirrors of blaze-drive's `Job` 280 bytes (no padding), `Task` 312 (1 byte), `Print` 160 (7), `Part` 72 (2), `Condition` 66 (1); a `Name` is 33 bytes at alignment 1 (type_sizes.log) | no padding to win; the size is four 32-byte `Vec`s and the 33-byte names | |

No probe panicked the compiler; no `rustc-ice-*.txt` was left.
