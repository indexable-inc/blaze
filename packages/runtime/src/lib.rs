//! Capability-based I/O, tasks and [deterministic simulation](/packages/runtime/std.md).
//!
//! [`Io`] drives both native and simulated effects. Check what the host offers with
//! [`Io::fs`] or require a capability with [`Io::need_fs`], which names the missing
//! capability in its error. Derive narrower rights from the supplied handles.
//! [`fs::Dir::quota`] bounds writes and [`net::Net::limit`] bounds network traffic.
//!
//! A call that can wait takes [`Cx`] first. Its deadline can only narrow. A wait
//! returns the completion or [`Stopped`]. Spans and events belong to that context's
//! world, so each simulation records its own trace. [`Io::disk`] counts the cost of
//! file operations in a simulation, including the durability the caller requested.
//!
//! Linear resources must be finished. Join the tasks and scope created with
//! [`Cx::scope`], wait for or cancel a [`Pending`], close writable files, and finish
//! buffered writers, connections and listeners. Blaze checks this obligation at
//! compile time. Under rustc, dropping an unfinished value follows the abandonment
//! path documented on its type, just as unwinding does.

#![cfg_attr(not(test), no_std)]
#![deny(unsafe_code)]
// A field marked `#[blaze::policy]` (a cost or a guarantee its maker decides) is never chosen
// by a `Default` or a `new()` that takes nothing (std.md, "The second rule").
#![warn(blaze::default_policy)]
// Two builders (std.md, "Two builders"): what is plain Rust is compiled by rustc and by blaze;
// what needs blaze's extensions is under `cfg(blaze)`, the cfg blaze sets for every crate it
// compiles, each with a plain form under `cfg(not(blaze))` that says what the extension adds.
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(
    allocator_ext,
    atomic_internals,
    auto_traits,
    coerce_unsized,
    const_cmp,
    const_trait_impl,
    contracts,
    core_intrinsics,
    custom_inner_attributes,
    default_field_values,
    fn_static,
    freeze,
    generic_atomic,
    intrinsics,
    macro_attr,
    marker_trait_attr,
    negative_impls,
    portable_simd,
    register_tool,
    rustc_attrs,
    specialization,
    thread_local,
    type_info,
    unsize
)]
#![allow(
    internal_features,
    reason = "`core_intrinsics` for the one reflection intrinsic `own::raw` asks directly \
              (`type_id_vtable`, of an unsized type); `atomic_internals` for the bound of \
              `Atomic<T>` (`AtomicPrimitive`), which `own`'s one `Owns` impl for every atomic \
              has to name; `rustc_attrs` for `#[rustc_comptime]` on `own`'s walk, which calls \
              reflection's compile-time-only functions and so is compile-time-only itself"
)]
#![allow(
    incomplete_features,
    reason = "`contracts`: nightly's `#[core::contracts::ensures]`, the one contract form both \
              builders read"
)]
#![register_tool(blaze)]

// Contracts (compiler/design/contracts.md): bstd's functions state what they
// promise as nightly's `#[core::contracts::ensures(..)]`, which rustc and blaze both read (blaze
// lowers it as the pinned nightly does: contracts.md, part 0), and which both run under
// `cfg(contract_checks)` (`-Zcontract-checks`). The native `requires`/`ensures` clauses
// (`blaze_verify`) are syntax rustc cannot parse, so they wait until blaze is the only builder;
// `blaze::native_contracts` then rewrites these. The first are on `budget`, `clock`, `kv` and
// `fs` (std.md, "Contracts"); each `ensures` names only its return and by-value arguments.
extern crate alloc;

pub mod args;
/// Sound: `AudioOut` and `AudioIn`, PCM streams pulled by the device.
pub mod audio;
/// Driving other applications: `Automation`, narrowed to one.
pub mod automation;
pub mod clock;
/// Turning data into instructions: `Code`, executable memory and native modules.
pub mod code;
pub mod cx;
/// The device capabilities: `Camera`, `Screen`, `Location`, `Bluetooth`, `Usb`, `Serial`,
/// `Clipboard`, `Notify`.
pub mod device;
/// The simulated disk's ledger: what file calls paid, and which names a crash may undo.
pub mod disk;
pub mod entry;
pub mod env;
/// Macro-free formatting to text, byte sinks and output streams.
pub mod fmt;
pub mod fs;
#[expect(
    unsafe_code,
    reason = "two calls of `Workers::each_made`, whose contract `&mut Gathered` (the only key, lent only to `with`) meets, each with its SAFETY"
)]
pub mod gathered;
pub mod gpu;
pub mod host;
/// The simulated host behind the capabilities blaze-core has no effect for, and how a call
/// on one fails.
pub mod hosted;
/// Standard input: `In`, the byte stream a program was started with.
pub mod input;
pub mod io;
/// The keychain: `Keys`, by named key, and the `Secret` a fetch gives.
pub mod keys;
pub mod mem;
mod narrow;
pub mod net;
/// The whole network, a `main` grant narrowed by the program itself (`Network`, D104 B1).
pub mod network;
pub mod par;
/// Handing a URL to the user's default application: `Opener`, narrowed to a scheme.
pub mod opener;
pub mod out;
/// Ownership properties derived by reflection (`Acyclic`, `NoCapability`), the walk they are
/// instances of, and the handles built on them: `Shared`, `LocalShared`, `Shares`.
#[expect(unsafe_code, reason = "ownership and allocator assertions for Shared and LocalShared")]
pub mod own;
pub mod path;
// `main`'s parameters as grants, and the run spec that grants them.
pub mod grant;
pub mod spec;
#[expect(
    unsafe_code,
    reason = "copies into and out of the host's exchange and calls through its table, each with its SAFETY"
)]
pub mod guest;
#[expect(
    unsafe_code,
    reason = "the C table's entries, its pointer back to its host and views of the exchange, each with its SAFETY"
)]
pub mod hosting;
// The `dry` and `ask` layers and the `fake` providers, at the host's seam.
pub mod layers;
/// The native backend's reads of its host's facts.
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
mod native;
pub mod pending;
/// Power: the battery, and keeping the machine awake.
pub mod power;
/// Other processes: `Procs`, from `Host`, narrowed to one.
pub mod procs;
/// Making requests: `Http`, one type over a `Net`, the host or a handler. Behind `requests`.
#[cfg(feature = "requests")]
pub mod requests;
/// Name lookup alone: `Resolver`, from a `Net`, with no connect.
pub mod resolver;
pub mod rng;
/// What bstd still takes from Rust's `std`: the one module that names it (S4's ban list).
#[expect(
    clippy::disallowed_types,
    reason = "`LazyLock` and `OnceLock`, named here once for `bstd::sync`'s re-export, which carries the ban's reason"
)]
pub(crate) mod rt;
/// Whom TLS trusts: `Roots`, a set of trust anchors.
pub mod roots;
/// Checked numbers, relative source spans, slice operations, deterministic map traversal,
/// recursion limits, bounded wire reads, portable relative paths, secrets and named atomics.
pub mod safety;
/// `#[bstd::test]`: a test shaped like `main`, run on the simulation under many seeds with its
/// faults on. Its items are [`test`]'s.
mod simtest;
/// Streams to an origin: `Streams`, from the host or a handler.
pub mod streams;
pub mod sync;
pub mod task;
// What a run used and where its time went, kept per worker and merged into one `Report` at
// exit (D178): spans, distributions, effects by kind, the pool, the longest chain.
pub mod telemetry;
/// The terminal as a device: `Term`, its size, raw mode, styled text and keys.
pub mod term;
pub mod trace;
/// The rustc debug build's check that a must-finish value was finished, not dropped.
pub mod unfinished;
/// Who is running: `User`, its name, ids and home directory.
pub mod user;
/// The program's windows: `Window`, a surface's size and its events.
pub mod window;
/// A worker's state as a value the pool owns, in typed columns (D171): `Workers`, `Slot<T>`,
/// `cx.on_worker`.
#[expect(
    unsafe_code,
    reason = "the cells' sparse reservation: typed columns reached by offset, each cell's making and drop, the keys' and handles' `Send`/`Sync`, and a gather's reach of a column (`each_made`), each with its SAFETY"
)]
pub mod workers;

pub use blaze_wire as wire;
pub use blaze_text::{Parts, Text};
pub use out::{eprint, panic, print, todo, unreachable};
pub use blaze_assert as assert;
pub use assert::assert;
#[cfg(test)]
mod tests;

/// Testing. `#[bstd::test]` (the attribute, [`test!`]) is the default test of a bstd program:
/// a function shaped like `main` run on the simulation under [`test::Seeds`], 256 by default,
/// with the [`test::Fault`] kinds its parameters can meet on unless it leaves one out by name, a failure saying its
/// seed and the line that replays it ([`test::granted`]; packages/runtime/bstd-sim-test.md).
/// Then blaze-core's seeded simulation itself ([`test::Sim`]: a virtual clock, shuffled
/// completions, failures, crashes), the model checker for lock-free code ([`test::model`], its
/// shims in [`test::checked`]), and allocation counting (`test::Counting`, `test::measure` with `batteries`).
/// A property test over generated inputs is `blaze_sim::check`, a direct dev-dependency
/// (packages/sim/sim.md), not re-exported here: it is blaze's own tests' engine.
pub mod test {
    #[cfg(feature = "batteries")]
    pub use blaze_alloc_count::{Counting, Used, assert_at_most, installed, measure};
    #[cfg(blaze_check)]
    pub use blaze_check::{Builder, MAX_THREADS, model};
    pub use blaze_core::sim::{
        Faults, Journal, KILLED, Program, Ran, Sim, SimAbove,
        seeds::{Broke, Counts, Ended, Failed, Fault, Given, Passed, Plan, Replay, Run, Seeds},
    };

    pub use crate::simtest::{BUDGET, Outcome, seeded};
    /// Asserts that print both sides by reflection, and a `Result`'s side taken without `Debug`
    /// on the other (packages/assert/src/test_asserts.rs).
    pub use blaze_assert::test_asserts::{assert_err, expect_err, expect_ok};
    pub use blaze_assert::{__bstd_test_assert_eq as assert_eq, __bstd_test_assert_ne as assert_ne};
    /// `#[bstd::test]` with grants (D109): the attribute's setup, the plan by parameter kind,
    /// the test entry, and its one-block report.
    pub use crate::simtest::granted::{
        ALL_FAULTS, Broken, Endpoint, File, Files, MOST_GRANTS, Planned, Setup, SetupError, Test, Var, bit, granted,
        one_seed, reach, report, simulated, spec_of,
    };
    /// What makes each parameter of a `#[bstd::test]` (D109): a capability or a drawn value.
    pub use crate::simtest::param::{
        Draws, DrawnReport, From, Making, Param, Slot, drawn, grant_count, grants, slot,
    };
    /// The drawn half (D109), with bstd's feature `sim-draws`.
    #[cfg(any(test, feature = "sim-draws"))]
    pub use crate::simtest::drawn::{CASES, CASES_MOST, DrawnGiven, TAPE_SALT, cases};
    #[cfg(feature = "sim-draws")]
    pub use blaze_sim::{Any, AnyIn};

    /// A native world over a test's directory, made with a test's root of real-OS authority
    /// (`blaze_core::testing::os()`): the one way a test makes a native world once batch B1
    /// deletes `Io::native`. Behind the `testing` feature.
    #[cfg(any(test, feature = "testing"))]
    pub use crate::rt::testing_native::native;

    /// Capture a panic as a value with its output suppressed.
    #[cfg(any(test, feature = "testing"))]
    pub use crate::rt::caught::{At, Caught, catch, expect_panic};
    #[cfg(any(test, feature = "testing"))]
    pub use blaze_test_kit::{Disp, List, Text, collect};
    /// The test arena the containers live in: never freed, the test process's (packages/test_kit/src/lib.rs).
    #[cfg(any(test, feature = "testing"))]
    pub use blaze_own::testing::arena;
    /// A test's own arena, reset between cases and freed when it ends: `with_arena(|arena| ..)`
    /// for one body, `TestArena::new(TestArenaOpts { .. })` with `reset` for a loop of cases
    /// (blaze-own testing.rs). For code under test that takes an `Arena<'a>`.
    #[cfg(any(test, feature = "testing"))]
    pub use blaze_own::testing::{TestArena, TestArenaOpts, with_arena};
    /// Formatting helpers for writing values into test text.
    #[cfg(any(test, feature = "testing"))]
    pub use blaze_text::{Dbg, Fixed, Hex, Show, show_with};

    /// The model checker's shims, with std's API: a crate's code switches to them under
    /// `cfg(blaze_check)`.
    #[cfg(blaze_check)]
    pub mod checked {
        pub use blaze_check::{cell, hint, linear, sync, thread};
    }
}
use core::fmt as core_fmt;
use core::time::Duration;

pub use crate::{
    clock::Clock,
    cx::Cx,
    env::{EnvVar, VarName},
    fmt::{
        ByteSink, DebugVal, FmtArg, FmtArgs, FmtArity, FmtError, FmtInput, FmtSpec, FmtSpecError,
        PlaceholderKind, PrintError, dbg, format, format_into, format_to, format_to_bytes,
        println, validate_fmt,
    },
    io::{Io, Missing, Offers},
    net::HostPort,
    path::Path,
    pending::Pending,
    safety::{
        Align, CheckedLeb128, Depth, DepthExceeded, FileOffset, FiniteF32, FiniteF64, IntNarrowExt,
        KeyRuns, LenMismatch, MonotonicCounter, PublishedBool, PublishedU64, PublishedUsize,
        RelPath, RelPathError, RelSpan, SanitizedTermIter, SanitizedTermStr, ScopeGuard, Secret,
        SliceSafeExt, WireSlice, decode_sleb128, decode_uleb128, eintr_retry, encode_sleb128,
        encode_uleb128, key_runs, sanitize_term_str, sorted_entries, truncate_utf8,
    },
    task::{Scope, Task},
};
#[cfg(feature = "requests")]
pub use crate::requests::Http;
pub use blaze_url::{Origin, Url};
pub use blaze_core::wait::Deadline;

/// Why a wait or an allocation stopped short of what it was for. Every blocking call ends in
/// what it waited for or in one of these (rules bounded-progress, deadline-waits).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Stopped {
    /// The task's deadline passed first, at `at` on the driver's clock.
    Deadline { span: &'static str, at: Duration },
    /// The task's scope was cancelled.
    Cancelled { span: &'static str },
    /// `arena` could not hand out `asked` more bytes within its limit.
    OutOfMemory { arena: &'static str, asked: usize },
    /// The driver said nothing was ready this many times in a row before the deadline with
    /// its clock not past it: a driver that does not keep its own deadline.
    Stalled { span: &'static str, polls: u32 },
}

impl core_fmt::Display for Stopped {
    fn fmt(&self, f: &mut core_fmt::Formatter<'_>) -> core_fmt::Result {
        match self {
            Stopped::Deadline { span, at } => {
                write!(f, "{span}: its deadline ({at:?} on the driver's clock) passed first")
            }
            Stopped::Cancelled { span } => write!(f, "{span}: its scope was cancelled"),
            Stopped::OutOfMemory { arena, asked } => {
                write!(f, "arena {arena}: {asked} more bytes would pass its limit")
            }
            Stopped::Stalled { span, polls } => write!(
                f,
                "{span}: the driver said nothing was ready {polls} times in a row before the \
                 deadline (rule bounded-progress)"
            ),
        }
    }
}

impl core::error::Error for Stopped {}

/// A test disables a safeguard to check that its oracle catches the bug.
/// Outside tests the driver always uses [`Plant::None`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(not(test), expect(dead_code, reason = "the planted bugs are made by the tests only"))]
#[cfg_attr(not(test), expect(blaze::unwired, reason = "wired: a planted-bug control only its tests make"))]
pub(crate) enum Plant {
    None,
    /// `Dir::subdir` keeps its parent's base: a narrowed directory reaches its parent.
    SubdirKeepsParent,
    /// `Dir::open` of a missing file makes it, through a read-only directory too.
    OpenCreates,
    /// A path's `..` is let in and resolved by text after the join, as `a/../../x`.
    LexicalParent,
    /// A wait polls with no deadline, so it ends when its effect does.
    WaitIgnoresDeadline,
    /// `Cx::until` takes the deadline it is given, later than its parent's or not.
    UntilWidens,
    /// A wait does not look at its task's cancellation.
    WaitIgnoresCancel,
    /// An arena is made with no limit of its own.
    ArenaUnlimited,
    /// `File::flush` says it flushed without asking the driver.
    SyncSkipped,
    /// `Env::only` replaces what is allowed rather than narrowing it.
    EnvOnlyReplaces,
    /// `Pending::cancel` returns without waiting for its op to end.
    CancelSkipsWait,
    /// `File::close_synced` says it closed without flushing.
    CloseSkipsSync,
    /// `Scope::join` returns `Ok` though a task failed.
    JoinDropsFailure,
    /// Every root accessor of `Io` hands its capability out, offered or not.
    OffersIgnored,
    /// A narrowing of the capabilities on `narrow::Allowed` (`Keys::only`, `Opener::only`, ...)
    /// and of `Location` and `Clipboard` gives what was asked for, reached before or not.
    OnlyWidens,
    /// Recording omits the last response.
    RecordDropsBack,
    /// `Http::only` hands back the capability it was given.
    HttpOnlyIgnored,
    /// A `Net`'s byte limit and a `Dir`'s quota are looked at after the bytes are sent or
    /// written, not before.
    BudgetCheckedAfter,
    /// Replay accepts an unchecked request.
    ReplayUnchecked,
    /// A publish hands its rename to the driver and reports done without waiting for it.
    PublishBeforeRename,
    /// A `_synced` file call skips the sync of its directory's names.
    DurableSkipsNameSync,
    /// An `_unsynced` rename or publish renames through the syncing `Effect::Rename`.
    UnsyncedRenameSyncs,
    /// `Written::flush` asks for the flush and hands out its `Flushed` without waiting for it.
    FlushedBeforeFlush,
    /// `Flushed::clone_to` does not look at whether its file was changed behind it.
    StaleFlushedCloned,
    /// `Swap::publish` drops the value it replaced at once, not after its grace.
    SwapFreesAtOnce,
    /// A `Flight` asked for a key already being computed starts a second computation.
    FlightComputesTwice,
    /// A full `Chan` takes one more value.
    ChanPassesCapacity,
    /// `Cx::lock_order` hands out a second token while the first is alive.
    OrderTokenTwice,
    /// A task resumed from a wait is put on another worker than the one it started on.
    TaskMigrates,
    /// `Fs::ancestors_in` asks the driver for every folder above the start, not only the granted
    /// ones: the bound not checked.
    AncestorsUnbounded,
    /// A publish's temporary file is named by the world's counter alone, without its per-world
    /// nonce: two processes running the same calls share it (fs.rs `beside`).
    SharedTemporary,
    /// `Dir::publish_new` renames over what its path holds rather than linking beside it.
    ReplaceOnPublish,
}


#[cfg(any(target_os = "linux", target_os = "macos"))]
pub use rt::retry_intr;
