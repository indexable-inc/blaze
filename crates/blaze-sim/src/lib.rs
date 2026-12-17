//! blaze's own test engine and simulation kit (docs/plan/design/sim.md): a test case is a
//! function of one tape of labelled, bounded choices, in which 0 is always the calm choice.
//!
//! - [`tape`]: the tape every part of a case draws from. A prefix of given values, then a tail
//!   that is calm (zeros) or the stream of a seed; a seeded tape gives exactly what
//!   `blaze_rng::SplitMix64` of its seed gives, and records each choice in canonical form, so the
//!   all-zero tape is the quiet sequential run.
//! - [`search`](mod@search): the sans-IO engine. It proposes the cases of a run (a given tape, a
//!   given seed, or seeds `first..first + cases`), and on the first failure shrinks it and runs
//!   the least tape once more, to a [`Verdict`]. [`Broke`] is what a case says broke it: an
//!   oracle's finding or the harness's own fault, written from parts by [`broke!`] (no
//!   `format!`: `broke!(oracle: "len ", a, " against ", b)`).
//! - [`shrink`]: the shrinker's passes over a failing tape, and the order "simpler" means.
//! - [`check`](mod@check): the driver, the one place that reads the environment, catches a panic and
//!   prints; a test is `blaze_sim::check(Config::cases(200), |tape| ..)`.
//! - [`control`](mod@control): planted-bug controls, a run that must find the bug a control
//!   plants. Typed (D165): [`controls`] over a [`plants!`] enum, each plant naming the invariant
//!   of the oracle's error type it must trip ([`Broken`]); the text form [`control`](fn@control)
//!   is deprecated.
//! - [`limits`]: a component's caps drawn by a simulation ([`Limits`], [`SimLimits`],
//!   `Tape::limit`, `Tape::tiny_cap`, `Tape::tiny_cap_or_shipped`) and typed reach points
//!   ([`points!`], `Tape::reach`, `Config::must_reach_points`).
//! - [`error_fault`]: draw or sweep a finite error union and track injection and recovery by slot.
//! - [`storage`]: durable-storage fault and corruption injection helpers ([`StorageFaultSwarm`],
//!   [`StorageFault`], [`StorageFaultPoint`], [`StorageFaultTarget`]) for missing artifacts, torn
//!   tail writes, stale manifest roots, reordered syncs, and mid-GC crash recovery.
//! - [`kind`]: a test's kind in its path ([`kind_test!`]), and [`simulate`], a simulation's entry
//!   point, which fails a draw that never varied.
//! - [`draw`]: the draws tests need beyond the tape's own (floats, text, maps, options), built
//!   only from the tape's public draws, so they replay and shrink with no code of their own.
//! - [`flight`]: answers in flight, delivered by choice, oldest first when calm, gone at a kill.
//! - [`formal`]: formal concurrency, linearizability, Büchi liveness, and quorum/FLP verifiers.
//! - [`scaling`]: empirical complexity scaling oracle over deterministic work units and allocated
//!   bytes (no wall-clock timing), verifying `O(1)`..`O(N^2)` growth on time and space axes.
//! - [`text`]: a tape as text, which a failure prints and `BLAZE_SIM_TAPE` gives back.

#![forbid(unsafe_code)]
// `variant_count`: `controls` checks that a plant enum's `ALL` lists every variant but `NONE`.
#![feature(allocator_ext, register_tool, custom_inner_attributes, variant_count)]
// `#![blaze::sans_io]` in each sans-IO module; inert under rustc.
#![register_tool(blaze)]
#![blaze::trust(
    unsafe,
    reason = "std's `thread_local!`, which the driver's panic hook keeps its depth and the caught panic in, expands to an `unsafe` block; the crate writes none (`forbid(unsafe_code)`)"
)]
#![expect(
    blaze::hot_alloc,
    reason = "a test engine: a tape's choices, a search's candidates and a flight's answers live in the test root (`Root`) and are kept across cases, cleared and not freed; a test process has no frame to name"
)]
#![expect(
    blaze::implicit_allocator,
    reason = "the public test API still hands out std's `Vec`, `String` and `Box` (`Tape::vec`, `bytes`, `text`, `Any`, `Broke`'s and a note's text, `Given::tape`, the report), which ~1,500 call sites outside the crate take as they are; the engine's own buffers are in `Root`"
)]

/// The test root (decision D102): the allocator every buffer the engine keeps across a test's
/// cases lives in (a tape's state and record, the search's points and least tape, a list's
/// replay copy, a flight's answers, the driver's observe lines). The engine runs only inside a
/// test process, whose entry is the test itself, so its root is `blaze_own::testing`'s heap,
/// named here once and never `Global`. A machine blaze ships ([`shrink::ShrinkerIn`],
/// [`tape::RecordIn`], run in blaze-run's parent) takes its allocator from its caller instead.
pub type Root = blaze_own::testing::TestHeap;

/// The same test root as [`Root`] for growing and releasing capability vectors.
#[inline]
fn root_alloc() -> blaze_own::Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// Borrow a capability vector with its concrete usize length index.
#[blaze::nopanic(trusted = "RawParts::ptr_non_null for usize uses the vector's valid pointer and initialized length")]
#[blaze::noalloc(trusted = "RawParts::ptr_non_null for usize borrows existing storage without growth")]
#[blaze::nonblocking(trusted = "RawParts::ptr_non_null for usize reads only the vector header")]
fn cap_slice<T>(values: &blaze_own::cap::Vec<T>) -> &[T] {
    values.as_slice()
}

pub mod any_in;
pub mod board;
pub mod check;
// `#[macro_use]` on the three modules that define D165's exported macros (`plants!`, `kind_test!`,
// `points!`): the crate's own tests (`mod tests`, declared after them) name the macros by textual
// scope, since `crate::plants!` is refused inside the defining crate
// (`macro_expanded_macro_exports_accessed_by_absolute_paths`).
// Other crates name them as `blaze_sim::plants!`.
#[macro_use]
pub mod control;
pub mod differ;
pub mod draw;
mod edge_ints;
mod edge_text;
pub mod error_fault;
pub mod flight;
pub mod guided;
pub mod kept;
#[macro_use]
pub mod kind;
#[macro_use]
pub mod limits;
pub mod observe;
pub mod scaling;
#[macro_use]
pub mod search;
// Declared after `#[macro_use] pub mod search;` so `formal::tests` can invoke `broke!` by textual scope.
pub mod formal;
pub mod shape;
pub mod shrink;
pub mod storage;
pub mod tape;
pub mod text;
pub mod unified;

#[cfg(test)]
mod tests;

pub use check::{Outcome, check, check_given, search};
/// Run a property in a plain `#[test]` using the same configuration and caller location as `check`.
/// Name the test `kind_simulation` inside a module named after the property for tier selection.
pub use check::check as check_prop;
pub use kept::check_kept;
pub use control::{
    ControlsFailed, Expect, MOST_PLANTS, NoPlant, Plant, Planted, Plants, Refusal, control,
    controls,
};
pub use kind::{Kind, simulate};
pub use limits::{Limits, Point, PointId, SimLimits, tiny_cap};
pub use observe::ObserveMode;
pub use storage::{
    STORAGE_SECTOR_BYTES, StorageFault, StorageFaultKind, StorageFaultPoint, StorageFaultState,
    StorageFaultSwarm, StorageFaultTarget, TearGranularity,
};
pub use differ::{Answer, Approved, Differ, Pair, Side, differ, differ_all};
pub use any_in::AnyIn;
pub use draw::Any;
pub use error_fault::{
    ErrorVariantSet, FaultSiteId, UnionFaultCoverage, UnionFaultSpec, inject_union_error,
};
pub use flight::{Flight, Nanos};
pub use scaling::{
    Axis, AxisError, ScalingBound, ScalingCheck, ScalingViolation, WorkSample, check_axis,
    check_scaling, check_work_scaling, verify_scaling,
};
pub use search::{
    Broke, Broken, Config, Ended, Failed, Failure, Given, GivenError, Origin, Passed, Verdict,
};
pub use tape::{Choice, Int, Note, Record, RecordIn, Span, Tail, Tape};
pub use unified::{
    CaseFaultRecovery, UnifiedCheckPlan, UnifiedCoverageError, UnifiedSimReport, UnrecoveredCase,
    VariantReplay, run_variant_seed_with_recovery,
    evaluate_fault_coverage, run_unified_sim, run_unified_sim_with_recovery, run_variant_seed,
};
