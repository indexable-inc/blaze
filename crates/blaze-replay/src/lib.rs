//! `blaze-replay`: Built-in Deterministic Time-Travel Replay & Reverse Debugger.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` replay core with zero
//! third-party dependencies, designed to run identically across macOS, Linux, and Windows:
//!
//! 1. **[`log`] (`BZRL01` Deterministic Boundary Event Log):**
//!    Records ONLY tiny non-deterministic boundary inputs ([`BoundaryEvent`]: monotonic clock
//!    ticks, RNG draws, network packets, actor ingress, syscall returns, filesystem reads, user
//!    input, and panic markers) with canonical little-endian framing, exact monotonic
//!    [`EventSeq`], incremental BLAKE3 hash chaining, zero-copy [`ReplayReader`], streaming
//!    [`ReplayRecorder`], Rule-74 proof token [`VerifiedLog`], and optional `BZRSIG01` Ed25519
//!    crash-bundle signing/verification (`blaze-ed25519`).
//! 2. **[`engine`] (Checkpointed Time-Travel & Reverse-Stepping Engine):**
//!    Generic over any deterministic sans-IO [`ReplayableState`] (directly compatible with
//!    `LinuxSentry::snapshot`/`restore_from`, `bstd::actors::SimActorRuntime`, and
//!    `blaze-core::sim`). Combines periodic checkpointing with logarithmic/binary thinning
//!    ([`CheckpointRing`]) for bounded memory on million-event traces, supporting `step_forward`,
//!    `step_back`, `goto_seq`, `reverse_until`, `reverse_until_changed`, O(log N)
//!    `bisect_divergence`, `watch_expr`, and `timeline_summary`.
//! 3. **[`adapters`] (`ReplayClock`, `ReplayRng`, `ReplayEnv`):**
//!    Zero-ambient-state clock & RNG providers that switch any Blaze program or actor seamlessly
//!    between live `BZRL01` recording and bit-for-bit deterministic replay.
//! 4. **[`tab`] (Zero-Allocation `blaze-tab` Formatters):**
//!    LLM- and human-first tabular output (`[[cols]; [rows]]`) for trace verification, event
//!    inspection, watchpoint histories, and checkpoint timelines.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![deny(blaze::as_cast)]

pub mod adapters;
pub mod engine;
pub mod log;
pub mod tab;

#[cfg(test)]
mod tests;

pub use adapters::{
    ClockProvider, ReplayClock, ReplayEnv, ReplayRng, RngProvider, SeededRng, SyntheticClock,
};
pub use engine::{
    Checkpoint, CheckpointRing, DEFAULT_CHECKPOINT_INTERVAL, DEFAULT_MAX_CHECKPOINTS,
    DivergenceReport, ReplayConfig, ReplayEngine, ReplayableState, StepOutcome, WatchResult,
};
pub use log::{
    BUNDLE_SIGNING_MESSAGE_LEN, BoundaryEvent, BundleSignature, BundleSigner, BundleTrailer,
    CountingSink, EventKindCounts, EventSeq, FLAG_SIGNED, FixedLogBuf, HEADER_LEN,
    KNOWN_HEADER_FLAGS, LOG_MAGIC, LOG_VERSION, LogHeader, LogSink, MAX_EVENT_BODY_LEN,
    MAX_EVENT_BODY_LEN_U32, RECORD_OVERHEAD, RecordedEvent, ReplayError, ReplayReader,
    ReplayRecorder, SliceSink, TAG_ACTOR_INGRESS, TAG_CLOCK_TICK, TAG_FS_READ, TAG_NET_RECV,
    TAG_PANIC_MARKER, TAG_RNG_DRAW, TAG_SYSCALL_RETURN, TAG_USER_INPUT, TRAILER_MAGIC,
    TRAILER_SENTINEL, TRAILER_SIGNED_LEN, TRAILER_UNSIGNED_LEN, VerifiedLog,
    bundle_signing_message, verify_bundle_signature,
};
pub use tab::{
    CheckpointSummary, TabBuf, WatchChange, format_events_tab, format_log_summary_tab,
    format_timeline_tab, format_watch_tab,
};
