//! `blaze-boot`: speed-of-light progressive installer and background hydrator (`#![no_std]`,
//! `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`).
//!
//! - [`plan`]: pure sans-IO priority scheduler (`HydratePriority`, `HydratePhaseState`,
//!   `PreemptRequest`, `HydratePlan`), Rule-74 verify-once cryptographic proof tokens
//!   (`VerifiedArtifact`, `verify_payload_once`), Rule-18 explicit deadlines (`HydrateDeadlines`),
//!   wire protocol codec for `~/.blaze/hydrate.sock` and `~/.blaze/hydrate.status`, `SHA256SUMS`
//!   parser, URL builders, and TTY progress bar renderer.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]

pub mod plan;

pub use plan::{
    ArtifactKind, DEFAULT_CAS_URL, DEFAULT_ORIGIN_URL, DigestKind, FailReason, HydrateAction,
    HydrateDeadlines, HydratePhaseState, HydratePlan, HydratePriority, InstallAction,
    MAX_ARGS_HINT_LEN, PreemptOutcome, PreemptRequest, RequiredBarrier, StatusSnapshot,
    UnverifiedPayload, VerifiedArtifact, VerifyError, build_bloom_url, build_release_url,
    build_remote_boot_url, build_std_seed_url, classify_blaze_args, decode_preempt_frame,
    decode_status_line, encode_preempt_frame, encode_status_line, format_tty_progress,
    host_target_triple, parse_sha256sums_line, verify_payload_once,
};
