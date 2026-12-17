//! Sans-IO front-end services shared by the CLI and embedders.
//! [`edition::CallerEdition`] selects call policy. [`edition::CalleeEdition`]
//! resolves the defining unit's guarantees from its [`world_hooks::FrontFunction`].
#![no_std]
#![feature(register_tool)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

pub mod body_batch;
pub mod body_facts;
pub mod body_notes;
pub mod body_plan;
pub mod check_policy;
pub mod diag_witness;
pub mod doctest;
pub mod edition;
pub mod head_notes;
pub mod head_shards;
pub mod line_record;
pub mod memory_frames;
pub mod outline_schedule;
pub mod phase_memory;
pub mod plan_cfg;
pub use plan_cfg::package_selectors;
pub mod run_shards;
pub mod single_file;
pub mod source_scan;
pub mod status;
pub mod unused_deps_lint;
pub mod world_hooks;
