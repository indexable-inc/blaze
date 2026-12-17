//! Consolidated `#![no_std]` integration tests for `blaze-ladder`.

#![no_std]

mod front2_body_head_capability;
mod front2_eb7_projections;
mod front2_fn_attrs;
mod front2_run_entry;

#[path = "../support/assertions.rs"]
pub mod assertions;
use assertions::must_ok;
