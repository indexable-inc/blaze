//! The atomics and thread-local this crate's slots and epoch use: `core`'s atomics and `std`'s
//! `thread_local!`, or under `cfg(blaze_check)` the model checker's (docs/v2/plan/design/model-checker.md
//! "The switch").

#[cfg(not(blaze_check))]
pub(crate) use core::sync::atomic;
#[cfg(not(blaze_check))]
pub(crate) use std::thread_local;

#[cfg(blaze_check)]
pub(crate) use blaze_check::{sync::atomic, thread_local};
