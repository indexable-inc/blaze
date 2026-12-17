//! Shared host-side services for Blaze command drivers.

#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod env;
pub mod failure;
pub mod fast_run;
pub mod item_name;
pub mod list_name;
pub mod native_cc_cache;
pub mod proc_callers;
pub mod proc_env;
#[cfg(test)]
mod proc_env_pkg_meta_tests;
#[cfg(test)]
mod proc_env_unknown_tests;
pub mod seal;
pub mod single_flight;
pub mod split_pane_driver;
pub mod store_consts;
pub mod telemetry;
pub mod test_sandbox;
