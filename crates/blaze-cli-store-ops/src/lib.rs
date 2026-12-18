//! Store operations shared by Blaze command drivers.

#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

pub mod bin_shelf;
pub mod bootstrap_tags;
pub mod code_store;
pub mod env_secret;
pub mod git_replay;
pub mod record_codec;
pub mod remote_cas_client;
pub mod singleflight;
pub mod store_usage;

/// Only a CLI built for publication may write public records.
pub const TRUSTED_BUILDER: bool = cfg!(feature = "publish");
