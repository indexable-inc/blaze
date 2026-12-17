//! Workspace files, launcher stubs, toolchain shelves and SDK discovery for Blaze.

#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

pub mod launcher_stub;
pub mod sdk;
pub mod source_io;
pub mod toolchain;
