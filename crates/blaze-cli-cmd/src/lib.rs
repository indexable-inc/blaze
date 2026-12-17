//! Argument parsing, command dispatch, RPC planning and live status for the Blaze CLI.

#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

pub mod env_cmd;
pub mod json_spec;
pub mod parse_util;
pub mod rpc_plan;
pub mod run_line;
pub mod test_args;
pub mod tool_dispatch;
