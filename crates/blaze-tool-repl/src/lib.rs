//! Shared library for `blaze-repl` (`blaze repl`, `blaze eval`) and `blaze-mcp` (`blaze mcp`).

#![feature(allocator_api, register_tool)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

pub mod host;
pub mod repl_command;
pub mod repl_driver;

pub use blaze_tool_rt::cli_util::format_usage_text;
pub use blaze_tool_rt::guarded;
pub use host::{CliError, Phases, parse_error_to_cli, store, user_home};
