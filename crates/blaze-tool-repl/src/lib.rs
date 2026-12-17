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

// The native Windows and WASI drivers refuse Effect::ReadStdin. Keep simulated
// input on the granted stream on every platform.
pub struct ToolInput<'a>(pub &'a bstd::input::In);

const MAX_INTERRUPTED_READS: usize = 64;

impl bstd::io::ReadSome for ToolInput<'_> {
    type Error = CliError;

    fn read_some(&mut self, cx: &bstd::Cx, into: &mut [u8]) -> Result<usize, CliError> {
        #[cfg(not(unix))]
        if !cx.is_simulated() {
            use std::io::{ErrorKind, Read};
            let mut input = std::io::stdin().lock();
            let mut retries = MAX_INTERRUPTED_READS;
            loop {
                match input.read(into) {
                    Err(err) if err.kind() == ErrorKind::Interrupted && retries > 0 => retries -= 1,
                    result => return result.map_err(|err| CliError::UsageText(format_usage_text(&err))),
                }
            }
        }
        self.0.read_into(into).wait(cx).map_err(|err| CliError::UsageText(format_usage_text(&err)))
    }
}
