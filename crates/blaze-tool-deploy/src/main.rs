//! Standalone sibling binary for `blaze deploy`.

#![feature(allocator_api, register_tool)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

mod deploy;

pub(crate) use blaze_tool_rt::cli_util::env_var;
use blaze_tool_rt::entry;
pub(crate) use blaze_tool_rt::entry::parse_error_to_cli;
use blaze_tool_rt::sibling::SiblingTool;
pub(crate) use blaze_tool_rt::{checkout, guarded};

#[global_allocator]
static HEAP: blaze_mem::counted::Counted = blaze_mem::counted::Counted;

type CliError = entry::CliError<blaze_own::Box<deploy::DeployError, blaze_own::Alloc<'static>>>;

fn main() -> bstd::entry::Exit {
    entry::main(SiblingTool::Deploy, |cx, args, io, heap| {
        deploy::command(
            cx, args, &io.need_fs()?, io.env().as_ref(), io.net().as_ref(),
            &io.need_clock()?, &io.need_out()?, heap,
        )
    })
}
