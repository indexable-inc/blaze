//! Standalone driver for `blaze size`.

#![feature(allocator_api, register_tool)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

mod size_command;

use blaze_tool_rt::entry;
use blaze_tool_rt::sibling::SiblingTool;

#[global_allocator]
static HEAP: blaze_mem::counted::Counted = blaze_mem::counted::Counted;

type CliError = entry::CliError;

fn main() -> bstd::entry::Exit {
    entry::main(SiblingTool::Size, |cx, args, io, heap| {
        size_command::run(cx, args, &io.need_fs()?, io.env().as_ref(), &io.need_out()?, heap)
    })
}
