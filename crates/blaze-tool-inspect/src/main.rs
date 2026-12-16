//! Standalone driver for `blaze inspect`.

#![feature(allocator_api, register_tool)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

mod inspect_command;

use blaze_tool_rt::entry;
use blaze_tool_rt::sibling::SiblingTool;

#[global_allocator]
static HEAP: blaze_mem::counted::Counted = blaze_mem::counted::Counted;

type CliError = entry::CliError<blaze_own::Box<blaze_ladder::front2::inspect::InspectError, blaze_own::Alloc<'static>>>;

fn main() -> bstd::entry::Exit {
    entry::main(SiblingTool::Inspect, |cx, args, io, heap| {
        inspect_command::run(cx, args, &io.need_fs()?, &io.need_out()?, heap)
    })
}
