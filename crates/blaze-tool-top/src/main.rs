//! Standalone entry for `blaze top`.

#![feature(allocator_api, register_tool)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

mod live_slot;
mod top_command;

use blaze_tool_rt::entry;
use blaze_tool_rt::sibling::SiblingTool;

#[global_allocator]
static HEAP: blaze_mem::counted::Counted = blaze_mem::counted::Counted;

fn main() -> bstd::entry::Exit {
    entry::main(SiblingTool::Top, |cx, args, io, _heap| {
        top_command::command(cx, args, &io.need_fs()?, io.env().as_ref(), &io.need_out()?)
    })
}
