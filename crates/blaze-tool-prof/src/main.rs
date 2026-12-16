//! Standalone entry for `blaze prof`.

#![feature(allocator_api, register_tool)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

mod prof;

use blaze_tool_rt::entry;
use blaze_tool_rt::sibling::SiblingTool;

#[global_allocator]
static HEAP: blaze_mem::counted::Counted = blaze_mem::counted::Counted;

fn main() -> bstd::entry::Exit {
    entry::main(SiblingTool::Prof, |cx, args, io, _heap| {
        prof::command(cx, args, &io.need_fs()?, io.env().as_ref(), &io.need_clock()?, &io.need_out()?, &io.need_err()?)
    })
}
