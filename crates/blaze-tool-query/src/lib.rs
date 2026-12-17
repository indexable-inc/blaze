//! Sibling entry points for Code DB commands.

#![feature(allocator_api, register_tool)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

mod auth_command;
mod query_command;

use blaze_tool_rt::{auth::AuthError, entry, sibling::SiblingTool};
use bstd::entry::Exit;

type CliError = entry::CliError<AuthError>;

#[global_allocator]
static HEAP: blaze_mem::counted::Counted = blaze_mem::counted::Counted;

pub fn query() -> Exit {
    entry::main(SiblingTool::Query, |cx, args, io, heap| {
        query_command::command(cx, args, &io.need_fs()?, io.env().as_ref(), &io.need_out()?, io.input(), heap)
    })
}

pub fn login() -> Exit {
    entry::main(SiblingTool::Login, |cx, args, io, _heap| {
        auth_command::run_login(
            cx, args, &io.need_fs()?, io.env().as_ref(), &mut io.need_rng()?, &io.need_out()?,
        )
    })
}

pub fn logout() -> Exit {
    entry::main(SiblingTool::Logout, |cx, args, io, _heap| {
        auth_command::run_logout(cx, args, &io.need_fs()?, io.env().as_ref(), &io.need_out()?)
    })
}
