//! What `blaze build`, `run`, `check` and `test` show while they work (docs/terminal.md, "While
//! `run` works"): the events a command says as it goes ([`Step`], to one [`Watch`]), the one
//! sans-IO core that turns them and the injected clock into the live status as data
//! ([`RunStatus`], answering [`StatusFrame`]s), and the pure encoder that makes a frame the
//! bytes one terminal takes ([`encode_status`], for `blaze_report::terminal::Terminal`). A
//! driver (blaze-cli's `run_line`) reads the terminal and the environment, hands them in
//! ([`Caps`], [`live`], [`unicode`]) and writes the bytes; nothing here owns a terminal, a
//! clock, a thread or a file, and nothing here allocates.

#![no_std]
#![forbid(unsafe_code)]
// `#![blaze::sans_io]` marks a sans-IO core for `blaze::sans_io_core`; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]

mod caps;
mod command;
mod encode;
mod run_line;

pub use caps::{Caps, live, unicode};
pub use command::Command;
pub use encode::encode_status;
pub use run_line::{
    ActiveGroupRef, ActiveItemRef, Activity, Answered, HINT_BYTES, ITEM_LABEL_BYTES, LineBuf, MAX_GROUP_ITEMS,
    PATH_BYTES, RUN_EVERY_MS, RUN_QUIET_MS, RunStatus, RunStatusOpts, STATUS_VERB_WIDTH, Stage, StatusBlock,
    StatusFrame, StatusGroup, StatusItem, StatusLine, StatusVerb, Step, Unwatched, WORK_KINDS, Watch, WorkKind,
    write_command_line, write_elapsed_secs, write_status_line,
};
