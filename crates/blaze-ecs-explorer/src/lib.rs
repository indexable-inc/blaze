//! Sans-IO Explorer for [`blaze_ecs::World`]. The [`explorer`] module serves HTTP, JSON and
//! TAB responses. The [`ui`] module mirrors snapshots and prepares WebGPU scene buffers.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]

pub mod explorer;
pub mod ui;

#[cfg(test)]
mod tests;

pub use explorer::{
    EXPLORER_HTML, ExplorerResponse, handle_http_request, handle_request, handle_request_with_wasm,
};
