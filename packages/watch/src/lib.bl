//! Zero-alloc typed linear filesystem watch requests and inert generational handles.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(custom_inner_attributes, register_tool)]
#![register_tool(blaze)]
#![blaze::sans_io]

pub mod req;

pub use req::{
    NextChangeReq, SimWatchHandler, SimWatchHandlerError, SimWatchOpts, UnwatchReq, WatchAns,
    WatchChange, WatchChangeKind, WatchDirOpts, WatchDirReq, WatchError, WatchHandle, WatchReq,
};
