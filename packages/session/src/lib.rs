//! What a session says, as data. It never writes for a reader: that is `blaze-view`.
//! packages/session/session-layers.md
#![feature(specialization, type_info, blaze_comptime, sized_hierarchy, allocator_api)]
extern crate alloc;
mod describe;
mod owned;
pub use describe::sample_list;
#[macro_use]
mod wire;
pub use wire::{Wire, WireError, decode, encode};
mod event;
mod sample;

pub use event::*;
pub use sample::*;

mod request;
mod client;
pub use request::Request;
pub use client::{ByteStream, Session, ClientError};

#[cfg(test)]
mod fixtures;
