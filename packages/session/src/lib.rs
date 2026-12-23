//! What a session says, as data. It never writes for a reader: that is `blaze-view`.
//! docs/plan/design/session-layers.md
mod event;
mod sample;

pub use event::*;
pub use sample::*;
