//! Host selection for the path-based incremental exporter.

#![blaze::host_glue]

#[cfg(unix)]
#[path = "incremental.rs"]
mod unix;

pub(crate) mod api {
    #[cfg(unix)]
    pub use super::unix::{
        IncrementalLinkError, IncrementalLinkReason, IncrementalLinkStats, IncrementalSlot,
        export_to_path_incremental,
    };
}

#[cfg(unix)]
pub use api::*;
#[cfg(unix)]
pub use unix::{IncrementalLinkPhases, read_slots};
