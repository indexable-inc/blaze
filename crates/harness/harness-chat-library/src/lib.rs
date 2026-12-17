//! Local conversations, discovered without starting or taking over their agents.
//! Parsing is bytes in, chat events out; filesystem access is confined to `source`'s drivers.

#![forbid(unsafe_code)]
#![feature(allocator_api, custom_inner_attributes, register_tool)]
#![register_tool(blaze)]

mod index;
mod metadata;
mod source;

pub use index::{Doing, Failed, Hit, Index, IndexError, IndexWhy};
pub use metadata::{Metadata, MetadataError, MetadataWhy, SessionMetadata, Sql, apply_metadata, metadata};
pub use source::{
    Os, ParseError, ParseWhy, Parsed, Place, Provider, RootVars, Roots, RootsError, Session, Source, SourceError, SourceWhy, discover, parse,
    read, read_session,
};
