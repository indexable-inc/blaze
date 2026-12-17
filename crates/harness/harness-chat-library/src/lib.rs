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

use blaze_own::{Alloc, DropWith, cap, replace_linear};

/// A temporary column whose grant stays live through early returns and unwinding.
struct Scratch<'a, T> {
    values: cap::Vec<T>,
    grant: Alloc<'a>,
}

impl<'a, T> Scratch<'a, T> {
    fn new(grant: Alloc<'a>) -> Self {
        Self { values: cap::Vec::new(), grant }
    }

    fn push(&mut self, value: T) {
        with alloc = self.grant { self.values.push(value) }
    }

    fn extend_from_slice(&mut self, values: &[T])
    where
        T: Clone,
    {
        with alloc = self.grant { self.values.extend_from_slice(values) }
    }
}

impl<T> Drop for Scratch<'_, T> {
    fn drop(&mut self) {
        replace_linear(&mut self.values, cap::Vec::new()).drop_with(self.grant);
    }
}

impl<T> core::ops::Deref for Scratch<'_, T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        self.values.as_slice()
    }
}

impl<T> core::ops::DerefMut for Scratch<'_, T> {
    fn deref_mut(&mut self) -> &mut [T] {
        self.values.as_mut_slice()
    }
}
