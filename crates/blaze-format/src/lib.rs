//! blaze v2's data format (docs/plan/design/bottom.md section 13): **the bytes in memory are the
//! bytes on disk**.
//!
//! The format itself (records, their views, [`Writer`], [`record!`]) is blaze-format-core's,
//! on `core` alone so a `#![no_std]` crate defines and reads records; this crate re-exports all
//! of it at the paths it always had, and adds the [`cursor`] codec and the
//! span side table ([`Spans`]). LEB128 is blaze-leb128's and hex blaze-hex's, the one homes. It
//! brings no third-party package. See blaze-format-core's crate docs for the format.
//!
//! Spans are never in a record that is hashed: they sit in a side table ([`Spans`]), and a
//! record names one by [`SpanRef`].
//!
//! # `core` only, and the `std` feature
//!
//! The crate is `#![no_std]`. Use [`cursor::Put`] with `(&mut cap::Vec<u8>, Alloc<'_>)`.
//! [`Persist`] takes its writer explicitly. [`Spans`] owns the allocator used to grow and
//! free its capability vector. The default `std` feature keeps the deprecated global heap
//! forms available until their callers migrate (D170), including `Put` for `std`'s `Vec<u8>`.
// Tests use std's collections and printing; the crate itself sees `std` only under its feature.
#![cfg_attr(not(test), no_std)]
#![cfg_attr(not(test), forbid(unsafe_code))]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

#[cfg(all(feature = "std", not(test)))]
extern crate std;

pub mod cursor;
pub mod wire_codec;
pub mod zero_copy;

use core::alloc::Allocator;
use core::mem::{align_of, size_of, size_of_val};

use blaze_format_core::declared::{Fields, Reflected, assert_declared};
use blaze_format_core::derive_record::usize_to_u64;
use blaze_ids::ContentId;
use blaze_own::{Erased, cap};

// Every public item of blaze-format-core, named one by one: a path of this crate is a promise
// to the hundred crates that use it, so none appears or goes by a glob.
pub use blaze_format_core::{
    ALIGN, AlignedIn, BUFFER_DOMAIN, ColumnError, FormatError, HEADER_LEN, Header, Items, MAGIC, Offset, Own,
    Part, Persist, Placed, Record, Rel, RelSpan, SCHEMA_DOMAIN, SchemaHash, Slice, SpanRef, Str,
    Text, Unfit, Verified, WRITER_CAPACITY, WordTable, WordTables, WriteBuffer, Writer, WriterIn,
    WriterOpts, buffer_id, bytes_of_slice, check_field, check_field_shallow, declared, field,
    field_columns, header, open, open_as, open_verified, read_verified, record, record_at, reopen,
    row_words, rows, schema, schema_of, to_bytes,
};
/// DEPRECATED (the `std` feature): a copy on the global heap; `AlignedIn` takes the allocator.
#[cfg(feature = "std")]
pub use blaze_format_core::Aligned;

/// A [`Spans`] buffer's root.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct SpansRoot {
    anchor: ContentId,
    spans: Slice<RelSpan>,
}

impl SpansRoot {
    const ANCHOR: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("anchor");
    const SPANS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("spans");
}

const _: () = assert!(
    size_of::<SpansRoot>() == size_of::<ContentId>() + size_of::<Slice<RelSpan>>(),
    "SpansRoot has padding: order its fields by alignment",
);

impl declared::Declared for SpansRoot {
    const SCHEMA: SchemaHash = schema_of(&[
        Part::Str("SpansRoot"),
        Part::U64(1),
        Part::Str("anchor"),
        Part::U64(usize_to_u64(Self::ANCHOR)),
        Part::Schema(<ContentId as Record>::SCHEMA),
        Part::Str("spans"),
        Part::U64(usize_to_u64(Self::SPANS)),
        Part::Schema(<Slice<RelSpan> as Record>::SCHEMA),
    ]);
    type Layout = Fields<(ContentId, (Slice<RelSpan>, ()))>;
}

const _: () = assert_declared::<SpansRoot>();

/// Why a span could not be appended to its anchor's table.
#[derive(Debug)]
pub enum SpanError {
    Index(core::num::TryFromIntError),
    Allocation(blaze_own::AllocFailure),
}

/// The span side table of one anchor: what a [`SpanRef`] of that anchor indexes. Its spans are
/// in the caller's allocator `A`; it is a [`Persist`] when `A` may cross threads
/// (`blaze_own::SharedAlloc`). Reading needs none of it ([`SpansRef`]).
pub struct Spans<A: Allocator> {
    pub anchor: ContentId,
    spans: cap::Vec<RelSpan>,
    alloc: A,
}

impl<A: Allocator> Drop for Spans<A> {
    fn drop(&mut self) {
        // Keep the vector paired with the allocator that grew it through teardown.
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() { self.spans.clear_and_free() }
    }
}

impl<A: Allocator> PartialEq for Spans<A> {
    fn eq(&self, other: &Spans<A>) -> bool {
        self.anchor == other.anchor && self.as_slice() == other.as_slice()
    }
}

impl<A: Allocator> Eq for Spans<A> {}

impl<A: Allocator> core::fmt::Debug for Spans<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Spans").field("anchor", &self.anchor).field("spans", &self.as_slice()).finish()
    }
}

impl<A: Allocator> Spans<A> {
    /// An empty table of `anchor`'s spans in `alloc` (nothing allocated until a span is pushed).
    pub fn new_in(anchor: ContentId, alloc: A) -> Spans<A> {
        Spans { anchor, spans: cap::Vec::new(), alloc }
    }

    /// All spans in index order.
    pub fn as_slice(&self) -> &[RelSpan] {
        self.spans.as_slice()
    }

    /// Adds a span `len` bytes long, `start` bytes from the anchor's start.
    /// Leaves the table unchanged on index overflow or allocation failure.
    pub fn push(&mut self, start: u32, len: u32) -> Result<SpanRef, SpanError> {
        let index = u32::try_from(self.spans.len()).map_err(SpanError::Index)?;
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() {
            self.spans.try_push(RelSpan { start, len }).map_err(|r| SpanError::Allocation(r.why))?;
        }
        Ok(SpanRef { anchor: self.anchor, index })
    }

    /// The span `span` names, `None` for a span of another anchor or past this table.
    pub fn get(&self, span: SpanRef) -> Option<RelSpan> {
        SpansRef { anchor: self.anchor, spans: self.as_slice() }.get(span)
    }
}

/// [`Spans`] read in place.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SpansRef<'a> {
    pub anchor: ContentId,
    pub spans: &'a [RelSpan],
}

impl SpansRef<'_> {
    pub fn get(&self, span: SpanRef) -> Option<RelSpan> {
        if span.anchor != self.anchor {
            return None;
        }
        let Ok(index) = usize::try_from(span.index) else { return None };
        self.spans.get(index).copied()
    }

    /// An owned copy in `alloc`, asked for by name.
    pub fn to_spans_in<A: Allocator>(&self, alloc: A) -> Spans<A> {
        let erased = Erased::new(&alloc);
        let spans = with alloc = erased.handle() { cap::Vec::from_slice(self.spans) };
        Spans { anchor: self.anchor, spans, alloc }
    }
}

/// The schema a [`Spans`] buffer is written under, whatever its allocator.
pub const SPANS_SCHEMA: SchemaHash =
    schema_of(&[Part::Str("Spans"), Part::U64(1), Part::Schema(SpansRoot::SCHEMA)]);

/// A [`Spans`] buffer read in place: with no `std` feature too.
pub fn read_spans(buffer: &[u8]) -> Result<SpansRef<'_>, FormatError> {
    let root = open_as::<SpansRoot>(buffer, SPANS_SCHEMA)?;
    let spans = field!(root, SpansRoot, spans).items().as_slice();
    Ok(SpansRef { anchor: root.anchor, spans })
}

impl<A: Allocator + Send + Sync + 'static> Persist for Spans<A> {
    const SCHEMA: SchemaHash = SPANS_SCHEMA;
    type Ref<'a> = SpansRef<'a>;

    fn write<P: WriterIn>(&self, out: &mut Writer<P>) -> u64 {
        // The column and root share alignment, so there is no intervening pad.
        // Check the entire backwards edge and reserve both before appending either.
        const { assert!(align_of::<RelSpan>() == align_of::<SpansRoot>()) };
        let Ok(start) = usize::try_from(out.next::<RelSpan>()) else {
            return u64::MAX;
        };
        let Some(at) = start.checked_add(size_of_val(self.as_slice())) else {
            return u64::MAX;
        };
        let Some(end) = at.checked_add(size_of::<SpansRoot>()) else {
            return u64::MAX;
        };
        if isize::try_from(end).is_err() {
            return u64::MAX;
        }
        // SPANS lies inside the root whose end just fit.
        let field = usize_to_u64(at + SpansRoot::SPANS);
        let Ok(spans) = Slice::<RelSpan>::between_as(field, usize_to_u64(start), self.spans.len()) else {
            return u64::MAX;
        };
        let Some(additional) = end.checked_sub(out.bytes.len()) else {
            return u64::MAX;
        };
        out.bytes.reserve(additional);
        out.push_slice(self.as_slice());
        out.push(&SpansRoot { anchor: self.anchor, spans })
    }

    fn read(buffer: &[u8]) -> Result<SpansRef<'_>, FormatError> {
        read_spans(buffer)
    }
}

#[cfg(test)]
mod own_tests;
#[cfg(test)]
mod placed_tests;
#[cfg(test)]
#[path = "../../blaze-format-core/src/test_writer.rs"]
mod test_writer;
#[cfg(test)]
mod tests;

#[cfg(test)]
#[track_caller]
pub(crate) fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>, msg: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{msg}: {error:?}"),
    }
}

#[cfg(test)]
#[track_caller]
pub(crate) fn must_err<T: core::fmt::Debug, E>(result: Result<T, E>, msg: &str) -> E {
    match result {
        Err(error) => error,
        Ok(value) => panic!("{msg}: unexpected success {value:?}"),
    }
}

#[cfg(test)]
#[track_caller]
pub(crate) fn must_some<T>(value: Option<T>, msg: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{msg}"),
    }
}
