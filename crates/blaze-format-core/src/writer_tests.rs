//! A writer's bytes are its records', never its allocator's (rule 25, rule 26): one value
//! written through writers in two different allocators, at two capacities, and through
//! [`to_bytes`], is byte for byte the same buffer, and that buffer is pinned here byte by byte.

use core::mem::size_of;

use blaze_own::{AllocFailure, Inline, cap::Vec as CapVec, testing::heap};

use crate::declared::{Fields, Reflected, assert_declared};
use crate::{
    AlignedIn, FormatError, Own, Part, Persist, Placed, Record, Rel, RelSpan, SchemaHash, Slice, Str,
    WriteBuffer, Writer, WriterIn, WriterOpts, must_ok, open, open_as, schema, schema_of, to_bytes,
};

/// These writers always grow and release their buffers on the same test heap.
pub(crate) struct TestHeap;

pub(crate) struct TestBytes(CapVec<u8>);

impl WriterIn for TestHeap {
    type Buffer = TestBytes;

    fn buffer(self, capacity: usize) -> TestBytes {
        with alloc = heap().alloc() { TestBytes(CapVec::with_capacity(capacity)) }
    }
}

impl TestBytes {
    pub(crate) fn as_slice(&self) -> &[u8] {
        self.0.as_slice()
    }
}

impl Drop for TestBytes {
    fn drop(&mut self) {
        with alloc = heap().alloc() { self.0.clear_and_free() }
    }
}

impl WriteBuffer for TestBytes {
    type In = TestHeap;

    fn len(&self) -> usize {
        self.0.len()
    }

    fn clear(&mut self) {
        self.0.clear();
    }

    fn reserve(&mut self, additional: usize) {
        with alloc = heap().alloc() { self.0.reserve(additional) }
    }

    fn extend_from_slice(&mut self, bytes: &[u8]) {
        with alloc = heap().alloc() { self.0.extend_from_slice(bytes) }
    }

    fn resize(&mut self, len: usize, fill: u8) {
        with alloc = heap().alloc() { self.0.resize(len, fill) }
    }

    fn as_mut_slice(&mut self) -> &mut [u8] {
        self.0.as_mut_slice()
    }
}

#[derive(Clone, Copy)]
#[repr(C)]
struct NoteRoot {
    spans: Slice<RelSpan>,
    text: Str,
    id: u64,
}

impl NoteRoot {
    const SPANS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("spans");
    const TEXT: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("text");
    const ID: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("id");
}

const _: () = assert!(
    size_of::<NoteRoot>() == size_of::<Slice<RelSpan>>()
        + size_of::<Str>()
        + size_of::<u64>(),
    "NoteRoot has padding: order its fields by alignment",
);

impl crate::declared::Declared for NoteRoot {
    const SCHEMA: SchemaHash = schema_of(&[
        Part::Str("NoteRoot"),
        Part::U64(1),
        Part::Str("spans"),
        Part::U64(crate::wire_size(Self::SPANS)),
        Part::Schema(<Slice<RelSpan> as Record>::SCHEMA),
        Part::Str("text"),
        Part::U64(crate::wire_size(Self::TEXT)),
        Part::Schema(<Str as Record>::SCHEMA),
        Part::Str("id"),
        Part::U64(crate::wire_size(Self::ID)),
        Part::Schema(<u64 as Record>::SCHEMA),
    ]);
    type Layout = Fields<(Slice<RelSpan>, (Str, (u64, ())))>;
}

const _: () = assert_declared::<NoteRoot>();

struct Note {
    spans: [RelSpan; 2],
    text: &'static str,
    id: u64,
}

impl Persist for Note {
    const SCHEMA: SchemaHash = schema("blaze-format-core writer test Note");
    type Ref<'a> = (&'a [RelSpan], &'a str, u64);

    fn write<P: WriterIn>(&self, out: &mut Writer<P>) -> u64 {
        let spans = out.push_slice(&self.spans);
        let text = out.push_str(self.text);
        let at = out.next::<NoteRoot>();
        let field = |offset: usize| at + crate::derive_record::usize_to_u64(offset);
        let root = NoteRoot {
            spans: Slice::between(field(NoteRoot::SPANS), spans, self.spans.len()),
            text: Slice::between(field(NoteRoot::TEXT), text, self.text.len()),
            id: self.id,
        };
        let written = out.push(&root);
        assert_eq!(written, at);
        at
    }

    fn read(buffer: &[u8]) -> Result<Self::Ref<'_>, FormatError> {
        let root = open_as::<NoteRoot>(buffer, Self::SCHEMA)?;
        Ok((root.spans.follow(buffer)?, root.text.as_str(buffer)?, root.id))
    }
}

fn note() -> Note {
    Note {
        spans: [RelSpan { start: 1, len: 2 }, RelSpan { start: 3, len: 4 }],
        text: "ab",
        id: 0x0102_0304_0506_0708,
    }
}

/// The buffer [`note`] is, written out by hand from the format's rules: the header, the spans
/// at 56, the text at 72, the root at 80 (aligned to 8), the end padded to 112.
fn pinned() -> TestBytes {
    let mut bytes = TestHeap.buffer(112);
    bytes.extend_from_slice(b"BLAZEV2\0");
    bytes.extend_from_slice(&Note::SCHEMA.0.0);
    bytes.extend_from_slice(&112u64.to_le_bytes());
    bytes.extend_from_slice(&80u64.to_le_bytes());
    for word in [1u32, 2, 3, 4] {
        bytes.extend_from_slice(&word.to_le_bytes());
    }
    bytes.extend_from_slice(b"ab");
    bytes.extend_from_slice(&[0; 6]);
    bytes.extend_from_slice(&(56i32 - 80).to_le_bytes());
    bytes.extend_from_slice(&2u32.to_le_bytes());
    bytes.extend_from_slice(&(72i32 - 88).to_le_bytes());
    bytes.extend_from_slice(&2u32.to_le_bytes());
    bytes.extend_from_slice(&0x0102_0304_0506_0708u64.to_le_bytes());
    bytes.extend_from_slice(&[0; 8]);
    bytes
}

#[test]
fn a_record_is_the_same_bytes_in_any_allocator() {
    let note = note();
    let heap = blaze_own::testing::heap().alloc();
    let inline = Inline::<8192>::new();

    let on_heap = to_bytes(&note, TestHeap);
    // Exercise the public Own adapter used by callers returning an allocator-bound Vec.
    let in_inline = to_bytes(&note, Own(&inline));
    assert_eq!(on_heap.as_slice(), pinned().as_slice(), "the bytes the format's rules give");
    assert_eq!(&in_inline[..], on_heap.as_slice(), "two allocators, one buffer");
    assert!(inline.used() > 0, "the second buffer was in the inline allocator");

    let mut small = Writer::new(WriterOpts { schema: Note::SCHEMA, alloc: TestHeap, capacity: Some(1) });
    let root = note.write(&mut small);
    assert_eq!(small.finish(root).as_slice(), on_heap.as_slice(), "a writer that grew writes the same bytes");

    let aligned = AlignedIn::copy_from(on_heap.as_slice(), heap);
    assert_eq!(Note::read(&aligned), Ok((&note.spans[..], note.text, note.id)), "read back in place");
}

#[test]
fn aligned_copy_reports_refusal_and_skips_empty_allocations() {
    let tiny = Inline::<1>::new();
    assert!(must_ok(AlignedIn::try_copy_from(&[], &tiny), "empty copy").is_empty());
    assert!(matches!(
        AlignedIn::try_copy_from(&[1], &tiny),
        Err(AllocFailure::Refused { layout, .. })
            if layout.size() == crate::ALIGN && layout.align() == crate::ALIGN
    ));
    let heap = blaze_own::testing::heap().alloc();
    let aligned = must_ok(AlignedIn::try_copy_from(pinned().as_slice(), heap), "pinned copy");
    let expected = note();
    assert_eq!(Note::read(&aligned), Ok((&expected.spans[..], expected.text, expected.id)));
}

#[test]
fn aligned_clone_releases_each_block_allocation_once() {
    let counting = blaze_own::testing::Counting::new(heap().alloc());
    let bytes = [7; crate::ALIGN + 1];
    let original = must_ok(AlignedIn::try_copy_from(&bytes, &counting), "counted copy");
    let copy = original.clone();
    assert_eq!(counting.live(), 2);
    drop(original);
    assert_eq!(counting.live(), 1);
    assert_eq!(&*copy, &bytes[..]);
    drop(copy);
    must_ok(counting.check(), "release both allocations");
}

#[test]
fn a_standalone_zero_sized_record_can_be_a_root_or_rel_target() {
    type Empty = [u64; 0];
    let heap = blaze_own::testing::heap().alloc();
    let writer = |schema| Writer::new(WriterOpts { schema, alloc: TestHeap, capacity: None });
    let mut out = writer(Empty::SCHEMA);
    let at = out.push(&[0u64; 0]);
    let root = must_ok(AlignedIn::try_copy_from(out.finish(at).as_slice(), heap), "root copy");
    assert!(must_ok(open::<Empty>(&root), "empty root").is_empty());

    let mut out = writer(Rel::<Empty>::SCHEMA);
    let target = out.push(&[0u64; 0]);
    let at = out.next::<Rel<Empty>>();
    out.push(&Rel::<Empty>::between(at, target));
    let root = must_ok(AlignedIn::try_copy_from(out.finish(at).as_slice(), heap), "root copy");
    assert!(must_ok(open::<Rel<Empty>>(&root), "relative reference").target().is_some());
}

#[test]
fn zero_sized_columns_have_no_per_item_padding() {
    type Column = Slice<[u64; 0]>;
    let heap = blaze_own::testing::heap().alloc();
    let mut out = Writer::new(WriterOpts { schema: Column::SCHEMA, alloc: TestHeap, capacity: None });
    let values = [[0u64; 0]; 3];
    let placed = Placed::push(&mut out, &values);
    let each = Placed::push_each(&mut out, values.len(), values.into_iter());
    assert_eq!(placed, each);
    assert_eq!(out.next::<u8>(), each.at);

    let at = out.next::<Column>();
    assert_eq!(at, each.at);
    out.push(&each.slice::<[u64; 0]>(at));
    let bytes = must_ok(AlignedIn::try_copy_from(out.finish(at).as_slice(), heap), "column copy");
    let column = must_ok(open::<Column>(&bytes), "zero-sized column");
    assert_eq!(column.items().len(), values.len());
}
