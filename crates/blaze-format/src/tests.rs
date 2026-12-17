use std::mem::offset_of;

use blaze_format_core::derive_record::usize_to_u64;
use blaze_ids::ContentId;
use blaze_own::{Alloc, SharedAlloc};

use crate::{
    AlignedIn, FormatError, HEADER_LEN, Own, Persist, Record, Rel, Slice, SpanRef, Str,
    Writer, WriterOpts, buffer_id, header, must_err, must_ok, must_some, open, open_as, open_verified, read_verified, record,
    schema, to_bytes,
};

/// The test's allocator (D170 C1: a test names one too).
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// The test's allocator that may cross threads: a [`Persist`] value's (`Spans`).
fn shared() -> SharedAlloc<'static> {
    blaze_own::testing::heap().shared()
}

/// A span table on the test's heap.
type Spans = crate::Spans<SharedAlloc<'static>>;

/// A buffer this file writes: in blaze's own vector, on the test's heap.
type Bytes = <Own<Alloc<'static>> as crate::WriterIn>::Buffer;
type Aligned = AlignedIn<Alloc<'static>>;

/// `bytes` at the format's alignment, on the test's heap.
fn aligned(bytes: &[u8]) -> Aligned {
    AlignedIn::copy_from(bytes, heap())
}

#[test]
fn plain_records_are_checked_by_their_bounds() {
    const { assert!(<u32 as Record>::PLAIN && <[u8; 7] as Record>::PLAIN) };
    const { assert!(<crate::RelSpan as Record>::PLAIN && <SpanRef as Record>::PLAIN) };
    const { assert!(<ContentId as Record>::PLAIN && <[ContentId; 2] as Record>::PLAIN) };
    const { assert!(!<bool as Record>::PLAIN && !<[bool; 2] as Record>::PLAIN) };
    const { assert!(!<Leaf as Record>::PLAIN && !<Root as Record>::PLAIN) };
    const { assert!(!<Rel<u32> as Record>::PLAIN && !<Slice<u32> as Record>::PLAIN) };
    const { assert!(<Rel<Leaf> as Record>::SHALLOW_PLAIN && <Slice<Leaf> as Record>::SHALLOW_PLAIN) };
    const { assert!(<Root as Record>::SHALLOW_PLAIN && <[Rel<Leaf>; 2] as Record>::SHALLOW_PLAIN) };
    const { assert!(<u32 as Record>::SHALLOW_PLAIN && <crate::RelSpan as Record>::SHALLOW_PLAIN) };
    const { assert!(!<Leaf as Record>::SHALLOW_PLAIN && !<bool as Record>::SHALLOW_PLAIN) };
    const { assert!(!<[Leaf; 2] as Record>::SHALLOW_PLAIN && !<Counted as Record>::SHALLOW_PLAIN) };
    let buffer = aligned(&written(1));
    let root = must_ok(open::<Root>(&buffer), "open");
    assert_eq!(root.numbers.get(&buffer), &[1, 2, 3]);
    assert!(matches!(
        open::<Root>(&aligned(&written(2))),
        Err(FormatError::Invalid { .. })
    ));
}

#[test]
fn a_verified_open_reads_only_the_buffer_its_key_names() {
    let buffer = aligned(&written(1));
    let key = buffer_id(&buffer);
    assert_eq!(key, ContentId::of(crate::BUFFER_DOMAIN, &buffer));
    let root = must_ok(open_verified::<Root>(&buffer, Root::SCHEMA, key), "open_verified");
    assert_eq!(root.numbers.get(&buffer), &[1, 2, 3]);

    let mut changed = written(1);
    let last = changed.len() - 1;
    changed[last] ^= 1;
    let changed = aligned(&changed);
    assert_eq!(
        open_verified::<Root>(&changed, Root::SCHEMA, key).err(),
        Some(FormatError::Hash { found: buffer_id(&changed), wanted: key })
    );
    assert!(matches!(
        open_verified::<Root>(&buffer, Leaf::SCHEMA, key),
        Err(FormatError::Schema { .. })
    ));

    let mut spans = Spans::new_in(ContentId::of("blaze v2 test 1", b"fn main"), shared());
    must_ok(spans.push(3, 4), "append span");
    let bytes = aligned(&to_bytes(&spans, Own(heap())));
    let read = must_ok(read_verified::<Spans>(&bytes, buffer_id(&bytes)), "read_verified");
    assert_eq!(read.to_spans_in(shared()), spans);
    assert!(matches!(read_verified::<Spans>(&bytes, key), Err(FormatError::Hash { .. })));
}

record! {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct Leaf: 1 {
        value: u64,
        flag: bool,
        pad: [u8; 7],
    }
}

record! {
    #[derive(Clone, Copy, Debug)]
    struct Root: 1 {
        leaf: Rel<Leaf>,
        numbers: Slice<u32>,
        name: Str,
        none: Rel<Leaf>,
        leaves: Slice<Leaf>,
    }
}

fn written(flag: u8) -> Bytes {
    written_by(Writer::new(WriterOpts { schema: Root::SCHEMA, alloc: Own(heap()), capacity: None }), flag)
}

fn written_by(mut out: Writer<Own<Alloc<'static>>>, flag: u8) -> Bytes {
    let leaf = out.push(&Leaf { value: 7, flag: true, pad: [0; 7] });
    let numbers = out.push_slice(&[1u32, 2, 3]);
    let name = out.push_str("blaze");
    let leaves = out.push_slice(&[
        Leaf { value: 1, flag: false, pad: [0; 7] },
        Leaf { value: 2, flag: true, pad: [0; 7] },
    ]);
    if flag != 1 {
        let at = must_ok(usize::try_from(leaf), "leaf fits in buffer") + offset_of!(Leaf, flag);
        out.bytes[at] = flag;
    }
    let at = out.next::<Root>();
    let field = |offset: usize| at + usize_to_u64(offset);
    let root = Root {
        leaf: Rel::between(field(offset_of!(Root, leaf)), leaf),
        numbers: Slice::between(field(offset_of!(Root, numbers)), numbers, 3),
        name: Str::between(field(offset_of!(Root, name)), name, 5),
        none: Rel::NONE,
        leaves: Slice::between(field(offset_of!(Root, leaves)), leaves, 2),
    };
    assert_eq!(out.push(&root), at);
    out.finish(at)
}

#[test]
fn a_buffer_reads_in_place() {
    let buffer = aligned(&written(1));
    let root = must_ok(open::<Root>(&buffer), "open");
    assert_eq!(root.leaf.get(&buffer), Some(&Leaf { value: 7, flag: true, pad: [0; 7] }));
    assert_eq!(root.numbers.get(&buffer), &[1, 2, 3]);
    assert_eq!(root.name.as_str(&buffer), Ok("blaze"));
    assert_eq!(root.none.get(&buffer), None);
    assert!(root.leaves.get(&buffer).iter().map(|it| it.value).eq([1, 2]));
    assert_eq!(must_ok(header(&buffer), "read header").len, usize_to_u64(buffer.len()));
    assert_eq!(buffer.len() % crate::ALIGN, 0);
}

#[test]
fn equal_values_are_equal_bytes() {
    assert_eq!(written(1), written(1));
}

#[test]
fn a_slice_of_records_is_its_little_endian_bytes() {
    let words = [1u32, 0x0102_0304, u32::MAX];
    let le = words.into_iter().flat_map(u32::to_le_bytes);
    assert!(crate::bytes_of_slice(&words).iter().copied().eq(le));
    let spans = [crate::RelSpan { start: 3, len: 4 }];
    assert_eq!(crate::bytes_of_slice(&spans), &[3, 0, 0, 0, 4, 0, 0, 0]);
    assert!(crate::bytes_of_slice::<u64>(&[]).is_empty());
}

std::thread_local! {
    static CHECKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn checks() -> usize {
    CHECKS.with(|it| it.replace(0))
}

/// A `u32` that counts its checks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
struct Counted(u32);

// SAFETY: `#[repr(C)]` single-field `u32` wrapper is `Copy + 'static` with the exact
// size, alignment, and layout of `u32`: no padding, pointer, reference, or ownership,
// and every bit pattern is valid. No offsets or columns are reachable (`COLUMNS`
// defaults to `false`). `PLAIN` and `SHALLOW_PLAIN` default to `false` so both walks
// count visits. The default `check_shallow` calls `check`, which verifies size and
// alignment without constructing a typed reference or relying on the surrounding buffer.
unsafe impl Record for Counted {
    const SCHEMA: crate::SchemaHash = schema("Counted");
    fn check(bytes: &[u8], _: &[u8]) -> Result<(), FormatError> {
        // Only a test observation. Wrapping cannot affect which bytes are accepted.
        CHECKS.with(|it| it.set(it.get().wrapping_add(1)));
        match bytes.len() == size_of::<Self>() && bytes.as_ptr().cast::<Self>().is_aligned() {
            true => Ok(()),
            false => Err(FormatError::Invalid { at: 0, what: "not a Counted" }),
        }
    }
}

record! {
    #[derive(Clone, Copy, Debug)]
    struct Node: 1 {
        leaf: Rel<Counted>,
        more: Slice<Counted>,
    }
}

record! {
    #[derive(Clone, Copy, Debug)]
    struct Nodes: 1 {
        nodes: Slice<Node>,
    }
}

/// `open` checks each record once; after it, following each reference of the buffer once
/// checks each record once more, where each `get` used to check all its target reaches again.
#[test]
fn a_get_after_open_checks_only_what_it_reaches_directly() {
    const NODES: usize = 50;
    let mut out = Writer::new(WriterOpts { schema: Nodes::SCHEMA, alloc: Own(heap()), capacity: None });
    let parts: [(u64, u64); NODES] = core::array::from_fn(|n| {
        let n = must_ok(u32::try_from(n), "node index fits in u32");
        (
            out.push(&Counted(n)),
            out.push_slice(&[Counted(10 * n), Counted(10 * n + 1), Counted(10 * n + 2)]),
        )
    });
    let at = out.next::<Node>();
    let nodes: [Node; NODES] = core::array::from_fn(|n| {
        let (leaf, more) = parts[n];
        let node = at + usize_to_u64(n * size_of::<Node>());
        Node {
            leaf: Rel::between(node + usize_to_u64(offset_of!(Node, leaf)), leaf),
            more: Slice::between(node + usize_to_u64(offset_of!(Node, more)), more, 3),
        }
    });
    assert_eq!(out.push_slice(&nodes), at);
    let root_at = out.next::<Nodes>();
    let field = root_at + usize_to_u64(offset_of!(Nodes, nodes));
    let root = Nodes { nodes: Slice::between(field, at, NODES) };
    assert_eq!(out.push(&root), root_at);
    let buffer = aligned(&out.finish(root_at));

    checks();
    let root = must_ok(open::<Nodes>(&buffer), "open");
    assert_eq!(checks(), 4 * NODES, "open checks every Counted once");
    let nodes = root.nodes.get(&buffer);
    assert_eq!(checks(), 0, "a slice of records holding only references is followed in O(1)");
    for (n, node) in nodes.iter().enumerate() {
        let n = must_ok(u32::try_from(n), "node index fits in u32");
        assert_eq!(node.leaf.get(&buffer), Some(&Counted(n)));
        assert_eq!(
            node.more.get(&buffer),
            &[Counted(10 * n), Counted(10 * n + 1), Counted(10 * n + 2)]
        );
    }
    assert_eq!(checks(), 4 * NODES, "each Counted checked once more, where it is reached");
}

#[test]
fn a_reused_buffer_writes_the_same_bytes_in_its_own_allocation() {
    let mut used = written(1);
    used.extend_from_slice(&[0xff; 4096]);
    let (at, capacity) = (used.as_ptr(), used.capacity());
    let again = written_by(Writer::with_buffer(Root::SCHEMA, used), 1);
    assert_eq!(again, written(1));
    assert_eq!((again.as_ptr(), again.capacity()), (at, capacity));
}

#[test]
fn a_buffer_reads_the_same_wherever_it_is() {
    let bytes = written(1);
    let (a, b) = (aligned(&bytes), aligned(&bytes));
    let (ra, rb) = (must_ok(open::<Root>(&a), "open"), must_ok(open::<Root>(&b), "open"));
    assert_eq!(ra.numbers.get(&a), rb.numbers.get(&b));
    assert_eq!(ra.leaf.get(&a), rb.leaf.get(&b));
}

#[test]
fn a_reader_of_another_schema_refuses() {
    let buffer = aligned(&written(1));
    assert_eq!(
        must_err(open_as::<Root>(&buffer, schema("root 2")), "reject invalid record"),
        FormatError::Schema { found: Root::SCHEMA, wanted: schema("root 2") }
    );
    assert!(matches!(open::<Leaf>(&buffer), Err(FormatError::Schema { .. })));
}

#[test]
fn not_a_buffer_is_refused() {
    let bytes = written(1);
    assert!(matches!(open::<Root>(&aligned(&bytes[..20])), Err(FormatError::Header(_))));
    let mut magic = bytes.clone();
    magic[0] = b'X';
    assert!(matches!(open::<Root>(&aligned(&magic)), Err(FormatError::Header(_))));
    let mut longer = bytes.clone();
    longer.extend([0; 16]);
    assert!(matches!(open::<Root>(&aligned(&longer)), Err(FormatError::Header(_))));
    let mut shifted = vec![0];
    shifted.extend_from_slice(&bytes);
    let shifted = aligned(&shifted);
    assert_eq!(
        must_err(open::<Root>(&shifted[1..]), "reject invalid record"),
        FormatError::Header("not at an address aligned to 16 bytes")
    );
}

#[test]
fn an_invalid_value_is_refused() {
    let buffer = aligned(&written(2));
    assert!(matches!(open::<Root>(&buffer), Err(FormatError::Invalid { .. })));
}

fn with_root(edit: impl FnOnce(&mut Bytes, usize)) -> Aligned {
    let mut bytes = written(1);
    let root = must_ok(usize::try_from(must_ok(header(&aligned(&bytes)), "read header").root), "root fits in buffer");
    edit(&mut bytes, root);
    aligned(&bytes)
}

fn set_i32(bytes: &mut [u8], at: usize, value: i32) {
    bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

#[test]
fn a_reference_that_leaves_is_refused() {
    let forward = with_root(|bytes, root| set_i32(bytes, root + offset_of!(Root, leaf), 8));
    assert!(matches!(open::<Root>(&forward), Err(FormatError::OutOfBounds { .. })));
    let into_header = with_root(|bytes, root| {
        let offset = 8 - must_ok(i32::try_from(root), "test root fits in i32");
        set_i32(bytes, root + offset_of!(Root, leaf), offset)
    });
    assert!(matches!(open::<Root>(&into_header), Err(FormatError::OutOfBounds { .. })));
    let misaligned = with_root(|bytes, root| {
        let at = root + offset_of!(Root, numbers);
        let offset = i32::from_le_bytes(must_ok(bytes[at..at + 4].try_into(), "four-byte offset"));
        set_i32(bytes, at, offset + 1)
    });
    assert!(matches!(open::<Root>(&misaligned), Err(FormatError::OutOfBounds { .. })));
    let too_long = with_root(|bytes, root| {
        let at = root + offset_of!(Root, numbers) + 4;
        bytes[at..at + 4].copy_from_slice(&u32::MAX.to_le_bytes());
    });
    assert!(matches!(open::<Root>(&too_long), Err(FormatError::OutOfBounds { .. })));
    let root_out = with_root(|bytes, _| {
        let at = offset_of!(crate::Header, root);
        bytes[at..at + 8].copy_from_slice(&(usize_to_u64(HEADER_LEN) - 8).to_le_bytes());
    });
    assert!(matches!(open::<Root>(&root_out), Err(FormatError::OutOfBounds { .. })));
}

#[test]
fn text_that_is_not_utf8_is_refused() {
    let buffer = with_root(|bytes, root| {
        let at = root + offset_of!(Root, name);
        let offset = i32::from_le_bytes(must_ok(bytes[at..at + 4].try_into(), "four-byte offset"));
        let offset = must_ok(isize::try_from(offset), "name offset fits in isize");
        let name = must_some(at.checked_add_signed(offset), "name is inside the test buffer");
        bytes[name] = 0xff;
    });
    let root = must_ok(open::<Root>(&buffer), "open");
    assert!(matches!(root.name.as_str(&buffer), Err(FormatError::Invalid { .. })));
}

#[test]
#[should_panic(expected = "leaves the buffer")]
fn following_into_another_buffer_panics() {
    let (a, b) = (aligned(&written(1)), aligned(&written(1)));
    let root = must_ok(open::<Root>(&a), "open");
    root.numbers.get(&b);
}

#[test]
fn refused_span_leaves_table_empty() {
    let tiny = blaze_own::Inline::<1>::new();
    let mut spans = crate::Spans::new_in(ContentId([0; 32]), &tiny);
    assert!(matches!(
        spans.push(0, 7),
        Err(crate::SpanError::Allocation(blaze_own::AllocFailure::Refused { .. }))
    ));
    assert!(spans.as_slice().is_empty());
}

#[test]
fn spans_round_trip() {
    let anchor = ContentId::of("blaze v2 test 1", b"fn main");
    let mut spans = Spans::new_in(anchor, shared());
    let a = must_ok(spans.push(0, 7), "append span");
    let b = must_ok(spans.push(3, 2), "append span");
    assert_eq!(b, SpanRef { anchor, index: 1 });
    let bytes = aligned(&to_bytes(&spans, Own(heap())));
    let read = must_ok(Spans::read(&bytes), "read spans");
    assert_eq!(read.anchor, anchor);
    assert_eq!(read.spans, spans.as_slice());
    assert_eq!(read.get(a), spans.get(a));
    assert_eq!(read.get(b).map(|it| (it.start, it.len)), Some((3, 2)));
    let other = SpanRef { anchor: ContentId::of("blaze v2 test 1", b"fn other"), index: 0 };
    assert_eq!(read.get(other), None);
    assert_eq!(read.to_spans_in(shared()), spans);
    let empty = Spans::new_in(anchor, shared());
    let bytes = aligned(&to_bytes(&empty, Own(heap())));
    assert_eq!(must_ok(Spans::read(&bytes), "read spans").spans, &[]);
}

#[test]
fn schemas_name_layouts() {
    assert_ne!(Root::SCHEMA, Leaf::SCHEMA);
    assert_ne!(<Rel<u32> as Record>::SCHEMA, <Rel<u64> as Record>::SCHEMA);
    assert_ne!(<Rel<u32> as Record>::SCHEMA, <Slice<u32> as Record>::SCHEMA);
    assert_ne!(<[u8; 4] as Record>::SCHEMA, <[u8; 5] as Record>::SCHEMA);
    assert_ne!(<Spans as Persist>::SCHEMA, <SpanRef as Record>::SCHEMA);
}
