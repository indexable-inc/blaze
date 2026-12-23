use core::mem::{offset_of, size_of};

use blaze_format_core::declared::{self, Fields, Reflected, assert_declared};
use blaze_format_core::derive_record::usize_to_u64;
use blaze_ids::ContentId;
use blaze_own::{Alloc, SharedAlloc};

use blaze_format_core::test_writer::{TestBytes, TestHeap};
use crate::{
    AlignedIn, FormatError, HEADER_LEN, Part, Persist, Record, Rel, SchemaHash, Slice, SpanRef,
    Str, WriteBuffer, Writer, WriterIn, WriterOpts, buffer_id, header, must_err, must_ok, must_some,
    open, open_as, open_verified, read_verified, schema, schema_of, to_bytes,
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
    let bytes = aligned(&to_bytes(&spans, TestHeap));
    let read = must_ok(read_verified::<Spans>(&bytes, buffer_id(&bytes)), "read_verified");
    assert_eq!(read.to_spans_in(shared()), spans);
    assert!(matches!(read_verified::<Spans>(&bytes, key), Err(FormatError::Hash { .. })));
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
struct Leaf {
    value: u64,
    flag: bool,
    pad: [u8; 7],
}

impl Leaf {
    const VALUE: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("value");
    const FLAG: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("flag");
    const PAD: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("pad");
}

const _: () = assert!(
    size_of::<Leaf>() == size_of::<u64>() + size_of::<bool>() + size_of::<[u8; 7]>(),
    "Leaf has padding: order its fields by alignment",
);

impl declared::Declared for Leaf {
    const SCHEMA: SchemaHash = schema_of(&[
        Part::Str("Leaf"),
        Part::U64(1),
        Part::Str("value"),
        Part::U64(usize_to_u64(Self::VALUE)),
        Part::Schema(<u64 as Record>::SCHEMA),
        Part::Str("flag"),
        Part::U64(usize_to_u64(Self::FLAG)),
        Part::Schema(<bool as Record>::SCHEMA),
        Part::Str("pad"),
        Part::U64(usize_to_u64(Self::PAD)),
        Part::Schema(<[u8; 7] as Record>::SCHEMA),
    ]);
    type Layout = Fields<(u64, (bool, ([u8; 7], ())))>;
}

const _: () = assert_declared::<Leaf>();

#[derive(Clone, Copy, Debug)]
#[repr(C)]
struct Root {
    leaf: Rel<Leaf>,
    numbers: Slice<u32>,
    name: Str,
    none: Rel<Leaf>,
    leaves: Slice<Leaf>,
}

impl Root {
    const LEAF: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("leaf");
    const NUMBERS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("numbers");
    const NAME: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("name");
    const NONE: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("none");
    const LEAVES: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("leaves");
}

const _: () = assert!(
    size_of::<Root>() == size_of::<Rel<Leaf>>()
        + size_of::<Slice<u32>>()
        + size_of::<Str>()
        + size_of::<Rel<Leaf>>()
        + size_of::<Slice<Leaf>>(),
    "Root has padding: order its fields by alignment",
);

impl declared::Declared for Root {
    const SCHEMA: SchemaHash = schema_of(&[
        Part::Str("Root"),
        Part::U64(1),
        Part::Str("leaf"),
        Part::U64(usize_to_u64(Self::LEAF)),
        Part::Schema(<Rel<Leaf> as Record>::SCHEMA),
        Part::Str("numbers"),
        Part::U64(usize_to_u64(Self::NUMBERS)),
        Part::Schema(<Slice<u32> as Record>::SCHEMA),
        Part::Str("name"),
        Part::U64(usize_to_u64(Self::NAME)),
        Part::Schema(<Str as Record>::SCHEMA),
        Part::Str("none"),
        Part::U64(usize_to_u64(Self::NONE)),
        Part::Schema(<Rel<Leaf> as Record>::SCHEMA),
        Part::Str("leaves"),
        Part::U64(usize_to_u64(Self::LEAVES)),
        Part::Schema(<Slice<Leaf> as Record>::SCHEMA),
    ]);
    type Layout = Fields<(Rel<Leaf>, (Slice<u32>, (Str, (Rel<Leaf>, (Slice<Leaf>, ())))))>;
}

const _: () = assert_declared::<Root>();

fn written(flag: u8) -> TestBytes {
    written_by(Writer::new(WriterOpts { schema: Root::SCHEMA, alloc: TestHeap, capacity: None }), flag)
}

fn written_by(mut out: Writer<TestHeap>, flag: u8) -> TestBytes {
    let leaf = out.push(&Leaf { value: 7, flag: true, pad: [0; 7] });
    let numbers = out.push_slice(&[1u32, 2, 3]);
    let name = out.push_str("blaze");
    let leaves = out.push_slice(&[
        Leaf { value: 1, flag: false, pad: [0; 7] },
        Leaf { value: 2, flag: true, pad: [0; 7] },
    ]);
    if flag != 1 {
        let at = must_ok(usize::try_from(leaf), "leaf fits in buffer") + Leaf::FLAG;
        out.bytes[at] = flag;
    }
    let at = out.next::<Root>();
    let field = |offset: usize| at + usize_to_u64(offset);
    let root = Root {
        leaf: Rel::between(field(Root::LEAF), leaf),
        numbers: Slice::between(field(Root::NUMBERS), numbers, 3),
        name: Str::between(field(Root::NAME), name, 5),
        none: Rel::NONE,
        leaves: Slice::between(field(Root::LEAVES), leaves, 2),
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
    assert_eq!(written(1).as_slice(), written(1).as_slice());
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

#[derive(Clone, Copy, Debug)]
#[repr(C)]
struct Node {
    leaf: Rel<Counted>,
    more: Slice<Counted>,
}

impl Node {
    const LEAF: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("leaf");
    const MORE: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("more");
}

const _: () = assert!(
    size_of::<Node>() == size_of::<Rel<Counted>>() + size_of::<Slice<Counted>>(),
    "Node has padding: order its fields by alignment",
);

impl declared::Declared for Node {
    const SCHEMA: SchemaHash = schema_of(&[
        Part::Str("Node"),
        Part::U64(1),
        Part::Str("leaf"),
        Part::U64(usize_to_u64(Self::LEAF)),
        Part::Schema(<Rel<Counted> as Record>::SCHEMA),
        Part::Str("more"),
        Part::U64(usize_to_u64(Self::MORE)),
        Part::Schema(<Slice<Counted> as Record>::SCHEMA),
    ]);
    type Layout = Fields<(Rel<Counted>, (Slice<Counted>, ()))>;
}

const _: () = assert_declared::<Node>();

#[derive(Clone, Copy, Debug)]
#[repr(C)]
struct Nodes {
    nodes: Slice<Node>,
}

impl Nodes {
    const NODES: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("nodes");
}

const _: () = assert!(
    size_of::<Nodes>() == size_of::<Slice<Node>>(),
    "Nodes has padding: order its fields by alignment",
);

impl declared::Declared for Nodes {
    const SCHEMA: SchemaHash = schema_of(&[
        Part::Str("Nodes"),
        Part::U64(1),
        Part::Str("nodes"),
        Part::U64(usize_to_u64(Self::NODES)),
        Part::Schema(<Slice<Node> as Record>::SCHEMA),
    ]);
    type Layout = Fields<(Slice<Node>, ())>;
}

const _: () = assert_declared::<Nodes>();

/// `open` checks each record once; after it, following each reference of the buffer once
/// checks each record once more, where each `get` used to check all its target reaches again.
#[test]
fn a_get_after_open_checks_only_what_it_reaches_directly() {
    const NODES: usize = 50;
    let mut out = Writer::new(WriterOpts { schema: Nodes::SCHEMA, alloc: TestHeap, capacity: None });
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
            leaf: Rel::between(node + usize_to_u64(Node::LEAF), leaf),
            more: Slice::between(node + usize_to_u64(Node::MORE), more, 3),
        }
    });
    assert_eq!(out.push_slice(&nodes), at);
    let root_at = out.next::<Nodes>();
    let field = root_at + usize_to_u64(Nodes::NODES);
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
    assert_eq!(again.as_slice(), written(1).as_slice());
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
    let mut magic = written(1);
    magic[0] = b'X';
    assert!(matches!(open::<Root>(&aligned(&magic)), Err(FormatError::Header(_))));
    let mut longer = written(1);
    longer.extend_from_slice(&[0; 16]);
    assert!(matches!(open::<Root>(&aligned(&longer)), Err(FormatError::Header(_))));
    let mut shifted = TestHeap.buffer(bytes.len() + 1);
    shifted.extend_from_slice(&[0]);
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

fn with_root(edit: impl FnOnce(&mut TestBytes, usize)) -> Aligned {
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
    let forward = with_root(|bytes, root| set_i32(bytes, root + Root::LEAF, 8));
    assert!(matches!(open::<Root>(&forward), Err(FormatError::OutOfBounds { .. })));
    let into_header = with_root(|bytes, root| {
        let offset = 8 - must_ok(i32::try_from(root), "test root fits in i32");
        set_i32(bytes, root + Root::LEAF, offset)
    });
    assert!(matches!(open::<Root>(&into_header), Err(FormatError::OutOfBounds { .. })));
    let misaligned = with_root(|bytes, root| {
        let at = root + Root::NUMBERS;
        let offset = i32::from_le_bytes(must_ok(bytes[at..at + 4].try_into(), "four-byte offset"));
        set_i32(bytes, at, offset + 1)
    });
    assert!(matches!(open::<Root>(&misaligned), Err(FormatError::OutOfBounds { .. })));
    let too_long = with_root(|bytes, root| {
        let at = root + Root::NUMBERS + 4;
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
        let at = root + Root::NAME;
        let offset = i32::from_le_bytes(must_ok(bytes[at..at + 4].try_into(), "four-byte offset"));
        let offset = must_ok(isize::try_from(offset), "name offset fits in isize");
        let name = must_some(at.checked_add_signed(offset), "name is inside the test buffer");
        bytes[name] = 0xff;
    });
    let root = must_ok(open::<Root>(&buffer), "open");
    assert!(matches!(root.name.as_str(&buffer), Err(FormatError::Invalid { .. })));
}

#[test]
fn following_into_another_buffer_is_refused() {
    let (a, b) = (aligned(&written(1)), aligned(&written(1)));
    let root = must_ok(open::<Root>(&a), "open");
    assert!(root.numbers.follow(&b).is_err());
    assert!(root.numbers.get(&b).is_empty());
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
    let bytes = aligned(&to_bytes(&spans, TestHeap));
    let read = must_ok(Spans::read(&bytes), "read spans");
    assert_eq!(read.anchor, anchor);
    assert_eq!(read.spans, spans.as_slice());
    assert_eq!(read.get(a), spans.get(a));
    assert_eq!(read.get(b).map(|it| (it.start, it.len)), Some((3, 2)));
    let other = SpanRef { anchor: ContentId::of("blaze v2 test 1", b"fn other"), index: 0 };
    assert_eq!(read.get(other), None);
    assert_eq!(read.to_spans_in(shared()), spans);
    let empty = Spans::new_in(anchor, shared());
    let bytes = aligned(&to_bytes(&empty, TestHeap));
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
