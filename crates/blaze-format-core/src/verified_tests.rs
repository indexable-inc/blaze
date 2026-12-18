//! Tests of [`crate::Verified`] and of narrow offsets, on blaze-sim.
//!
//! The oracle of the fuzz is a reader of its own (`reference`), written from the format's
//! rules byte by byte and sharing no code with the checks it judges: `open` must refuse every
//! buffer that reader refuses, and every unchecked read of a buffer `open` accepts must equal
//! what that reader decodes. Each control plants a bug in `open`'s walk ([`crate::planted`]) and
//! is seen to be caught; the unchecked reads run only once the reference has accepted the
//! buffer, so a planted run never reads past what it may (the tests stay Miri-clean).

use std::borrow::ToOwned;
use std::format;
use std::string::String;
use std::vec::Vec;

use blaze_own::{Alloc, Erased, cap::Vec as CapVec};
use blaze_sim::{Broke, Config, Tape};
use core::mem::{align_of, size_of};

use crate::declared::{ByteEnum, Declared, Fields, FromByte, Layout, Reflected, Verdict, assert_declared};
use crate::planted::{self, Plant};
use crate::test_writer::TestHeap;
use crate::{
    ColumnError, FormatError, HEADER_LEN, Offset, Part, Record, Rel, SchemaHash, Slice,
    Text, Unfit, Verified, WordTable, Writer, WriterOpts, bytes_of_slice, must_ok, must_some, open,
    schema, schema_of,
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
enum Kind {
    A = 0,
    B = 1,
    C = 5,
}

impl FromByte for Kind {
    const WHAT: &'static str = "a byte that is no Kind";
    fn from_byte(byte: u8) -> Option<Kind> {
        match byte {
            0 => Some(Kind::A),
            1 => Some(Kind::B),
            5 => Some(Kind::C),
            _ => None,
        }
    }
}

impl Declared for Kind {
    const SCHEMA: SchemaHash = schema("verified_tests Kind 1");
    type Layout = ByteEnum;
}

#[derive(Clone, Copy, PartialEq, Debug)]
#[repr(C)]
struct Leaf {
    value: u32,
    flag: bool,
    kind: Kind,
    pad: [u8; 2],
}

impl Leaf {
    const VALUE: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("value");
    const FLAG: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("flag");
    const KIND: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("kind");
    const PAD: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("pad");
}

const _: () = assert!(
    size_of::<Leaf>() == size_of::<u32>()
        + size_of::<bool>()
        + size_of::<Kind>()
        + size_of::<[u8; 2]>(),
    "Leaf has padding: order its fields by alignment",
);

impl Declared for Leaf {
    const SCHEMA: SchemaHash = schema_of(&[
        Part::Str("Leaf"),
        Part::U64(1),
        Part::Str("value"),
        Part::U64(crate::wire_size(Self::VALUE)),
        Part::Schema(<u32 as Record>::SCHEMA),
        Part::Str("flag"),
        Part::U64(crate::wire_size(Self::FLAG)),
        Part::Schema(<bool as Record>::SCHEMA),
        Part::Str("kind"),
        Part::U64(crate::wire_size(Self::KIND)),
        Part::Schema(<Kind as Record>::SCHEMA),
        Part::Str("pad"),
        Part::U64(crate::wire_size(Self::PAD)),
        Part::Schema(<[u8; 2] as Record>::SCHEMA),
    ]);
    type Layout = Fields<(u32, (bool, (Kind, ([u8; 2], ()))))>;
}

const _: () = assert_declared::<Leaf>();

/// Every kind of reference, wide and narrow, each with what it points at written just
/// before the node, so the narrow ones fit.
#[derive(Clone, Copy, PartialEq, Debug)]
#[repr(C)]
struct Node {
    words: Slice<u32>,
    leaves: Slice<Leaf>,
    name: Text,
    leaf: Rel<Leaf>,
    short: Slice<Leaf, i16>,
    near: Rel<Leaf, i16>,
    tiny: Slice<u32, i8>,
    small: Text<i8>,
    pad: [u8; 2],
}

impl Node {
    const WORDS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("words");
    const LEAVES: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("leaves");
    const NAME: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("name");
    const LEAF: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("leaf");
    const SHORT: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("short");
    const NEAR: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("near");
    const TINY: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("tiny");
    const SMALL: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("small");
    const PAD: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("pad");
}

const _: () = assert!(
    size_of::<Node>() == size_of::<Slice<u32>>()
        + size_of::<Slice<Leaf>>()
        + size_of::<Text>()
        + size_of::<Rel<Leaf>>()
        + size_of::<Slice<Leaf, i16>>()
        + size_of::<Rel<Leaf, i16>>()
        + size_of::<Slice<u32, i8>>()
        + size_of::<Text<i8>>()
        + size_of::<[u8; 2]>(),
    "Node has padding: order its fields by alignment",
);

impl Declared for Node {
    const SCHEMA: SchemaHash = schema_of(&[
        Part::Str("Node"),
        Part::U64(1),
        Part::Str("words"),
        Part::U64(crate::wire_size(Self::WORDS)),
        Part::Schema(<Slice<u32> as Record>::SCHEMA),
        Part::Str("leaves"),
        Part::U64(crate::wire_size(Self::LEAVES)),
        Part::Schema(<Slice<Leaf> as Record>::SCHEMA),
        Part::Str("name"),
        Part::U64(crate::wire_size(Self::NAME)),
        Part::Schema(<Text as Record>::SCHEMA),
        Part::Str("leaf"),
        Part::U64(crate::wire_size(Self::LEAF)),
        Part::Schema(<Rel<Leaf> as Record>::SCHEMA),
        Part::Str("short"),
        Part::U64(crate::wire_size(Self::SHORT)),
        Part::Schema(<Slice<Leaf, i16> as Record>::SCHEMA),
        Part::Str("near"),
        Part::U64(crate::wire_size(Self::NEAR)),
        Part::Schema(<Rel<Leaf, i16> as Record>::SCHEMA),
        Part::Str("tiny"),
        Part::U64(crate::wire_size(Self::TINY)),
        Part::Schema(<Slice<u32, i8> as Record>::SCHEMA),
        Part::Str("small"),
        Part::U64(crate::wire_size(Self::SMALL)),
        Part::Schema(<Text<i8> as Record>::SCHEMA),
        Part::Str("pad"),
        Part::U64(crate::wire_size(Self::PAD)),
        Part::Schema(<[u8; 2] as Record>::SCHEMA),
    ]);
    type Layout = Fields<(
        Slice<u32>,
        (Slice<Leaf>, (Text, (Rel<Leaf>, (
            Slice<Leaf, i16>,
            (Rel<Leaf, i16>, (Slice<u32, i8>, (Text<i8>, ([u8; 2], ())))),
        )))),
    )>;
}

const _: () = assert_declared::<Node>();

#[derive(Clone, Copy, PartialEq, Debug)]
#[repr(C)]
struct Root {
    nodes: Slice<Rel<Node>>,
    first: Rel<Node>,
    title: Text,
}

impl Root {
    const NODES: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("nodes");
    const FIRST: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("first");
    const TITLE: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("title");
}

const _: () = assert!(
    size_of::<Root>() == size_of::<Slice<Rel<Node>>>()
        + size_of::<Rel<Node>>()
        + size_of::<Text>(),
    "Root has padding: order its fields by alignment",
);

impl Declared for Root {
    const SCHEMA: SchemaHash = schema_of(&[
        Part::Str("Root"),
        Part::U64(1),
        Part::Str("nodes"),
        Part::U64(crate::wire_size(Self::NODES)),
        Part::Schema(<Slice<Rel<Node>> as Record>::SCHEMA),
        Part::Str("first"),
        Part::U64(crate::wire_size(Self::FIRST)),
        Part::Schema(<Rel<Node> as Record>::SCHEMA),
        Part::Str("title"),
        Part::U64(crate::wire_size(Self::TITLE)),
        Part::Schema(<Text as Record>::SCHEMA),
    ]);
    type Layout = Fields<(Slice<Rel<Node>>, (Rel<Node>, (Text, ())))>;
}

const _: () = assert_declared::<Root>();

/// A value as the tests know it, whoever read it.
#[derive(Clone, PartialEq, Debug)]
struct LeafModel {
    value: u32,
    flag: bool,
    kind: Kind,
}

#[derive(Clone, PartialEq, Debug)]
struct NodeModel {
    words: Vec<u32>,
    leaves: Vec<LeafModel>,
    name: String,
    leaf: Option<LeafModel>,
    short: Vec<LeafModel>,
    near: Option<LeafModel>,
    tiny: Vec<u32>,
    small: String,
}

#[derive(Clone, PartialEq, Debug)]
struct RootModel {
    nodes: Vec<Option<NodeModel>>,
    first: Option<NodeModel>,
    title: String,
}

fn draw_leaf(tape: &Tape) -> LeafModel {
    LeafModel {
        value: tape.int("value"),
        flag: tape.coin("flag"),
        kind: *tape.one_of(&[Kind::A, Kind::B, Kind::C], "kind"),
    }
}

const TEXT: &str = "az\u{e9}\u{20ac}\u{1f600}";

fn draw_node(tape: &Tape) -> NodeModel {
    NodeModel {
        words: tape.vec(0..=8, "words", |tape| tape.int("word")),
        leaves: tape.vec(0..=4, "leaves", draw_leaf),
        name: tape.text_from(TEXT, 0..=12, "name"),
        leaf: tape.coin("has leaf").then(|| draw_leaf(tape)),
        short: tape.vec(0..=3, "short", draw_leaf),
        near: tape.coin("has near").then(|| draw_leaf(tape)),
        tiny: tape.vec(0..=6, "tiny", |tape| tape.int("tiny word")),
        small: tape.text_from(TEXT, 0..=6, "small"),
    }
}

fn draw_root(tape: &Tape) -> RootModel {
    let nodes: Vec<Option<NodeModel>> = tape.vec(0..=3, "nodes", |tape| Some(draw_node(tape)));
    let first = match nodes.first() {
        Some(node) if tape.coin("has first") => node.clone(),
        Some(_) | None => None,
    };
    RootModel { nodes, first, title: tape.text_from(TEXT, 0..=8, "title") }
}

/// Where a buffer's references are, for the fuzz to aim at: each an integer `width` bytes long.
#[derive(Default)]
struct Aims {
    words: Vec<(u64, usize)>,
}

type Out = Writer<TestHeap>;

/// A writer of `schema` on the test's heap.
fn out_of(schema: SchemaHash) -> Out {
    Writer::new(WriterOpts { schema, alloc: TestHeap, capacity: None })
}

fn leaf_of(model: &LeafModel) -> Leaf {
    Leaf { value: model.value, flag: model.flag, kind: model.kind, pad: [0; 2] }
}

fn push_leaves(out: &mut Out, leaves: &[LeafModel]) -> u64 {
    let leaves: Vec<Leaf> = leaves.iter().map(leaf_of).collect();
    out.push_slice(&leaves)
}

/// Aims at a reference's words: its offset, and its length after it when it is a slice.
fn aim<O: Offset>(aims: &mut Aims, field_at: u64, slice: bool) {
    aims.words.push((field_at, size_of::<O>()));
    if slice {
        aims.words.push((field_at + crate::wire_size(size_of::<O>()), size_of::<O>()));
    }
}

fn write_node(out: &mut Out, aims: &mut Aims, node: &NodeModel) -> u64 {
    let words = out.push_slice(&node.words);
    let leaves = push_leaves(out, &node.leaves);
    let name = out.push_str(&node.name);
    let leaf = node.leaf.as_ref().map(|leaf| out.push(&leaf_of(leaf)));
    let short = push_leaves(out, &node.short);
    let near = node.near.as_ref().map(|leaf| out.push(&leaf_of(leaf)));
    let tiny = out.push_slice(&node.tiny);
    let small = out.push_str(&node.small);
    let at = out.next::<Node>();
    let field = |offset: usize| at + crate::wire_size(offset);
    fn rel_to<O: Offset>(field_at: u64, target: Option<u64>) -> Result<Rel<Leaf, O>, Unfit> {
        match target {
            Some(target) => Rel::between_as(field_at, target),
            None => Ok(Rel::NONE),
        }
    }
    let rel = |offset: usize, target: Option<u64>| rel_to::<i32>(field(offset), target);
    let fit = "a test node's references are written to fit";
    let record = Node {
        words: must_ok(Slice::between_as(field(Node::WORDS), words, node.words.len()), fit),
        leaves: must_ok(Slice::between_as(field(Node::LEAVES), leaves, node.leaves.len()), fit),
        name: must_ok(Text::between_as(field(Node::NAME), name, node.name.len()), fit),
        leaf: must_ok(rel(Node::LEAF, leaf), fit),
        short: must_ok(Slice::between_as(field(Node::SHORT), short, node.short.len()), fit),
        near: must_ok(rel_to::<i16>(field(Node::NEAR), near), fit),
        tiny: must_ok(Slice::between_as(field(Node::TINY), tiny, node.tiny.len()), fit),
        small: must_ok(Text::between_as(field(Node::SMALL), small, node.small.len()), fit),
        pad: [0; 2],
    };
    aim::<i32>(aims, field(Node::WORDS), true);
    aim::<i32>(aims, field(Node::LEAVES), true);
    aim::<i32>(aims, field(Node::NAME), true);
    aim::<i32>(aims, field(Node::LEAF), false);
    aim::<i16>(aims, field(Node::SHORT), true);
    aim::<i16>(aims, field(Node::NEAR), false);
    aim::<i8>(aims, field(Node::TINY), true);
    aim::<i8>(aims, field(Node::SMALL), true);
    let written = out.push(&record);
    assert_eq!(written, at);
    at
}

/// `model` as a buffer, and where its references are.
fn write(model: &RootModel) -> (Aligned, Aims) {
    let mut out = out_of(<Root as Record>::SCHEMA);
    let mut aims = Aims::default();
    let nodes: Vec<Option<u64>> = model
        .nodes
        .iter()
        .map(|node| node.as_ref().map(|node| write_node(&mut out, &mut aims, node)))
        .collect();
    let rels_at = out.next::<Rel<Node>>();
    let fit = "a test root's references are written to fit";
    let rels: Vec<Rel<Node>> = nodes
        .iter()
        .enumerate()
        .map(|(index, node)| {
            let field_at = rels_at + crate::wire_size(index * size_of::<Rel<Node>>());
            aims.words.push((field_at, 4));
            match node {
                Some(node) => must_ok(Rel::between_as(field_at, *node), fit),
                None => Rel::NONE,
            }
        })
        .collect();
    let rels_written = out.push_slice(&rels);
    assert!(rels.is_empty() || rels_written == rels_at);
    let title = out.push_str(&model.title);
    let at = out.next::<Root>();
    let field = |offset: usize| at + crate::wire_size(offset);
    let first = match model.first {
        Some(_) => {
            let target = must_some(nodes.first().copied().flatten(), "first node must exist");
            must_ok(Rel::between_as(field(Root::FIRST), target), fit)
        }
        None => Rel::NONE,
    };
    let root = Root {
        nodes: must_ok(Slice::between_as(field(Root::NODES), rels_at, rels.len()), fit),
        first,
        title: must_ok(Text::between_as(field(Root::TITLE), title, model.title.len()), fit),
    };
    aim::<i32>(&mut aims, field(Root::NODES), true);
    aim::<i32>(&mut aims, field(Root::FIRST), false);
    aim::<i32>(&mut aims, field(Root::TITLE), true);
    out.push(&root);
    let bytes = out.finish(at);
    (Aligned::of(bytes.as_slice()), aims)
}

/// Bytes at an address aligned to 16, as a buffer is, that a test may change.
struct Aligned {
    words: Vec<u128>,
    len: usize,
}

impl Aligned {
    fn of(bytes: &[u8]) -> Aligned {
        let words = bytes
            .chunks(16)
            .map(|chunk| {
                let mut word = [0; 16];
                word[..chunk.len()].copy_from_slice(chunk);
                u128::from_le_bytes(word)
            })
            .collect();
        Aligned { words, len: bytes.len() }
    }

    fn bytes(&self) -> &[u8] {
        &bytes_of_slice(&self.words)[..self.len]
    }

    fn set(&mut self, at: usize, byte: u8) {
        let mut word = self.words[at / 16].to_le_bytes();
        word[at % 16] = byte;
        self.words[at / 16] = u128::from_le_bytes(word);
    }

    /// Writes `value`'s low `width` bytes at `at`, little-endian.
    fn set_int(&mut self, at: usize, width: usize, value: i64) {
        for (index, byte) in value.to_le_bytes().iter().take(width).enumerate() {
            if at + index < self.len {
                self.set(at + index, *byte);
            }
        }
    }
}

#[test]
fn a_zero_sized_root_still_needs_a_position_inside_the_buffer() {
    type Empty = [u64; 0];
    let mut out = out_of(Empty::SCHEMA);
    let at = out.push(&[0u64; 0]);
    let mut buffer = Aligned::of(out.finish(at).as_slice());
    let end = must_ok(i64::try_from(buffer.len), "small test buffer");
    const ROOT: usize =
        Reflected::<crate::Header>::checked_offset::<{ Reflected::<crate::Header>::COUNT }>("root");
    buffer.set_int(ROOT, 8, end);
    let end = crate::wire_size(buffer.len);
    let error = FormatError::OutOfBounds { at: end };
    assert_eq!(crate::header(buffer.bytes()).err(), Some(error.clone()));
    assert_eq!(crate::record_at::<Empty>(buffer.bytes(), end).err(), Some(error));
}

#[test]
fn field_offset_overflow_is_an_error() {
    let bytes = [0u8; 2];
    assert!(crate::check_field::<u8>(&bytes[1..], usize::MAX, &bytes).is_err());
}

#[test]
#[should_panic(expected = "too few values for column")]
fn a_short_iterator_cannot_publish_an_oversized_column() {
    let mut out = out_of(Slice::<u32>::SCHEMA);
    crate::Placed::push_each(&mut out, 2, core::iter::once(1u32));
}

#[test]
fn a_zero_sized_slice_checks_and_follows_at_maximum_count() {
    type EmptyRows = Slice<[bool; 0]>;
    let mut out = out_of(EmptyRows::SCHEMA);
    let at = out.next::<EmptyRows>();
    let count = must_ok(usize::try_from(u32::MAX), "at least 32-bit target");
    out.push(&EmptyRows::between(at, at, count));
    let buffer = Aligned::of(out.finish(at).as_slice());
    let opened = open::<EmptyRows>(buffer.bytes());
    if isize::try_from(count).is_err() {
        assert_eq!(opened.err(), Some(FormatError::OutOfBounds { at }));
    } else {
        let rows = must_ok(opened, "zero-sized elements occupy no bytes");
        let items = rows.items();
        assert_eq!(items.len(), count);
        assert_eq!(items.as_slice().len(), count);
        let last = must_some(items.get(count - 1), "last zero-sized item");
        assert_eq!(Verified::at(last), Verified::at(rows));
        assert!(items.get(count).is_none());
        assert_eq!(must_ok(rows.follow(buffer.bytes()), "shallow slice").len(), count);
    }
}

#[test]
fn distinct_overlapping_slices_share_one_visit_budget() {
    let mut out = out_of(Slice::<Slice<bool>>::SCHEMA);
    let flags = out.push_slice(&[true; 640]);
    let slices = out.next::<Slice<bool>>();
    for index in 0..256u64 {
        let at = out.next::<Slice<bool>>();
        out.push(&Slice::<bool>::between(at, flags + index, 384));
    }
    let at = out.next::<Slice<Slice<bool>>>();
    out.push(&Slice::<Slice<bool>>::between(at, slices, 256));
    let buffer = Aligned::of(out.finish(at).as_slice());
    // The root charges 256 visits. Exactly 170 of the distinct slices fit after that.
    let bytes = buffer.bytes();
    let expected = Some(FormatError::Invalid {
        at: slices + 170 * crate::wire_size(size_of::<Slice<bool>>()),
        what: "record reference graph exceeds check budget",
    });
    let _scope = must_ok(crate::check_ctx::enter(bytes, at), "outer walk");
    assert_eq!(open::<Slice<Slice<bool>>>(bytes).err(), expected);
    // Keeping this exhausted walk alive must not exhaust another worker's budget.
    #[cfg(target_thread_local)]
    std::thread::scope(|scope| {
        scope.spawn(|| assert_eq!(open::<Slice<Slice<bool>>>(bytes).err(), expected));
    });
}

#[test]
fn shifted_text_windows_share_validation_and_forget_it_after_open() {
    let mut out = out_of(Slice::<Text>::SCHEMA);
    let payload = "a€".repeat(16_384);
    let start = out.push_str(&payload);
    let texts = out.next::<Text>();
    let width = payload.len() - 4 * 4095;
    for index in 0..4096u64 {
        let at = out.next::<Text>();
        out.push(&Text::between(at, start + 4 * index, width));
    }
    let at = out.next::<Slice<Text>>();
    out.push(&Slice::<Text>::between(at, texts, 4096));
    let mut buffer = Aligned::of(out.finish(at).as_slice());
    let root = must_ok(open::<Slice<Text>>(buffer.bytes()), "overlapping UTF-8 windows");
    assert_eq!(root.items().len(), 4096);
    // Reuse the allocation. The last byte belongs only to the final window.
    buffer.set(must_ok(usize::try_from(start), "test buffer offset") + payload.len() - 1, 0xff);
    assert_eq!(
        open::<Slice<Text>>(buffer.bytes()).err(),
        Some(FormatError::Invalid {
            at: start + crate::wire_size(payload.len() - '€'.len_utf8()),
            what: "text that is not UTF-8",
        })
    );
}

#[test]
fn cached_text_still_requires_both_utf8_boundaries() {
    // Validate the euro sign first, then query inside it or across either end.
    let payload = "a€z";
    for (begin, end) in [(2, 4), (1, 3), (0, 3), (2, 5), (0, 5)] {
        let mut out = out_of(Slice::<Text>::SCHEMA);
        let start = out.push_str(payload);
        let texts = out.next::<Text>();
        out.push(&Text::between(texts, start + 1, 3));
        let at = out.next::<Text>();
        let target = start + crate::wire_size(begin);
        out.push(&Text::between(at, target, end - begin));
        let at = out.next::<Slice<Text>>();
        out.push(&Slice::<Text>::between(at, texts, 2));
        let buffer = Aligned::of(out.finish(at).as_slice());
        let expected = payload.get(begin..end).ok_or(FormatError::Invalid {
            at: target,
            what: "text that is not UTF-8",
        }).err();
        let _scope = must_ok(crate::check_ctx::enter(buffer.bytes(), at), "outer walk");
        for _ in 0..2 {
            assert_eq!(open::<Slice<Text>>(buffer.bytes()).err(), expected);
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
struct DagNode {
    left: Rel<DagNode>,
    right: Rel<DagNode>,
    ok: bool,
    pad: [u8; 3],
}

impl DagNode {
    const LEFT: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("left");
    const RIGHT: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("right");
    const OK: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("ok");
}

// Name this recursive schema directly so its hash does not depend on itself.
impl Declared for DagNode {
    const SCHEMA: SchemaHash = schema("verified_tests DagNode 1");
    type Layout = Fields<(Rel<DagNode>, (Rel<DagNode>, (bool, ([u8; 3], ()))))>;
}

#[test]
fn a_long_reference_chain_exhausts_depth_before_the_stack() {
    let mut out = out_of(<DagNode as Record>::SCHEMA);
    let leaf = out.push(&DagNode { left: Rel::NONE, right: Rel::NONE, ok: true, pad: [0; 3] });
    let mut child = leaf;
    for _ in 0..256 {
        let at = out.next::<DagNode>();
        child = out.push(&DagNode {
            left: Rel::between(at, child),
            right: Rel::NONE,
            ok: true,
            pad: [0; 3],
        });
    }
    let buffer = Aligned::of(out.finish(child).as_slice());
    assert!(matches!(
        open::<DagNode>(buffer.bytes()),
        Err(FormatError::Invalid { what: "too many active record checks on one buffer", .. })
    ));
    must_ok(crate::record_at::<DagNode>(buffer.bytes(), leaf), "failed walk released its guards");
}

#[repr(C)]
#[derive(Clone, Copy)]
struct ArrayNode {
    next: [Rel<ArrayNode>; 1],
}

impl Declared for ArrayNode {
    const SCHEMA: SchemaHash = schema("verified_tests ArrayNode 1");
    type Layout = Fields<([Rel<ArrayNode>; 1], ())>;
}

/// Compare the whole walk on success and release partial output on refusal.
fn check_columns<R: Record>(
    bytes: &[u8], buffer: &[u8], alloc: Alloc<'_>, expected: &[WordTable],
) -> Result<(), ColumnError> {
    with alloc = alloc {
        let mut rows = CapVec::<WordTable>::new();
        R::columns(bytes, buffer, &mut |table: WordTable| {
            with alloc = alloc {
                rows.try_push(table).map_err(|refused| ColumnError::Alloc(refused.why))
            }
        })?;
        assert_eq!(rows.as_slice(), expected);
    }
    Ok(())
}

#[test]
fn inline_arrays_do_not_double_reference_depth_in_columns() {
    let mut out = out_of(<ArrayNode as Record>::SCHEMA);
    let mut child = out.push(&ArrayNode { next: [Rel::NONE] });
    for _ in 0..65 {
        let at = out.next::<ArrayNode>();
        child = out.push(&ArrayNode { next: [Rel::between(at, child)] });
    }
    let buffer = Aligned::of(out.finish(child).as_slice());
    let root = must_ok(open::<ArrayNode>(buffer.bytes()), "65 reference edges");
    let bytes = bytes_of_slice(core::slice::from_ref(Verified::get(root)));
    let alloc = blaze_own::testing::heap().alloc();
    assert_eq!(check_columns::<ArrayNode>(bytes, buffer.bytes(), alloc, &[]), Ok(()));
}

fn shared_dag(levels: usize) -> (Aligned, u64) {
    let mut out = out_of(<DagNode as Record>::SCHEMA);
    let leaf = out.push(&DagNode { left: Rel::NONE, right: Rel::NONE, ok: true, pad: [0; 3] });
    let mut child = leaf;
    for _ in 0..levels {
        let at = out.next::<DagNode>();
        child = out.push(&DagNode {
            left: Rel::between(at + crate::wire_size(DagNode::LEFT), child),
            right: Rel::between(at + crate::wire_size(DagNode::RIGHT), child),
            ok: true,
            pad: [0; 3],
        });
    }
    (Aligned::of(out.finish(child).as_slice()), leaf)
}

#[test]
fn sibling_fields_share_one_column_budget() {
    // Each root field visits 2^16 - 1 targets, just under the 65,536 visit limit.
    let (buffer, _) = shared_dag(16);
    let dag = must_ok(open::<DagNode>(buffer.bytes()), "shared children");
    let bytes = bytes_of_slice(core::slice::from_ref(Verified::get(dag)));
    let alloc = blaze_own::testing::heap().alloc();
    assert!(matches!(
        check_columns::<DagNode>(bytes, buffer.bytes(), alloc, &[]),
        Err(ColumnError::Format(FormatError::Invalid {
            what: "record reference graph exceeds column budget", ..
        }))
    ));
}

#[test]
fn shared_dag_targets_are_checked_once_per_open() {
    let (mut buffer, leaf) = shared_dag(60);
    let dag = must_ok(open::<DagNode>(buffer.bytes()), "sixty levels of shared children");
    // Validation can memoize a child. Emission must account for both paths to it.
    let alloc = blaze_own::testing::heap().alloc();
    let bytes = bytes_of_slice(core::slice::from_ref(Verified::get(dag)));
    assert!(matches!(
        check_columns::<DagNode>(bytes, buffer.bytes(), alloc, &[]),
        Err(ColumnError::Format(FormatError::Invalid {
            what: "record reference graph exceeds column budget", ..
        }))
    ));
    let at = leaf + crate::wire_size(DagNode::OK);
    buffer.set(must_ok(usize::try_from(at), "test buffer offset"), 2);
    assert_eq!(
        open::<DagNode>(buffer.bytes()).err(),
        Some(FormatError::Invalid { at, what: "a bool that is neither 0 nor 1" })
    );
}

#[test]
fn column_walk_preserves_aliases_and_reports_allocator_refusal() {
    type Pair = [Slice<u32>; 2];
    let mut out = out_of(Pair::SCHEMA);
    let words = out.push_slice(&[11u32, 22]);
    let at = out.next::<Pair>();
    let root = out.push(&[
        Slice::<u32>::between(at, words, 2),
        Slice::<u32>::between(at + crate::wire_size(size_of::<Slice<u32>>()), words, 2),
    ]);
    let buffer = Aligned::of(out.finish(root).as_slice());
    let pair = must_ok(open::<Pair>(buffer.bytes()), "two aliases of the same words");
    let bytes = bytes_of_slice(core::slice::from_ref(Verified::get(pair)));
    let tiny = blaze_own::Inline::<1>::new();
    let limited = Erased::new(&tiny);
    assert!(matches!(
        check_columns::<Pair>(bytes, buffer.bytes(), limited.handle(), &[]),
        Err(ColumnError::Alloc(blaze_own::AllocFailure::Refused { .. }))
    ));
    let alloc = blaze_own::testing::heap().alloc();
    let expected = WordTable { at: must_ok(usize::try_from(words), "test buffer offset"), rows: 2, stride: 1 };
    assert_eq!(check_columns::<Pair>(bytes, buffer.bytes(), alloc, &[expected, expected]), Ok(()));
}

// The reads through the proof, with no check.

fn leaf_unchecked(leaf: &Verified<Leaf>) -> LeafModel {
    LeafModel {
        value: Verified::get(leaf).value,
        flag: *Verified::get(Verified::<Leaf>::field::<_, { Leaf::FLAG }>(leaf, |r: &Leaf| &r.flag)),
        kind: *Verified::get(Verified::<Leaf>::field::<_, { Leaf::KIND }>(leaf, |r: &Leaf| &r.kind)),
    }
}

fn node_unchecked(node: &Verified<Node>) -> NodeModel {
    NodeModel {
        words: Verified::<Node>::field::<_, { Node::WORDS }>(node, |r: &Node| &r.words)
            .items().as_slice().to_vec(),
        leaves: Verified::<Node>::field::<_, { Node::LEAVES }>(node, |r: &Node| &r.leaves)
            .items().iter().map(leaf_unchecked).collect(),
        name: Verified::<Node>::field::<_, { Node::NAME }>(node, |r: &Node| &r.name)
            .as_str().to_owned(),
        leaf: Verified::<Node>::field::<_, { Node::LEAF }>(node, |r: &Node| &r.leaf)
            .target().map(leaf_unchecked),
        short: Verified::<Node>::field::<_, { Node::SHORT }>(node, |r: &Node| &r.short)
            .items().iter().map(leaf_unchecked).collect(),
        near: Verified::<Node>::field::<_, { Node::NEAR }>(node, |r: &Node| &r.near)
            .target().map(leaf_unchecked),
        tiny: Verified::<Node>::field::<_, { Node::TINY }>(node, |r: &Node| &r.tiny)
            .items().as_slice().to_vec(),
        small: Verified::<Node>::field::<_, { Node::SMALL }>(node, |r: &Node| &r.small)
            .as_str().to_owned(),
    }
}

fn root_unchecked(root: &Verified<Root>) -> RootModel {
    let nodes = Verified::<Root>::field::<_, { Root::NODES }>(root, |r: &Root| &r.nodes).items();
    RootModel {
        nodes: nodes.iter().map(|rel| rel.target().map(node_unchecked)).collect(),
        first: Verified::<Root>::field::<_, { Root::FIRST }>(root, |r: &Root| &r.first)
            .target().map(node_unchecked),
        title: Verified::<Root>::field::<_, { Root::TITLE }>(root, |r: &Root| &r.title)
            .as_str().to_owned(),
    }
}

// The reads of the bytes `open` did not prove: each reference checked as it is followed.

fn leaf_checked(leaf: &Leaf) -> LeafModel {
    LeafModel { value: leaf.value, flag: leaf.flag, kind: leaf.kind }
}

fn node_checked(node: &Node, buffer: &[u8]) -> Result<NodeModel, FormatError> {
    Ok(NodeModel {
        words: node.words.follow(buffer)?.to_vec(),
        leaves: node.leaves.follow(buffer)?.iter().map(leaf_checked).collect(),
        name: node.name.as_str(buffer)?.to_owned(),
        leaf: node.leaf.follow(buffer)?.map(leaf_checked),
        short: node.short.follow(buffer)?.iter().map(leaf_checked).collect(),
        near: node.near.follow(buffer)?.map(leaf_checked),
        tiny: node.tiny.follow(buffer)?.to_vec(),
        small: node.small.as_str(buffer)?.to_owned(),
    })
}

fn root_checked(root: &Root, buffer: &[u8]) -> Result<RootModel, FormatError> {
    let nodes = root
        .nodes
        .follow(buffer)?
        .iter()
        .map(|rel| rel.follow(buffer)?.map(|node| node_checked(node, buffer)).transpose())
        .collect::<Result<_, _>>()?;
    Ok(RootModel {
        nodes,
        first: root.first.follow(buffer)?.map(|node| node_checked(node, buffer)).transpose()?,
        title: root.title.as_str(buffer)?.to_owned(),
    })
}

/// The format's rules, byte by byte, from scratch: the fuzz's oracle.
mod reference {
    use std::format;
    use std::string::String;
    use std::vec::Vec;

    use super::{Kind, LeafModel, NodeModel, RootModel};
    use crate::HEADER_LEN;

    pub(super) struct Reader<'a> {
        pub(super) buffer: &'a [u8],
    }

    type Read<T> = Result<T, String>;

    impl Reader<'_> {
        fn int(&self, at: usize, width: usize) -> Read<u64> {
            let bytes = self.buffer.get(at..at + width).ok_or(format!("{at}+{width}: past the end"))?;
            Ok(bytes.iter().rev().fold(0, |word, byte| word << 8 | u64::from(*byte)))
        }

        fn signed(&self, at: usize, width: usize) -> Read<i64> {
            let word = self.int(at, width)?;
            let shift = 64 - 8 * width;
            Ok(i64::from_le_bytes((word << shift).to_le_bytes()) >> shift)
        }

        /// The `count` items of `size` and `align` a reference at `field` with offset `offset`
        /// reaches: where the first is.
        fn target(&self, field: usize, offset: i64, count: usize, size: usize, align: usize) -> Read<usize> {
            let offset = isize::try_from(offset).map_err(|_| format!("offset {offset} out of range"))?;
            let target = field.checked_add_signed(offset)
                .ok_or_else(|| format!("a reference at {field} offset by {offset} overflows"))?;
            if target < HEADER_LEN {
                return Err(format!("a reference at {field} to {target}, in the header"));
            }
            let end = size
                .checked_mul(count)
                .and_then(|len| len.checked_add(target))
                .ok_or(format!("a reference at {field} of {count} items: too long"))?;
            if end > field {
                return Err(format!("a reference at {field} reaching {end}, past itself"));
            }
            if self.buffer.as_ptr().wrapping_add(target).addr() % align != 0 {
                return Err(format!("a reference at {field} to {target}, misaligned"));
            }
            Ok(target)
        }

        fn rel(&self, field: usize, width: usize, size: usize, align: usize) -> Read<Option<usize>> {
            match self.signed(field, width)? {
                0 => Ok(None),
                offset => self.target(field, offset, 1, size, align).map(Some),
            }
        }

        fn slice(&self, field: usize, width: usize, size: usize, align: usize) -> Read<(usize, usize)> {
            let offset = self.signed(field, width)?;
            let count = usize::try_from(self.int(field + width, width)?)
                .map_err(|_| format!("count at {field} out of range"))?;
            match count {
                0 => Ok((0, 0)),
                count => Ok((self.target(field, offset, count, size, align)?, count)),
            }
        }

        fn word(&self, at: usize) -> Read<u32> {
            u32::try_from(self.int(at, 4)?).map_err(|_| format!("word at {at} out of range"))
        }

        fn text(&self, field: usize, width: usize) -> Read<String> {
            let (at, len) = self.slice(field, width, 1, 1)?;
            let bytes = &self.buffer[at..at + len];
            String::from_utf8(bytes.to_vec()).map_err(|error| format!("text at {at}: {error}"))
        }

        fn words(&self, field: usize, width: usize) -> Read<Vec<u32>> {
            let (at, len) = self.slice(field, width, 4, 4)?;
            (0..len).map(|index| self.word(at + 4 * index)).collect()
        }

        fn leaf(&self, at: usize) -> Read<LeafModel> {
            let flag = match self.int(at + 4, 1)? {
                0 => false,
                1 => true,
                other => return Err(format!("a bool at {} of {other}", at + 4)),
            };
            let kind = match self.int(at + 5, 1)? {
                0 => Kind::A,
                1 => Kind::B,
                5 => Kind::C,
                other => return Err(format!("a Kind at {} of {other}", at + 5)),
            };
            Ok(LeafModel { value: self.word(at)?, flag, kind })
        }

        fn leaves(&self, field: usize, width: usize) -> Read<Vec<LeafModel>> {
            let (at, len) = self.slice(field, width, 8, 4)?;
            (0..len).map(|index| self.leaf(at + 8 * index)).collect()
        }

        fn leaf_rel(&self, field: usize, width: usize) -> Read<Option<LeafModel>> {
            self.rel(field, width, 8, 4)?.map(|at| self.leaf(at)).transpose()
        }

        /// A `Node` at `at`: words 0, leaves 8, name 16, leaf 24, short 28, near 32, tiny 34,
        /// small 36.
        fn node(&self, at: usize) -> Read<NodeModel> {
            Ok(NodeModel {
                words: self.words(at, 4)?,
                leaves: self.leaves(at + 8, 4)?,
                name: self.text(at + 16, 4)?,
                leaf: self.leaf_rel(at + 24, 4)?,
                short: self.leaves(at + 28, 2)?,
                near: self.leaf_rel(at + 32, 2)?,
                tiny: self.words(at + 34, 1)?,
                small: self.text(at + 36, 1)?,
            })
        }

        fn node_rel(&self, field: usize) -> Read<Option<NodeModel>> {
            self.rel(field, 4, 40, 4)?.map(|at| self.node(at)).transpose()
        }

        /// The root the header names: nodes 0, first 8, title 12.
        pub(super) fn root(&self) -> Read<RootModel> {
            let at = usize::try_from(self.int(48, 8)?).map_err(|_| String::from("root offset out of range"))?;
            if at < HEADER_LEN || at.checked_add(20).map_or(true, |end| end > self.buffer.len()) || at % 4 != 0 {
                return Err(format!("a root at {at}"));
            }
            let (nodes, count) = self.slice(at, 4, 4, 4)?;
            Ok(RootModel {
                nodes: (0..count).map(|index| self.node_rel(nodes + 4 * index)).collect::<Read<_>>()?,
                first: self.node_rel(at + 8)?,
                title: self.text(at + 12, 4)?,
            })
        }
    }
}

const _: () = {
    assert!(size_of::<Node>() == 40 && align_of::<Node>() == 4);
    assert!(Node::SHORT == 28 && Node::NEAR == 32);
    assert!(Node::TINY == 34 && Node::SMALL == 36);
    assert!(size_of::<Root>() == 20 && Root::TITLE == 12);
};

#[test]
fn every_read_through_the_proof_is_the_checked_read() {
    blaze_sim::check(Config::cases(300), |tape| {
        let model = draw_root(tape);
        let (buffer, _) = write(&model);
        let buffer = buffer.bytes();
        let root = open::<Root>(buffer).map_err(|error| Broke::Oracle(format!("{error}")))?;
        let unchecked = root_unchecked(root);
        let checked = root_checked(root, buffer).map_err(|error| Broke::Oracle(format!("{error}")))?;
        match (unchecked == checked, checked == model) {
            (true, true) => Ok(()),
            (false, _) => Err(Broke::Oracle(format!(
                "the unchecked read {unchecked:?} is not the checked read {checked:?}"
            ))),
            (true, false) => Err(Broke::Oracle(format!("read {checked:?}, wrote {model:?}"))),
        }
    });
}

/// A valid buffer, changed in a few words: `open` refuses it, or the reference reads it too and
/// every unchecked read is the reference's. Whether `open` accepted it.
fn fuzz(tape: &Tape) -> Result<bool, Broke> {
    let model = draw_root(tape);
    let (mut buffer, aims) = write(&model);
    let changes = tape.int_in(1..=3usize, "changes");
    for _ in 0..changes {
        match aims.words.is_empty() || tape.one_in(4, "anywhere") {
            true => {
                let at = tape.int_in(HEADER_LEN..=buffer.len - 1, "at");
                buffer.set(at, tape.int("byte"));
            }
            false => {
                let &(at, width) = tape.one_of(&aims.words, "aim");
                let value = tape.int_in(-96i64..=96, "value");
                buffer.set_int(must_ok(usize::try_from(at), "test buffer offset"), width, value);
            }
        }
    }
    let buffer = buffer.bytes();
    let Ok(root) = open::<Root>(buffer) else {
        return Ok(false);
    };
    let reference = reference::Reader { buffer }.root().map_err(|why| {
        Broke::Oracle(format!("open accepted a buffer the reference reader refuses: {why}"))
    })?;
    // Only now, the reference having accepted the buffer, are the unchecked reads made.
    let unchecked = root_unchecked(root);
    let checked = root_checked(root, buffer).map_err(|error| {
        Broke::Oracle(format!("open accepted a buffer a checked read refuses: {error}"))
    })?;
    match unchecked == reference && checked == reference {
        true => Ok(true),
        false => Err(Broke::Oracle(format!(
            "an unchecked read {unchecked:?} or a checked one {checked:?} is not the reference's {reference:?}"
        ))),
    }
}

/// The refinement: `Verified::open` refuses every buffer the byte-by-byte reference reader refuses (including out-of-bounds references and invalid UTF-8), and every unchecked read agrees with the reference.
#[test]
fn open_refuses_every_buffer_an_unchecked_read_would_misread() {
    // A fuzz whose changes `open` always refused would read nothing unchecked: the cases it
    // accepted are counted, and some must be.
    let accepted = core::cell::Cell::new(0u32);
    blaze_sim::check(Config::cases(1000), |tape| -> Result<(), Broke> {
        let opened = fuzz(tape)?;
        accepted.set(accepted.get() + u32::from(opened));
        Ok(())
    });
    assert!(accepted.get() >= 50, "open accepted only {} changed buffers", accepted.get());
}

#[test]
fn the_oracle_catches_a_reference_past_its_field() {
    let run = |tape: &Tape, plant: Plant| planted::with(plant, || fuzz(tape)).map(drop);
    blaze_sim::control(Config::cases(1000), Plant::Clean, Plant::Forward, "refuses", run);
}

#[test]
fn the_oracle_catches_text_that_is_not_utf8() {
    let run = |tape: &Tape, plant: Plant| planted::with(plant, || fuzz(tape)).map(drop);
    blaze_sim::control(Config::cases(1000), Plant::Clean, Plant::NotUtf8, "refuses", run);
}

/// Whether a reference `distance` bytes back fits `O`, by `between`, against the range of `O`.
fn fits_back<O: Offset>(distance: u64) -> Result<(), Broke> {
    let field_at = 1 << 40;
    let target_at = field_at - distance;
    let delta = -i64::try_from(distance).map_err(|_| Broke::Oracle(format!("distance {distance} out of range")))?;
    let fits = O::of_distance(delta).is_some();
    let rel = Rel::<u32, O>::between_as(field_at, target_at);
    let slice = Slice::<u32, O>::between_as(field_at, target_at, 1);
    let far = Unfit::Far { field_at, target_at, offset: O::NAME };
    match (fits, rel, slice) {
        (true, Ok(rel), Ok(slice)) if rel.offset.distance() == delta
            && slice.offset == rel.offset =>
        {
            Ok(())
        }
        (false, Err(rel), Err(slice)) if rel == far && slice == far => Ok(()),
        (_, rel, slice) => Err(Broke::Oracle(format!(
            "{distance} bytes back as {}: {rel:?} and {slice:?}",
            O::NAME
        ))),
    }
}

#[test]
fn a_narrow_reference_is_refused_past_its_width() {
    for (o, edge) in [("i8", 128u64), ("i16", 32_768), ("i32", 1 << 31)] {
        for distance in [1, edge - 1, edge, edge + 1, edge * 2] {
            let checked = match o {
                "i8" => fits_back::<i8>(distance),
                "i16" => fits_back::<i16>(distance),
                _ => fits_back::<i32>(distance),
            };
            assert_eq!(checked, Ok(()), "{distance} bytes back as {o}");
        }
    }
    blaze_sim::check(Config::cases(500), |tape| {
        let distance = tape.int_in(1u64..=70_000, "distance");
        fits_back::<i8>(distance)?;
        fits_back::<i16>(distance)?;
        fits_back::<i32>(distance)
    });
    // The length of a narrow slice is refused past its width, and a reference ahead of its
    // field always.
    assert_eq!(Slice::<u8, i8>::between_as(1000, 900, 255).map(|it| it.len), Ok(255));
    assert_eq!(
        Slice::<u8, i8>::between_as(1000, 900, 256),
        Err(Unfit::Long { field_at: 1000, len: 256, offset: "i8" })
    );
    assert_eq!(Slice::<u8, i16>::between_as(1000, 900, 65_535).map(|it| it.len), Ok(65_535));
    assert!(Slice::<u8, i16>::between_as(1000, 900, 65_536).is_err());
    assert_eq!(Rel::<u8, i8>::between_as(100, 100), Err(Unfit::Forward { field_at: 100, target_at: 100 }));
    assert_eq!(Slice::<u8, i8>::between_as(100, 100, 0).map(|it| it.offset), Ok(0));
    assert!(Slice::<u8, i8>::between_as(100, 101, 0).is_err());
}

#[test]
fn an_invalid_text_edge_cannot_be_read_as_empty_text() {
    let mut out = out_of(Text::<i32>::SCHEMA);
    let at = out.next::<Text>();
    assert_eq!(
        Text::<i32>::between_as(at, at + 1, 0),
        Err(Unfit::Forward { field_at: at, target_at: at + 1 })
    );
    out.push(&Text::between(at, at + 1, 0));
    let buffer = Aligned::of(out.finish(at).as_slice());
    assert_eq!(open::<Text>(buffer.bytes()).err(), Some(FormatError::OutOfBounds { at }));
}

#[test]
fn a_narrow_reference_at_its_edge_opens_and_reads() {
    // A `Rel<u32, i8>` exactly 128 bytes back, the farthest an `i8` reaches.
    #[derive(Clone, Copy)]
    #[repr(C)]
    struct Edge {
        word: Rel<u32, i8>,
    }

    impl Edge {
        const WORD: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("word");
    }

    const _: () = assert!(
        size_of::<Edge>() == size_of::<Rel<u32, i8>>(),
        "Edge has padding: order its fields by alignment",
    );

    impl Declared for Edge {
        const SCHEMA: SchemaHash = schema_of(&[
            Part::Str("Edge"),
            Part::U64(1),
            Part::Str("word"),
            Part::U64(crate::wire_size(Self::WORD)),
            Part::Schema(<Rel<u32, i8> as Record>::SCHEMA),
        ]);
        type Layout = Fields<(Rel<u32, i8>, ())>;
    }

    const _: () = assert_declared::<Edge>();
    let mut out = out_of(<Edge as Record>::SCHEMA);
    let word = out.push(&0xfeed_u32);
    out.push_slice(&[0u8; 124]);
    let at = out.next::<Edge>();
    assert_eq!(at - word, 128);
    let root = Edge { word: must_ok(Rel::between_as(at, word), "128 bytes back fits an i8") };
    out.push(&root);
    let buffer = Aligned::of(out.finish(at).as_slice());
    let root = must_ok(open::<Edge>(buffer.bytes()), "a buffer just written");
    let reference = Verified::<Edge>::field::<_, { Edge::WORD }>(root, |r: &Edge| &r.word);
    assert_eq!(reference.target().map(|it| *Verified::get(it)), Some(0xfeed));
    assert_eq!(Rel::<u32, i8>::between_as(at + 1, word), Err(Unfit::Far { field_at: at + 1, target_at: word, offset: "i8" }));
}

#[test]
fn a_narrow_reference_has_a_schema_of_its_own() {
    let wide = schema_of(&[Part::Str("Rel"), Part::Schema(u32::SCHEMA)]);
    assert_eq!(Rel::<u32>::SCHEMA, wide, "the default width keeps the hash it had");
    assert_eq!(
        Slice::<u32>::SCHEMA,
        schema_of(&[Part::Str("Slice"), Part::Schema(u32::SCHEMA)])
    );
    let all = [
        Rel::<u32, i8>::SCHEMA,
        Rel::<u32, i16>::SCHEMA,
        Rel::<u32, i32>::SCHEMA,
        Slice::<u32, i8>::SCHEMA,
        Slice::<u32, i16>::SCHEMA,
        Slice::<u32, i32>::SCHEMA,
        Text::<i8>::SCHEMA,
        Text::<i32>::SCHEMA,
        <Slice<u8> as Record>::SCHEMA,
    ];
    for (index, a) in all.iter().enumerate() {
        assert!(all[index + 1..].iter().all(|b| a != b), "schema {index} repeats");
    }
    assert_eq!((size_of::<Rel<u32, i8>>(), size_of::<Slice<u32, i8>>()), (1, 2));
    assert_eq!((size_of::<Rel<u32, i16>>(), size_of::<Slice<u32, i16>>()), (2, 4));
    assert_eq!((size_of::<Rel<u32>>(), size_of::<Slice<u32>>()), (4, 8));
}

#[test]
fn declared_rejects_packed_and_unsound_nested_fields() {
    #[repr(C, packed)]
    #[derive(Clone, Copy)]
    struct Packed {
        a: u8,
        b: u32,
    }
    impl Declared for Packed {
        const SCHEMA: SchemaHash = schema("verified_tests Packed 1");
        type Layout = Fields<(u8, (u32, ()))>;
    }

    #[repr(C, packed(1))]
    #[derive(Clone, Copy)]
    struct PackedSingle {
        word: u32,
    }
    impl Declared for PackedSingle {
        const SCHEMA: SchemaHash = schema("verified_tests PackedSingle 1");
        type Layout = Fields<(u32, ())>;
    }

    #[repr(C)]
    #[derive(Clone, Copy)]
    struct LyingBool {
        flag: bool,
    }
    impl Declared for LyingBool {
        const SCHEMA: SchemaHash = schema("verified_tests LyingBool 1");
        type Layout = Fields<(u8, ())>;
    }

    #[repr(C)]
    #[derive(Clone, Copy)]
    struct OuterStruct {
        inner: LyingBool,
    }
    impl Declared for OuterStruct {
        const SCHEMA: SchemaHash = schema("verified_tests OuterStruct 1");
        type Layout = Fields<(LyingBool, ())>;
    }

    #[repr(C)]
    #[derive(Clone, Copy)]
    struct OuterArray {
        items: [LyingBool; 2],
    }
    impl Declared for OuterArray {
        const SCHEMA: SchemaHash = schema("verified_tests OuterArray 1");
        type Layout = Fields<([LyingBool; 2], ())>;
    }

    assert_eq!(<<Packed as Declared>::Layout as Layout<Packed>>::VERDICT, Verdict::MisalignedField);
    assert!(!<Packed as Record>::SOUND);
    assert_eq!(
        <<PackedSingle as Declared>::Layout as Layout<PackedSingle>>::VERDICT,
        Verdict::MisalignedField
    );
    assert!(!<PackedSingle as Record>::SOUND);

    assert_eq!(<<LyingBool as Declared>::Layout as Layout<LyingBool>>::VERDICT, Verdict::FieldType);
    assert!(!<LyingBool as Record>::SOUND);
    assert_eq!(
        <<OuterStruct as Declared>::Layout as Layout<OuterStruct>>::VERDICT,
        Verdict::UnsoundField
    );
    assert!(!<OuterStruct as Record>::SOUND);
    assert_eq!(
        <<OuterArray as Declared>::Layout as Layout<OuterArray>>::VERDICT,
        Verdict::UnsoundField
    );
    assert!(!<OuterArray as Record>::SOUND);

    assert_eq!(<<Leaf as Declared>::Layout as Layout<Leaf>>::VERDICT, Verdict::Sound);
    assert!(<Leaf as Record>::SOUND);
    assert_eq!(<<Node as Declared>::Layout as Layout<Node>>::VERDICT, Verdict::Sound);
    assert!(<Node as Record>::SOUND);
    assert_eq!(<<Root as Declared>::Layout as Layout<Root>>::VERDICT, Verdict::Sound);
    assert!(<Root as Record>::SOUND);
    crate::declared::assert_declared::<Leaf>();
    crate::declared::assert_declared::<Node>();
    crate::declared::assert_declared::<Root>();
    assert!(std::panic::catch_unwind(|| Verdict::MisalignedField.assert()).is_err());
    assert!(std::panic::catch_unwind(|| Verdict::UnsoundField.assert()).is_err());
}
