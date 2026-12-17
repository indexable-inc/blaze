//! The [`Document`]: one node per table, array and value, in columns, each with the byte range
//! of its key and of itself in the text.
//!
//! The node columns (an `Soa`) are what a lookup and a walk read: a node's kind, its parent,
//! its first and last child and next sibling (children in the order the text names them), its
//! key as a range of the text or of the arena (a quoted key with escapes is decoded there), its
//! key's and its own byte range, and one word of payload (an integer's or a float's bits, a
//! bool, a decoded string's range in the arena, a datetime's index, a section's body end).

use core::{alloc::Allocator, fmt, ops::Range};

use blaze_own::cap::{CompactString, CompactVec, Soa};
use blaze_own::{AllocFailure, Brand, BrandedAlloc, DropWith, Erased, Int};
use blaze_text::{Dbg, DebugForm, Put, Show, Shown, Writes as _};

/// No node: the end of a chain.
pub(crate) const NONE: u32 = u32::MAX;

/// What a node is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// A table: `[a]`, one made by `[a.b]` or `a.b = 1`, an inline `{ }`, or an element of
    /// an array of tables.
    Table,
    /// `[1, 2]`, or the array `[[a]]` makes.
    Array,
    String,
    Integer,
    Float,
    Bool,
    Datetime,
}

impl Kind {
    pub fn name(self) -> &'static str {
        match self {
            Kind::Table => "a table",
            Kind::Array => "an array",
            Kind::String => "a string",
            Kind::Integer => "an integer",
            Kind::Float => "a float",
            Kind::Bool => "a bool",
            Kind::Datetime => "a datetime",
        }
    }
}

/// How a table or array came to be, which decides what may add to it later (TOML 1.1's
/// rules, as makepad/relax's reader states them).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Origin {
    /// Named only on the way to another: `a` in `[a.b]`. A later `[a]` may define it once.
    Implicit,
    /// Defined by its own header `[a]`; for an array, made by `[[a]]` (and each element too).
    Header,
    /// Made by a dotted key `a.b = 1`: more dotted keys may add to it, a header may not
    /// define it, a header may name it on the way to a sub-table.
    Dotted,
    /// `{ }`: closed once written.
    Inline,
    /// A value, or an array written `[ ]`: closed once written.
    Value,
}

impl Origin {
    fn debug_name(self) -> &'static str {
        match self {
            Self::Implicit => "Implicit",
            Self::Header => "Header",
            Self::Dotted => "Dotted",
            Self::Inline => "Inline",
            Self::Value => "Value",
        }
    }
}

impl fmt::Debug for Origin {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.debug_name())
    }
}

impl DebugForm for Origin {
    fn debug_form(&self, out: &mut dyn Put) {
        out.put_str(self.debug_name());
    }
}

/// Text that is either a range of the source or of the arena.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Text {
    pub(crate) at: u32,
    pub(crate) len: u32,
    pub(crate) arena: bool,
}

impl Text {
    pub(crate) const EMPTY: Text = Text { at: 0, len: 0, arena: false };

    fn resolve<'a>(self, source: &'a str, arena: &'a str) -> &'a str {
        let text = if self.arena { arena } else { source };
        let start = widen(self.at);
        text.get(start..start.saturating_add(widen(self.len))).unwrap_or_default()
    }
}

/// A byte range of the source.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Span {
    pub(crate) start: u32,
    pub(crate) end: u32,
}

impl Span {
    pub(crate) fn range(self) -> Range<usize> {
        widen(self.start)..widen(self.end)
    }
}

pub(crate) fn widen(n: u32) -> usize {
    n.widen_to::<usize>()
}

/// A source offset as stored; the reader has checked the text fits.
pub(crate) fn narrow(n: usize) -> u32 {
    n.truncate_to::<u32>()
}

pub(crate) struct Node {
    pub(crate) kind: Kind,
    pub(crate) origin: Origin,
    pub(crate) parent: u32,
    pub(crate) key: Text,
    pub(crate) key_span: Span,
    pub(crate) span: Span,
    pub(crate) payload: u64,
    pub(crate) first_child: u32,
    pub(crate) last_child: u32,
    pub(crate) child_count: u32,
    pub(crate) next_sibling: u32,
}

pub(crate) struct NodeRef<'a> {
    pub(crate) kind: &'a Kind,
    pub(crate) origin: &'a Origin,
    pub(crate) parent: &'a u32,
    pub(crate) key: &'a Text,
    pub(crate) key_span: &'a Span,
    pub(crate) span: &'a Span,
    pub(crate) payload: &'a u64,
    pub(crate) first_child: &'a u32,
    pub(crate) last_child: &'a u32,
    pub(crate) child_count: &'a u32,
    pub(crate) next_sibling: &'a u32,
}

/// Keep allocator identity invariant across growth and document teardown.
#[blaze::linear]
pub(crate) struct Nodes<'id> {
    rows: Soa<(Kind, Origin, u32, Text, Span, Span, u64, u32, u32, u32, u32)>,
    _brand: Brand<'id>,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<Nodes<'_>>() == 16);

impl<'id> Nodes<'id> {
    pub(crate) fn new(brand: Brand<'id>) -> Self {
        Self { rows: Soa::new(), _brand: brand }
    }

    pub(crate) fn len(&self) -> usize {
        self.rows.len()
    }

    pub(crate) fn try_push<A: Allocator>(&mut self, owner: &BrandedAlloc<'id, A>, node: Node) -> Result<(), AllocFailure> {
        let erased = Erased::new(owner.alloc());
        let Node { kind, origin, parent, key, key_span, span, payload, first_child, last_child, child_count, next_sibling } = node;
        with alloc = erased.handle() {
            self.rows.try_push((kind, origin, parent, key, key_span, span, payload, first_child, last_child, child_count, next_sibling))
                .map_err(|refused| refused.why)
        }
    }

    pub(crate) fn get(&self, index: usize) -> Option<NodeRef<'_>> {
        let (kind, origin, parent, key, key_span, span, payload, first_child, last_child, child_count, next_sibling) = self.rows.get(index)?;
        Some(NodeRef { kind, origin, parent, key, key_span, span, payload, first_child, last_child, child_count, next_sibling })
    }

    fn next_siblings(&self) -> &[u32] {
        self.rows.column::<10>()
    }

    pub(crate) fn origins_mut(&mut self) -> &mut [Origin] {
        self.rows.column_mut::<1>()
    }

    pub(crate) fn spans_mut(&mut self) -> &mut [Span] {
        self.rows.column_mut::<5>()
    }

    pub(crate) fn payloads_mut(&mut self) -> &mut [u64] {
        self.rows.column_mut::<6>()
    }

    pub(crate) fn first_children_mut(&mut self) -> &mut [u32] {
        self.rows.column_mut::<7>()
    }

    pub(crate) fn last_children_mut(&mut self) -> &mut [u32] {
        self.rows.column_mut::<8>()
    }

    pub(crate) fn child_counts_mut(&mut self) -> &mut [u32] {
        self.rows.column_mut::<9>()
    }

    pub(crate) fn next_siblings_mut(&mut self) -> &mut [u32] {
        self.rows.column_mut::<10>()
    }
}

/// A calendar date.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Date {
    pub year: u16,
    pub month: u8,
    pub day: u8,
}

/// A time of day; a fraction past nanoseconds is cut, as TOML allows.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Time {
    pub hour: u8,
    pub minute: u8,
    /// Up to 60, for a leap second.
    pub second: u8,
    pub nanosecond: u32,
}

/// A UTC offset.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Offset {
    /// `Z`.
    Z,
    /// `+05:30` is 330.
    Minutes(i16),
}

/// TOML's four datetime forms: offset date-time (all three), local date-time (no offset),
/// local date, local time.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Datetime {
    pub date: Option<Date>,
    pub time: Option<Time>,
    pub offset: Option<Offset>,
}

/// RFC 3339's form: `1979-05-27T07:32:00.5-07:00`, the fraction without trailing zeros.
impl Show for Datetime {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        if let Some(Date { year, month, day }) = self.date {
            out.int_zeros(year, 4).byte(b'-').int_zeros(month, 2).byte(b'-').int_zeros(day, 2);
            if self.time.is_some() {
                out.byte(b'T');
            }
        }
        if let Some(Time { hour, minute, second, nanosecond }) = self.time {
            out.int_zeros(hour, 2).byte(b':').int_zeros(minute, 2).byte(b':').int_zeros(second, 2);
            if nanosecond > 0 {
                let mut digits = 9;
                let mut n = nanosecond;
                while n % 10 == 0 {
                    n /= 10;
                    digits -= 1;
                }
                out.byte(b'.').int_zeros(n, digits);
            }
        }
        match self.offset {
            None => {}
            Some(Offset::Z) => _ = out.byte(b'Z'),
            Some(Offset::Minutes(m)) => {
                let sign = if m < 0 { b'-' } else { b'+' };
                let m = m.unsigned_abs();
                out.byte(sign).int_zeros(m / 60, 2).byte(b':').int_zeros(m % 60, 2);
            }
        }
    }
}

/// The bridge for `{}` users: the text is [`Show`]'s.
impl fmt::Display for Datetime {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&Shown(self), f)
    }
}

/// A TOML text read: its nodes, the decoded strings, and the datetimes, over the text itself.
///
/// Stores no allocator (`#[blaze::linear]`): release via [`Document::free`] or [`DropWith`] with
/// the matching `&BrandedAlloc<'id, A>`, or parse transiently via [`Document::with_parsed`].
#[blaze::linear]
pub struct Document<'t, 'id> {
    pub(crate) text: &'t str,
    pub(crate) nodes: Nodes<'id>,
    pub(crate) arena: CompactString,
    pub(crate) datetimes: CompactVec<Datetime>,
    /// Keyed nodes in sorted runs, largest first, one run for each set bit of the length.
    pub(crate) index: CompactVec<u32>,
}

impl<'t, 'id> Document<'t, 'id> {
    /// The text read.
    pub fn text(&self) -> &'t str {
        self.text
    }

    /// The root table.
    pub fn root(&self) -> Item<'_, 't, 'id> {
        Item { doc: self, id: 0 }
    }

    /// How many nodes: tables, arrays and values.
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.len() <= 1
    }

    /// Frees the document's node columns, key index, string arena, and datetimes in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            let Document { text: _, nodes, arena, datetimes, index } = self;
            let Nodes { rows, _brand: _ } = nodes;
            rows.free();
            arena.free();
            datetimes.free();
            index.free();
        }
    }

    pub(crate) fn text_of(&self, text: Text) -> &str {
        text.resolve(self.text, self.arena.as_str())
    }

    fn order<'a>(nodes: &'a Nodes<'id>, source: &'a str, arena: &'a str, id: u32) -> Option<(u32, usize, &'a str)> {
        let node = nodes.get(widen(id))?;
        let key = node.key.resolve(source, arena);
        Some((*node.parent, key.len(), key))
    }

    pub(crate) fn sort_new_run(&mut self) -> Option<()> {
        // A binary carry combines only the trailing runs. Each ID participates
        // at most once per size, and document sibling order never changes.
        let end = self.index.len();
        let start = end & end.checked_sub(1)?;
        let nodes = &self.nodes;
        let source = self.text;
        let arena = self.arena.as_str();
        let run = self.index.as_mut_slice().get_mut(start..)?;
        run.sort_unstable_by_key(|&id| Self::order(nodes, source, arena, id));
        Some(())
    }

    /// Share the parser's duplicate index with readers and batches of edits.
    pub(crate) fn child(&self, parent: u32, key: &str) -> Option<u32> {
        let wanted = Some((parent, key.len(), key));
        let ids = self.index.as_slice();
        let mut end = ids.len();
        while end != 0 {
            let start = end & (end - 1);
            let run = ids.get(start..end)?;
            let slot = run.binary_search_by_key(&wanted, |&id| Self::order(&self.nodes, self.text, self.arena.as_str(), id));
            if let Ok(i) = slot {
                return run.get(i).copied();
            }
            end = start;
        }
        None
    }
}

impl<'a, 't, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for Document<'t, 'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// One node of a [`Document`], to read.
#[derive(Clone, Copy)]
pub struct Item<'d, 't, 'id> {
    pub(crate) doc: &'d Document<'t, 'id>,
    pub(crate) id: u32,
}

impl<'d, 't, 'id> Item<'d, 't, 'id> {
    // Only the parser creates nodes. A published document always has row zero,
    // and links only name rows already pushed. Keep the infallible view total
    // with the representation of an empty document's root.
    #[inline]
    fn row(&self) -> NodeRef<'d> {
        const EMPTY_ROOT: NodeRef<'static> = NodeRef {
            kind: &Kind::Table,
            origin: &Origin::Header,
            parent: &NONE,
            key: &Text::EMPTY,
            key_span: &Span { start: 0, end: 0 },
            span: &Span { start: 0, end: 0 },
            payload: &0,
            first_child: &NONE,
            last_child: &NONE,
            child_count: &0,
            next_sibling: &NONE,
        };
        self.doc.nodes.get(widen(self.id)).unwrap_or(EMPTY_ROOT)
    }

    pub fn kind(&self) -> Kind {
        *self.row().kind
    }

    pub fn origin(&self) -> Origin {
        *self.row().origin
    }

    /// The key it is under, decoded; empty for the root and an array's element.
    pub fn key(&self) -> &'d str {
        self.doc.text_of(*self.row().key)
    }

    /// The byte range of its key as written (for a header, the header's last key); empty for
    /// the root and an array's element.
    pub fn key_span(&self) -> Range<usize> {
        self.row().key_span.range()
    }

    /// Its byte range: a value's text; a header table's `[a.b]` or `[[a.b]]`; an inline
    /// table's or an array's brackets and all; for a table named only by keys, its first key.
    pub fn span(&self) -> Range<usize> {
        self.row().span.range()
    }

    /// The 1-based line and column of its start.
    pub fn line_col(&self) -> (usize, usize) {
        crate::line_col(self.doc.text, self.span().start)
    }

    pub(crate) fn payload(&self) -> u64 {
        *self.row().payload
    }

    pub fn parent(&self) -> Option<Item<'d, 't, 'id>> {
        let parent = *self.row().parent;
        (parent != NONE).then_some(Item { doc: self.doc, id: parent })
    }

    pub fn as_str(&self) -> Option<&'d str> {
        (self.kind() == Kind::String).then(|| self.string_payload())
    }

    pub(crate) fn string_payload(&self) -> &'d str {
        let p = self.payload();
        self.doc.text_of(Text { at: high(p), len: low(p), arena: true })
    }

    pub fn as_integer(&self) -> Option<i64> {
        (self.kind() == Kind::Integer).then(|| self.integer_payload())
    }

    pub(crate) fn integer_payload(&self) -> i64 {
        i64::from_ne_bytes(self.payload().to_ne_bytes())
    }

    pub fn as_float(&self) -> Option<f64> {
        (self.kind() == Kind::Float).then(|| f64::from_bits(self.payload()))
    }

    pub fn as_bool(&self) -> Option<bool> {
        (self.kind() == Kind::Bool).then(|| self.payload() != 0)
    }

    pub fn as_datetime(&self) -> Option<&'d Datetime> {
        match self.kind() {
            Kind::Datetime => match usize::try_from(self.payload()) {
                Ok(index) => self.doc.datetimes.get(index),
                Err(_) => None,
            },
            Kind::Table | Kind::Array | Kind::Integer | Kind::Float | Kind::String | Kind::Bool => None,
        }
    }

    pub fn is_table(&self) -> bool {
        self.kind() == Kind::Table
    }

    pub fn is_array(&self) -> bool {
        self.kind() == Kind::Array
    }

    /// The entry `key` of a table.
    pub fn get(&self, key: &str) -> Option<Item<'d, 't, 'id>> {
        match self.kind() {
            Kind::Table => self.doc.child(self.id, key).map(|id| Item { doc: self.doc, id }),
            Kind::Datetime | Kind::Array | Kind::Integer | Kind::Float | Kind::String | Kind::Bool => None,
        }
    }

    /// A table's entries or an array's elements, in the order the text names them.
    pub fn children(&self) -> Children<'d, 't, 'id> {
        Children { doc: self.doc, at: *self.row().first_child }
    }

    /// How many entries or elements.
    pub fn len(&self) -> usize {
        widen(*self.row().child_count)
    }

    pub fn is_empty(&self) -> bool {
        *self.row().first_child == NONE
    }

    /// The element `index` of an array.
    pub fn at(&self, index: usize) -> Option<Item<'d, 't, 'id>> {
        match self.kind() {
            Kind::Array if index >= self.len() => None,
            Kind::Array if index + 1 == self.len() => {
                Some(Item { doc: self.doc, id: *self.row().last_child })
            }
            Kind::Array => self.children().nth(index),
            Kind::Datetime | Kind::Table | Kind::Integer | Kind::Float | Kind::String | Kind::Bool => None,
        }
    }
}

/// `Item(table "key" at 3..9)`: its own debug form, in place of reflection's reading of the
/// document it points into.
impl DebugForm for Item<'_, '_, '_> {
    fn debug_form(&self, out: &mut dyn Put) {
        out.str("Item(").str(self.kind().name()).byte(b' ').debug(self.key()).str(" at ").debug(&self.span()).byte(b')');
    }
}

/// The bridge for `{:?}` users (`assert_eq!`, `unwrap`): the debug form above.
impl fmt::Debug for Item<'_, '_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&Shown(Dbg(self)), f)
    }
}

/// The children of an [`Item`].
pub struct Children<'d, 't, 'id> {
    doc: &'d Document<'t, 'id>,
    at: u32,
}

impl<'d, 't, 'id> Iterator for Children<'d, 't, 'id> {
    type Item = Item<'d, 't, 'id>;

    fn next(&mut self) -> Option<Item<'d, 't, 'id>> {
        if self.at == NONE {
            return None;
        }
        let item = Item { doc: self.doc, id: self.at };
        self.at = *self.doc.nodes.next_siblings().get(widen(self.at))?;
        Some(item)
    }
}

pub(crate) fn pack(at: u32, len: u32) -> u64 {
    (u64::from(at) << 32) | u64::from(len)
}

pub(crate) fn high(p: u64) -> u32 {
    (p >> 32).truncate_to::<u32>()
}

pub(crate) fn low(p: u64) -> u32 {
    p.truncate_to::<u32>()
}
