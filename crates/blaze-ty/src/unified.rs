//! Flat, hash-consed types, constants and generic instances. Handles belong to
//! one pool. Local Ty and TyListId leaves additionally require one shared Tys
//! namespace. Use portable nodes and pooled lists for arena-independent data.

use crate::{Ty, TyListId, Tys, guarded::guard, hash, ids::ix};
use blaze_id::{ContentId, ItemKey};
use blaze_int::{Int, len32};
use blaze_own::{Alloc, AllocFailure, Erased, cap::Vec};
use core::alloc::Allocator;
use core::cmp::Ordering;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
#[repr(transparent)]
pub struct InternId(u32);

impl InternId {
    pub const fn from_raw(raw: u32) -> Self { Self(raw) }
    pub const fn raw(self) -> u32 { self.0 }
    pub fn index(self) -> usize { ix(self.0) }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
#[repr(transparent)]
pub struct PoolTyId(InternId);

impl PoolTyId {
    pub const fn from_raw(raw: u32) -> Self { Self(InternId(raw)) }
    pub const fn raw(self) -> u32 { self.0.raw() }
    pub const fn intern_id(self) -> InternId { self.0 }
    pub fn index(self) -> usize { self.0.index() }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
#[repr(transparent)]
pub struct PoolTyListId(InternId);

impl PoolTyListId {
    const fn from_raw(raw: u32) -> Self { Self(InternId(raw)) }
    pub const fn raw(self) -> u32 { self.0.raw() }
    pub const fn intern_id(self) -> InternId { self.0 }
    pub fn index(self) -> usize { self.0.index() }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
#[repr(transparent)]
pub struct ConstValId(InternId);

impl ConstValId {
    pub const fn from_raw(raw: u32) -> Self { Self(InternId(raw)) }
    pub const fn raw(self) -> u32 { self.0.raw() }
    pub const fn intern_id(self) -> InternId { self.0 }
    pub fn index(self) -> usize { self.0.index() }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
#[repr(transparent)]
pub struct ConstListId(InternId);

impl ConstListId {
    pub const fn from_raw(raw: u32) -> Self { Self(InternId(raw)) }
    pub const fn raw(self) -> u32 { self.0.raw() }
    pub const fn intern_id(self) -> InternId { self.0 }
    pub fn index(self) -> usize { self.0.index() }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
#[repr(transparent)]
pub struct MonoKeyId(InternId);

impl MonoKeyId {
    pub const fn from_raw(raw: u32) -> Self { Self(InternId(raw)) }
    pub const fn raw(self) -> u32 { self.0.raw() }
    pub const fn intern_id(self) -> InternId { self.0 }
    pub fn index(self) -> usize { self.0.index() }
}

pub type TyId = PoolTyId;

#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InternTag {
    TyLocal = 1,
    TyPrimitive = 2,
    TyNode = 3,
    TyItem = 4,
    TyListLocal = 5,
    TyList = 6,
    ConstList = 7,
    MonoKey = 8,
    Int = 9,
    Float = 10,
    Bool = 11,
    Bytes = 12,
    Struct = 13,
    Tuple = 14,
    Array = 15,
    FnItem = 16,
    Zst = 17,
}

impl InternTag {
    fn decode(code: u8) -> Result<Self, PoolSnapshotError> {
        match code {
            1 => Ok(Self::TyLocal),
            2 => Ok(Self::TyPrimitive),
            3 => Ok(Self::TyNode),
            4 => Ok(Self::TyItem),
            5 => Ok(Self::TyListLocal),
            6 => Ok(Self::TyList),
            7 => Ok(Self::ConstList),
            8 => Ok(Self::MonoKey),
            9 => Ok(Self::Int),
            10 => Ok(Self::Float),
            11 => Ok(Self::Bool),
            12 => Ok(Self::Bytes),
            13 => Ok(Self::Struct),
            14 => Ok(Self::Tuple),
            15 => Ok(Self::Array),
            16 => Ok(Self::FnItem),
            17 => Ok(Self::Zst),
            _ => Err(PoolSnapshotError::Tag),
        }
    }

    fn code(self) -> u8 {
        match self {
            Self::TyLocal => 1,
            Self::TyPrimitive => 2,
            Self::TyNode => 3,
            Self::TyItem => 4,
            Self::TyListLocal => 5,
            Self::TyList => 6,
            Self::ConstList => 7,
            Self::MonoKey => 8,
            Self::Int => 9,
            Self::Float => 10,
            Self::Bool => 11,
            Self::Bytes => 12,
            Self::Struct => 13,
            Self::Tuple => 14,
            Self::Array => 15,
            Self::FnItem => 16,
            Self::Zst => 17,
        }
    }
}

use InternTag as Tag;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PoolSnapshotError {
    Magic, Version, Bounds, Padding, Digest, Tag, Reference, Order, Value,
}

pub type SnapshotError = PoolSnapshotError;

fn narrow(n: usize) -> u32 {
    let Ok(value) = len32(n) else { panic!("intern pool exceeds u32") };
    value
}

fn read_word(bytes: &[u8], i: usize) -> u32 {
    let p = i * 4;
    u32::from_le_bytes([bytes[p], bytes[p + 1], bytes[p + 2], bytes[p + 3]])
}

/// The same logical sequence in native columns or an unaligned wire image.
#[derive(Clone, Copy, Debug)]
pub enum WordsRef<'a> {
    Native(&'a [u32]),
    Le(&'a [u8]),
}

impl WordsRef<'_> {
    pub fn len(self) -> usize {
        match self {
            Self::Native(w) => w.len(),
            Self::Le(b) => b.len() / 4,
        }
    }

    pub fn is_empty(self) -> bool { self.len() == 0 }

    pub fn get(self, i: usize) -> Option<u32> {
        if i < self.len() { Some(self.at(i)) } else { None }
    }

    fn at(self, i: usize) -> u32 {
        match self {
            Self::Native(w) => w[i],
            Self::Le(b) => read_word(b, i),
        }
    }

    fn range(self, start: usize, end: usize) -> Self {
        match self {
            Self::Native(w) => Self::Native(&w[start..end]),
            Self::Le(b) => Self::Le(&b[start * 4..end * 4]),
        }
    }

    fn compare(self, other: Self) -> Ordering {
        let mut i = 0;
        while i < self.len() && i < other.len() {
            let ord = self.at(i).cmp(&other.at(i));
            if ord != Ordering::Equal { return ord; }
            i += 1;
        }
        self.len().cmp(&other.len())
    }
}

impl PartialEq for WordsRef<'_> {
    fn eq(&self, other: &Self) -> bool {
        // Le is publicly constructible. A partial final word must never
        // disappear from the identity of a MonoKeyRef or PoolTyRef.
        match (*self, *other) {
            (Self::Native(a), Self::Native(b)) => a == b,
            (Self::Le(a), Self::Le(b)) => a == b,
            (Self::Le(bytes), Self::Native(_)) | (Self::Native(_), Self::Le(bytes)) => {
                bytes.len() % 4 == 0 && self.compare(*other) == Ordering::Equal
            }
        }
    }
}
impl Eq for WordsRef<'_> {}

/// A local list needs its originating Tys to resolve its members. A pooled
/// list contains the ordered PoolTyId words directly.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PoolTyList<'a> {
    Local(TyListId),
    Pooled(WordsRef<'a>),
}

impl PoolTyList<'_> {
    /// Number of materialized pool words. Match Local to query the arity in Tys.
    pub fn len(self) -> usize {
        match self {
            Self::Local(_) => 0,
            Self::Pooled(words) => words.len(),
        }
    }

    /// Whether there are no materialized pool words. Local lists always
    /// have their storage in Tys, even when their arity is positive.
    pub fn is_empty(self) -> bool { self.len() == 0 }

    /// Get a materialized PoolTyId word. Resolve Local members via Tys.
    pub fn get(self, i: usize) -> Option<u32> {
        match self {
            Self::Local(_) => None,
            Self::Pooled(words) => words.get(i),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BytesRef<'a> {
    words: WordsRef<'a>,
    len: usize,
}

impl BytesRef<'_> {
    pub fn len(self) -> usize { self.len }
    pub fn is_empty(self) -> bool { self.len == 0 }
    pub fn get(self, i: usize) -> Option<u8> {
        if i >= self.len { return None; }
        Some(self.words.at(i / 4).to_le_bytes()[i % 4])
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PoolTyRef<'a> {
    Local(Ty),
    Primitive(u32),
    Node { kind: u32, children: PoolTyListId, data: WordsRef<'a> },
    Item { item: ItemKey, args: PoolTyListId },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ConstValRef<'a> {
    Int { ty: PoolTyId, bits: u128 },
    Float { ty: PoolTyId, bits: u128 },
    Bool { ty: PoolTyId, value: bool },
    Bytes { ty: PoolTyId, bytes: BytesRef<'a> },
    Struct { ty: PoolTyId, variant: u32, fields: ConstListId },
    Tuple { ty: PoolTyId, elems: ConstListId },
    Array { ty: PoolTyId, elems: ConstListId },
    FnItem { ty: PoolTyId, mono: MonoKeyId },
    Zst { ty: PoolTyId },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MonoKeyRef<'a> {
    pub item: ItemKey,
    pub ty_list: PoolTyListId,
    pub const_list: ConstListId,
    pub arg_order_bits: WordsRef<'a>,
}

#[derive(Clone, Copy)]
enum Items<'a> {
    Native(&'a [ItemKey]),
    Le(&'a [u8]),
}

impl Items<'_> {
    fn len(self) -> usize {
        match self {
            Self::Native(items) => items.len(),
            Self::Le(b) => b.len() / 32,
        }
    }

    fn at(self, i: usize) -> ItemKey {
        match self {
            Self::Native(items) => items[i],
            Self::Le(b) => {
                let mut key = [0; 32];
                key.copy_from_slice(&b[i * 32..i * 32 + 32]);
                ItemKey(ContentId(key))
            }
        }
    }
}

/// Validated snapshot or borrowed mutable-pool columns.
#[derive(Clone, Copy)]
pub struct InternPoolView<'a> {
    items: Items<'a>,
    tags: &'a [u8],
    payloads: WordsRef<'a>,
    extra: WordsRef<'a>,
}

// Inline rows have no extra words. Variable rows carry their own length,
// so looking up any row never scans past intervening inline payloads.
impl Tag {
    fn width(self, tail: WordsRef<'_>) -> Result<usize, SnapshotError> {
        let (base, count) = match self {
            Self::TyLocal | Self::TyPrimitive | Self::TyListLocal | Self::Zst => (0, 0),
            Self::TyItem | Self::Bool | Self::Tuple | Self::Array | Self::FnItem => (2, 0),
            Self::Struct => (3, 0),
            Self::Int | Self::Float => (5, 0),
            Self::TyList | Self::ConstList => (1, ix(tail.get(0).ok_or(SnapshotError::Bounds)?)),
            Self::TyNode => (3, ix(tail.get(2).ok_or(SnapshotError::Bounds)?)),
            Self::MonoKey => (4, ix(tail.get(3).ok_or(SnapshotError::Bounds)?)),
            Self::Bytes => {
                let len = ix(tail.get(1).ok_or(SnapshotError::Bounds)?);
                (2, len / 4 + usize::from(len % 4 != 0))
            }
        };
        count.checked_add(base).ok_or(SnapshotError::Bounds)
    }

    fn inline(self) -> bool {
        matches!(self, Self::TyLocal | Self::TyPrimitive | Self::TyListLocal | Self::Zst)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Class { Ty, TyList, Const, ConstList, Mono }

impl Tag {
    fn class(self) -> Class {
        match self {
            Self::TyLocal | Self::TyPrimitive | Self::TyNode | Self::TyItem => Class::Ty,
            Self::TyList | Self::TyListLocal => Class::TyList,
            Self::ConstList => Class::ConstList,
            Self::MonoKey => Class::Mono,
            Self::Int | Self::Float | Self::Bool | Self::Bytes | Self::Struct |
            Self::Tuple | Self::Array | Self::FnItem | Self::Zst => Class::Const,
        }
    }

    // Indices in the logical row, including the single word of inline rows.
    // Validation, depth computation and renumbering use the same edge schema.
    fn edge(self, i: usize) -> Option<Class> {
        match self {
            Self::TyLocal | Self::TyPrimitive | Self::TyListLocal => None,
            Self::TyList => (i > 0).then_some(Class::Ty),
            Self::ConstList => (i > 0).then_some(Class::Const),
            Self::TyNode | Self::TyItem => (i == 1).then_some(Class::TyList),
            Self::MonoKey => match i {
                1 => Some(Class::TyList),
                2 => Some(Class::ConstList),
                _ => None,
            },
            Self::Struct if i == 2 => Some(Class::ConstList),
            Self::Tuple | Self::Array if i == 1 => Some(Class::ConstList),
            Self::FnItem if i == 1 => Some(Class::Mono),
            Self::Int | Self::Float | Self::Bool | Self::Bytes | Self::Struct |
            Self::Tuple | Self::Array | Self::FnItem | Self::Zst => (i == 0).then_some(Class::Ty),
        }
    }
}


fn wide(w: WordsRef<'_>) -> u128 {
    u128::from(w.at(1)) | (u128::from(w.at(2)) << 32)
        | (u128::from(w.at(3)) << 64) | (u128::from(w.at(4)) << 96)
}

impl<'a> InternPoolView<'a> {
    pub fn len(&self) -> usize { self.tags.len() }
    pub fn is_empty(&self) -> bool { self.tags.is_empty() }
    pub fn item_count(&self) -> usize { self.items.len() }
    pub fn item(&self, i: usize) -> ItemKey {
        assert!(i < self.item_count());
        self.items.at(i)
    }
    pub fn tag(&self, id: InternId) -> Tag {
        let Ok(tag) = Tag::decode(self.tags[id.index()]) else { unreachable!("validated intern tag") };
        tag
    }
    pub fn payload(&self, id: InternId) -> u32 {
        let Some(value) = self.payloads.get(id.index()) else { panic!("intern payload index out of bounds") };
        value
    }
    pub fn extra(&self, i: usize) -> u32 {
        let Some(value) = self.extra.get(i) else { panic!("intern extra index out of bounds") };
        value
    }

    fn row(&self, id: InternId) -> WordsRef<'a> {
        let tag = self.tag(id);
        if tag.inline() { return self.payloads.range(id.index(), id.index() + 1); }
        let p = ix(self.payload(id));
        let tail = self.extra.range(p, self.extra.len());
        let Ok(width) = tag.width(tail) else { unreachable!("validated intern row") };
        tail.range(0, width)
    }

    pub fn ty(&self, id: PoolTyId) -> PoolTyRef<'a> {
        let w = self.row(id.0);
        match self.tag(id.0) {
            Tag::TyLocal => PoolTyRef::Local(Ty(w.at(0))),
            Tag::TyPrimitive => PoolTyRef::Primitive(w.at(0)),
            Tag::TyNode => PoolTyRef::Node {
                kind: w.at(0), children: PoolTyListId::from_raw(w.at(1)), data: w.range(3, w.len()),
            },
            Tag::TyItem => PoolTyRef::Item {
                item: self.item(ix(w.at(0))), args: PoolTyListId::from_raw(w.at(1)),
            },
            Tag::TyListLocal | Tag::TyList | Tag::ConstList | Tag::MonoKey |
            Tag::Int | Tag::Float | Tag::Bool | Tag::Bytes | Tag::Struct |
            Tag::Tuple | Tag::Array | Tag::FnItem | Tag::Zst => panic!("expected pool type"),
        }
    }

    pub fn ty_id_of(&self, id: PoolTyId) -> Option<Ty> {
        if self.tag(id.0) == Tag::TyLocal { Some(Ty(self.payload(id.0))) } else { None }
    }

    pub fn ty_list(&self, id: PoolTyListId) -> PoolTyList<'a> {
        match self.tag(id.0) {
            Tag::TyListLocal => PoolTyList::Local(TyListId(self.payload(id.0))),
            Tag::TyList => {
                let w = self.row(id.0);
                PoolTyList::Pooled(w.range(1, w.len()))
            }
            Tag::TyLocal | Tag::TyPrimitive | Tag::TyNode | Tag::TyItem |
            Tag::ConstList | Tag::MonoKey | Tag::Int | Tag::Float | Tag::Bool |
            Tag::Bytes | Tag::Struct | Tag::Tuple | Tag::Array | Tag::FnItem |
            Tag::Zst => panic!("expected pool type list"),
        }
    }

    pub fn const_list(&self, id: ConstListId) -> WordsRef<'a> {
        assert_eq!(self.tag(id.0), Tag::ConstList);
        let w = self.row(id.0);
        w.range(1, w.len())
    }

    pub fn const_val(&self, id: ConstValId) -> ConstValRef<'a> {
        let w = self.row(id.0);
        let ty = PoolTyId::from_raw(w.at(0));
        match self.tag(id.0) {
            Tag::Int => ConstValRef::Int { ty, bits: wide(w) },
            Tag::Float => ConstValRef::Float { ty, bits: wide(w) },
            Tag::Bool => ConstValRef::Bool { ty, value: w.at(1) != 0 },
            Tag::Bytes => ConstValRef::Bytes {
                ty, bytes: BytesRef { words: w.range(2, w.len()), len: ix(w.at(1)) },
            },
            Tag::Struct => ConstValRef::Struct {
                ty, variant: w.at(1), fields: ConstListId::from_raw(w.at(2)),
            },
            Tag::Tuple => ConstValRef::Tuple { ty, elems: ConstListId::from_raw(w.at(1)) },
            Tag::Array => ConstValRef::Array { ty, elems: ConstListId::from_raw(w.at(1)) },
            Tag::FnItem => ConstValRef::FnItem { ty, mono: MonoKeyId::from_raw(w.at(1)) },
            Tag::Zst => ConstValRef::Zst { ty },
            Tag::TyLocal | Tag::TyPrimitive | Tag::TyNode | Tag::TyItem |
            Tag::TyListLocal | Tag::TyList | Tag::ConstList | Tag::MonoKey => {
                panic!("expected pool constant")
            }
        }
    }

    pub fn mono_key(&self, id: MonoKeyId) -> MonoKeyRef<'a> {
        assert_eq!(self.tag(id.0), Tag::MonoKey);
        let w = self.row(id.0);
        MonoKeyRef {
            item: self.item(ix(w.at(0))),
            ty_list: PoolTyListId::from_raw(w.at(1)),
            const_list: ConstListId::from_raw(w.at(2)),
            arg_order_bits: w.range(4, w.len()),
        }
    }
}

fn row_hash(tag: Tag, w: WordsRef<'_>) -> u64 {
    let mut h = hash::row(tag.code(), narrow(w.len()), w.at(0));
    let mut i = 1;
    while i < w.len() {
        h = hash::key(h ^ u64::from(w.at(i)));
        i += 1;
    }
    h
}

fn item_hash(item: ItemKey) -> u64 {
    let mut h = 0;
    let mut i = 0;
    while i < 8 {
        h = hash::key(h ^ u64::from(read_word(&item.0.0, i)));
        i += 1;
    }
    h
}

pub struct InternPool<A: Allocator + Copy> {
    alloc: Erased<A>,
    tags: Vec<u8>,
    payloads: Vec<u32>,
    extra: Vec<u32>,
    items: Vec<ItemKey>,
    slots: Vec<u32>,
    item_index: Vec<u32>,
}

impl<A: Allocator + Copy> Drop for InternPool<A> {
    fn drop(&mut self) {
        let alloc = self.alloc.handle();
        let _item_index = crate::GuardedVec::take_from(&mut self.item_index, alloc);
        let _slots = crate::GuardedVec::take_from(&mut self.slots, alloc);
        let _items = crate::GuardedVec::take_from(&mut self.items, alloc);
        let _extra = crate::GuardedVec::take_from(&mut self.extra, alloc);
        let _payloads = crate::GuardedVec::take_from(&mut self.payloads, alloc);
        let _tags = crate::GuardedVec::take_from(&mut self.tags, alloc);
    }
}

// Keep the existing infallible interning API at the allocation boundary.
fn allocated<T>(result: Result<T, AllocFailure>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("intern pool: {error}"),
    }
}

fn home(h: u64, capacity: usize) -> usize {
    h.truncate_to::<usize>() & (capacity - 1)
}

impl<A: Allocator + Copy> InternPool<A> {
    pub fn new_in(alloc: A) -> Self {
        Self {
            alloc: Erased::new(alloc),
            tags: Vec::new(), payloads: Vec::new(), extra: Vec::new(),
            items: Vec::new(), slots: Vec::new(), item_index: Vec::new(),
        }
    }

    pub fn view(&self) -> InternPoolView<'_> {
        InternPoolView {
            items: Items::Native(&self.items), tags: &self.tags,
            payloads: WordsRef::Native(&self.payloads), extra: WordsRef::Native(&self.extra),
        }
    }

    pub fn len(&self) -> usize { self.tags.len() }
    pub fn is_empty(&self) -> bool { self.tags.is_empty() }
    pub fn item_count(&self) -> usize { self.items.len() }
    pub fn item(&self, i: usize) -> ItemKey { self.items[i] }
    pub fn tag(&self, id: InternId) -> Tag { self.view().tag(id) }
    pub fn payload(&self, id: InternId) -> u32 { self.payloads[id.index()] }
    pub fn extra(&self, i: usize) -> u32 { self.extra[i] }
    pub fn ty(&self, id: PoolTyId) -> PoolTyRef<'_> { self.view().ty(id) }
    pub fn ty_id_of(&self, id: PoolTyId) -> Option<Ty> { self.view().ty_id_of(id) }
    pub fn ty_list(&self, id: PoolTyListId) -> PoolTyList<'_> { self.view().ty_list(id) }
    pub fn const_list(&self, id: ConstListId) -> WordsRef<'_> { self.view().const_list(id) }
    pub fn const_val(&self, id: ConstValId) -> ConstValRef<'_> { self.view().const_val(id) }
    pub fn mono_key(&self, id: MonoKeyId) -> MonoKeyRef<'_> { self.view().mono_key(id) }

    // A power of two makes a unit-stride masked probe visit every slot.
    // Leave at least a quarter empty, including after snapshot hydration.
    fn try_reindex(&mut self, items: bool) -> Result<(), AllocFailure> {
        let count = if items { self.items.len() } else { self.len() };
        let mut capacity = 16_usize;
        while count >= capacity - capacity / 4 {
            capacity = capacity.checked_mul(2).ok_or(AllocFailure::CapacityOverflow {
                what: "intern index", len: capacity, additional: capacity,
            })?;
        }
        let alloc = self.alloc.handle();
        let mut storage = guard(Vec::<u32>::new(), alloc);
        let table = &mut storage.0;
        with alloc = alloc { table.try_resize(capacity, 0) }?;
        let mut i = 0;
        while i < count {
            let id = InternId(narrow(i));
            let h = if items { item_hash(self.items[i]) }
                else { row_hash(self.tag(id), self.view().row(id)) };
            let mut p = home(h, capacity);
            while table[p] != 0 { p = (p + 1) & (capacity - 1); }
            table[p] = id.raw() + 1;
            i += 1;
        }
        let previous = if items { &mut self.item_index } else { &mut self.slots };
        core::mem::swap(previous, table);
        Ok(())
    }

    fn try_item_idx(&mut self, item: ItemKey) -> Result<u32, AllocFailure> {
        let cap = self.item_index.len();
        if self.items.len() >= cap - cap / 4 { self.try_reindex(true)?; }
        let cap = self.item_index.len();
        let mut p = home(item_hash(item), cap);
        while self.item_index[p] != 0 {
            let id = self.item_index[p] - 1;
            if self.items[ix(id)] == item { return Ok(id); }
            p = (p + 1) & (cap - 1);
        }
        let id = narrow(self.items.len());
        assert!(id < u32::MAX);
        let pushed = with alloc = self.alloc.handle() { self.items.try_push(item) };
        pushed.map_err(|e| e.why)?;
        self.item_index[p] = id + 1;
        Ok(id)
    }

    fn try_reserve_columns(&mut self, rows: usize, words: usize, items: usize) -> Result<(), AllocFailure> {
        with alloc = self.alloc.handle() {
            self.tags.try_reserve(rows)?;
            self.payloads.try_reserve(rows)?;
            self.extra.try_reserve(words)?;
            self.items.try_reserve(items)
        }
    }

    // Grow all columns and the probe table before staging any words.
    // A refusal can change spare capacity but never a logical row length.
    fn try_reserve_row(&mut self, words: usize) -> Result<(), AllocFailure> {
        self.try_reserve_columns(1, words, 0)?;
        let cap = self.slots.len();
        if self.len() >= cap - cap / 4 { self.try_reindex(false)?; }
        Ok(())
    }

    fn begin_row(&mut self, words: usize) -> u32 {
        allocated(self.try_reserve_row(words));
        narrow(self.extra.len())
    }

    fn inline(&mut self, tag: Tag, payload: u32) -> InternId {
        self.finish(tag, payload)
    }

    // Variable rows are staged at the tail. A hit releases the staging space
    // immediately, keeping one allocation even for long lists and byte strings.
    fn finish(&mut self, tag: Tag, payload: u32) -> InternId {
        // Hash lengths are u32. Roll back oversized rows before hashing.
        if !tag.inline() && len32(self.extra.len() - ix(payload)).is_err() {
            self.extra.truncate(ix(payload));
            panic!("intern row exceeds u32");
        }
        let cap = self.slots.len();
        let inline = [payload];
        let w = if tag.inline() { WordsRef::Native(&inline) }
            else { WordsRef::Native(&self.extra[ix(payload)..]) };
        let hash = row_hash(tag, w);
        let mut p = if cap == 0 { 0 } else { home(hash, cap) };
        while cap != 0 && self.slots[p] != 0 {
            let id = InternId(self.slots[p] - 1);
            if self.tag(id) == tag && self.view().row(id) == w {
                if !tag.inline() { self.extra.truncate(ix(payload)); }
                return id;
            }
            p = (p + 1) & (cap - 1);
        }
        // Only a miss changes the wire column length.
        if self.len() >= ix(u32::MAX) || (!tag.inline() && len32(self.extra.len()).is_err()) {
            if !tag.inline() { self.extra.truncate(ix(payload)); }
            panic!("intern column exceeds u32");
        }
        let id = InternId(narrow(self.len()));
        if let Err(error) = self.view().validate_row(tag, w, self.len()) {
            if !tag.inline() { self.extra.truncate(ix(payload)); }
            panic!("invalid intern pool input for {tag:?}: {error:?}");
        }
        // Inline rows need no staging. Reserve only on a miss and re-probe after growth.
        if tag.inline() {
            self.begin_row(0);
            let new_cap = self.slots.len();
            if new_cap != cap {
                p = home(hash, new_cap);
                while self.slots[p] != 0 { p = (p + 1) & (new_cap - 1); }
            }
        }
        with alloc = self.alloc.handle() {
            self.tags.push(tag.code());
            self.payloads.push(payload);
        }
        self.slots[p] = id.raw() + 1;
        id
    }

    fn append(&mut self, tag: Tag, words: &[u32]) -> InternId {
        let p = self.begin_row(words.len());
        with alloc = self.alloc.handle() { self.extra.extend_from_slice(words); }
        self.finish(tag, p)
    }

    pub fn intern_ty_id(&mut self, ty: crate::TyId) -> PoolTyId {
        PoolTyId(self.inline(Tag::TyLocal, ty.index()))
    }

    pub fn intern_ty_from_tys(&mut self, tys: &Tys<'_>, ty: crate::TyId) -> PoolTyId {
        assert!(ix(ty.index()) < tys.type_count());
        self.intern_ty_id(ty)
    }

    pub fn intern_ty_list_id(&mut self, list: TyListId) -> PoolTyListId {
        PoolTyListId(self.inline(Tag::TyListLocal, list.index()))
    }

    pub fn intern_ty_list_from_tys(&mut self, tys: &Tys<'_>, list: TyListId) -> PoolTyListId {
        let src = tys.ty_slice(list);
        let scratch = Erased::new(*self.alloc.inner());
        let alloc = scratch.handle();
        with alloc = alloc {
            let mut ids = guard(Vec::with_capacity(src.len()), alloc);
            for &ty in src {
                ids.0.push(self.intern_ty_from_tys(tys, ty));
            }
            self.intern_ty_list(ids.0.as_slice())
        }
    }

    pub fn intern_ty_primitive(&mut self, code: u32) -> PoolTyId {
        PoolTyId(self.inline(Tag::TyPrimitive, code))
    }

    /// Caller-defined portable kind and scalar metadata (ABI, mutability,
    /// schema, exact bits, etc.). Put every child in children so it is remapped.
    pub fn intern_ty_node(&mut self, kind: u32, children: &[PoolTyId], data: &[u32]) -> PoolTyId {
        let list = self.intern_ty_list(children);
        let p = self.begin_row(3 + data.len());
        with alloc = self.alloc.handle() {
            self.extra.extend_from_slice(&[kind, list.raw(), narrow(data.len())]);
            self.extra.extend_from_slice(data);
        }
        PoolTyId(self.finish(Tag::TyNode, p))
    }

    pub fn intern_ty_item(&mut self, item: ItemKey, args: &[PoolTyId]) -> PoolTyId {
        let list = self.intern_ty_list(args);
        let p = self.begin_row(2);
        let idx = allocated(self.try_item_idx(item));
        with alloc = self.alloc.handle() { self.extra.extend_from_slice(&[idx, list.raw()]); }
        PoolTyId(self.finish(Tag::TyItem, p))
    }

    pub fn intern_ty_list(&mut self, types: &[PoolTyId]) -> PoolTyListId {
        let p = self.begin_row(1 + types.len());
        with alloc = self.alloc.handle() {
            self.extra.push(narrow(types.len()));
            let mut i = 0;
            while i < types.len() {
                self.extra.push(types[i].raw());
                i += 1;
            }
        }
        PoolTyListId(self.finish(Tag::TyList, p))
    }

    pub fn intern_const_list(&mut self, values: &[ConstValId]) -> ConstListId {
        let p = self.begin_row(1 + values.len());
        with alloc = self.alloc.handle() {
            self.extra.push(narrow(values.len()));
            let mut i = 0;
            while i < values.len() {
                self.extra.push(values[i].raw());
                i += 1;
            }
        }
        ConstListId(self.finish(Tag::ConstList, p))
    }

    fn scalar(&mut self, tag: Tag, ty: PoolTyId, bits: u128) -> ConstValId {
        ConstValId(self.append(tag, &[ty.raw(), bits.truncate_to::<u32>(), (bits >> 32).truncate_to::<u32>(),
            (bits >> 64).truncate_to::<u32>(), (bits >> 96).truncate_to::<u32>()]))
    }

    pub fn intern_int(&mut self, ty: PoolTyId, bits: u128) -> ConstValId {
        self.scalar(Tag::Int, ty, bits)
    }

    pub fn intern_float(&mut self, ty: PoolTyId, bits: u128) -> ConstValId {
        self.scalar(Tag::Float, ty, bits)
    }

    pub fn intern_bool(&mut self, ty: PoolTyId, value: bool) -> ConstValId {
        ConstValId(self.append(Tag::Bool, &[ty.raw(), u32::from(value)]))
    }

    pub fn intern_bytes(&mut self, ty: PoolTyId, bytes: &[u8]) -> ConstValId {
        let p = self.begin_row(2 + bytes.len().div_ceil(4));
        with alloc = self.alloc.handle() {
            self.extra.extend_from_slice(&[ty.raw(), narrow(bytes.len())]);
            let mut i = 0;
            while i < bytes.len() {
                let mut word = [0; 4];
                let n = (bytes.len() - i).min(4);
                word[..n].copy_from_slice(&bytes[i..i + n]);
                self.extra.push(u32::from_le_bytes(word));
                i += n;
            }
        }
        ConstValId(self.finish(Tag::Bytes, p))
    }

    pub fn intern_struct(&mut self, ty: PoolTyId, variant: u32, fields: ConstListId) -> ConstValId {
        ConstValId(self.append(Tag::Struct, &[ty.raw(), variant, fields.raw()]))
    }

    pub fn intern_tuple(&mut self, ty: PoolTyId, elems: ConstListId) -> ConstValId {
        ConstValId(self.append(Tag::Tuple, &[ty.raw(), elems.raw()]))
    }

    pub fn intern_array(&mut self, ty: PoolTyId, elems: ConstListId) -> ConstValId {
        ConstValId(self.append(Tag::Array, &[ty.raw(), elems.raw()]))
    }

    pub fn intern_fn_item(&mut self, ty: PoolTyId, mono: MonoKeyId) -> ConstValId {
        ConstValId(self.append(Tag::FnItem, &[ty.raw(), mono.raw()]))
    }

    pub fn intern_zst(&mut self, ty: PoolTyId) -> ConstValId {
        ConstValId(self.inline(Tag::Zst, ty.raw()))
    }

    pub fn intern_mono_key(&mut self, item: ItemKey, tys: TyListId, consts: ConstListId) -> MonoKeyId {
        let list = self.intern_ty_list_id(tys);
        self.mono(item, list, consts, &[])
    }

    /// Low bit first, one for const. Empty means all types followed by all constants.
    /// Otherwise supply exactly enough words for all arguments, with zero high padding.
    pub fn intern_mono_key_pooled(&mut self, item: ItemKey, ty_args: &[PoolTyId],
        const_args: &[ConstValId], arg_order_bits: &[u32]) -> MonoKeyId {
        let Ok(default) = check_shape(ty_args.len(), const_args.len(), WordsRef::Native(arg_order_bits)) else {
            panic!("invalid generic argument order")
        };
        let tys = self.intern_ty_list(ty_args);
        let consts = self.intern_const_list(const_args);
        self.mono(item, tys, consts, if default { &[] } else { arg_order_bits })
    }

    fn mono(&mut self, item: ItemKey, tys: PoolTyListId, consts: ConstListId, bits: &[u32]) -> MonoKeyId {
        let p = self.begin_row(4 + bits.len());
        let idx = allocated(self.try_item_idx(item));
        with alloc = self.alloc.handle() {
            self.extra.extend_from_slice(&[idx, tys.raw(), consts.raw(), narrow(bits.len())]);
            self.extra.extend_from_slice(bits);
        }
        MonoKeyId(self.finish(Tag::MonoKey, p))
    }
}


fn check_shape(types: usize, consts: usize, bits: WordsRef<'_>) -> Result<bool, SnapshotError> {
    if bits.is_empty() { return Ok(true); }
    let n = types.checked_add(consts).ok_or(SnapshotError::Bounds)?;
    if bits.len() != n / 32 + usize::from(n % 32 != 0) { return Err(SnapshotError::Value); }
    let mut ones = 0_usize;
    let mut default = true;
    let mut i = 0;
    while i < bits.len() {
        let word = bits.at(i);
        let used = (n - i * 32).min(32);
        if used < 32 && word >> used != 0 { return Err(SnapshotError::Padding); }
        let zeros = types.saturating_sub(i * 32).min(used);
        let mask = u32::MAX >> (32 - used);
        let expected = if zeros == 32 { 0 } else { mask & (u32::MAX << zeros) };
        if word != expected { default = false; }
        ones += ix(word.count_ones());
        i += 1;
    }
    if ones != consts { return Err(SnapshotError::Value); }
    Ok(default)
}

const MAGIC: &[u8; 8] = b"BZIN01\0\0";
const DOMAIN: &str = "blaze-ty unified intern pool v1";
const HEADER: usize = 48;
const WIDTHS: [usize; 4] = [32, 1, 4, 4];

fn align(n: usize) -> Result<usize, SnapshotError> {
    Ok(n.checked_add(15).ok_or(SnapshotError::Bounds)? & !15)
}

impl<'a> InternPoolView<'a> {
    // The greatest child plus one is zero for leaves. In canonical order this
    // strictly increases between depths, allowing a streaming order check.
    fn validate_row(&self, tag: Tag, w: WordsRef<'_>, limit: usize) -> Result<u32, SnapshotError> {
        let mut greatest = 0_u32;
        let mut i = 0;
        while i < w.len() {
            if let Some(expected) = tag.edge(i) {
                let child = InternId(w.at(i));
                if child.index() >= limit || self.tag(child).class() != expected {
                    return Err(SnapshotError::Reference);
                }
                greatest = greatest.max(child.raw() + 1);
            }
            i += 1;
        }
        if matches!(tag, Tag::TyItem | Tag::MonoKey) && ix(w.at(0)) >= self.item_count() {
            return Err(SnapshotError::Reference);
        }
        match tag {
            Tag::TyLocal | Tag::TyListLocal => {
                if w.at(0) > crate::ids::MOST_ROWS { return Err(SnapshotError::Reference); }
            }
            Tag::Bool => {
                if w.at(1) > 1 { return Err(SnapshotError::Value); }
            }
            Tag::Bytes => {
                let used = w.at(1) % 4;
                if used != 0 && w.at(w.len() - 1) >> (used * 8) != 0 {
                    return Err(SnapshotError::Padding);
                }
            }
            Tag::TyNode | Tag::TyItem | Tag::MonoKey => {
                let list = InternId(w.at(1));
                if self.tag(list) == Tag::TyListLocal {
                    if tag != Tag::MonoKey || w.len() != 4 { return Err(SnapshotError::Reference); }
                } else if tag == Tag::MonoKey && w.len() > 4 {
                    let types = ix(self.row(list).at(0));
                    let consts = ix(self.row(InternId(w.at(2))).at(0));
                    if check_shape(types, consts, w.range(4, w.len()))? {
                        return Err(SnapshotError::Value);
                    }
                }
            }
            Tag::TyPrimitive | Tag::TyList | Tag::ConstList | Tag::Int | Tag::Float |
            Tag::Struct | Tag::Tuple | Tag::Array | Tag::FnItem | Tag::Zst => {}
        }
        Ok(greatest)
    }

    fn validate(&self) -> Result<(), SnapshotError> {
        let mut i = 1;
        while i < self.item_count() {
            if self.item(i - 1) >= self.item(i) { return Err(SnapshotError::Order); }
            i += 1;
        }
        let mut cursor = 0;
        let mut previous = 0_u32;
        i = 0;
        while i < self.len() {
            let id = InternId(narrow(i));
            let tag = Tag::decode(self.tags[i])?;
            if !tag.inline() {
                if ix(self.payload(id)) != cursor { return Err(SnapshotError::Bounds); }
                let tail = self.extra.range(cursor, self.extra.len());
                let width = tag.width(tail)?;
                if width > tail.len() { return Err(SnapshotError::Bounds); }
                cursor += width;
            }
            let row = self.row(id);
            let greatest = self.validate_row(tag, row, i)?;
            if i > 0 {
                let prev = InternId(narrow(i - 1));
                if previous > greatest || (previous == greatest &&
                    self.compare_rows(prev, id) != Ordering::Less) {
                    return Err(SnapshotError::Order);
                }
            }
            previous = greatest;
            i += 1;
        }
        if cursor != self.extra.len() { return Err(SnapshotError::Bounds); }
        Ok(())
    }

    fn compare_rows(&self, a: InternId, b: InternId) -> Ordering {
        let ord = self.tags[a.index()].cmp(&self.tags[b.index()]);
        if ord == Ordering::Equal { self.row(a).compare(self.row(b)) } else { ord }
    }

    /// Header: magic, version, section count, then four (byte offset, count)
    /// pairs. All section starts are 16-byte aligned relative to the image.
    pub fn from_bytes(bytes: &'a [u8]) -> Result<Self, SnapshotError> {
        if bytes.len() < HEADER + 32 { return Err(SnapshotError::Bounds); }
        let (body, digest) = bytes.split_at(bytes.len() - 32);
        if &body[..8] != MAGIC { return Err(SnapshotError::Magic); }
        if read_word(body, 2) != 1 || read_word(body, 3) != 4 { return Err(SnapshotError::Version); }
        if &ContentId::of(DOMAIN, body).0[..] != digest { return Err(SnapshotError::Digest); }
        let mut sections: [&[u8]; 4] = [&[]; 4];
        let mut end = HEADER;
        let mut i = 0;
        while i < 4 {
            let start = ix(read_word(body, 4 + i * 2));
            let count = ix(read_word(body, 5 + i * 2));
            if start != align(end)? || start > body.len() || count > (body.len() - start) / WIDTHS[i] {
                return Err(SnapshotError::Bounds);
            }
            while end < start {
                if body[end] != 0 { return Err(SnapshotError::Padding); }
                end += 1;
            }
            end = start + count * WIDTHS[i];
            sections[i] = &body[start..end];
            i += 1;
        }
        if end != body.len() || sections[1].len() != sections[2].len() / 4 {
            return Err(SnapshotError::Bounds);
        }
        let view = Self {
            items: Items::Le(sections[0]), tags: sections[1],
            payloads: WordsRef::Le(sections[2]), extra: WordsRef::Le(sections[3]),
        };
        view.validate()?;
        Ok(view)
    }
}

impl<A: Allocator + Copy> InternPool<A> {
    fn copy_columns(view: InternPoolView<'_>, alloc: A) -> Self {
        let mut pool = Self::new_in(alloc);
        allocated(pool.try_reserve_columns(view.len(), view.extra.len(), view.item_count()));
        with alloc = pool.alloc.handle() {
            pool.tags.extend_from_slice(view.tags);
            let mut i = 0;
            while i < view.item_count() {
                pool.items.push(view.item(i));
                i += 1;
            }
            i = 0;
            while i < view.len() {
                pool.payloads.push(view.payloads.at(i));
                i += 1;
            }
            i = 0;
            while i < view.extra.len() {
                pool.extra.push(view.extra.at(i));
                i += 1;
            }
        }
        pool
    }

    pub fn from_snapshot(view: InternPoolView<'_>, alloc: A) -> Self {
        let mut pool = Self::copy_columns(view, alloc);
        if !pool.is_empty() { allocated(pool.try_reindex(false)); }
        if !pool.items.is_empty() { allocated(pool.try_reindex(true)); }
        pool
    }
}


// In-place heapsort keeps snapshot scratch bounded even for a single wide
// depth. No comparison ever follows a child into its subtree.
enum SortKey<'a> {
    Item(&'a [ItemKey]),
    Depth(&'a [u32]),
    Row(InternPoolView<'a>, &'a [u32]),
}

impl SortKey<'_> {
    fn less(&self, a: u32, b: u32) -> bool {
        match self {
            Self::Item(items) => items[ix(a)] < items[ix(b)],
            Self::Depth(depth) => depth[ix(a)] < depth[ix(b)],
            Self::Row(view, greatest) => {
                let x = greatest[ix(a)];
                let y = greatest[ix(b)];
                x < y || (x == y && view.compare_rows(InternId(a), InternId(b)) == Ordering::Less)
            }
        }
    }

    fn sift(&self, ids: &mut [u32], mut i: usize) {
        while i < ids.len() / 2 {
            let mut child = 2 * i + 1;
            if child + 1 < ids.len() && self.less(ids[child], ids[child + 1]) { child += 1; }
            if !self.less(ids[i], ids[child]) { break; }
            ids.swap(i, child);
            i = child;
        }
    }

    fn sort(&self, ids: &mut [u32]) {
        let mut i = ids.len() / 2;
        while i > 0 {
            i -= 1;
            self.sift(ids, i);
        }
        i = ids.len();
        while i > 1 {
            i -= 1;
            ids.swap(0, i);
            self.sift(&mut ids[..i], 0);
        }
    }
}

fn put_word(out: &mut [u8], offset: usize, word: u32) {
    out[offset..offset + 4].copy_from_slice(&word.to_le_bytes());
}

// All three columns share one allocation capability, including on unwind.
struct SnapshotOrder<'a> {
    alloc: Alloc<'a>,
    order: Vec<u32>,
    item_map: Vec<u32>,
    ranks: Vec<u32>,
}

impl Drop for SnapshotOrder<'_> {
    fn drop(&mut self) {
        let alloc = self.alloc;
        let _order = crate::GuardedVec::take_from(&mut self.order, alloc);
        let _item_map = crate::GuardedVec::take_from(&mut self.item_map, alloc);
        let _ranks = crate::GuardedVec::take_from(&mut self.ranks, alloc);
    }
}

impl<A: Allocator + Copy> InternPool<A> {
    pub fn encode_snapshot(&self, alloc: A) -> blaze_own::Vec<u8, A> {
        self.encode_snapshot_with_remap(alloc).0
    }

    /// Returns the canonical image and the image handle for each local id.
    /// Local Ty and TyListId leaves are external keys and retain their numbers.
    pub fn encode_snapshot_with_remap(&self, alloc: A) -> (blaze_own::Vec<u8, A>, blaze_own::Vec<InternId, A>) {
        let counts = [self.items.len(), self.len(), self.len(), self.extra.len()];
        let mut starts = [0_usize; 4];
        let mut out = blaze_own::Vec::new_in(alloc);
        out.resize(HEADER, 0);
        out[..8].copy_from_slice(MAGIC);
        put_word(&mut out, 8, 1);
        put_word(&mut out, 12, 4);
        let mut i = 0;
        while i < 4 {
            let Ok(start) = align(out.len()) else { panic!("snapshot offset overflow") };
            starts[i] = start;
            put_word(&mut out, 16 + i * 8, narrow(start));
            put_word(&mut out, 20 + i * 8, narrow(counts[i]));
            let Some(size) = counts[i].checked_mul(WIDTHS[i]) else { panic!("snapshot size overflow") };
            let Some(end) = start.checked_add(size) else { panic!("snapshot extent overflow") };
            out.resize(end, 0);
            i += 1;
        }

        let scratch = Erased::new(alloc);
        let mut columns = SnapshotOrder {
            alloc: scratch.handle(),
            order: Vec::new(),
            item_map: Vec::new(),
            ranks: Vec::new(),
        };
        let SnapshotOrder { order, item_map, ranks, .. } = &mut columns;
        with alloc = scratch.handle() {
            order.reserve(self.len().max(self.items.len()));
            ranks.reserve(self.len());
            item_map.resize(self.items.len(), 0);
            for item in 0..self.items.len() {
                order.push(narrow(item));
            }
        }
        SortKey::Item(self.items.as_slice()).sort(order.as_mut_slice());
        i = 0;
        while i < order.len() {
            let old = ix(order[i]);
            item_map[old] = narrow(i);
            let start = starts[0] + i * 32;
            out[start..start + 32].copy_from_slice(&self.items[old].0.0);
            i += 1;
        }

        // Child rows precede parents in the source. After grouping by depth
        // reuse the depth column for the largest translated child plus one.
        order.clear();
        i = 0;
        while i < self.len() {
            let id = InternId(narrow(i));
            let tag = self.tag(id);
            let row = self.view().row(id);
            let mut depth = 0_u32;
            let mut j = 0;
            while j < row.len() {
                if tag.edge(j).is_some() { depth = depth.max(ranks[ix(row.at(j))] + 1); }
                j += 1;
            }
            with alloc = scratch.handle() {
                ranks.push(depth);
                order.push(id.raw());
            }
            i += 1;
        }
        SortKey::Depth(ranks.as_slice()).sort(order.as_mut_slice());
        let mut translated = Self::copy_columns(self.view(), alloc);
        let mut remap = blaze_own::Vec::new_in(alloc);
        remap.resize(self.len(), InternId(0));
        let mut first = 0;
        let mut cursor = 0;
        while first < order.len() {
            let depth = ranks[ix(order[first])];
            let mut end = first + 1;
            while end < order.len() && ranks[ix(order[end])] == depth { end += 1; }
            i = first;
            while i < end {
                let id = InternId(order[i]);
                let tag = self.tag(id);
                let row = self.view().row(id);
                let mut greatest = 0_u32;
                let mut j = 0;
                while j < row.len() {
                    let old = ix(row.at(j));
                    let new = if tag.edge(j).is_some() {
                        let child = remap[old].raw();
                        greatest = greatest.max(child + 1);
                        child
                    } else if j == 0 && matches!(tag, Tag::TyItem | Tag::MonoKey) {
                        item_map[old]
                    } else {
                        row.at(j)
                    };
                    if tag.inline() { translated.payloads[id.index()] = new; }
                    else { translated.extra[ix(self.payload(id)) + j] = new; }
                    j += 1;
                }
                ranks[id.index()] = greatest;
                i += 1;
            }
            SortKey::Row(translated.view(), ranks.as_slice()).sort(&mut order.as_mut_slice()[first..end]);
            i = first;
            while i < end {
                let id = InternId(order[i]);
                remap[id.index()] = InternId(narrow(i));
                let tag = self.tag(id);
                out[starts[1] + i] = tag.code();
                let row = translated.view().row(id);
                let payload = if tag.inline() { row.at(0) } else { narrow(cursor) };
                put_word(&mut out, starts[2] + i * 4, payload);
                if !tag.inline() {
                    let mut j = 0;
                    while j < row.len() {
                        put_word(&mut out, starts[3] + cursor * 4, row.at(j));
                        cursor += 1;
                        j += 1;
                    }
                }
                i += 1;
            }
            first = end;
        }
        let digest = ContentId::of(DOMAIN, &out);
        out.extend_from_slice(&digest.0);
        (out, remap)
    }
}


#[cfg(test)]
mod tests {
    use super::{
        Allocator, ConstListId, ConstValId, ConstValRef, ContentId, DOMAIN, InternPool, InternPoolView,
        ItemKey, MonoKeyId, MonoKeyRef, PoolSnapshotError, PoolTyId, PoolTyList, PoolTyListId, PoolTyRef,
        SnapshotError, Tag, Ty, TyListId, Tys, WordsRef, home, item_hash, ix, put_word, read_word, row_hash,
    };
    use crate::{FloatTy, IntTy, UintTy};
    use blaze_own::testing::{FailAt, heap};

    #[test]
    fn refusal_does_not_publish_a_partial_row_or_item() {
        let alloc = heap().alloc();
        // Tag, payload, extra and probe table each grow on the first list.
        for event in 0..4 {
            let fail = FailAt::at(alloc, event);
            let mut pool = InternPool::new_in(&fail);
            assert!(pool.try_reserve_row(1).is_err());
            assert!(pool.tags.is_empty() && pool.payloads.is_empty() && pool.extra.is_empty());
            let list = pool.intern_ty_list(&[]);
            assert_eq!(list.raw(), 0);
            assert_eq!(pool.intern_ty_list(&[]), list);
            assert_eq!(pool.extra.len(), 1);
        }
        let item = ItemKey(ContentId([9; 32]));
        for event in 0..2 {
            let fail = FailAt::at(alloc, event);
            let mut pool = InternPool::new_in(&fail);
            assert!(pool.try_item_idx(item).is_err());
            assert_eq!(pool.item_count(), 0);
            assert_eq!(pool.try_item_idx(item), Ok(0));
            assert_eq!(pool.try_item_idx(item), Ok(0));
        }
    }

    #[test]
    #[should_panic(expected = "expected pool type list")]
    fn ty_list_rejects_a_const_list_with_the_same_layout() {
        let mut pool = InternPool::new_in(heap().alloc());
        let constants = pool.intern_const_list(&[]);
        let _ = pool.ty_list(PoolTyListId::from_raw(constants.raw()));
    }

    #[test]
    fn local_list_survives_mono_key_remapping() -> Result<(), PoolSnapshotError> {
        let alloc = heap().alloc();
        let mut tys = Tys::new_in(alloc);
        let list = tys.intern_ty_slice(&[Ty::BOOL]);
        let mut pool = InternPool::new_in(alloc);
        let local = pool.intern_ty_list_id(list);
        assert_eq!(pool.ty_list(local), PoolTyList::Local(list));
        let args = pool.intern_const_list(&[]);
        let key = pool.intern_mono_key(ItemKey(ContentId([7; 32])), list, args);
        let (image, map) = pool.encode_snapshot_with_remap(alloc);
        let view = InternPoolView::from_bytes(&image)?;
        let mapped = map.get(key.index()).ok_or(SnapshotError::Reference)?;
        let mono = view.mono_key(MonoKeyId(*mapped));
        assert_eq!(view.ty_list(mono.ty_list), PoolTyList::Local(list));
        Ok(())
    }

    #[test]
    fn mono_key_equality_never_drops_a_partial_word() {
        let key = MonoKeyRef {
            item: ItemKey(ContentId([5; 32])),
            ty_list: PoolTyListId::from_raw(0),
            const_list: ConstListId::from_raw(1),
            arg_order_bits: WordsRef::Native(&[1]),
        };
        let wire = [1, 0, 0, 0, 2, 3, 4];
        let exact = MonoKeyRef { arg_order_bits: WordsRef::Le(&wire[..4]), ..key };
        assert_eq!(key, exact);
        for end in 5..=7 {
            let partial = MonoKeyRef { arg_order_bits: WordsRef::Le(&wire[..end]), ..key };
            assert_ne!(key, partial);
            assert_ne!(partial, exact);
            assert_eq!(partial, partial);
        }
        assert_ne!(WordsRef::Le(&wire[..1]), WordsRef::Native(&[]));
    }

    #[test]
    fn local_handles_and_portable_nodes_have_distinct_identities() {
        let alloc = heap().alloc();
        let mut tys = Tys::new_in(alloc);
        let mut pool = InternPool::new_in(alloc);
        let pair = tys.tuple_of(&[Ty::BOOL, Ty::CHAR]);
        let list = tys.intern_ty_slice(&[pair, Ty::BOOL]);
        let local = pool.intern_ty_from_tys(&tys, pair);
        assert_eq!(pool.ty_id_of(local), Some(pair));
        assert_eq!(pool.intern_ty_id(pair), local);
        let args = pool.intern_ty_list_from_tys(&tys, list);
        assert_eq!(pool.ty_list(args).get(0), Some(local.raw()));

        let prim = pool.intern_ty_primitive(pair.index());
        assert_ne!(local, prim);
        assert_eq!(pool.ty_id_of(prim), None);
        let node = pool.intern_ty_node(3, &[prim, prim], &[1, 2]);
        assert_eq!(pool.intern_ty_node(3, &[prim, prim], &[1, 2]), node);
        assert_ne!(pool.intern_ty_node(3, &[prim], &[1, 2]), node);
        assert_ne!(pool.intern_ty_node(3, &[prim, prim], &[2, 1]), node);

        let item = ItemKey(ContentId([9; 32]));
        let empty = pool.intern_const_list(&[]);
        assert_eq!(pool.intern_const_list(&[]), empty);
        let mono = pool.intern_mono_key(item, list, empty);
        assert_eq!(pool.intern_mono_key(item, list, empty), mono);
        assert_ne!(pool.intern_mono_key(item, TyListId::EMPTY, empty), mono);
    }

    #[test]
    fn scalar_identity_includes_type_tag_and_every_bit() {
        let mut pool = InternPool::new_in(heap().alloc());
        for (kind, bits) in [
            (IntTy::I8, 0xff_u128),
            (IntTy::I16, 0xffff),
            (IntTy::I32, 0xffff_ffff),
            (IntTy::I64, 0xffff_ffff_ffff_ffff),
            (IntTy::I128, u128::MAX),
        ] {
            let ty = pool.intern_ty_id(Ty::int(kind));
            let id = pool.intern_int(ty, bits);
            assert_eq!(pool.const_val(id), ConstValRef::Int { ty, bits });
            assert_eq!(pool.intern_int(ty, bits).intern_id(), id.intern_id());
        }
        let unsigned = pool.intern_ty_id(Ty::uint(UintTy::U128));
        let signed = pool.intern_ty_id(Ty::int(IntTy::I128));
        assert_ne!(pool.intern_int(unsigned, u128::MAX), pool.intern_int(signed, u128::MAX));
        for (kind, sign, bits) in [
            (FloatTy::F16, 1_u128 << 15, 0x7e01_u128),
            (FloatTy::F32, 1 << 31, 0x7fc0_0001),
            (FloatTy::F64, 1 << 63, 0x7ff8_0000_0000_0001),
            (FloatTy::F128, 1 << 127, (0x7fff_8000_u128 << 96) | 1),
        ] {
            let ty = pool.intern_ty_id(Ty::float(kind));
            assert_ne!(pool.intern_float(ty, sign), pool.intern_float(ty, 0));
            let nan = pool.intern_float(ty, bits);
            assert_eq!(pool.const_val(nan), ConstValRef::Float { ty, bits });
            assert_ne!(pool.intern_float(ty, bits + 1), nan);
            assert_ne!(pool.intern_int(ty, bits), nan);
        }
    }

    #[test]
    fn byte_lengths_and_little_endian_tail_padding() {
        let mut pool = InternPool::new_in(heap().alloc());
        let ty = pool.intern_ty_id(Ty::STR);
        let data = [1, 2, 3, 4, 5, 6, 7, 8];
        for len in 0..=data.len() {
            let id = pool.intern_bytes(ty, &data[..len]);
            assert_eq!(pool.intern_bytes(ty, &data[..len]), id);
            let ConstValRef::Bytes { ty: actual, bytes } = pool.const_val(id) else {
                panic!("expected bytes");
            };
            assert_eq!(actual, ty);
            assert_eq!(bytes.len(), len);
            assert_eq!(bytes.get(len), None);
            let start = ix(pool.payload(id.intern_id()));
            for (i, &byte) in data[..len].iter().enumerate() {
                assert_eq!(bytes.get(i), Some(byte));
            }
            let mut offset = 0;
            while offset < len {
                let mut word = [0; 4];
                let n = (len - offset).min(4);
                word[..n].copy_from_slice(&data[offset..offset + n]);
                assert_eq!(pool.extra(start + 2 + offset / 4), u32::from_le_bytes(word));
                offset += 4;
            }
        }
        assert_ne!(pool.intern_bytes(ty, &[1]), pool.intern_bytes(ty, &[1, 0]));
    }

    #[test]
    fn aggregate_fields_and_mixed_argument_positions_are_structural() {
        let mut pool = InternPool::new_in(heap().alloc());
        let ty = pool.intern_ty_primitive(4);
        let flag = pool.intern_bool(ty, true);
        assert_eq!(pool.const_val(flag), ConstValRef::Bool { ty, value: true });
        assert_ne!(pool.intern_bool(ty, false), flag);
        let unit = pool.intern_zst(ty);
        assert_eq!(pool.payload(unit.intern_id()), ty.raw());
        assert_eq!(pool.const_val(unit), ConstValRef::Zst { ty });
        let elems = pool.intern_const_list(&[flag, unit]);
        assert_ne!(pool.intern_const_list(&[unit, flag]), elems);
        let tuple = pool.intern_tuple(ty, elems);
        let array = pool.intern_array(ty, elems);
        assert_ne!(tuple, array);
        assert_eq!(pool.const_val(tuple), ConstValRef::Tuple { ty, elems });
        assert_eq!(pool.const_val(array), ConstValRef::Array { ty, elems });
        let fields = pool.intern_const_list(&[tuple, array]);
        let value = pool.intern_struct(ty, 7, fields);
        assert_eq!(pool.const_val(value), ConstValRef::Struct { ty, variant: 7, fields });
        assert_ne!(pool.intern_struct(ty, 8, fields), value);
        assert_eq!(pool.const_list(fields).get(1), Some(array.raw()));

        let item = ItemKey(ContentId([3; 32]));
        let mono = pool.intern_mono_key_pooled(item, &[ty], &[value], &[1]);
        assert_eq!(pool.intern_mono_key_pooled(item, &[ty], &[value], &[1]), mono);
        assert_ne!(pool.intern_mono_key_pooled(item, &[ty], &[value], &[2]), mono);
        let function = pool.intern_fn_item(ty, mono);
        assert_eq!(pool.const_val(function), ConstValRef::FnItem { ty, mono });
    }

    #[test]
    fn repeated_growth_preserves_dense_handles_and_full_equality() {
        let mut pool = InternPool::new_in(heap().alloc());
        let ty = pool.intern_ty_primitive(0);
        let start = pool.len();
        for i in 0..1024_u32 {
            let bits = (u128::from(i) << 96) | 7;
            let id = pool.intern_int(ty, bits);
            assert_eq!(id.index(), start + ix(i));
        }
        for i in 0..1024_u32 {
            let n = i * 733 % 1024;
            let bits = (u128::from(n) << 96) | 7;
            assert_eq!(pool.intern_int(ty, bits).index(), start + ix(n));
        }
        assert_eq!(pool.len(), start + 1024);
    }

    #[test]
    fn colliding_rows_and_items_wrap_and_survive_growth() {
        let mut pool = InternPool::new_in(heap().alloc());
        // The last bucket at capacity 32 also lands last at capacity 16.
        // Repeat the same probes after both tables have doubled.
        for _ in 0..2 {
            let mut rows = 0_u32;
            let mut items = 0_u32;
            for code in 0..4096_u32 {
                if rows < 16 && home(row_hash(Tag::TyPrimitive, WordsRef::Native(&[code])), 32) == 31 {
                    assert_eq!(pool.intern_ty_primitive(code).raw(), rows);
                    rows += 1;
                }
                let mut key = [0; 32];
                key[..4].copy_from_slice(&code.to_le_bytes());
                let item = ItemKey(ContentId(key));
                if items < 16 && home(item_hash(item), 32) == 31 {
                    assert_eq!(pool.try_item_idx(item), Ok(items));
                    items += 1;
                }
                if rows == 16 && items == 16 { break; }
            }
            assert_eq!((rows, items), (16, 16));
            assert_eq!((pool.len(), pool.item_count()), (16, 16));
        }
    }

    #[test]
    fn empty_lists_keep_their_classes_after_hydration() -> Result<(), PoolSnapshotError> {
        let alloc = heap().alloc();
        let mut pool = InternPool::new_in(alloc);
        let item = ItemKey(ContentId([12; 32]));
        let mono = pool.intern_mono_key_pooled(item, &[], &[], &[]);
        let (image, map) = pool.encode_snapshot_with_remap(alloc);
        let view = InternPoolView::from_bytes(&image)?;
        let canonical = MonoKeyId(map[mono.index()]);
        let key = view.mono_key(canonical);
        assert_ne!(key.ty_list.raw(), key.const_list.raw());
        assert_eq!(view.ty_list(key.ty_list), PoolTyList::Pooled(WordsRef::Native(&[])));
        assert!(view.const_list(key.const_list).is_empty());
        let mut restored = InternPool::from_snapshot(view, alloc);
        assert_eq!(restored.intern_mono_key_pooled(item, &[], &[], &[]), canonical);
        assert_eq!(restored.len(), pool.len());
        Ok(())
    }

    fn instance<A: Allocator + Copy>(pool: &mut InternPool<A>, key: u8) -> MonoKeyId {
        let item = ItemKey(ContentId([key; 32]));
        let ty = pool.intern_ty_primitive(u32::from(key));
        let node = pool.intern_ty_node(5, &[ty], &[0, 9]);
        let bytes = pool.intern_bytes(node, &[key, 0, 1]);
        let args = pool.intern_const_list(&[bytes]);
        let value = pool.intern_struct(node, 1, args);
        pool.intern_mono_key_pooled(item, &[node], &[value], &[1])
    }

    #[test]
    fn permutation_remaps_all_edges_and_hydrates_both_indexes() -> Result<(), PoolSnapshotError> {
        let alloc = heap().alloc();
        let mut left = InternPool::new_in(alloc);
        let mut right = InternPool::new_in(alloc);
        for i in 0..64_u8 {
            instance(&mut left, i);
            instance(&mut right, 63 - i);
        }
        let original = instance(&mut right, 42);
        let (image, remap) = right.encode_snapshot_with_remap(alloc);
        assert_eq!(left.encode_snapshot(alloc).as_slice(), image.as_slice());
        let view = InternPoolView::from_bytes(&image)?;
        let canonical = MonoKeyId::from_raw(remap[original.index()].raw());
        let mono = view.mono_key(canonical);
        assert_eq!(mono.item, ItemKey(ContentId([42; 32])));
        assert_eq!(mono.arg_order_bits.get(0), Some(1));
        let node = view.ty_list(mono.ty_list).get(0).ok_or(SnapshotError::Reference)?;
        let raw = view.const_list(mono.const_list).get(0).ok_or(SnapshotError::Reference)?;
        let value = ConstValId::from_raw(raw);
        let ConstValRef::Struct { ty, variant, fields } = view.const_val(value) else {
            panic!("expected nested struct");
        };
        assert_eq!((ty.raw(), variant), (node, 1));
        let first = ConstValId::from_raw(view.const_list(fields).get(0).ok_or(SnapshotError::Reference)?);
        let ConstValRef::Bytes { ty: byte_ty, bytes } = view.const_val(first) else {
            panic!("expected nested bytes");
        };
        assert_eq!(byte_ty, ty);
        assert_eq!(bytes.get(0), Some(42));
        let mut restored = InternPool::from_snapshot(view, alloc);
        assert_eq!(instance(&mut restored, 42), canonical);
        assert_eq!(restored.len(), right.len());
        assert_eq!(restored.encode_snapshot(alloc).as_slice(), image.as_slice());
        Ok(())
    }

    #[test]
    fn portable_item_and_multiword_argument_order_survive_remapping() -> Result<(), PoolSnapshotError> {
        let alloc = heap().alloc();
        let mut pool = InternPool::new_in(alloc);
        let item = ItemKey(ContentId([11; 32]));
        let base = pool.intern_ty_primitive(17);
        let adt = pool.intern_ty_item(item, &[base]);
        let value = pool.intern_int(base, u128::MAX);
        let types = [adt; 32];
        let mono = pool.intern_mono_key_pooled(item, &types, &[value], &[1, 0]);
        let default = pool.intern_mono_key_pooled(item, &types, &[value], &[]);
        assert_eq!(default, pool.intern_mono_key_pooled(item, &types, &[value], &[0, 1]));
        assert_ne!(mono, default);
        let (image, map) = pool.encode_snapshot_with_remap(alloc);
        let view = InternPoolView::from_bytes(&image)?;
        assert_eq!(view.item_count(), 1);
        let key = view.mono_key(MonoKeyId(map[mono.index()]));
        assert_eq!(key.arg_order_bits.get(0), Some(1));
        assert_eq!(key.arg_order_bits.get(1), Some(0));
        assert_eq!(view.ty_list(key.ty_list).get(31), Some(map[adt.index()].raw()));
        let PoolTyRef::Item { item: actual, args } = view.ty(PoolTyId(map[adt.index()])) else {
            panic!("expected portable item");
        };
        assert_eq!(actual, item);
        assert_eq!(view.ty_list(args).get(0), Some(map[base.index()].raw()));
        assert_eq!(view.const_val(ConstValId(map[value.index()])), ConstValRef::Int {
            ty: PoolTyId(map[base.index()]), bits: u128::MAX,
        });
        Ok(())
    }

    #[test]
    fn rejects_resealed_byte_tail_and_oversized_length() {
        let alloc = heap().alloc();
        let mut pool = InternPool::new_in(alloc);
        let ty = pool.intern_ty_primitive(0);
        pool.intern_bytes(ty, &[1]);
        let mut image = pool.encode_snapshot(alloc);
        let end = image.len() - 32;
        let extra = ix(read_word(&image, 10));
        for (offset, word, error) in [
            (extra + 8, 257, SnapshotError::Padding),
            (extra + 4, u32::MAX, SnapshotError::Bounds),
        ] {
            let saved = read_word(&image, offset / 4);
            put_word(&mut image, offset, word);
            let digest = ContentId::of(DOMAIN, &image[..end]);
            image[end..].copy_from_slice(&digest.0);
            assert_eq!(InternPoolView::from_bytes(&image).err(), Some(error));
            put_word(&mut image, offset, saved);
        }
    }

    #[test]
    fn rejects_truncation_and_resealed_invalid_rows() {
        let alloc = heap().alloc();
        let mut pool = InternPool::new_in(alloc);
        let ty = pool.intern_ty_primitive(1);
        let zst = pool.intern_zst(ty);
        let (mut image, remap) = pool.encode_snapshot_with_remap(alloc);
        for end in 0..image.len() {
            assert!(InternPoolView::from_bytes(&image[..end]).is_err());
        }
        let end = image.len() - 32;
        image[end] ^= 1;
        assert_eq!(InternPoolView::from_bytes(&image).err(), Some(PoolSnapshotError::Digest));
        image[end] ^= 1;
        // No items. The tag column starts immediately after the header.
        let tags = 48;
        let payloads = (tags + pool.len() + 15) & !15;
        let zst_at = payloads + remap[zst.index()].index() * 4;
        for (offset, bad, error) in [
            (0, 0, PoolSnapshotError::Magic),
            (8, 2, PoolSnapshotError::Version),
            (24, 49, PoolSnapshotError::Bounds),
            (tags, 255, PoolSnapshotError::Tag),
            (tags + pool.len(), 1, PoolSnapshotError::Padding),
            (zst_at, 255, PoolSnapshotError::Reference),
        ] {
            let saved = image[offset];
            image[offset] = bad;
            let digest = ContentId::of(DOMAIN, &image[..end]);
            image[end..].copy_from_slice(&digest.0);
            assert_eq!(InternPoolView::from_bytes(&image).err(), Some(error));
            image[offset] = saved;
        }
    }
}
