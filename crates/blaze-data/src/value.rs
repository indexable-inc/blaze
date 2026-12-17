//! [`Value`], [`Int`] and [`Kind`].

#![blaze::sans_io]

use core::alloc::Allocator;
use core::{cmp::Ordering, fmt, ops::ControlFlow};

use blaze_own::{Erased, String, Vec, cap};

use crate::{ArrayBuilder, Map, Order, Visit, Walk, map::MapCopy};

/// An integer as written: any `u64` or any `i64`, one representation per number (a
/// non-negative one is always held as `u64`), so equality is the numbers' equality.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Int(Repr);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Repr {
    NonNegative(u64),
    /// Below zero, always.
    Negative(i64),
}

impl Int {
    pub const fn from_u64(n: u64) -> Int {
        Int(Repr::NonNegative(n))
    }

    pub fn from_i64(n: i64) -> Int {
        match u64::try_from(n) {
            Ok(n) => Int(Repr::NonNegative(n)),
            Err(_) => Int(Repr::Negative(n)),
        }
    }

    pub fn as_u64(self) -> Option<u64> {
        match self.0 {
            Repr::NonNegative(n) => Some(n),
            Repr::Negative(_) => None,
        }
    }

    pub fn as_i64(self) -> Option<i64> {
        match self.0 {
            Repr::NonNegative(n) => i64::try_from(n).ok(),
            Repr::Negative(n) => Some(n),
        }
    }

    /// Every `Int` fits.
    pub fn as_i128(self) -> i128 {
        match self.0 {
            Repr::NonNegative(n) => i128::from(n),
            Repr::Negative(n) => i128::from(n),
        }
    }

    pub fn is_negative(self) -> bool {
        matches!(self.0, Repr::Negative(_))
    }

    /// The number as a float when the float is exactly it (`|n| <= 2^53`, or a power of two's
    /// multiple that lands exactly), else `None`.
    pub fn as_f64_exact(self) -> Option<f64> {
        let magnitude = match self.0 {
            Repr::NonNegative(n) => n,
            Repr::Negative(n) => n.unsigned_abs(),
        };
        // Only the bits from the highest to the lowest set bit need a significand.
        let width = u64::BITS - magnitude.leading_zeros();
        if width.saturating_sub(magnitude.trailing_zeros()) > f64::MANTISSA_DIGITS {
            return None;
        }
        let [a, b, c, d, e, f, g, h] = magnitude.to_le_bytes();
        let lo = u32::from_le_bytes([a, b, c, d]);
        let hi = u32::from_le_bytes([e, f, g, h]);
        let exact = f64::from(hi) * 4_294_967_296.0 + f64::from(lo);
        Some(if self.is_negative() { -exact } else { exact })
    }
}

impl PartialOrd for Int {
    fn partial_cmp(&self, other: &Int) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Int {
    fn cmp(&self, other: &Int) -> Ordering {
        self.as_i128().cmp(&other.as_i128())
    }
}

impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Repr::NonNegative(n) => write!(f, "{n}"),
            Repr::Negative(n) => write!(f, "{n}"),
        }
    }
}

impl From<u64> for Int {
    fn from(n: u64) -> Int {
        Int::from_u64(n)
    }
}

impl From<i64> for Int {
    fn from(n: i64) -> Int {
        Int::from_i64(n)
    }
}

/// What a value is, for errors and dispatch.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Kind {
    Null,
    Bool,
    Int,
    Float,
    Text,
    Bytes,
    List,
    Map,
}

impl Kind {
    pub fn name(self) -> &'static str {
        match self {
            Kind::Null => "null",
            Kind::Bool => "bool",
            Kind::Int => "integer",
            Kind::Float => "float",
            Kind::Text => "text",
            Kind::Bytes => "bytes",
            Kind::List => "list",
            Kind::Map => "map",
        }
    }
}

impl fmt::Display for Kind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// A format-neutral value; see the crate's documentation.
pub enum Value<A: Allocator> {
    Null,
    Bool(bool),
    Int(Int),
    Float(f64),
    Text(String<A>),
    Bytes(Vec<u8, A>),
    List(Vec<Value<A>, A>),
    Map(Map<A>),
}

enum CopyFrame<'v, A: Allocator, B: Allocator + Clone> {
    List(&'v [Value<A>], ArrayBuilder<B>),
    Map(MapCopy<'v, A, B>, &'v str),
}

/// Walk back up through the slots vacated by the children. This needs neither recursion
/// on depth nor spare capacity, even when dropping a partially built tree after allocation
/// failed. Only leaves and emptied containers reach the nested drops.
impl<A: Allocator> Drop for Value<A> {
    fn drop(&mut self) {
        // Return before creating a local Value whose own drop takes this same path.
        if self.last_for_drop().is_none() {
            return;
        }
        let mut parent = Value::Null;
        loop {
            if let Some(child) = self.last_for_drop() {
                if child.last_for_drop().is_some() {
                    // The child's slot stores the previous parent until we return.
                    core::mem::swap(child, &mut parent);
                    core::mem::swap(self, &mut parent);
                    continue;
                }
            } else if let Some(slot) = parent.last_for_drop() {
                core::mem::swap(slot, self);
                core::mem::swap(self, &mut parent);
            } else {
                return;
            }
            match self {
                Value::List(list) => drop(list.pop()),
                Value::Map(map) => drop(map.pop_for_drop()),
                Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                | Value::Text(_) | Value::Bytes(_) => return,
            }
        }
    }
}

impl<A: Allocator> Value<A> {
    fn last_for_drop(&mut self) -> Option<&mut Value<A>> {
        match self {
            Value::List(list) => list.last_mut(),
            Value::Map(map) => map.last_mut_for_drop(),
            Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Text(_) | Value::Bytes(_) => None,
        }
    }
}

/// Owners taken out. `Value` has a `Drop`, so `match v { Value::Map(m) => m, .. }` by value
/// does not compile; these take the owner and leave an empty one in the same allocator.
impl<A: Allocator + Clone> Value<A> {
    pub fn into_text(mut self) -> Option<String<A>> {
        match &mut self {
            Value::Text(text) => {
                let empty = String::new_in(text.allocator().clone());
                Some(core::mem::replace(text, empty))
            }
            Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Bytes(_) | Value::List(_) | Value::Map(_) => None,
        }
    }

    pub fn into_bytes(mut self) -> Option<Vec<u8, A>> {
        match &mut self {
            Value::Bytes(bytes) => {
                let empty = Vec::new_in(bytes.allocator().clone());
                Some(core::mem::replace(bytes, empty))
            },
            Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Text(_) | Value::List(_) | Value::Map(_) => None,
        }
    }

    pub fn into_list(mut self) -> Option<Vec<Value<A>, A>> {
        match &mut self {
            Value::List(list) => {
                let empty = Vec::new_in(list.allocator().clone());
                Some(core::mem::replace(list, empty))
            },
            Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Text(_) | Value::Bytes(_) | Value::Map(_) => None,
        }
    }

    pub fn into_map(mut self) -> Option<Map<A>> {
        match &mut self {
            Value::Map(map) => Some(map.take()),
            Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Text(_) | Value::Bytes(_) | Value::List(_) => None,
        }
    }
}

impl<A: Allocator> Value<A> {
    pub fn kind(&self) -> Kind {
        match self {
            Value::Null => Kind::Null,
            Value::Bool(_) => Kind::Bool,
            Value::Int(_) => Kind::Int,
            Value::Float(_) => Kind::Float,
            Value::Text(_) => Kind::Text,
            Value::Bytes(_) => Kind::Bytes,
            Value::List(_) => Kind::List,
            Value::Map(_) => Kind::Map,
        }
    }

    pub fn is_null(&self) -> bool {
        matches!(self, Value::Null)
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Value::Bool(b) => Some(*b),
            Value::Null | Value::Int(_) | Value::Float(_) | Value::Text(_)
            | Value::Bytes(_) | Value::List(_) | Value::Map(_) => None,
        }
    }

    pub fn as_int(&self) -> Option<Int> {
        match self {
            Value::Int(n) => Some(*n),
            Value::Null | Value::Bool(_) | Value::Float(_) | Value::Text(_)
            | Value::Bytes(_) | Value::List(_) | Value::Map(_) => None,
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        self.as_int().and_then(Int::as_u64)
    }

    pub fn as_i64(&self) -> Option<i64> {
        self.as_int().and_then(Int::as_i64)
    }

    /// A float, or an integer the float holds exactly.
    pub fn as_f64(&self) -> Option<f64> {
        match self {
            Value::Float(f) => Some(*f),
            Value::Int(n) => n.as_f64_exact(),
            Value::Null | Value::Bool(_) | Value::Text(_) | Value::Bytes(_)
            | Value::List(_) | Value::Map(_) => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Value::Text(text) => Some(text.as_str()),
            Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Bytes(_) | Value::List(_) | Value::Map(_) => None,
        }
    }

    pub fn as_bytes(&self) -> Option<&[u8]> {
        match self {
            Value::Bytes(bytes) => Some(bytes.as_slice()),
            Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Text(_) | Value::List(_) | Value::Map(_) => None,
        }
    }

    pub fn as_list(&self) -> Option<&[Value<A>]> {
        match self {
            Value::List(list) => Some(list.as_slice()),
            Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Text(_) | Value::Bytes(_) | Value::Map(_) => None,
        }
    }

    pub fn as_list_mut(&mut self) -> Option<&mut Vec<Value<A>, A>> {
        match self {
            Value::List(list) => Some(list),
            Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Text(_) | Value::Bytes(_) | Value::Map(_) => None,
        }
    }

    pub fn as_map(&self) -> Option<&Map<A>> {
        match self {
            Value::Map(map) => Some(map),
            Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Text(_) | Value::Bytes(_) | Value::List(_) => None,
        }
    }

    pub fn as_map_mut(&mut self) -> Option<&mut Map<A>> {
        match self {
            Value::Map(map) => Some(map),
            Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Text(_) | Value::Bytes(_) | Value::List(_) => None,
        }
    }

    /// The value under `key` of a map; `None` for a missing key or a value that is no map.
    pub fn get(&self, key: &str) -> Option<&Value<A>> {
        self.as_map().and_then(|map| map.get(key))
    }

    pub fn get_mut(&mut self, key: &str) -> Option<&mut Value<A>> {
        self.as_map_mut().and_then(|map| map.get_mut(key))
    }

    /// The element at `index` of a list.
    pub fn at(&self, index: usize) -> Option<&Value<A>> {
        self.as_list().and_then(|list| list.get(index))
    }

    /// A deep copy into `alloc`, walked without recursion (its stack in `alloc` too).
    pub fn copy_in<B: Allocator + Clone>(&self, alloc: B) -> Value<B> {
        let owner = &alloc;
        let storage = Erased::new(owner);
        with alloc = storage.handle() {
            let mut open = cap::Vec::<CopyFrame<'_, A, B>>::new();
            let mut next = self;
            // Each frame owns the copied prefix and the continuation for its pending child.
            'descend: loop {
                let mut value = match next {
                    Value::Null => Value::Null,
                    Value::Bool(b) => Value::Bool(*b),
                    Value::Int(n) => Value::Int(*n),
                    Value::Float(f) => Value::Float(*f),
                    Value::Text(text) => Value::Text(String::from_str_in(text.as_str(), owner.clone())),
                    Value::Bytes(bytes) => Value::Bytes(Vec::from_slice_in(bytes.as_slice(), owner.clone())),
                    Value::List(list) => {
                        let out = ArrayBuilder::with_capacity(list.len(), owner.clone());
                        if let Some((first, rest)) = list.as_slice().split_first() {
                            open.push(CopyFrame::List(rest, out));
                            next = first;
                            continue;
                        }
                        out.build()
                    }
                    Value::Map(map) => match MapCopy::new_in(map, owner.clone()).next_entry() {
                        ControlFlow::Continue((prefix, key, child)) => {
                            open.push(CopyFrame::Map(prefix, key));
                            next = child;
                            continue;
                        }
                        ControlFlow::Break(out) => Value::Map(out),
                    },
                };
                loop {
                    value = match open.pop() {
                        None => {
                            open.free();
                            return value;
                        }
                        Some(CopyFrame::List(rest, mut list)) => {
                            list.push_value(value);
                            if let Some((child, tail)) = rest.split_first() {
                                open.push(CopyFrame::List(tail, list));
                                next = child;
                                continue 'descend;
                            }
                            list.build()
                        }
                        Some(CopyFrame::Map(mut prefix, key)) => {
                            prefix.push(key, value);
                            match prefix.next_entry() {
                                ControlFlow::Continue((prefix, key, child)) => {
                                    open.push(CopyFrame::Map(prefix, key));
                                    next = child;
                                    continue 'descend;
                                }
                                ControlFlow::Break(out) => Value::Map(out),
                            }
                        }
                    };
                }
            }
        }
    }
}

impl<A: Allocator + Clone> Clone for Value<A> {
    fn clone(&self) -> Value<A> {
        match self {
            Value::Null => Value::Null,
            Value::Bool(b) => Value::Bool(*b),
            Value::Int(n) => Value::Int(*n),
            Value::Float(f) => Value::Float(*f),
            Value::Text(text) => Value::Text(text.clone()),
            Value::Bytes(bytes) => Value::Bytes(bytes.clone()),
            Value::List(list) => self.copy_in(list.allocator().clone()),
            Value::Map(map) => Value::Map(map.clone()),
        }
    }
}

impl<A: Allocator> Value<A> {
    fn scratch(&self) -> Option<&A> {
        match self {
            Value::List(list) => Some(list.allocator()),
            Value::Map(map) => Some(map.allocator()),
            Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Text(_) | Value::Bytes(_) => None,
        }
    }

    fn leaf_eq<B: Allocator>(&self, other: &Value<B>) -> bool {
        match self {
            Value::Null => other.is_null(),
            Value::Bool(a) => other.as_bool() == Some(*a),
            Value::Int(a) => other.as_int() == Some(*a),
            Value::Float(a) => matches!(other, Value::Float(b) if a.to_bits() == b.to_bits()),
            Value::Text(a) => other.as_str() == Some(a.as_str()),
            Value::Bytes(a) => other.as_bytes() == Some(a.as_slice()),
            Value::List(_) | Value::Map(_) => false,
        }
    }
}

/// Structural, with floats compared by bits and maps in sorted key order.
impl<A: Allocator, B: Allocator> PartialEq<Value<B>> for Value<A> {
    fn eq(&self, other: &Value<B>) -> bool {
        let Some(scratch) = self.scratch() else { return self.leaf_eq(other) };
        let mut right = Walk::new_in(other, Order::Sorted, scratch);
        for event in Walk::new_in(self, Order::Sorted, scratch) {
            let next = right.next();
            let same = match event {
                Visit::Leaf(a) => matches!(next, Some(Visit::Leaf(b)) if a.leaf_eq(b)),
                Visit::StartList(a) => matches!(next, Some(Visit::StartList(b)) if a.len() == b.len()),
                Visit::StartMap(a) => matches!(next, Some(Visit::StartMap(b)) if a.len() == b.len()),
                Visit::Item(_) => matches!(next, Some(Visit::Item(_))),
                Visit::Key(_, a) => matches!(next, Some(Visit::Key(_, b)) if a == b),
                Visit::EndList(_) => matches!(next, Some(Visit::EndList(_))),
                Visit::EndMap(_) => matches!(next, Some(Visit::EndMap(_))),
            };
            if !same {
                return false;
            }
        }
        right.next().is_none()
    }
}

impl<A: Allocator> Eq for Value<A> {}

impl<A: Allocator> PartialEq<str> for Value<A> {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == Some(other)
    }
}

impl<A: Allocator> PartialEq<&str> for Value<A> {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == Some(*other)
    }
}

impl<A: Allocator> PartialEq<bool> for Value<A> {
    fn eq(&self, other: &bool) -> bool {
        self.as_bool() == Some(*other)
    }
}

impl<A: Allocator> PartialEq<u64> for Value<A> {
    fn eq(&self, other: &u64) -> bool {
        self.as_int() == Some(Int::from_u64(*other))
    }
}

impl<A: Allocator> PartialEq<i64> for Value<A> {
    fn eq(&self, other: &i64) -> bool {
        self.as_int() == Some(Int::from_i64(*other))
    }
}

impl<A: Allocator> PartialEq<i32> for Value<A> {
    fn eq(&self, other: &i32) -> bool {
        self.as_int() == Some(Int::from_i64(i64::from(*other)))
    }
}

/// CBOR's diagnostic notation (RFC 8949, section 8): `{"a": [1, 2.5, h'00ff', null]}`, maps in
/// insertion order. For tests and messages; a format's writer is that format's crate.
impl<A: Allocator> fmt::Debug for Value<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some(scratch) = self.scratch() else { return self.fmt_leaf(f) };
        for event in Walk::new_in(self, Order::Insertion, scratch) {
            match event {
                Visit::Leaf(value) => value.fmt_leaf(f)?,
                Visit::StartList(_) => f.write_str("[")?,
                Visit::StartMap(_) => f.write_str("{")?,
                Visit::Item(0) => {}
                Visit::Item(_) => f.write_str(", ")?,
                Visit::Key(i, key) => {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{key:?}: ")?;
                }
                Visit::EndList(_) => f.write_str("]")?,
                Visit::EndMap(_) => f.write_str("}")?,
            }
        }
        Ok(())
    }
}

impl<A: Allocator> Value<A> {
    fn fmt_leaf(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Null => f.write_str("null"),
            Value::Bool(b) => write!(f, "{b}"),
            Value::Int(n) => write!(f, "{n}"),
            Value::Float(x) if x.is_nan() => f.write_str("NaN"),
            Value::Float(x) if x.is_infinite() => {
                f.write_str(if x.is_sign_negative() { "-Infinity" } else { "Infinity" })
            }
            Value::Float(x) => write!(f, "{x:?}"),
            Value::Text(text) => write!(f, "{:?}", text.as_str()),
            Value::Bytes(bytes) => write!(f, "h'{}'", blaze_hex::Hex(bytes.as_slice())),
            Value::List(_) | Value::Map(_) => Err(fmt::Error),
        }
    }
}
