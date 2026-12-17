//! A [`Document`] lowered to the format-neutral [`Value`]: tables to maps in the order the text
//! names their keys, arrays to lists, strings to text, integers and floats as they are, booleans,
//! and a datetime to its RFC 3339 text (TOML's datetimes have no `Value` variant of their own;
//! [`Item::as_datetime`] keeps the typed form for a caller that needs it).
//!
//! Each open container keeps an iterator over its remaining children, so no depth recurses.

use core::alloc::Allocator;

use blaze_data::{Int, Map, Value};
use blaze_own::{String, Vec};

use crate::doc::{Document, Item, Kind, low, widen};

impl Document<'_, '_> {
    /// The whole document as a map in `alloc`.
    pub fn to_value_in<B: Allocator + Clone>(&self, alloc: B) -> Value<B> {
        Value::Map(self.to_map_in(alloc))
    }

    /// The whole document as a map in `alloc`, unwrapped: the root is always a table.
    pub fn to_map_in<B: Allocator + Clone>(&self, alloc: B) -> Map<B> {
        let mut map = Map::new_in(alloc.clone());
        for child in self.root().children() {
            map.insert(String::from_str_in(child.key(), alloc.clone()), child.to_value_in(alloc.clone()));
        }
        map
    }
}

enum Open<B: Allocator> {
    Table(Map<B>),
    Array(Vec<Value<B>, B>),
}

impl Item<'_, '_, '_> {
    /// This node and all under it as a value in `alloc`; the walk's stack is in `alloc` too.
    pub fn to_value_in<B: Allocator + Clone>(&self, alloc: B) -> Value<B> {
        let mut stack = Vec::new_in(alloc.clone());
        let mut item = *self;
        loop {
            let mut value = match item.kind() {
                Kind::Table => {
                    let map = Map::new_in(alloc.clone());
                    let mut children = item.children();
                    if let Some(first) = children.next() {
                        stack.push((item, children, Open::Table(map)));
                        item = first;
                        continue;
                    }
                    Value::Map(map)
                }
                Kind::Array => {
                    let list = Vec::new_in(alloc.clone());
                    let mut children = item.children();
                    if let Some(first) = children.next() {
                        stack.push((item, children, Open::Array(list)));
                        item = first;
                        continue;
                    }
                    Value::List(list)
                }
                Kind::String => Value::Text(String::from_str_in(item.string_payload(), alloc.clone())),
                Kind::Integer => Value::Int(Int::from_i64(item.payload().cast_signed())),
                Kind::Float => Value::Float(f64::from_bits(item.payload())),
                Kind::Bool => Value::Bool(item.payload() != 0),
                Kind::Datetime => {
                    // The reader publishes this index only after pushing into the u32-indexed arena.
                    let dt = &item.doc.datetimes.as_slice()[widen(low(item.payload()))];
                    let mut text = String::new_in(alloc.clone());
                    blaze_own::format_into!(&mut text, "{dt}");
                    Value::Text(text)
                }
            };
            // The parser has already checked that each table's keys are distinct.
            loop {
                let Some((parent, mut children, mut open)) = stack.pop() else { return value };
                match &mut open {
                    Open::Table(map) => {
                        map.insert(String::from_str_in(item.key(), alloc.clone()), value);
                    }
                    Open::Array(list) => list.push(value),
                }
                if let Some(next) = children.next() {
                    stack.push((parent, children, open));
                    item = next;
                    break;
                }
                item = parent;
                value = match open {
                    Open::Table(map) => Value::Map(map),
                    Open::Array(list) => Value::List(list),
                };
            }
        }
    }
}
