//! A [`Document`] lowered to the format-neutral [`Value`]: tables to maps in the order the text
//! names their keys, arrays to lists, strings to text, integers and floats as they are, booleans,
//! and a datetime to its RFC 3339 text (TOML's datetimes have no `Value` variant of their own;
//! [`Item::as_datetime`] keeps the typed form for a caller that needs it).

use core::alloc::Allocator;

use blaze_data::{ArrayBuilder, Build, Int, Map, Value};
use blaze_own::{Erased, String, cap};

use crate::doc::{Document, Item, Kind};

/// Bound the first allocation for either kind of container.
const INITIAL_CAPACITY: usize = 32;

impl Document<'_, '_> {
    /// The whole document as a map in `alloc`.
    pub fn to_value_in<B: Allocator + Clone>(&self, alloc: B) -> Value<B> {
        Value::Map(self.to_map_in(alloc))
    }

    /// The whole document as a map in `alloc`, unwrapped: the root is always a table.
    pub fn to_map_in<B: Allocator + Clone>(&self, alloc: B) -> Map<B> {
        let root = self.root();
        let mut map = root.table_in(alloc.clone());
        for child in root.children() {
            put(&mut map, child.key(), child.to_value_in(alloc.clone()), &alloc);
        }
        map
    }
}

enum Container<B: Allocator + Clone> {
    Table(Map<B>),
    Array(ArrayBuilder<B>),
}

fn put<B: Allocator + Clone>(map: &mut Map<B>, key: &str, value: Value<B>, alloc: &B) {
    if let Some(slot) = map.get_mut(key) {
        *slot = value;
    } else {
        drop(map.insert(String::from_str_in(key, alloc.clone()), value));
    }
}

impl Item<'_, '_, '_> {
    // Build wide indexes once, avoiding quadratic shifts for descending keys. Only keys
    // are staged, so if scratch allocation fails ordinary insertion can still fill every
    // entry in order, with the same infallible allocation policy as the other containers.
    fn table_in<B: Allocator + Clone>(&self, alloc: B) -> Map<B> {
        let len = self.len();
        if len <= INITIAL_CAPACITY {
            return Map::with_capacity_in(len, alloc);
        }
        let mut build = Build::new_in(alloc.clone(), alloc.clone());
        build.start_map(INITIAL_CAPACITY);
        for child in self.children() {
            if build.alloc_failed() {
                break;
            }
            build.key_last_wins(String::from_str_in(child.key(), alloc.clone()));
            build.value(Value::Null);
        }
        build.end();
        build.finish().and_then(Value::into_map).unwrap_or_else(|| Map::new_in(alloc))
    }

    /// This node and all under it as a value in `alloc`; the walk's stack is in `alloc` too.
    pub fn to_value_in<B: Allocator + Clone>(&self, alloc: B) -> Value<B> {
        let owner = alloc;
        let erased = Erased::new(&owner);
        with alloc = erased.handle() {
            let mut stack = cap::Vec::new();
            let mut item = *self;
            loop {
                let mut value = match item.kind() {
                    Kind::Table | Kind::Array => {
                        let container = if item.is_table() {
                            Container::Table(item.table_in(owner.clone()))
                        } else {
                            Container::Array(ArrayBuilder::with_capacity(item.len().min(INITIAL_CAPACITY), owner.clone()))
                        };
                        let mut children = item.children();
                        if let Some(first) = children.next() {
                            stack.push((item, children, container));
                            item = first;
                            continue;
                        }
                        match container {
                            Container::Table(map) => Value::Map(map),
                            Container::Array(list) => list.build(),
                        }
                    }
                    Kind::String => Value::Text(String::from_str_in(item.string_payload(), owner.clone())),
                    Kind::Integer => Value::Int(Int::from_i64(item.integer_payload())),
                    Kind::Float => Value::Float(f64::from_bits(item.payload())),
                    Kind::Bool => Value::Bool(item.payload() != 0),
                    Kind::Datetime => {
                        let mut text = String::new_in(owner.clone());
                        if let Some(dt) = item.as_datetime() {
                            blaze_own::text::format_into(&mut text, core::format_args!("{dt}"));
                        } else if let Some(raw) = item.doc.text().get(item.span()) {
                            text.push_str(raw);
                        }
                        Value::Text(text)
                    }
                };
                loop {
                    let Some((parent, mut children, mut container)) = stack.pop() else {
                        stack.free();
                        return value;
                    };
                    match &mut container {
                        Container::Table(map) => put(map, item.key(), value, &owner),
                        Container::Array(list) => {
                            list.push_value(value);
                        }
                    }
                    if let Some(next) = children.next() {
                        stack.push((parent, children, container));
                        item = next;
                        break;
                    }
                    item = parent;
                    value = match container {
                        Container::Table(map) => Value::Map(map),
                        Container::Array(list) => list.build(),
                    };
                }
            }
        }
    }
}
