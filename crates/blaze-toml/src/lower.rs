//! A [`Document`] lowered to the format-neutral [`Value`]: tables to maps in the order the text
//! names their keys, arrays to lists, strings to text, integers and floats as they are, booleans,
//! and a datetime to its RFC 3339 text (TOML's datetimes have no `Value` variant of their own;
//! [`Item::as_datetime`] keeps the typed form for a caller that needs it).
//!
//! Parent and sibling links drive the walk. Only [`Build`] needs a stack of open containers.

use core::alloc::Allocator;

use blaze_data::{Build, Int, Map, Value};
use blaze_own::String;

use crate::doc::{Document, Item, Kind, NONE, low, widen};

impl Document<'_, '_> {
    /// The whole document as a map in `alloc`.
    pub fn to_value_in<B: Allocator + Clone>(&self, alloc: B) -> Value<B> {
        self.root().to_value_in(alloc)
    }

    /// The whole document as a map in `alloc`, unwrapped: the root is always a table.
    pub fn to_map_in<B: Allocator + Clone>(&self, alloc: B) -> Map<B> {
        self.to_value_in(alloc).into_map().expect("TOML document root must be a table")
    }
}

impl Item<'_, '_, '_> {
    /// This node and all under it as a value in `alloc`; the walk's stack is in `alloc` too.
    pub fn to_value_in<B: Allocator + Clone>(&self, alloc: B) -> Value<B> {
        let mut build = Build::new_in(alloc.clone(), alloc.clone());
        let nodes = &self.doc.nodes;
        let mut item = *self;
        loop {
            if item.id != self.id && item.parent().is_some_and(|parent| parent.is_table()) {
                // Parsing already proved uniqueness. Build indexes wide maps in batches.
                build.key_last_wins(String::from_str_in(item.key(), alloc.clone()));
            }
            match item.kind() {
                Kind::Table => build.start_map(item.len()),
                Kind::Array => build.start_list(item.len()),
                Kind::String => build.value(Value::Text(String::from_str_in(item.string_payload(), alloc.clone()))),
                Kind::Integer => build.value(Value::Int(Int::from_i64(item.payload().cast_signed()))),
                Kind::Float => build.value(Value::Float(f64::from_bits(item.payload()))),
                Kind::Bool => build.value(Value::Bool(item.payload() != 0)),
                Kind::Datetime => {
                    // The reader publishes this index only after pushing into the u32-indexed arena.
                    let dt = &item.doc.datetimes.as_slice()[widen(low(item.payload()))];
                    let mut text = String::new_in(alloc.clone());
                    blaze_own::format_into!(&mut text, "{dt}");
                    build.value(Value::Text(text));
                }
            }
            assert!(!build.alloc_failed(), "allocation failed while lowering TOML");
            if let Some(first) = item.children().next() {
                item = first;
                continue;
            }
            loop {
                if matches!(item.kind(), Kind::Table | Kind::Array) {
                    build.end();
                    assert!(!build.alloc_failed(), "allocation failed while closing a TOML container");
                }
                if item.id == self.id {
                    return build.finish().expect("TOML subtree must produce one complete value");
                }
                let next = nodes.next_siblings()[widen(item.id)];
                if next != NONE {
                    item.id = next;
                    break;
                }
                item.id = nodes.parents()[widen(item.id)];
            }
        }
    }
}
