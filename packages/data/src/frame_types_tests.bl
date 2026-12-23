//! Compare capability containers with their slice, text and map representations.

use blaze_own::{DropWith, LinearGuard, cap, testing};

use crate::ToValue;

#[test]
fn a_cap_vec_writes_what_a_slice_writes() {
    testing::with_arena(|arena| {
        let alloc = arena.alloc();
        with alloc = alloc {
            let items: [u32; 4] = [3, 0, u32::MAX, 7];
            let new = cap::Vec::from_slice(&items);
            let expected = items.as_slice().to_value(alloc);
            assert_eq!(ToValue::to_value(&new, alloc), expected);
            new.free();
            let compact = cap::CompactVec::from_slice(&items);
            assert_eq!(ToValue::to_value(&compact, alloc), expected);
            compact.free();
            let empty = cap::CompactVec::<u32>::new();
            let no_items: [u32; 0] = [];
            assert_eq!(ToValue::to_value(&empty, alloc), no_items.as_slice().to_value(alloc));
            empty.free();
        }
    });
}

#[test]
fn a_cap_string_writes_what_a_str_writes() {
    testing::with_arena(|arena| {
        let alloc = arena.alloc();
        with alloc = alloc {
            for text in ["", "a", "naïve \u{1f525} text"] {
                let new = cap::String::from_str(text);
                let expected = text.to_value(alloc);
                assert_eq!(ToValue::to_value(&new, alloc), expected, "{text:?}");
                new.free();
                let compact = cap::CompactString::from_str(text);
                assert_eq!(ToValue::to_value(&compact, alloc), expected, "{text:?}");
                compact.free();
            }
        }
    });
}

#[test]
fn a_box_writes_what_its_value_writes() {
    testing::with_arena(|arena| {
        let alloc = arena.alloc();
        with alloc = alloc {
            let text = cap::Box::new("boxed");
            assert_eq!(ToValue::to_value(&text, alloc), "boxed".to_value(alloc));
            text.free();
            let mut list = LinearGuard::new(
                cap::Box::new(cap::Vec::new()),
                |b: cap::Box<cap::Vec<i64>>| {
                    with alloc = alloc { b.into_inner().drop_with(alloc) }
                },
            );
            let empty = ToValue::to_value(&*list, alloc);
            list.extend_from_slice(&[1i64, -2]);
            assert!(empty.as_list().is_some_and(|items| items.is_empty()));
            assert_eq!(ToValue::to_value(&*list, alloc), [1i64, -2].to_value(alloc));
        }
    });
}

#[test]
fn a_flat_set_writes_its_sorted_values() {
    testing::with_arena(|arena| {
        let alloc = arena.alloc();
        with alloc = alloc {
            let mut set = cap::FlatSet::new();
            assert!(ToValue::to_value(&set, alloc).as_list().is_some_and(|items| items.is_empty()));
            for value in [5u8, 1, 9, 1, 3] {
                set.insert(value);
            }

            assert_eq!(ToValue::to_value(&set, alloc), [1u8, 3, 5, 9].to_value(alloc));
            set.free();
        }
    });
}

#[test]
fn a_flat_map_writes_a_map_in_key_order() {
    testing::with_arena(|arena| {
        let alloc = arena.alloc();
        with alloc = alloc {
            let mut map = cap::FlatMap::new();
            assert!(ToValue::to_value(&map, alloc).as_map().is_some_and(|m| m.is_empty()));
            for (key, value) in [("b", 0u32), ("a", 1), ("c", 3)] {
                assert_eq!(map.insert(key, value), None);
            }
            assert_eq!(map.insert("b", 2), Some(0));

            let new = ToValue::to_value(&map, alloc);
            map.free();
            let expected = [("a", 1u32), ("b", 2), ("c", 3)].map(|(k, v)| (k, v.to_value(alloc)));
            assert!(new.as_map().is_some_and(|m| m.iter().eq(expected.iter().map(|(k, v)| (*k, v)))));
            let value = {
                let key = cap::String::from_str("k");
                let mut keyed = cap::FlatMap::new();
                assert_eq!(keyed.insert(key.as_str(), true), None);
                let value = ToValue::to_value(&keyed, alloc);
                keyed.free();
                key.free();
                value
            };
            assert!(value.as_map().is_some_and(|m| m.iter().eq([("k", &true.to_value(alloc))])));
        }
    });
}
