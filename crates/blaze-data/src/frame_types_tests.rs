//! Compare capability containers with their slice, text and map representations.

use blaze_own::{DropWith, FrameBox, FrameSortedMap, FrameSortedSet, LinearGuard, cap, testing};

use crate::ToValue;

#[test]
fn a_cap_vec_writes_what_a_slice_writes() {
    testing::with_arena(|arena| {
        let alloc = arena.alloc();
        let items: [u32; 4] = [3, 0, u32::MAX, 7];
        let new = LinearGuard::new(
            with alloc = alloc { cap::Vec::from_slice(&items) },
            |v: cap::Vec<u32>| v.drop_with(alloc),
        );
        let expected = items.as_slice().to_value(alloc);
        assert_eq!(ToValue::to_value(&*new, alloc), expected);
        let compact = LinearGuard::new(
            with alloc = alloc { cap::CompactVec::from_slice(&items) },
            |v: cap::CompactVec<u32>| v.drop_with(alloc),
        );
        assert_eq!(ToValue::to_value(&*compact, alloc), expected);
        let empty = LinearGuard::new(cap::CompactVec::new(), |v: cap::CompactVec<u32>| v.drop_with(alloc));
        let no_items: [u32; 0] = [];
        assert_eq!(ToValue::to_value(&*empty, alloc), no_items.as_slice().to_value(alloc));
    });
}

#[test]
fn a_cap_string_writes_what_a_str_writes() {
    testing::with_arena(|arena| {
        let alloc = arena.alloc();
        for text in ["", "a", "naïve \u{1f525} text"] {
            let new = LinearGuard::new(
                with alloc = alloc { cap::String::from_str(text) },
                |s: cap::String| s.drop_with(alloc),
            );
            let expected = text.to_value(alloc);
            assert_eq!(ToValue::to_value(&*new, alloc), expected, "{text:?}");
            let compact = LinearGuard::new(
                with alloc = alloc { cap::CompactString::from_str(text) },
                |s: cap::CompactString| s.drop_with(alloc),
            );
            assert_eq!(ToValue::to_value(&*compact, alloc), expected, "{text:?}");
        }
    });
}

#[test]
fn a_box_writes_what_its_value_writes() {
    testing::with_arena(|arena| {
        let alloc = arena.alloc();
        let text = LinearGuard::new(
            with alloc = alloc { cap::Box::new("boxed") },
            |b: cap::Box<&str>| b.drop_with(alloc),
        );
        assert_eq!(ToValue::to_value(&*text, alloc), "boxed".to_value(alloc));
        let boxed = FrameBox::new_in(&arena, "boxed");
        assert_eq!(ToValue::to_value(&boxed, alloc), "boxed".to_value(alloc));
        let mut list = LinearGuard::new(
            with alloc = alloc { cap::Box::new(cap::Vec::new()) },
            |b: cap::Box<cap::Vec<i64>>| {
                let inner = with alloc = alloc { b.into_inner() };
                inner.drop_with(alloc);
            },
        );
        with alloc = alloc { list.extend_from_slice(&[1i64, -2]) };
        assert_eq!(ToValue::to_value(&*list, alloc), [1i64, -2].to_value(alloc));
    });
}

#[test]
fn a_flat_set_writes_its_sorted_values() {
    testing::with_arena(|arena| {
        let alloc = arena.alloc();
        let mut frame = FrameSortedSet::new();
        let mut set = LinearGuard::new(cap::FlatSet::new(), |s: cap::FlatSet<u8>| s.drop_with(alloc));
        with alloc = alloc {
            for value in [5u8, 1, 9, 1, 3] {
                frame.insert(&arena, value);
                set.insert(value);
            }
        };
        assert_eq!(frame.to_value(alloc), ToValue::to_value(&*set, alloc));
        assert_eq!(ToValue::to_value(&*set, alloc), [1u8, 3, 5, 9].to_value(alloc));
    });
}

#[test]
fn a_flat_map_writes_a_map_in_key_order() {
    testing::with_arena(|arena| {
        let alloc = arena.alloc();
        let mut frame = FrameSortedMap::new();
        let mut map = LinearGuard::new(cap::FlatMap::new(), |m: cap::FlatMap<&str, u32>| m.drop_with(alloc));
        with alloc = alloc {
            for (key, value) in [("b", 2u32), ("a", 1), ("c", 3)] {
                assert_eq!(frame.insert(&arena, key, value), None);
                assert_eq!(map.insert(key, value), None);
            }
        };
        let new = ToValue::to_value(&*map, alloc);
        assert_eq!(frame.to_value(alloc), new);
        let expected = [("a", 1u32), ("b", 2), ("c", 3)].map(|(k, v)| (k, v.to_value(alloc)));
        assert!(new.as_map().is_some_and(|m| m.iter().eq(expected.iter().map(|(k, v)| (*k, v)))));
        let value = {
            let key = LinearGuard::new(
                with alloc = alloc { cap::String::from_str("k") },
                |s: cap::String| s.drop_with(alloc),
            );
            let mut keyed = LinearGuard::new(
                cap::FlatMap::new(),
                |m: cap::FlatMap<&str, bool>| m.drop_with(alloc),
            );
            with alloc = alloc { assert_eq!(keyed.insert(key.as_str(), true), None); };
            ToValue::to_value(&*keyed, alloc)
        };
        assert!(value.as_map().is_some_and(|m| m.iter().eq([("k", &true.to_value(alloc))])));
    });
}
