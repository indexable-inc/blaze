//! Capability and arena containers' values against the values of the forms they replace:
//! each test builds the same contents both ways, in one arena, and compares the two values.

use blaze_own::{
    DropWith, FrameBox, FrameSortedMap, FrameSortedSet, LinearGuard, String, Vec, cap, testing,
};

use crate::{Map, ToValue, Value};

#[test]
fn a_cap_vec_writes_what_a_vec_writes() {
    testing::with_arena(|arena| {
        let alloc = arena.alloc();
        let items: [u32; 4] = [3, 0, u32::MAX, 7];
        let mut old = Vec::new_in(alloc);
        old.extend_from_slice(&items);
        let new = LinearGuard::new(
            with alloc = alloc { cap::Vec::from_slice(&items) },
            |v: cap::Vec<u32>| v.drop_with(alloc),
        );
        let expected = old.to_value(alloc);
        assert_eq!(ToValue::to_value(&*new, alloc), expected);
        let compact = LinearGuard::new(
            with alloc = alloc { cap::CompactVec::from_slice(&items) },
            |v: cap::CompactVec<u32>| v.drop_with(alloc),
        );
        assert_eq!(ToValue::to_value(&*compact, alloc), expected);
        let empty = LinearGuard::new(cap::CompactVec::new(), |v: cap::CompactVec<u32>| v.drop_with(alloc));
        assert_eq!(ToValue::to_value(&*empty, alloc), Vec::<u32, _>::new_in(alloc).to_value(alloc));
    });
}

#[test]
fn a_cap_string_writes_what_a_string_writes() {
    testing::with_arena(|arena| {
        let alloc = arena.alloc();
        for text in ["", "a", "naïve \u{1f525} text"] {
            let old = String::from_str_in(text, alloc);
            let new = LinearGuard::new(
                with alloc = alloc { cap::String::from_str(text) },
                |s: cap::String| s.drop_with(alloc),
            );
            let expected = old.to_value(alloc);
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
        let old = String::from_str_in("boxed", alloc);
        let new = FrameBox::new_in(&arena, String::from_str_in("boxed", alloc));
        assert_eq!(new.to_value(alloc), (&old).to_value(alloc));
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
fn a_frame_sorted_set_writes_its_sorted_vec() {
    testing::with_arena(|arena| {
        let alloc = arena.alloc();
        let mut new = FrameSortedSet::new();
        for value in [5u8, 1, 9, 1, 3] {
            new.insert(&arena, value);
        }
        let mut old = Vec::new_in(alloc);
        old.extend_from_slice(&[1u8, 3, 5, 9]);
        assert_eq!(new.to_value(alloc), old.to_value(alloc));
    });
}

#[test]
fn a_frame_sorted_map_writes_a_map_in_key_order() {
    testing::with_arena(|arena| {
        let alloc = arena.alloc();
        let mut new = FrameSortedMap::new();
        for (key, value) in [("b", 2u32), ("a", 1), ("c", 3)] {
            new.insert(&arena, key, value);
        }
        // What a hand impl over a `BTreeMap<String, u32>` wrote: its entries, in key order.
        let mut old = Map::new_in(alloc);
        for (key, value) in [("a", 1u32), ("b", 2), ("c", 3)] {
            old.insert(String::from_str_in(key, alloc), value.to_value(alloc));
        }
        let old = Value::Map(old);
        let new = new.to_value(alloc);
        assert_eq!(new, old);
        let (Value::Map(new), Value::Map(old)) = (&new, &old) else { panic!("both are maps") };
        assert!(new.iter().map(|(key, _)| key).eq(old.iter().map(|(key, _)| key)), "the same insertion order");
        let key = LinearGuard::new(
            with alloc = alloc { cap::String::from_str("k") },
            |s: cap::String| s.drop_with(alloc),
        );
        let value = {
            let mut keyed = FrameSortedMap::new();
            keyed.insert(&arena, key.as_str(), true);
            keyed.to_value(alloc)
        };
        assert_eq!(value, {
            let mut map = Map::new_in(alloc);
            map.insert(String::from_str_in("k", alloc), Value::Bool(true));
            Value::Map(map)
        });
    });
}
