//! [`ToValue`] borrows capability and arena containers and copies their contents into the
//! destination allocator. The representation is independent of the source index width:
//!
//! - `cap::VecIdx<T, I>`, `FrameVec<T>`: a list, as `Vec<T, B>` (through `[T]`);
//! - `cap::StringIdx<I>`, `FrameString`: text, as `String<B>`;
//! - `cap::Box<T>`, `FrameBox<T>`: the boxed value's own, as `&T`;
//! - `FrameSortedSet<T>`: a list in the set's order, as the `Vec` of its sorted values;
//! - `FrameSortedMap<K, V>`, text keys: a [`Map`] whose entries go in in key order, as a hand
//!   impl over a `BTreeMap<String, V>` writes it (harness-proto msg.rs `text_map`), so the
//!   insertion order and the sorted view agree.
//!
//! blaze-hash's `FrameMap` / `FrameSet` get none: their iteration order is the hash's, and a
//! value is what a report or a record is encoded from (v3 section 4: map order never reaches
//! output). A caller sorts its entries (`FrameSortedMap::from_sorted`) and writes that.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{FrameBox, FrameSortedMap, FrameSortedSet, FrameString, FrameVec, LenIdx, String, cap};

use crate::{Map, ToValue, Value};

impl<A: Allocator + Clone, T: ToValue<A>, I: LenIdx> ToValue<A> for cap::VecIdx<T, I> {
    fn to_value(&self, alloc: A) -> Value<A> {
        self.as_slice().to_value(alloc)
    }
}

impl<A: Allocator + Clone, I: LenIdx> ToValue<A> for cap::StringIdx<I> {
    fn to_value(&self, alloc: A) -> Value<A> {
        self.as_str().to_value(alloc)
    }
}

impl<A: Allocator + Clone, T: ToValue<A>> ToValue<A> for cap::Box<T> {
    fn to_value(&self, alloc: A) -> Value<A> {
        (**self).to_value(alloc)
    }
}

impl<A: Allocator + Clone, T: ToValue<A>> ToValue<A> for FrameVec<'_, T> {
    fn to_value(&self, alloc: A) -> Value<A> {
        self.as_slice().to_value(alloc)
    }
}

impl<A: Allocator + Clone> ToValue<A> for FrameString<'_> {
    fn to_value(&self, alloc: A) -> Value<A> {
        self.as_str().to_value(alloc)
    }
}

impl<A: Allocator + Clone, T: ToValue<A> + ?Sized> ToValue<A> for FrameBox<'_, T> {
    fn to_value(&self, alloc: A) -> Value<A> {
        (**self).to_value(alloc)
    }
}

impl<A: Allocator + Clone, T: ToValue<A>> ToValue<A> for FrameSortedSet<'_, T> {
    fn to_value(&self, alloc: A) -> Value<A> {
        let mut list = blaze_own::Vec::with_capacity_in(self.len(), alloc.clone());
        for item in self.iter() {
            list.push(item.to_value(alloc.clone()));
        }
        Value::List(list)
    }
}

impl<A: Allocator + Clone, K: AsRef<str>, V: ToValue<A>> ToValue<A> for FrameSortedMap<'_, K, V> {
    fn to_value(&self, alloc: A) -> Value<A> {
        let mut map = Map::with_capacity_in(self.len(), alloc.clone());
        for (key, value) in self.iter() {
            let replaced = map.insert(String::from_str_in(key.as_ref(), alloc.clone()), value.to_value(alloc.clone()));
            assert!(
                replaced.is_none(),
                "ToValue for FrameSortedMap: two keys spell the text {:?} (the key type's order is not its text's)",
                key.as_ref()
            );
        }
        Value::Map(map)
    }
}
