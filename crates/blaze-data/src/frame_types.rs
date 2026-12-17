//! [`ToValue`] borrows capability and arena containers and copies their contents into the
//! destination allocator. Vectors and strings encode independently of index width.
//! Boxes encode their contents. Flat sets and maps preserve key order in the
//! resulting list or [`Map`], so hash iteration order never reaches the output.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{FrameBox, FrameSortedMap, FrameSortedSet, LenIdx, String, cap};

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

impl<A: Allocator + Clone, T: ToValue<A> + ?Sized> ToValue<A> for FrameBox<'_, T> {
    fn to_value(&self, alloc: A) -> Value<A> {
        (**self).to_value(alloc)
    }
}

impl<A: Allocator + Clone, T: ToValue<A>> ToValue<A> for cap::FlatSet<T> {
    fn to_value(&self, alloc: A) -> Value<A> {
        self.as_slice().to_value(alloc)
    }
}

impl<A: Allocator + Clone, K: AsRef<str>, V: ToValue<A>> ToValue<A> for cap::FlatMap<K, V> {
    fn to_value(&self, alloc: A) -> Value<A> {
        sorted_map_value(self.as_slice(), alloc)
    }
}

impl<A: Allocator + Clone, T: ToValue<A>> ToValue<A> for FrameSortedSet<'_, T> {
    fn to_value(&self, alloc: A) -> Value<A> {
        self.as_slice().to_value(alloc)
    }
}

impl<A: Allocator + Clone, K: AsRef<str>, V: ToValue<A>> ToValue<A> for FrameSortedMap<'_, K, V> {
    fn to_value(&self, alloc: A) -> Value<A> {
        sorted_map_value(self.as_slice(), alloc)
    }
}

fn sorted_map_value<A: Allocator + Clone, K: AsRef<str>, V: ToValue<A>>(entries: &[(K, V)], alloc: A) -> Value<A> {
    let mut map = Map::with_capacity_in(entries.len(), alloc.clone());
    for (key, value) in entries {
        // Distinct keys can spell the same text. As in value! maps, the last value wins.
        let key = String::from_str_in(key.as_ref(), alloc.clone());
        drop(map.insert(key, value.to_value(alloc.clone())));
    }
    Value::Map(map)
}
