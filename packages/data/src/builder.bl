//! Construct values from iterators or one field or item at a time.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{AllocFailure, Refused, String, Vec};

use crate::{Map, ToValue, Value};

impl<A: Allocator + Clone> Value<A> {
    /// Encode a borrowed value in the given allocator.
    pub fn from_in<T: ToValue<A> + ?Sized>(value: &T, alloc: A) -> Self {
        value.to_value(alloc)
    }

    /// Copy UTF-8 text into the given allocator.
    pub fn text(text: &str, alloc: A) -> Self {
        Self::Text(String::from_str_in(text, alloc))
    }

    /// Construct an empty list.
    pub fn empty_array(alloc: A) -> Self {
        Self::List(Vec::new_in(alloc))
    }

    /// Construct an empty map.
    pub fn empty_object(alloc: A) -> Self {
        Self::Map(Map::new_in(alloc))
    }

    /// Collect bytes into a binary value in iteration order.
    pub fn bytes_from<I: IntoIterator<Item = u8>>(items: I, alloc: A) -> Self {
        Self::Bytes(Vec::from_iter_in(items, alloc))
    }

    /// Move values into a list in iteration order.
    pub fn array_from<I: IntoIterator<Item = Value<A>>>(items: I, alloc: A) -> Self {
        let iter = items.into_iter();
        let mut array = Vec::with_capacity_in(iter.size_hint().0, alloc);
        for value in iter {
            array.push(value);
        }
        Self::List(array)
    }

    /// Copy keys and move values into a map. Repeated keys keep their first
    /// position and take their last value.
    pub fn object_from<K: AsRef<str>, I: IntoIterator<Item = (K, Value<A>)>>(
        entries: I,
        alloc: A,
    ) -> Self {
        let iter = entries.into_iter();
        let mut map = Map::with_capacity_in(iter.size_hint().0, alloc.clone());
        for (name, value) in iter {
            let key = String::from_str_in(name.as_ref(), alloc.clone());
            drop(map.insert(key, value));
        }
        Self::Map(map)
    }

    /// Build a map from named values with the same ordering as [`Self::object_from`].
    pub fn object_from_fields<'a, I: IntoIterator<Item = Field<'a, A>>>(
        fields: I,
        alloc: A,
    ) -> Self {
        Self::object_from(fields.into_iter().map(|field| (field.name, field.value)), alloc)
    }

    /// Start a map with named fields.
    pub fn record(alloc: A) -> RecordBuilder<A> {
        RecordBuilder::new(alloc)
    }

    /// Start a list of values.
    pub fn array(alloc: A) -> ArrayBuilder<A> {
        ArrayBuilder::new(alloc)
    }
}

/// A borrowed name and an owned value for [`Value::object_from_fields`].
pub struct Field<'a, A: Allocator> {
    pub name: &'a str,
    pub value: Value<A>,
}

impl<'a, A: Allocator> Field<'a, A> {
    /// Pair a name with an existing value.
    pub fn new(name: &'a str, value: Value<A>) -> Self {
        Self { name, value }
    }

    /// Encode a borrowed value and pair it with a name.
    pub fn of<T: ToValue<A> + ?Sized>(name: &'a str, value: &T, alloc: A) -> Self
    where
        A: Clone,
    {
        Self::new(name, value.to_value(alloc))
    }
}

/// Build a map in insertion order. Repeated names replace values in place.
pub struct RecordBuilder<A: Allocator + Clone> {
    map: Map<A>,
}

impl<A: Allocator + Clone> RecordBuilder<A> {
    /// Start an empty record.
    pub fn new(alloc: A) -> Self {
        Self { map: Map::new_in(alloc) }
    }

    /// Reserve space for `capacity` fields.
    pub fn with_capacity(capacity: usize, alloc: A) -> Self {
        Self { map: Map::with_capacity_in(capacity, alloc) }
    }

    /// Encode and insert a field.
    pub fn field<T: ToValue<A> + ?Sized>(mut self, name: impl AsRef<str>, value: &T) -> Self {
        self.push_field(name, value);
        self
    }

    /// Insert an existing value without copying it.
    pub fn entry(mut self, name: impl AsRef<str>, value: Value<A>) -> Self {
        self.push_entry(name, value);
        self
    }

    /// Insert a present field. `None` leaves the record unchanged.
    pub fn opt_field<T: ToValue<A>>(mut self, name: impl AsRef<str>, value: &Option<T>) -> Self {
        self.push_opt_field(name, value);
        self
    }

    /// Encode and insert a field through a mutable borrow.
    pub fn push_field<T: ToValue<A> + ?Sized>(
        &mut self,
        name: impl AsRef<str>,
        value: &T,
    ) -> &mut Self {
        let value = value.to_value(self.map.allocator().clone());
        self.push_entry(name, value)
    }

    /// Copy the name and move the value into the record.
    pub fn push_entry(&mut self, name: impl AsRef<str>, value: Value<A>) -> &mut Self {
        let key = String::from_str_in(name.as_ref(), self.map.allocator().clone());
        drop(self.map.insert(key, value));
        self
    }

    /// Insert a present field through a mutable borrow, skipping `None`.
    pub fn push_opt_field<T: ToValue<A>>(
        &mut self,
        name: impl AsRef<str>,
        value: &Option<T>,
    ) -> &mut Self {
        if let Some(value) = value {
            self.push_field(name, value);
        }
        self
    }

    /// Take the completed map.
    pub fn build_map(self) -> Map<A> {
        self.map
    }

    /// Finish the record as a map value.
    pub fn build(self) -> Value<A> {
        Value::Map(self.build_map())
    }
}

/// Build a list in insertion order.
pub struct ArrayBuilder<A: Allocator + Clone> {
    items: Vec<Value<A>, A>,
}

impl<A: Allocator + Clone> ArrayBuilder<A> {
    /// Start an empty list.
    pub fn new(alloc: A) -> Self {
        Self { items: Vec::new_in(alloc) }
    }

    /// Reserve space for `capacity` items.
    pub fn with_capacity(capacity: usize, alloc: A) -> Self {
        Self { items: Vec::with_capacity_in(capacity, alloc) }
    }

    // Build directly in the final Value::List allocation, including on fallible reads.
    pub(crate) fn try_with_capacity(capacity: usize, alloc: A) -> Result<Self, AllocFailure> {
        Ok(Self { items: Vec::try_with_capacity_in(capacity, alloc)? })
    }

    pub(crate) fn try_push_value(&mut self, value: Value<A>) -> Result<(), Refused<Value<A>>> {
        self.items.try_push(value)
    }

    /// Encode and append an item.
    pub fn item<T: ToValue<A> + ?Sized>(mut self, value: &T) -> Self {
        self.push_item(value);
        self
    }

    /// Append an existing value without copying it.
    pub fn value(mut self, value: Value<A>) -> Self {
        self.push_value(value);
        self
    }

    /// Encode and append an item through a mutable borrow.
    pub fn push_item<T: ToValue<A> + ?Sized>(&mut self, value: &T) -> &mut Self {
        let value = value.to_value(self.items.allocator().clone());
        self.push_value(value)
    }

    /// Move a value into the list through a mutable borrow.
    pub fn push_value(&mut self, value: Value<A>) -> &mut Self {
        self.items.push(value);
        self
    }

    /// Take the completed vector.
    pub fn build_vec(self) -> Vec<Value<A>, A> {
        self.items
    }

    /// Finish the array as a list value.
    pub fn build(self) -> Value<A> {
        Value::List(self.build_vec())
    }
}
