//! Path selection precedes paging. Only the selected value sees skip.
//! A failed step returns the empty record PathError::InvalidStep.
use crate::{Ask, Describe, Field, Sample, Step};

fn invalid() -> Sample {
    Sample::Record {
        name: "PathError".to_string(), variant: Some("InvalidStep".to_string()),
        fields: Vec::new(), private: 0,
    }
}

impl Ask {
    fn tail(self) -> Ask {
        Ask { path: self.path.iter().skip(1).cloned().collect(), skip: self.skip, items: self.items, text: self.text, depth: self.depth }
    }

    fn child(self) -> Ask {
        Ask { path: Vec::new(), skip: 0, depth: self.depth.saturating_sub(1), items: self.items, text: self.text }
    }

    fn stop(self, ty: &str) -> Option<Sample> {
        if self.path.is_empty() && self.depth == 0 {
            return Some(Sample::Deeper { ty: ty.to_string() });
        }
        None
    }
}

fn opaque(ask: Ask, ty: &str) -> Sample {
    if !ask.path.is_empty() { return invalid(); }
    Sample::Opaque { ty: ty.to_string() }
}

macro_rules! scalar {
    ($($ty:ty),*) => {$(
        impl Describe for $ty {
            fn describe(self, ask: Ask) -> Sample {
                if !ask.path.is_empty() { return invalid(); }
                Sample::Number(self.to_string())
            }
        }
    )*};
}
scalar!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, f32, f64);

impl Describe for () {
    fn describe(self, ask: Ask) -> Sample {
        if ask.path.is_empty() { Sample::Unit } else { invalid() }
    }
}

impl Describe for bool {
    fn describe(self, ask: Ask) -> Sample {
        if ask.path.is_empty() { Sample::Bool(self) } else { invalid() }
    }
}

impl Describe for char {
    fn describe(self, ask: Ask) -> Sample {
        self.encode_utf8(&mut [0; 4]).describe(ask)
    }
}

impl Describe for String {
    fn describe(self, ask: Ask) -> Sample { self.as_str().describe(ask) }
}

fn offset(skip: u64, len: usize) -> usize {
    usize::try_from(skip).unwrap_or(usize::MAX).min(len)
}

impl Describe for str {
    fn describe(self, ask: Ask) -> Sample {
        if !ask.path.is_empty() { return invalid(); }
        let begin = self.ceil_char_boundary(offset(ask.skip, self.len()));
        let end = self.floor_char_boundary(begin.saturating_add(ask.text as usize).min(self.len()));
        Sample::Text { start: self[begin..end].to_string(), len: self.len() as u64 }
    }
}

impl Describe for [u8] {
    fn describe(self, ask: Ask) -> Sample {
        if !ask.path.is_empty() { return indexed(self, ask); }
        let begin = offset(ask.skip, self.len());
        let end = begin.saturating_add(ask.text as usize).min(self.len());
        Sample::Bytes { start: self[begin..end].to_vec(), len: self.len() as u64 }
    }
}

/// The callback seeks directly to an index. None ends the page without probing further.
/// Pass no length when counting would run a query.
pub fn sample_list(ask: Ask, ty: &str, move len: Option<u64>,
    move mut at: impl FnMut(u64, &Ask) -> Option<Sample>) -> Sample {
    if let Some(step) = ask.path.first() {
        let Step::Item(index) = step else { return invalid(); };
        if len.is_some_and(|n| index >= n) { return invalid(); }
        return at(index, &ask.tail()).unwrap_or_else(invalid);
    }
    if let Some(stop) = ask.stop(ty) { return stop; }
    let child = ask.child();
    let mut items = Vec::new();
    for i in 0..ask.items {
        let Some(index) = ask.skip.checked_add(i as u64) else { break; };
        if len.is_some_and(|n| index >= n) { break; }
        let Some(item) = at(index, &child) else { break; };
        items.push(move item);
    }
    Sample::List { items, len }
}

fn indexed<T: Describe>(values: &[T], ask: Ask) -> Sample {
    sample_list(ask, core::any::type_name::<[T]>(), Some(values.len() as u64), |i, child| {
        Some(values.get(usize::try_from(i).ok()?)?.describe(child))
    })
}

impl<T: Describe> Describe for [T] {
    default fn describe(self, ask: Ask) -> Sample { indexed(&self, ask) }
}

impl<T: Describe, const N: usize> Describe for [T; N] {
    fn describe(self, ask: Ask) -> Sample { self.as_slice().describe(ask) }
}

impl<T: Describe> Describe for Vec<T> {
    fn describe(self, ask: Ask) -> Sample { self.as_slice().describe(ask) }
}

impl<T: Describe + ?Sized> Describe for &T {
    fn describe(self, ask: Ask) -> Sample { (*self).describe(ask) }
}

impl<T: Describe + ?Sized> Describe for &mut T {
    fn describe(self, ask: Ask) -> Sample { (*self).describe(ask) }
}

impl<T: Describe + ?Sized> Describe for Box<T> {
    fn describe(self, ask: Ask) -> Sample { (*self).describe(ask) }
}

impl<T: Describe + ?Sized, A: core::alloc::Allocator> Describe for blaze_own::Rc<T, A> {
    fn describe(self, ask: Ask) -> Sample { (*self).describe(ask) }
}

impl<T: Describe + ?Sized, A: core::alloc::Allocator> Describe for blaze_own::Box<T, A> {
    fn describe(self, ask: Ask) -> Sample { (*self).describe(ask) }
}

impl<T: Describe, A: core::alloc::Allocator> Describe for blaze_own::Vec<T, A> {
    fn describe(self, ask: Ask) -> Sample { self.as_slice().describe(ask) }
}

// Keep specialization on one axis at a time. An explicit Describe always wins.
impl<T: core::marker::PointeeSized> Describe for T {
    default fn describe(self, ask: Ask) -> Sample { opaque(ask, "opaque") }
}

impl<T> Describe for T {
    default fn describe(self, ask: Ask) -> Sample { self.structure(ask) }
}

trait Structure {
    fn structure(self, ask: Ask) -> Sample;
}

impl<T> Structure for T {
    default fn structure(self, ask: Ask) -> Sample { self.enumeration(ask) }
}

trait Enumeration {
    fn enumeration(self, ask: Ask) -> Sample;
}

impl<T> Enumeration for T {
    default fn enumeration(self, ask: Ask) -> Sample {
        let name = core::any::type_name::<T>();
        // A sealed struct has no Struct witness. Read only its field count.
        let hidden = const {
            let id = core::mem::type_info::of::<T>();
            if let core::mem::type_info::TypeKind::Struct = &id.info().kind {
                Some(id.fields(0))
            } else { None }
        };
        if let Some(count) = hidden {
            if !ask.path.is_empty() { return invalid(); }
            if let Some(stop) = ask.stop(name) { return stop; }
            return Sample::Record {
                name: name.to_string(), variant: None, fields: Vec::new(),
                private: u32::try_from(count).unwrap_or(u32::MAX),
            };
        }
        opaque(ask, name)
    }
}

fn member<T: core::marker::PointeeSized>(mut out: Vec<Field>, ask: Ask, name: &str, value: &T) -> Option<Sample> {
    if let Some(step) = ask.path.first() {
        if let Step::Field(key) = step {
            if key.as_str() == name { return Some(Describe::describe(value, ask.tail())); }
        }
    } else {
        out.push(Field { name: name.to_string(), value: Describe::describe(value, ask.child()) });
    }
    None
}

impl<T: core::reflect::Struct> Structure for T {
    fn structure(self, ask: Ask) -> Sample {
        let name = core::any::type_name::<T>();
        if let Some(stop) = ask.stop(name) { return stop; }
        let mut out = Vec::new();
        inline for f in fields::<T>() {
            let item = &self.[f];
            if let Some(value) = member(mut out, ask, f.name, item) { return value; }
        }
        if !ask.path.is_empty() { return invalid(); }
        Sample::Record { name: name.to_string(), variant: None, fields: out, private: 0 }
    }
}

impl<T: core::reflect::Enum> Enumeration for T {
    fn enumeration(self, ask: Ask) -> Sample {
        let name = core::any::type_name::<T>();
        if let Some(stop) = ask.stop(name) { return stop; }
        inline for v in &self {
            let payload = v.payload;
            let mut out = Vec::new();
            inline for f in payload {
                if let Some(value) = member(mut out, ask, f.name, f) { return value; }
            }
            if !ask.path.is_empty() { return invalid(); }
            return Sample::Record {
                name: name.to_string(), variant: Some(v.name.to_string()), fields: out, private: 0,
            };
        }
        invalid()
    }
}

impl<T: Describe + ?Sized> Describe for alloc::rc::Rc<T> {
    fn describe(self, ask: Ask) -> Sample { (*self).describe(ask) }
}

impl<A: core::alloc::Allocator> Describe for blaze_own::String<A> {
    fn describe(self, ask: Ask) -> Sample { self.as_str().describe(ask) }
}

// A busy cell, like a lock or channel with hidden fields, needs no wait.
impl<T: Describe> Describe for core::cell::RefCell<T> {
    fn describe(self, ask: Ask) -> Sample {
        match self.try_borrow() {
            Ok(value) => (*value).describe(ask),
            Err(_) => opaque(ask, core::any::type_name::<Self>()),
        }
    }
}

impl<T> Describe for core::cell::Cell<T> {
    fn describe(self, ask: Ask) -> Sample { opaque(ask, core::any::type_name::<Self>()) }
}

fn entry<K: Describe, V: Describe>(key: &K, value: &V, ask: Ask) -> Sample {
    if let Some(stop) = ask.stop("Entry") { return stop; }
    let mut fields = Vec::new();
    if let Some(hit) = member(mut fields, ask, "key", key) { return hit; }
    if let Some(hit) = member(mut fields, ask, "value", value) { return hit; }
    if !ask.path.is_empty() { return invalid(); }
    Sample::Record { name: "Entry".to_string(), variant: None, fields, private: 0 }
}

fn entries<'a, K: Describe + 'a, V: Describe + 'a>(
    ask: Ask, name: &str, len: usize, move mut pairs: impl Iterator<Item = (&'a K, &'a V)>,
) -> Sample {
    // Map iterators can seek only forward. Skip once, without describing skipped entries.
    let mut next = 0;
    sample_list(ask, name, Some(len as u64), |i, child| {
        let (key, value) = pairs.nth(usize::try_from(i.checked_sub(next)?).ok()?)?;
        next = i.checked_add(1)?;
        Some(entry(key, value, child))
    })
}

impl<K: Describe, V: Describe, A: core::alloc::Allocator> Describe for blaze_own::BTreeMap<K, V, A> {
    fn describe(self, ask: Ask) -> Sample {
        entries(ask, core::any::type_name::<Self>(), self.len(), self.iter())
    }
}

impl<K: Describe, V: Describe, S, A: core::alloc::Allocator> Describe for blaze_hash::Map<K, V, S, A> {
    fn describe(self, ask: Ask) -> Sample {
        entries(ask, core::any::type_name::<Self>(), self.len(), self.iter())
    }
}

impl<K: Describe, V: Describe> Describe for alloc::collections::BTreeMap<K, V> {
    fn describe(self, ask: Ask) -> Sample {
        entries(ask, core::any::type_name::<Self>(), self.len(), self.iter())
    }
}

impl<T: Describe> Describe for blaze_own::cap::Rc<T> {
    fn describe(self, ask: Ask) -> Sample { (*self).describe(ask) }
}

impl<T: Describe> Describe for blaze_own::cap::Box<T> {
    fn describe(self, ask: Ask) -> Sample { (*self).describe(ask) }
}

impl<T: Describe> Describe for blaze_own::cap::Vec<T> {
    fn describe(self, ask: Ask) -> Sample { self.as_slice().describe(ask) }
}

impl Describe for blaze_own::cap::String {
    fn describe(self, ask: Ask) -> Sample { self.as_str().describe(ask) }
}

impl<K: Describe, V: Describe> Describe for blaze_own::cap::BTreeMap<K, V> {
    fn describe(self, ask: Ask) -> Sample {
        entries(ask, core::any::type_name::<Self>(), self.len(), self.iter())
    }
}

impl<K: Describe, V: Describe, S> Describe for blaze_hash::cap::Map<K, V, S> {
    fn describe(self, ask: Ask) -> Sample {
        entries(ask, core::any::type_name::<Self>(), self.len(), self.iter())
    }
}
