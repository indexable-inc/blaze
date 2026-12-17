//! The wire shapes every type here is written and read in, in one place: what serde's derive gave them before, kept
//! byte for byte (the fixtures in `fixtures/` hold it).
//!
//! - A struct is a map, one key per field named as the field; a tagged enum is that map with its tag key (`t`, `op`,
//!   `ev`, `reply`) naming the variant in snake case; a newtype variant's struct writes its fields beside the tag.
//! - Writing ([`Out`]): a field left out when it holds its "nothing" (an `Option`'s `None`, an empty list or text, a
//!   `false`) only where serde had `skip_serializing_if`; every other field always, `None` as null.
//! - Reading ([`record`]): keys a reader does not know are skipped, as serde's derive skipped them, so a newer peer's
//!   new optional field reaches an older one unharmed (a change an older reader would misread bumps
//!   [`crate::SCHEMA`] instead). A field with a default (serde's `default`) reads missing or null as it; any other
//!   missing field is refused naming its path. A float reads an integer too: dCBOR writes `2.0` as `2`.
#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_data::{Cursor, Fields, FromValue, Map, Shape, ShapeError, ToValue, Value};
use blaze_own::{DefaultIn, String};
use crate::OwnedVec;

/// Limit speculative allocation for incoming collections. Grow as entries are decoded.
pub(crate) const INITIAL_ENTRIES: usize = 256;

/// Copy protocol text into `alloc`.
#[must_use]
pub fn text<A: Allocator>(s: &str, alloc: A) -> String<A> {
    String::from_str_in(s, alloc)
}

/// Copy optional protocol text into `alloc`.
#[must_use]
pub fn opt_text<A: Allocator>(s: Option<&str>, alloc: A) -> Option<String<A>> {
    s.map(|s| text(s, alloc))
}

/// Copy a list and its strings into `alloc`.
#[must_use]
pub fn texts<S: AsRef<str>, A: Allocator + Clone>(v: &[S], alloc: A) -> OwnedVec<String<A>, A> {
    let mut out = OwnedVec::with_capacity_in(v.len().min(INITIAL_ENTRIES), alloc.clone());
    for s in v {
        out.push(text(s.as_ref(), alloc.clone()));
    }
    out
}

/// A map being written, one call per field.
pub(crate) struct Out<A: Allocator + Clone> {
    map: Map<A>,
    alloc: A,
}

impl<A: Allocator + Clone> Out<A> {
    pub(crate) fn new(alloc: A) -> Self {
        Self { map: Map::new_in(alloc.clone()), alloc }
    }

    pub(crate) fn alloc(&self) -> A {
        self.alloc.clone()
    }

    pub(crate) fn tag(&mut self, key: &str, name: &str) -> &mut Self {
        self.field(key, name)
    }

    /// `key: v`, always.
    pub(crate) fn field<T: ToValue<A> + ?Sized>(&mut self, key: &str, v: &T) -> &mut Self {
        let value = v.to_value(self.alloc.clone());
        self.map.insert(text(key, self.alloc.clone()), value);
        self
    }

    /// `key: v` unless `v` is `None` (serde's `skip_serializing_if = "Option::is_none"`).
    pub(crate) fn some<T: ToValue<A>>(&mut self, key: &str, v: &Option<T>) -> &mut Self {
        if let Some(v) = v {
            self.field(key, v);
        }
        self
    }

    /// `key: v` unless `v` is empty text (`skip_serializing_if = "String::is_empty"`).
    pub(crate) fn text_unless_empty(&mut self, key: &str, v: &str) -> &mut Self {
        if !v.is_empty() {
            self.field(key, v);
        }
        self
    }

    /// `key: v` unless `v` is an empty list (`skip_serializing_if = "Vec::is_empty"`).
    pub(crate) fn list_unless_empty<T: ToValue<A>>(&mut self, key: &str, v: &[T]) -> &mut Self {
        if !v.is_empty() {
            self.field(key, v);
        }
        self
    }

    /// `key: true` unless it is false (`skip_serializing_if = "Not::not"`).
    pub(crate) fn unless_false(&mut self, key: &str, v: bool) -> &mut Self {
        if v {
            self.field(key, &v);
        }
        self
    }

    /// `key: v`, `v` a value written already (a nested map, a list built by the caller).
    pub(crate) fn value(&mut self, key: &str, v: Value<A>) -> &mut Self {
        self.map.insert(text(key, self.alloc.clone()), v);
        self
    }

    /// Every entry of `m` beside the fields (serde's `flatten` of an open record).
    pub(crate) fn entries<B: Allocator>(&mut self, m: &Map<B>) -> &mut Self {
        for (key, value) in m.iter() {
            self.map.insert(text(key, self.alloc.clone()), value.copy_in(self.alloc.clone()));
        }
        self
    }

    pub(crate) fn done(self) -> Value<A> {
        Value::Map(self.map)
    }
}

/// A map read as a struct, skipping the keys `read` does not take (see the module).
pub(crate) fn record<T, A: Allocator + Clone>(
    c: &Cursor<'_, '_, A>,
    read: impl FnOnce(&Fields<'_, '_, '_, A>) -> Result<T, ShapeError<A>>,
) -> Result<T, ShapeError<A>> {
    // The keys not taken are a newer peer's fields (or a tag an outer reader took): skipped, as serde skipped them.
    c.fields_allowing_extra(read).map(|(value, _skipped)| value)
}

/// The field `key`, its default (`DefaultIn`) when missing or null: serde's `#[serde(default)]`.
pub(crate) fn or_default<T: FromValue<A> + DefaultIn<A>, A: Allocator + Clone>(
    f: &Fields<'_, '_, '_, A>,
    key: &'static str,
    alloc: &A,
) -> Result<T, ShapeError<A>> {
    Ok(match f.take_opt(key)? {
        Some(v) => v,
        None => T::default_in(alloc.clone()),
    })
}

/// The field `key` as an open record, null when missing (`#[serde(default)] value: Value`).
pub(crate) fn value_or_null<A: Allocator + Clone>(f: &Fields<'_, '_, '_, A>, key: &'static str) -> Result<Value<A>, ShapeError<A>> {
    Ok(f.take_opt::<Value<A>>(key)?.unwrap_or(Value::Null))
}

/// A float field, an integer read as the float it is.
pub(crate) fn float<A: Allocator + Clone>(f: &Fields<'_, '_, '_, A>, key: &'static str) -> Result<f64, ShapeError<A>> {
    finite_value(&f.cursor(key)?)
}

fn finite_value<A: Allocator + Clone>(c: &Cursor<'_, '_, A>) -> Result<f64, ShapeError<A>> {
    let x = c.f64_or_int()?;
    if !x.is_finite() {
        return Err(c.error(Shape::OutOfRange { ty: "f64" }));
    }
    Ok(x)
}

/// A float field that may be missing or null.
pub(crate) fn float_opt<A: Allocator + Clone>(f: &Fields<'_, '_, '_, A>, key: &'static str) -> Result<Option<f64>, ShapeError<A>> {
    match f.cursor_opt(key)? {
        Some(c) if !c.is_null() => finite_value(&c).map(Some),
        Some(_) | None => Ok(None),
    }
}

/// A float field, 0 when missing or null (`#[serde(default)] x: f32`).
pub(crate) fn single_or_zero<A: Allocator + Clone>(f: &Fields<'_, '_, '_, A>, key: &'static str) -> Result<f32, ShapeError<A>> {
    match f.cursor_opt(key)? {
        Some(c) if !c.is_null() => single_value(&c),
        Some(_) | None => Ok(0.0),
    }
}

/// A single-precision float field: the double read, narrowed as serde's `f32` narrowed it.
pub(crate) fn single<A: Allocator + Clone>(f: &Fields<'_, '_, '_, A>, key: &'static str) -> Result<f32, ShapeError<A>> {
    single_value(&f.cursor(key)?)
}

fn single_value<A: Allocator + Clone>(c: &Cursor<'_, '_, A>) -> Result<f32, ShapeError<A>> {
    bstd::ecs::guarded::f64_to_f32_no_cast(c.f64_or_int()?).ok_or_else(|| c.error(Shape::OutOfRange { ty: "f32" }))
}

/// A pair of `u32`s, written as a list of two (`[u32; 2]`).
pub(crate) fn pair<A: Allocator + Clone>(c: &Cursor<'_, '_, A>) -> Result<[u32; 2], ShapeError<A>> {
    let list = c.list()?;
    if list.len() != 2 {
        return Err(c.error(Shape::Invalid { ty: "[u32; 2]" }));
    }
    Ok([c.index(0)?.get()?, c.index(1)?.get()?])
}

/// A `[u32; 2]` field, which must be there.
pub(crate) fn pair_field<A: Allocator + Clone>(f: &Fields<'_, '_, '_, A>, key: &'static str) -> Result<[u32; 2], ShapeError<A>> {
    pair(&f.cursor(key)?)
}

/// A `[u32; 2]` field that may be missing or null.
pub(crate) fn pair_opt<A: Allocator + Clone>(f: &Fields<'_, '_, '_, A>, key: &'static str) -> Result<Option<[u32; 2]>, ShapeError<A>> {
    match f.cursor_opt(key)? {
        Some(c) if !c.is_null() => pair(&c).map(Some),
        Some(_) | None => Ok(None),
    }
}

/// The text of tag `key`, which must be there.
pub(crate) fn tag<'v, A: Allocator + Clone>(c: &Cursor<'v, '_, A>, key: &'static str) -> Result<&'v str, ShapeError<A>> {
    c.field(key)?.text()
}

/// The refusal of tag `key` naming no variant of `known`: the name, the closest, and the known ones.
pub(crate) fn unknown_tag<A: Allocator + Clone>(c: &Cursor<'_, '_, A>, key: &'static str, known: &[&str]) -> ShapeError<A> {
    match c.field(key) {
        Ok(t) => match t.one_of(known) {
            Err(e) => e,
            Ok(_) => t.error(Shape::UnknownVariant),
        },
        Err(e) => e,
    }
}

/// The entries of the map at `c` but those under the keys `consumed` (an outer reader's tags): serde's `flatten`
/// into an open record.
pub(crate) fn rest<A: Allocator + Clone>(c: &Cursor<'_, '_, A>, consumed: &[&str]) -> Result<Map<A>, ShapeError<A>> {
    let map = c.map()?;
    let alloc = c.alloc().clone();
    let mut out = Map::with_capacity_in(map.len().min(INITIAL_ENTRIES), alloc.clone());
    for (key, value) in map.iter() {
        if !consumed.contains(&key) {
            out.insert(text(key, alloc.clone()), value.copy_in(alloc.clone()));
        }
    }
    Ok(out)
}

/// A unit enum written as its snake-case name: [`ToValue`] and [`FromValue`] from the one table of names.
macro_rules! names {
    ($ty:ident { $($variant:ident => $name:literal),* $(,)? }) => {
        impl $ty {
            /// Its name on the wire.
            #[must_use]
            pub const fn name(self) -> &'static str {
                match self {
                    $(Self::$variant => $name,)*
                }
            }

            /// Every name, in declaration order.
            pub const NAMES: &'static [&'static str] = &[$($name),*];
            const ALL: &'static [$ty] = &[$(Self::$variant),*];
        }

        impl<A: ::core::alloc::Allocator + ::core::clone::Clone> ::blaze_data::ToValue<A> for $ty {
            fn to_value(&self, alloc: A) -> ::blaze_data::Value<A> {
                ::blaze_data::Value::Text(::blaze_own::String::from_str_in(self.name(), alloc))
            }
        }

        impl<A: ::core::alloc::Allocator + ::core::clone::Clone> ::blaze_data::FromValue<A> for $ty {
            fn from_value(c: &::blaze_data::Cursor<'_, '_, A>) -> ::core::result::Result<Self, ::blaze_data::ShapeError<A>> {
                let i = c.one_of(Self::NAMES)?;
                Self::ALL.get(i).copied().ok_or_else(|| c.error(::blaze_data::Shape::UnknownVariant))
            }
        }
    };
}
pub(crate) use names;
