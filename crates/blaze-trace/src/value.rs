//! A field's value: a number as itself, text borrowed, anything else borrowed as `Display` or
//! `Debug` and formatted only by a sink that wants its text.
//!
//! [`ToValue`] is implemented for blaze-own's `String`, `Box`, `Arc` and `Rc` over any allocator,
//! and still for `alloc`'s `String`, `Cow<str>`, `Box`, `Arc` and `Rc`: those impls name the types
//! only (nothing here allocates), and exist because crates give such values as plain fields
//! today. They go when no caller gives one (each caller's crate on blaze-own's types).

// A core: a value borrowed from the site, read by a visitor; no allocation, no clock, no IO.
#![blaze::sans_io]

use alloc::{borrow::Cow, boxed::Box, rc::Rc, string::String, sync::Arc};
use core::{alloc::Allocator, fmt, num};

use blaze_own::Int as _;

use crate::field::{Field, Visit};

/// One field's value, borrowed from the site for the call that gives it to the sink.
#[derive(Clone, Copy)]
pub enum Value<'a> {
    I64(i64),
    U64(u64),
    F64(f64),
    Bool(bool),
    I128(i128),
    U128(u128),
    Str(&'a str),
    /// `field = ?value`.
    Debug(&'a dyn fmt::Debug),
    /// `field = %value`, and an event's message.
    Display(&'a dyn fmt::Display),
}

impl Value<'_> {
    /// Gives the value to `visitor`'s method of its type.
    pub fn visit(&self, field: &Field, visitor: &mut dyn Visit) {
        match *self {
            Value::I64(it) => visitor.record_i64(field, it),
            Value::U64(it) => visitor.record_u64(field, it),
            Value::F64(it) => visitor.record_f64(field, it),
            Value::Bool(it) => visitor.record_bool(field, it),
            Value::I128(it) => visitor.record_i128(field, it),
            Value::U128(it) => visitor.record_u128(field, it),
            Value::Str(it) => visitor.record_str(field, it),
            Value::Debug(it) => visitor.record_debug(field, it),
            Value::Display(it) => visitor.record_debug(field, &Shown(it)),
        }
    }
}

impl fmt::Debug for Value<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Value::I64(it) => it.fmt(f),
            Value::U64(it) => it.fmt(f),
            Value::F64(it) => it.fmt(f),
            Value::Bool(it) => it.fmt(f),
            Value::I128(it) => it.fmt(f),
            Value::U128(it) => it.fmt(f),
            Value::Str(it) => it.fmt(f),
            Value::Debug(it) => it.fmt(f),
            Value::Display(it) => it.fmt(f),
        }
    }
}

/// A `Display` value read through `Debug`: prints its `Display`.
struct Shown<'a>(&'a dyn fmt::Display);

impl fmt::Debug for Shown<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// A field declared and given no value yet: `krate = field::Empty`, then `span.record(..)`.
#[derive(Clone, Copy, Debug)]
pub struct Empty;

/// What a plain field (`field = value`, or `field` alone) may hold: numbers, text, and those
/// behind a reference, a box or an `Option` (`None` is no value). Anything else is written
/// `%value` or `?value`.
pub trait ToValue {
    fn to_value(&self) -> Option<Value<'_>>;
}

impl ToValue for i8 {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::I64(i64::from(*self)))
    }
}

impl ToValue for num::NonZero<i8> {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::I64(i64::from(self.get())))
    }
}

impl ToValue for i16 {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::I64(i64::from(*self)))
    }
}

impl ToValue for num::NonZero<i16> {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::I64(i64::from(self.get())))
    }
}

impl ToValue for i32 {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::I64(i64::from(*self)))
    }
}

impl ToValue for num::NonZero<i32> {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::I64(i64::from(self.get())))
    }
}

impl ToValue for i64 {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::I64(*self))
    }
}

impl ToValue for num::NonZero<i64> {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::I64(self.get()))
    }
}

impl ToValue for isize {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::I64((*self).widen_to::<i64>()))
    }
}

impl ToValue for num::NonZero<isize> {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::I64(self.get().widen_to::<i64>()))
    }
}

impl ToValue for u8 {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::U64(u64::from(*self)))
    }
}

impl ToValue for num::NonZero<u8> {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::U64(u64::from(self.get())))
    }
}

impl ToValue for u16 {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::U64(u64::from(*self)))
    }
}

impl ToValue for num::NonZero<u16> {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::U64(u64::from(self.get())))
    }
}

impl ToValue for u32 {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::U64(u64::from(*self)))
    }
}

impl ToValue for num::NonZero<u32> {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::U64(u64::from(self.get())))
    }
}

impl ToValue for u64 {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::U64(*self))
    }
}

impl ToValue for num::NonZero<u64> {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::U64(self.get()))
    }
}

impl ToValue for usize {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::U64((*self).widen_to::<u64>()))
    }
}

impl ToValue for num::NonZero<usize> {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::U64(self.get().widen_to::<u64>()))
    }
}

impl ToValue for f32 {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::F64(f64::from(*self)))
    }
}

impl ToValue for f64 {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::F64(*self))
    }
}

impl ToValue for i128 {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::I128(*self))
    }
}

impl ToValue for num::NonZero<i128> {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::I128(self.get()))
    }
}

impl ToValue for u128 {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::U128(*self))
    }
}

impl ToValue for num::NonZero<u128> {
    #[inline]
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::U128(self.get()))
    }
}

impl ToValue for bool {
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::Bool(*self))
    }
}

impl ToValue for str {
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::Str(self))
    }
}

impl ToValue for String {
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::Str(self))
    }
}

impl ToValue for Cow<'_, str> {
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::Str(self))
    }
}

impl ToValue for fmt::Arguments<'_> {
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::Display(self))
    }
}

impl ToValue for dyn core::error::Error + 'static {
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::Display(self))
    }
}

impl ToValue for Empty {
    fn to_value(&self) -> Option<Value<'_>> {
        None
    }
}

impl<T: ToValue> ToValue for Option<T> {
    fn to_value(&self) -> Option<Value<'_>> {
        self.as_ref()?.to_value()
    }
}

impl<T: ToValue + ?Sized> ToValue for &T {
    fn to_value(&self) -> Option<Value<'_>> {
        (**self).to_value()
    }
}

impl<T: ToValue + ?Sized> ToValue for &mut T {
    fn to_value(&self) -> Option<Value<'_>> {
        (**self).to_value()
    }
}

impl<T: ToValue + ?Sized> ToValue for Box<T> {
    fn to_value(&self) -> Option<Value<'_>> {
        (**self).to_value()
    }
}

impl<T: ToValue + ?Sized> ToValue for Arc<T> {
    fn to_value(&self) -> Option<Value<'_>> {
        (**self).to_value()
    }
}

impl<T: ToValue + ?Sized> ToValue for Rc<T> {
    fn to_value(&self) -> Option<Value<'_>> {
        (**self).to_value()
    }
}

impl<A: Allocator> ToValue for blaze_own::String<A> {
    fn to_value(&self) -> Option<Value<'_>> {
        Some(Value::Str(self))
    }
}

impl<T: ToValue + ?Sized, A: Allocator> ToValue for blaze_own::Box<T, A> {
    fn to_value(&self) -> Option<Value<'_>> {
        (**self).to_value()
    }
}

impl<T: ToValue + ?Sized, A: Allocator> ToValue for blaze_own::Arc<T, A> {
    fn to_value(&self) -> Option<Value<'_>> {
        (**self).to_value()
    }
}

impl<T: ToValue + ?Sized, A: Allocator> ToValue for blaze_own::Rc<T, A> {
    fn to_value(&self) -> Option<Value<'_>> {
        (**self).to_value()
    }
}
