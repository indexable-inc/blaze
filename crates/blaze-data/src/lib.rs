//! The one format-neutral value: what blaze's formats read into and write from.
//!
//! A [`Value`] is not JSON, CBOR or TOML: each format is a reader and a writer over it
//! (`blaze-json`, `blaze-toml`, and blaze-cbor's deterministic CBOR for the agent API, rule 33).
//! It holds what all three can say, and each writer refuses, by a typed error naming the path,
//! what its format cannot (JSON has no bytes and no non-finite float, TOML no null):
//!
//! | variant | holds |
//! |---|---|
//! | `Null` | nothing |
//! | `Bool` | `bool` |
//! | `Int` | an [`Int`]: any `u64` or any `i64`, exactly, never through a float |
//! | `Float` | `f64`, any bits; equality is by bits, so `NaN == NaN` and `0.0 != -0.0` |
//! | `Text` | UTF-8 [`String`] |
//! | `Bytes` | [`Vec<u8>`](Vec) |
//! | `List` | values in order |
//! | `Map` | a [`Map`]: text keys, unique, in insertion order, with a sorted view |
//!
//! Build values without macros using [`Value::object_from`] for key-value pairs and
//! [`Value::array_from`] for items. [`Value::object_from_fields`] accepts [`Field`]s with
//! borrowed names. A repeated name replaces the value at its original position.
//!
//! For incremental construction, [`Value::record`] starts a [`RecordBuilder`] and
//! [`Value::array`] starts an [`ArrayBuilder`]. Both accept existing values or convert
//! borrowed inputs with [`ToValue`]. Call `build()` to finish. For example,
//! `Value::record(alloc).field("id", &7u64).opt_field("label", &label).build()`
//! omits the label when it is `None`.
//!
//! Implement [`FromValue`] with [`Cursor::fields`] and one [`Fields::take`] per required
//! field. Errors name the path (`a.b[3]: expected text, found integer`).
//!
//! Reading is strict by default: a key no field takes, a kind read as another, an integer
//! outside its type and a name outside an enum's variants are each refused with the path;
//! opting out is a call named for it ([`Cursor::fields_allowing_extra`],
//! [`Cursor::f64_or_int`]). Every reader refuses a duplicate key, bytes after the value and
//! text that is not UTF-8.
//!
//! Nothing here recurses on a value's depth: [`Walk`] and [`Build`] keep their open containers
//! on a stack in a given allocator, every format's reader and writer goes through them, and
//! `Value`'s drop links parents through vacated child slots without allocating. So a value at
//! any depth a reader accepts is read, written, copied and dropped in a small stack. Cloning a
//! list or map uses the outer container's allocator for the traversal and all descendants.
//! Equality and diagnostic formatting borrow the outer allocator for their iterative walks.
//!
//! The legacy `value!` and `fields!` macros remain exported for compatibility until
//! external callers migrate.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
// Each core module is marked `#![blaze::sans_io]`, not the crate: a tool attribute is an
// expansion, and one on the crate root makes the `#[macro_export]` macros macro-expanded, which
// the crate itself then cannot name by `$crate::` path (the macros module stays unmarked; it
// holds no code).
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

mod builder;
mod macros;
mod frame_types;
mod lossy;
mod map;
mod path;
mod plant;
#[cfg(not(blaze_stage0_rustc))]
pub mod pointer;
pub mod reflect;
mod traits;
#[cfg(feature = "std")]
mod std_types;
mod value;
mod walk;

#[cfg(test)]
mod frame_types_tests;
#[cfg(test)]
mod lossy_tests;
#[cfg(test)]
mod tests;

#[cfg(test)]
mod test_support {
    #[track_caller]
    pub(crate) fn ok<T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
        match result {
            Ok(value) => value,
            Err(error) => panic!("expected success, got {error:?}"),
        }
    }

    #[track_caller]
    pub(crate) fn some<T>(option: Option<T>) -> T {
        let Some(value) = option else { panic!("expected Some, got None") };
        value
    }

    #[track_caller]
    pub(crate) fn err<T, E>(result: Result<T, E>) -> E {
        let Err(error) = result else { panic!("expected an error, got Ok") };
        error
    }
}

pub use builder::{ArrayBuilder, Field, RecordBuilder};
pub use lossy::{
    Decoded, FromValueLossy, IsolatedList, ItemOutcome, LossyFields, LossyPlant,
    decode_list_isolated, decode_lossy, decode_strict, decode_versioned_str, merge_unknown_into,
    merge_unknown_into_planted,
};
pub use map::{Map, Taken};
pub use plant::DataPlant;
pub use path::{At, Cursor, Extra, Fields, Shape, ShapeError, Step, write_step};
pub use reflect::{FieldDesc, ReflectType, TypeReflect, TypeTag};
pub use traits::{FromValue, ToValue};
pub use value::{Int, Kind, Value};
pub use walk::{Build, Order, Visit, Walk};

/// What `value!` expands to; not an interface.
#[doc(hidden)]
pub mod __private {
    use core::alloc::Allocator;

    pub use blaze_own::{String, Vec};

    use crate::{Map, Value};

    /// `value` as a value of `alloc`'s type.
    #[inline(always)]
    pub fn of<A: Allocator>(_alloc: &A, value: Value<A>) -> Value<A> {
        value
    }

    /// `key` into `map`, a later one replacing an earlier one as a literal's would.
    pub fn insert<A: Allocator + Clone, K: AsRef<str> + ?Sized>(
        map: &mut Map<A>,
        key: &K,
        value: Value<A>,
        alloc: &A,
    ) {
        map.insert(blaze_own::String::from_str_in(key.as_ref(), alloc.clone()), value);
    }
}
