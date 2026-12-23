//! The check runs once. Both borrows live through the failure call so
//! even a temporary can be printed without copying it.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(intrinsics, rustc_attrs, specialization, custom_inner_attributes, register_tool)]
#![register_tool(blaze)]

#![allow(internal_features, incomplete_features)]

pub mod test_asserts;

use core::fmt::{self, Debug, Formatter};

#[rustc_intrinsic]
const fn blaze_source_of<F>() -> &'static str;

#[track_caller]
#[rustc_diagnostic_item = "blaze_assert"]
pub fn assert<F: FnOnce() -> bool>(code check: F) {
    if !check() {
        core::panic!("assertion failed: {}", blaze_source_of::<F>());
    }
}

struct Side<'a, T: ?Sized>(&'a T);

impl<T: ?Sized> Debug for Side<'_, T> {
    default fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(core::any::type_name::<T>())
    }
}

impl<T: Debug + ?Sized> Debug for Side<'_, T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Debug::fmt(self.0, f)
    }
}

#[doc(hidden)]
#[cold]
#[track_caller]
#[rustc_diagnostic_item = "blaze_assert_failed"]
pub fn failed<L: ?Sized, R: ?Sized>(source: &str, left: &L, right: &R) -> ! {
    core::panic!("assertion failed: {}\n  left: {:?}\n right: {:?}", source, Side(left), Side(right))
}

#[cfg(test)]
mod tests {
    use super::assert;

    #[test]
    fn comparison_borrows_both_temporaries_once_in_order() {
        let mut count = 0;
        assert({ count += 1; count } < { count += 1; count });
        assert(count == 2);
    }

    #[test]
    #[should_panic(expected = "assertion failed: false")]
    fn boolean_failure() {
        assert(false);
    }

    #[test]
    #[should_panic(expected = "assertion failed: 3 <= 2\n  left: 3\n right: 2")]
    fn comparison_failure() {
        assert(3 <= 2);
    }

    struct Opaque;

    impl PartialEq<i32> for Opaque {
        fn eq(&self, _: &i32) -> bool {
            false
        }
    }

    #[test]
    #[should_panic(expected = "Opaque\n right: 42")]
    fn debug_is_selected_independently_for_each_side() {
        assert(Opaque == 42);
    }
}
