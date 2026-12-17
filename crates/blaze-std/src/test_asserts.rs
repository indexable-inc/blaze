//! `bstd::test::assert_eq!`, `assert_ne!`, [`expect_err`] and [`expect_ok`]: a test's
//! comparisons and `Result` checks that print what they saw through blaze-text's reflection
//! debug ([`Writes::debug`]), so the types a test compares need no `#[derive(Debug)]` and no
//! `Debug` impl kept only for tests (core's `assert_eq!` and `Result::unwrap_err` ask
//! `T: Debug` of every value they might print).
//!
//! | was | is |
//! |---|---|
//! | `assert_eq!(a, b)` | `assert_eq!(a, b)` with `use bstd::test::assert_eq;` |
//! | `assert_eq!(a, b, "lesson {n}")` | `assert_eq!(a, b, show_with(\|o\| _ = o.str("lesson ").int(n)))` |
//! | `assert_eq!(a, b, "plain words")` | the same: a `&str` is a [`Show`] |
//! | `assert_ne!(..)` | `assert_ne!(..)`, the same forms |
//! | `r.unwrap_err()` | `expect_err(r)` |
//! | take the success value of a `Result` | `expect_ok(r)` |
//!
//! The message is one expression of any [`Show`] type, not a format string: a literal's
//! `{}` and `{x}` are printed as they are. It is evaluated only when the assertion fails, as
//! core's is. The panic text is core's, byte for byte for a type whose derived `Debug` would
//! have printed the same (blaze-text's debug form is core's):
//!
//! ```text
//! assertion `left == right` failed: <message>
//!   left: <left's debug form>
//!  right: <right's debug form>
//! ```
//!
//! Each failure is one call of a `#[cold]` `#[track_caller]` function that is not generic
//! ([`failed`], [`unexpected`]); the expansion holds only the comparison and one closure a
//! side, which is the one piece generic over the compared type. The panic reaches core's
//! `panic!` once there, as `"{}"` of [`Shown`]: core has no panic entry that takes a text
//! written by a `Put`, and this is the one `fmt` crossing.

use blaze_text::{Put, Shown, Writes, show_with};

#[doc(hidden)]
pub use blaze_text::{Put as __Put, Show as __Show, Writes as __Writes};

/// A side of a failed check, written on demand: the closure the macro built over the value.
#[doc(hidden)]
pub type Side<'a> = &'a dyn Fn(&mut dyn Put);

/// Which comparison failed: how its message spells it.
#[doc(hidden)]
#[derive(Clone, Copy)]
pub enum Op {
    Eq,
    Ne,
}

/// Which [`Result`] check failed, and so which variant came instead.
#[derive(Clone, Copy)]
enum Expected {
    /// [`expect_err`] was handed an `Ok`.
    Err,
    /// [`expect_ok`] was handed an `Err`.
    Ok,
}

/// The panic of a failed `assert_eq!` or `assert_ne!`, in core's layout.
#[doc(hidden)]
#[cold]
#[inline(never)]
#[track_caller]
pub fn failed(op: Op, left: Side<'_>, right: Side<'_>, message: Option<Side<'_>>) -> ! {
    let spelled = match op {
        Op::Eq => "==",
        Op::Ne => "!=",
    };
    let text = show_with(|o| {
        o.str("assertion `left ").str(spelled).str(" right` failed");
        if let Some(message) = message {
            o.str(": ");
            message(&mut *o);
        }
        o.str("\n  left: ");
        left(&mut *o);
        o.str("\n right: ");
        right(&mut *o);
    });
    core::panic!("{}", Shown(&text))
}

/// The panic of [`expect_err`] or [`expect_ok`] handed the other variant: its value's debug form.
#[cold]
#[inline(never)]
#[track_caller]
fn unexpected(expected: Expected, value: Side<'_>) -> ! {
    let (called, came) = match expected {
        Expected::Err => ("expect_err", "Ok"),
        Expected::Ok => ("expect_ok", "Err"),
    };
    let text = show_with(|o| {
        o.str("called `").str(called).str("` on an `").str(came).str("` value: ");
        value(&mut *o);
    });
    core::panic!("{}", Shown(&text))
}

/// The error of `result`; on `Ok(v)` a panic at the caller printing `v` by reflection, so `T`
/// needs no `Debug` (`Result::unwrap_err` asks `T: Debug`). A function, not a macro: it takes
/// a value and gives one, and `#[track_caller]` already names the caller's line.
///
/// `let e = expect_err(outline().with_steps(text, H));`
#[track_caller]
#[inline]
pub fn expect_err<T, E>(#[blaze::consumes] result: Result<T, E>) -> E {
    match result {
        Ok(value) => unexpected(Expected::Err, &|o: &mut dyn Put| _ = o.debug(&value)),
        Err(error) => error,
    }
}

/// The value of `result`; on `Err(e)` a panic at the caller printing `e` by reflection, so `E`
/// needs no `Debug` (`Result::unwrap` asks `E: Debug`).
///
/// `let course = expect_ok(Course::parse(saved, H));`
#[track_caller]
#[inline]
pub fn expect_ok<T, E>(#[blaze::consumes] result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => unexpected(Expected::Ok, &|o: &mut dyn Put| _ = o.debug(&error)),
    }
}

/// Asserts that `result` is `Err`, consuming a linear or `#[blaze::must_handle]` error value
/// cleanly on success and panicking at the caller printing `Ok(v)` on failure.
#[track_caller]
#[inline]
#[blaze::consumes]
pub fn assert_err<T, E>(#[blaze::consumes] result: Result<T, E>) {
    if let Ok(value) = result {
        unexpected(Expected::Err, &|o: &mut dyn Put| _ = o.debug(&value));
    }
}

/// `bstd::test::assert_eq!(left, right)` or `assert_eq!(left, right, message)`: `left == right`
/// or a panic at the caller printing both by reflection debug, with no `Debug` bound. `message`
/// is one expression of a [`Show`] type (`"words"`, `show_with(|o| _ = o.str("lesson ").int(n))`),
/// evaluated only on a failure; no format string. The module doc has the panic's layout.
///
/// `assert_eq!(learns("what is a monad?"), "a monad");`
///
/// Legacy transition. Migrate equality checks to generic `bstd::test` assertions.
#[doc(hidden)]
#[macro_export]
macro_rules! __bstd_test_assert_eq {
    ($left:expr, $right:expr $(,)?) => {
        match (&$left, &$right) {
            (left, right) => {
                if !(*left == *right) {
                    $crate::test_asserts::failed(
                        $crate::test_asserts::Op::Eq,
                        &|o: &mut dyn $crate::test_asserts::__Put| _ = $crate::test_asserts::__Writes::debug(o, left),
                        &|o: &mut dyn $crate::test_asserts::__Put| _ = $crate::test_asserts::__Writes::debug(o, right),
                        ::core::option::Option::None,
                    )
                }
            }
        }
    };
    ($left:expr, $right:expr, $message:expr $(,)?) => {
        match (&$left, &$right) {
            (left, right) => {
                if !(*left == *right) {
                    $crate::test_asserts::failed(
                        $crate::test_asserts::Op::Eq,
                        &|o: &mut dyn $crate::test_asserts::__Put| _ = $crate::test_asserts::__Writes::debug(o, left),
                        &|o: &mut dyn $crate::test_asserts::__Put| _ = $crate::test_asserts::__Writes::debug(o, right),
                        ::core::option::Option::Some(&|o: &mut dyn $crate::test_asserts::__Put| {
                            $crate::test_asserts::__Show::show(&$message, o)
                        }),
                    )
                }
            }
        }
    };
}

/// `bstd::test::assert_ne!(left, right)` or `assert_ne!(left, right, message)`: `left != right`
/// or a panic at the caller printing both by reflection debug; the forms of `assert_eq!`.
///
/// `assert_ne!(view.order, [0, 1, 2], "an order check is never shown solved");`
///
/// Legacy transition. Migrate inequality checks to generic `bstd::test` assertions.
#[doc(hidden)]
#[macro_export]
macro_rules! __bstd_test_assert_ne {
    ($left:expr, $right:expr $(,)?) => {
        match (&$left, &$right) {
            (left, right) => {
                if *left == *right {
                    $crate::test_asserts::failed(
                        $crate::test_asserts::Op::Ne,
                        &|o: &mut dyn $crate::test_asserts::__Put| _ = $crate::test_asserts::__Writes::debug(o, left),
                        &|o: &mut dyn $crate::test_asserts::__Put| _ = $crate::test_asserts::__Writes::debug(o, right),
                        ::core::option::Option::None,
                    )
                }
            }
        }
    };
    ($left:expr, $right:expr, $message:expr $(,)?) => {
        match (&$left, &$right) {
            (left, right) => {
                if *left == *right {
                    $crate::test_asserts::failed(
                        $crate::test_asserts::Op::Ne,
                        &|o: &mut dyn $crate::test_asserts::__Put| _ = $crate::test_asserts::__Writes::debug(o, left),
                        &|o: &mut dyn $crate::test_asserts::__Put| _ = $crate::test_asserts::__Writes::debug(o, right),
                        ::core::option::Option::Some(&|o: &mut dyn $crate::test_asserts::__Put| {
                            $crate::test_asserts::__Show::show(&$message, o)
                        }),
                    )
                }
            }
        }
    };
}

#[cfg(test)]
mod tests {
    use core::cell::Cell;

    use blaze_text::{Writes, show_with};

    use super::{expect_err, expect_ok};
    use crate::{__bstd_test_assert_eq as assert_eq, __bstd_test_assert_ne as assert_ne};

    /// Compared and printed, with no `Debug`: only `PartialEq`. Adding `#[derive(Debug)]` is
    /// what these tests make unneeded; core's `assert_eq!` on it does not compile.
    #[derive(PartialEq)]
    struct Opaque {
        id: u32,
        name: &'static str,
    }

    /// An error with no `Debug` either, for the `Result` checks.
    #[derive(PartialEq)]
    enum Refused {
        TooLong { words: usize },
    }

    fn a() -> Opaque {
        Opaque { id: 1, name: "a" }
    }

    fn b() -> Opaque {
        Opaque { id: 2, name: "a" }
    }

    /// The passing forms; each `should_panic` test below is its rejected control (the same
    /// call with one side changed).
    #[test]
    fn equal_values_pass_and_differing_ones_pass_assert_ne() {
        assert_eq!(a(), a());
        assert_eq!(a(), a(), "same");
        assert_ne!(a(), b());
        assert_ne!(a(), b(), show_with(|o| _ = o.str("id ").int(2u32)));
        let words = expect_err(Err::<Opaque, Refused>(Refused::TooLong { words: 91 }));
        assert!(words == Refused::TooLong { words: 91 });
        assert!(expect_ok(Ok::<Opaque, Refused>(a())) == a());
    }

    /// The message is not evaluated when the check holds, as core's is not; the second check
    /// is the control (removing its `!` from the `if` in `__bstd_test_assert_eq!` flips both).
    #[test]
    fn a_message_is_evaluated_only_on_failure() {
        let evaluated = Cell::new(false);
        assert_eq!(1u8, 1u8, {
            evaluated.set(true);
            "m"
        });
        assert!(!evaluated.get());
        // `AssertUnwindSafe`: the `Cell` is read only after the unwind, to see it was set.
        let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            assert_eq!(1u8, 2u8, {
                evaluated.set(true);
                "m"
            })
        }));
        assert!(failed.is_err() && evaluated.get());
    }

    #[test]
    #[should_panic(expected = "assertion `left == right` failed\n  left: Opaque { id: 1, name: \"a\" }\n right: Opaque { id: 2, name: \"a\" }")]
    fn unequal_values_print_both_sides_with_no_debug_impl() {
        assert_eq!(a(), b());
    }

    #[test]
    #[should_panic(expected = "assertion `left == right` failed: lesson 3\n  left: Opaque { id: 1, name: \"a\" }\n right: Opaque { id: 2, name: \"a\" }")]
    fn a_failed_assert_eq_prints_its_shown_message() {
        let n = 3u32;
        assert_eq!(a(), b(), show_with(|o| _ = o.str("lesson ").int(n)));
    }

    #[test]
    #[should_panic(expected = "assertion `left != right` failed: same twice\n  left: Opaque { id: 1, name: \"a\" }\n right: Opaque { id: 1, name: \"a\" }")]
    fn equal_values_fail_assert_ne_printing_both() {
        assert_ne!(a(), a(), "same twice");
    }

    #[test]
    #[should_panic(expected = "called `expect_err` on an `Ok` value: Opaque { id: 1, name: \"a\" }")]
    fn expect_err_of_an_ok_prints_the_value() {
        _ = expect_err(Ok::<Opaque, Refused>(a()));
    }

    #[test]
    #[should_panic(expected = "called `expect_ok` on an `Err` value: TooLong { words: 91 }")]
    fn expect_ok_of_an_err_prints_the_error() {
        _ = expect_ok(Err::<Opaque, Refused>(Refused::TooLong { words: 91 }));
    }
}
