//! Shared assertions for the ladder integration test crates.
use std::fmt::Debug;

pub(crate) trait Must {
    type Value;

    #[track_caller]
    fn must(self, context: &str) -> Self::Value;
}

impl<T> Must for Option<T> {
    type Value = T;

    fn must(self, context: &str) -> T {
        match self {
            Some(value) => value,
            None => panic!("{context}: got None"),
        }
    }
}

impl<T, E: Debug> Must for Result<T, E> {
    type Value = T;

    fn must(self, context: &str) -> T {
        match self {
            Ok(value) => value,
            Err(error) => panic!("{context}: {error:?}"),
        }
    }
}

pub(crate) trait MustErr {
    type Error;

    #[track_caller]
    fn must_err(self, context: &str) -> Self::Error;
}

impl<T: Debug, E> MustErr for Result<T, E> {
    type Error = E;

    fn must_err(self, context: &str) -> E {
        match self {
            Err(error) => error,
            Ok(value) => panic!("{context}: unexpected success {value:?}"),
        }
    }
}

#[test]
fn _test_assert_self_check() {
    assert_eq!(Some(1u8).must("some"), 1);
    assert_eq!(Ok::<u8, ()>(2).must("ok"), 2);
    assert_eq!(Err::<u8, u8>(3).must_err("err"), 3);
}
