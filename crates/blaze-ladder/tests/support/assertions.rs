//! Assertions shared by the ladder integration test crates.

#[track_caller]
pub fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>, context: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{context}: {error:?}"),
    }
}

#[track_caller]
pub fn must_some<T>(value: Option<T>, context: &str) -> T {
    let Some(value) = value else { panic!("{context}") };
    value
}

#[cfg(test)]
#[track_caller]
pub fn must_err<T, E>(result: Result<T, E>, context: &str) -> E {
    match result {
        Err(error) => error,
        Ok(_) => panic!("{context}: unexpectedly succeeded"),
    }
}

#[test]
fn _assertions_self_check() {
    assert_eq!(must_ok::<u8, ()>(Ok(1), "ok"), 1);
    assert_eq!(must_some(Some(2u8), "some"), 2);
    assert_eq!(must_err::<u8, u8>(Err(3), "err"), 3);
}
