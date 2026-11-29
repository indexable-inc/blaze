//! `always!` and `never!`: an assertion that evaluates to the condition, for a caller written as
//! `if never!(broken) { .. }`.
//!
//! They began as matklad's always-assert (SQLite's recoverable `assert()`): in a release build a
//! failed one logged, counted the bug in a process-wide table, and went on. That is a fallback
//! (rule 3), so it is gone with its table, thread-local and exit hook: a failed one panics in
//! every build, naming the condition or the caller's message, which fails its own job (rule 20).
//! A recovery branch behind one is therefore unreachable; each caller (crates/syntax) is to say
//! so with a plain `assert!` or a typed error and drop the branch, and these go with the last.

/// Asserts that the condition is true and evaluates to it, so always to `true`: a false one
/// panics, with `format!`-style arguments when given.
#[macro_export]
macro_rules! always {
    ($cond:expr) => {
        $crate::always!($cond, "assertion failed: {}", stringify!($cond))
    };

    ($cond:expr, $fmt:literal $($arg:tt)*) => {{
        let cond: bool = $cond;
        assert!(cond, $fmt $($arg)*);
        cond
    }};
}

/// Asserts that the condition is false and evaluates to it, so always to `false`: a true one
/// panics, with `format!`-style arguments when given. With no condition it is `unreachable!`.
#[macro_export]
macro_rules! never {
    (true $($tt:tt)*) => { $crate::never!((true) $($tt)*) };
    (false $($tt:tt)*) => { $crate::never!((false) $($tt)*) };
    () => { $crate::never!("assertion failed: entered unreachable code") };
    ($fmt:literal $(, $($arg:tt)*)?) => {{
        unreachable!($fmt $(, $($arg)*)?)
    }};

    ($cond:expr) => {{
        let cond = !$crate::always!(!$cond);
        cond
    }};

    ($cond:expr, $fmt:literal $($arg:tt)*) => {{
        let cond = !$crate::always!(!$cond, $fmt $($arg)*);
        cond
    }};
}
