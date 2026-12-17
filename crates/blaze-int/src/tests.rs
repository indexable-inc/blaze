//! Every pair of the table, made from the same rows as the impls, at its edges: the source's
//! minimum and maximum and one inside each, 0, 1 and its wrap of -1, its middle, and the
//! target's minimum and maximum and one past each where the source holds them. Against std as
//! the oracle: `narrow` agrees with `TryFrom`, `truncate` and `widen` with `as`, a widening
//! round-trips through `TryFrom`, `saturate` is `TryFrom` clamped, `narrow_or_stop` is
//! `narrow` where it fits, and a narrowing of two
//! fixed-width types fails at some edge (else it would be a widening the table missed). The
//! table names each other type once per source, and `truncate`'s targets are `narrow`'s with
//! no more bits.

use std::{panic, string::String};

use crate::{Cast, Int, Narrowed, Value, len32};

/// The 12 primitive integer types.
const TYPES: [&str; 12] = ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"];

/// The source edges and arithmetic depend only on the primitive, not on the pair.
trait Primitive: Int + core::fmt::Debug + Ord {
    const NAME: &'static str;
    const MIN: Self;
    const MAX: Self;
    const ZERO: Self;
    const CASES: [Self; 9];

    fn neighbors(self) -> [Self; 3];
}

fn edges<S: Primitive + TryFrom<T>, T: Primitive>() -> impl Iterator<Item = S> {
    S::CASES.into_iter().chain(
        [T::MAX, T::MIN]
            .into_iter()
            .filter_map(|limit| S::try_from(limit).ok())
            .flat_map(S::neighbors),
    )
}

fn check_widen<S, T>(widen: fn(S) -> T, oracle: fn(S) -> T)
where
    S: Primitive + TryFrom<T> + crate::Widen<T>,
    T: Primitive,
{
    for v in edges::<S, T>() {
        let wide = widen(v);
        assert_eq!(wide, oracle(v), "{} -> {} widen of {v:?}", S::NAME, T::NAME);
        assert_eq!(S::try_from(wide).ok(), Some(v), "{} -> {} lost {v:?}", S::NAME, T::NAME);
        assert_eq!(v.widen_to::<T>(), wide);
    }
}

fn check_narrow<S, T>(narrow: fn(S) -> Result<T, Narrowed>, saturate: fn(S) -> T, stop: fn(S) -> T)
where
    S: Primitive + TryFrom<T> + crate::Narrow<T> + crate::Saturate<T>,
    T: Primitive + TryFrom<S>,
    u128: TryFrom<S>,
    i128: TryFrom<S>,
{
    let (from, to) = (S::NAME, T::NAME);
    let mut failed = false;
    for v in edges::<S, T>() {
        let got = narrow(v);
        let oracle = T::try_from(v).ok();
        assert_eq!(got.ok(), oracle, "{from} -> {to} narrow of {v:?}");
        assert_eq!(v.narrow::<T>(), got);
        let clamped = oracle.unwrap_or(if v < S::ZERO { T::MIN } else { T::MAX });
        assert_eq!(saturate(v), clamped, "{from} -> {to} saturate of {v:?}");
        assert_eq!(v.saturate::<T>(), clamped);
        match got {
            Ok(it) => {
                assert_eq!(v.narrow_or_stop::<T>(), it);
                assert_eq!(stop(v), it);
            }
            Err(e) => {
                failed = true;
                let value = if S::MIN == S::ZERO {
                    let Ok(wide) = u128::try_from(v) else { panic!("unsigned {from} {v:?} exceeds u128") };
                    Value::Unsigned(wide)
                } else {
                    let Ok(wide) = i128::try_from(v) else { panic!("signed {from} {v:?} exceeds i128") };
                    Value::Signed(wide)
                };
                assert_eq!(e, Narrowed { value, from, to });
            }
        }
    }
    // Pointer-sized pairs can fail only on the other supported width.
    let pointer = [from, to].iter().any(|it| *it == "usize" || *it == "isize");
    assert!(failed || pointer, "{from} -> {to} never fails at its edges: it is a widening");
}

fn check_truncate<S, T>(truncate: fn(S) -> T, oracle: fn(S) -> T)
where
    S: Primitive + TryFrom<T> + crate::Truncate<T>,
    T: Primitive,
{
    assert!(core::mem::size_of::<T>() <= core::mem::size_of::<S>(), "{} -> {} grows", S::NAME, T::NAME);
    for v in edges::<S, T>() {
        assert_eq!(truncate(v), oracle(v), "{} -> {} truncate of {v:?}", S::NAME, T::NAME);
        assert_eq!(v.truncate_to::<T>(), oracle(v));
    }
}

macro_rules! check_pairs {
    ($(
        $s:ident $sign:ident: widen [$($w:ident),*] widen_ptr [$($p:ident),*]
            narrow [$($n:ident),*] truncate [$($t:ident),*];
    )*) => {
        $(
            impl Primitive for $s {
                const NAME: &'static str = stringify!($s);
                const MIN: Self = <$s>::MIN;
                const MAX: Self = <$s>::MAX;
                const ZERO: Self = 0;
                const CASES: [Self; 9] = [
                    Self::MIN, Self::MIN + 1, Self::MAX - 1, Self::MAX,
                    0, 1, Self::wrapping_sub(0, 1), Self::MAX / 2, Self::MAX / 2 + 1,
                ];

                fn neighbors(self) -> [Self; 3] {
                    [self, self.wrapping_add(1), self.wrapping_sub(1)]
                }
            }
        )*

        fn check_all_pairs() {
            $(
                $( check_widen(Cast::<$s, $w>::widen, |v| v as $w); )*
                $(
                    #[cfg(any(target_pointer_width = "32", target_pointer_width = "64"))]
                    check_widen(Cast::<$s, $p>::widen, |v| v as $p);
                )*
                $( check_narrow(Cast::<$s, $n>::narrow, Cast::<$s, $n>::saturate, Cast::<$s, $n>::narrow_or_stop); )*
                $( check_truncate(Cast::<$s, $t>::truncate, |v| v as $t); )*
                let named: &[&str] = &[$(stringify!($w),)* $(stringify!($p),)* $(stringify!($n),)*];
                let narrowed: &[&str] = &[$(stringify!($n),)*];
                let truncated: &[&str] = &[$(stringify!($t),)*];
                each_other_once(stringify!($s), named);
                for it in truncated {
                    assert!(narrowed.contains(it), "{} -> {it} truncates but is no narrowing", stringify!($s));
                }
            )*
        }
    };
}

/// `named`, a source's targets, are the 11 other types, each once.
fn each_other_once(source: &str, named: &[&str]) {
    for it in TYPES {
        let times = named.iter().filter(|n| **n == it).count();
        let want = usize::from(it != source);
        assert_eq!(times, want, "the table's row {source} names {it} {times} times");
    }
    assert_eq!(named.len(), TYPES.len() - 1, "the table's row {source}: {named:?}");
}

table!(check_pairs);

#[test]
fn every_pair_at_its_edges() {
    check_all_pairs();
}

#[test]
fn narrow_or_stop_names_the_value_and_both_types() {
    let caught = panic::catch_unwind(|| 5_000_000_000u64.narrow_or_stop::<u32>());
    let payload = caught.expect_err("5000000000 does not fit in u32");
    let said = payload.downcast_ref::<String>().expect("a formatted message");
    assert!(said.contains("the u64 5000000000 does not fit in u32"), "{said}");
    // The `const` form names the types; it cannot format the value.
    let caught = panic::catch_unwind(|| Cast::<i32, u8>::narrow_or_stop(-1));
    let payload = caught.expect_err("-1 does not fit in u8");
    let said = payload.downcast_ref::<&str>().expect("a literal message");
    assert!(said.contains("a i32 value does not fit in u8"), "{said}");
}

#[test]
fn conversions_are_const() {
    const NARROWED: u32 = Cast::<u64, u32>::narrow_or_stop(7);
    const WIDE: u64 = Cast::<u32, u64>::widen(u32::MAX);
    const LOW: u8 = Cast::<u32, u8>::truncate(0x1234);
    const CLAMPED: i8 = Cast::<i64, i8>::saturate(-1000);
    assert_eq!((NARROWED, WIDE, LOW, CLAMPED), (7, 4_294_967_295, 0x34, -128));
    #[cfg(any(target_pointer_width = "32", target_pointer_width = "64"))]
    {
        const INDEX: usize = crate::idx(3);
        assert_eq!(INDEX, 3);
    }
    const MAX_LEN: Result<u32, Narrowed> = len32(usize::MAX);
    #[cfg(target_pointer_width = "64")]
    {
        let e = MAX_LEN.expect_err("usize::MAX is longer than u32::MAX");
        assert_eq!(e, Narrowed { value: Value::Unsigned(u128::from(u64::MAX)), from: "usize", to: "u32" });
        assert_eq!(std::format!("{e}"), "the usize 18446744073709551615 does not fit in u32");
    }
    #[cfg(not(target_pointer_width = "64"))]
    assert_eq!(MAX_LEN, Ok(u32::try_from(usize::MAX).unwrap()));
    assert_eq!(len32(5), Ok(5));
    let negative = (-3i64).narrow::<u16>().expect_err("-3 is not a u16");
    assert_eq!(std::format!("{negative}"), "the i64 -3 does not fit in u16");
    let min = i64::MIN.narrow::<u64>().expect_err("i64::MIN is negative");
    assert_eq!(std::format!("{min}"), "the i64 -9223372036854775808 does not fit in u64");
}

/// What `as` does in one step across a sign and a width is two named steps: sign-extend then
/// reinterpret, or reinterpret then zero-extend.
#[test]
fn a_cast_across_sign_and_width_is_two_steps() {
    for v in [i32::MIN, -1, 0, 1, i32::MAX] {
        assert_eq!(u64::from_ne_bytes(v.widen_to::<i64>().to_ne_bytes()), v as u64);
        assert_eq!(u32::from_ne_bytes(v.to_ne_bytes()).widen_to::<u64>(), u64::from(v as u32));
    }
}

/// Time as a number: the units saturate, a duration round-trips where it fits and clamps where
/// it does not, and a deadline's edges (`PASSED`, `NEVER`, one past the clock's end) hold.
#[test]
fn nanos_and_deadlines_saturate_at_their_edges() {
    use core::time::Duration;

    use crate::time::{Clock, Deadline, Nanos};

    assert_eq!(Nanos::from_secs(2), Nanos(2_000_000_000));
    assert_eq!(Nanos::from_millis(3), Nanos(3_000_000));
    assert_eq!(Nanos::from_micros(4), Nanos(4_000));
    assert_eq!(Nanos::from_secs(u64::MAX), Nanos::MAX);
    for d in [Duration::ZERO, Duration::from_nanos(1), Duration::from_secs(7), Duration::from_nanos(u64::MAX)] {
        assert_eq!(Nanos::from_duration(d).to_duration(), d);
    }
    assert_eq!(Nanos::from_duration(Duration::MAX), Nanos::MAX);
    assert_eq!(Nanos(5).since(Nanos(7)), Nanos::ZERO);
    assert_eq!(Nanos(7).since(Nanos(5)), Nanos(2));
    assert_eq!(Nanos::MAX.checked_add(Nanos(1)), None);
    assert_eq!(Nanos::MAX.saturating_add(Nanos(1)), Nanos::MAX);

    let now = Nanos(100);
    assert!(Deadline::PASSED.passed(now));
    assert!(Deadline::PASSED.passed(Nanos::ZERO));
    assert!(!Deadline::NEVER.passed(now));
    assert!(!Deadline::NEVER.passed(Nanos::MAX));
    assert!(Deadline::at(Nanos(u64::MAX - 1)).passed(Nanos::MAX));
    assert_eq!(Deadline::NEVER.finite(), None);
    assert_eq!(Deadline::after(Nanos::MAX, Nanos(1)), Deadline::NEVER);
    let d = Deadline::after(now, Nanos(50));
    assert_eq!(d.get(), Nanos(150));
    assert_eq!(d.finite(), Some(d));
    assert_eq!(d.left(now), Nanos(50));
    assert_eq!(d.left(Nanos(200)), Nanos::ZERO);
    assert!(!d.passed(Nanos(149)));
    assert!(d.passed(Nanos(150)));
    assert_eq!(d.min(Deadline::NEVER), d);
    assert_eq!(Deadline::NEVER.min(d), d);
    assert_eq!(Deadline::at(Nanos(9)), Deadline::after(Nanos(4), Nanos(5)));

    /// A test's clock: each read one tick after the last.
    struct Ticks(core::cell::Cell<u64>);
    impl Clock for Ticks {
        fn now(&self) -> Nanos {
            self.0.set(self.0.get() + 1);
            Nanos(self.0.get())
        }
    }
    fn first_two(clock: &impl Clock) -> (Nanos, Nanos) {
        (clock.now(), clock.now())
    }
    let ticks = Ticks(core::cell::Cell::new(0));
    assert_eq!(first_two(&ticks), (Nanos(1), Nanos(2)));
    assert_eq!(first_two(&&ticks), (Nanos(3), Nanos(4)), "a reference to a clock is the clock");
}
