//! Exercise each pair at its edges: the source's
//! minimum and maximum and one inside each, 0, 1 and its wrap of -1, its middle, and the
//! target's minimum and maximum and one past each where the source holds them. Against core as
//! the oracle: `narrow` and `widen` agree with `TryFrom`, `truncate` takes the low bytes, a widening
//! round-trips through `TryFrom`, `saturate` is `TryFrom` clamped, `narrow_or_stop` is
//! `narrow` where it fits, and a narrowing of two
//! fixed-width types fails at some edge (else it would be a widening). The
//! checks cover each other type once per source, and `truncate`'s targets are `narrow`'s with
//! no more bits.

use core::fmt::{self, Write};

use crate::{Cast, Int, Narrowed, Value, len32};

/// The 12 primitive integer types.
const TYPES: [&str; 12] = ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"];

/// The source edges and arithmetic depend only on the primitive, not on the pair.
pub(super) trait Primitive: Int + fmt::Debug + Ord {
    type Bytes: AsRef<[u8]>;
    const NAME: &'static str;
    const MIN: Self;
    const MAX: Self;
    const ZERO: Self;
    const CASES: [Self; 9];

    fn neighbors(self) -> [Self; 3];
    fn big_endian(self) -> Self::Bytes;
}

fn edges<S: Primitive + TryFrom<T>, T: Primitive>() -> impl Iterator<Item = S> {
    S::CASES.into_iter().chain(
        [T::MAX, T::MIN]
            .into_iter()
            .filter_map(|limit| S::try_from(limit).ok())
            .flat_map(S::neighbors),
    )
}

pub(super) fn check_widen<S, T>(widen: fn(S) -> T) -> &'static str
where
    S: Primitive + TryFrom<T> + crate::Widen<T>,
    T: Primitive + TryFrom<S>,
{
    for v in edges::<S, T>() {
        let wide = widen(v);
        let Ok(expected) = T::try_from(v) else { panic!("{} -> {} rejects {v:?}", S::NAME, T::NAME) };
        assert_eq!(wide, expected, "{} -> {} widen of {v:?}", S::NAME, T::NAME);
        assert_eq!(S::try_from(wide).ok(), Some(v), "{} -> {} lost {v:?}", S::NAME, T::NAME);
        assert_eq!(v.widen_to::<T>(), wide);
    }
    T::NAME
}

pub(super) fn check_narrow<S, T>(
    narrow: fn(S) -> Result<T, Narrowed>,
    saturate: fn(S) -> T,
    stop: fn(S) -> T,
) -> &'static str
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
        let clamped = match oracle {
            Some(it) => it,
            None if v < S::ZERO => T::MIN,
            None => T::MAX,
        };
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
    T::NAME
}

pub(super) fn check_truncate<S, T>(truncate: fn(S) -> T) -> &'static str
where
    S: Primitive + TryFrom<T> + crate::Truncate<T>,
    T: Primitive,
{
    assert!(core::mem::size_of::<T>() <= core::mem::size_of::<S>(), "{} -> {} grows", S::NAME, T::NAME);
    for v in edges::<S, T>() {
        let low = truncate(v);
        assert!(
            v.big_endian().as_ref().ends_with(low.big_endian().as_ref()),
            "{} -> {} truncate of {v:?}",
            S::NAME,
            T::NAME,
        );
        assert_eq!(v.truncate_to::<T>(), low);
    }
    T::NAME
}

/// Count the targets returned by the edge checks themselves.
pub(super) fn each_other_once(source: &str, widened: &[&str], narrowed: &[&str], truncated: &[&str]) {
    for it in TYPES {
        let times = widened.iter().chain(narrowed).filter(|n| **n == it).count();
        let want = usize::from(it != source);
        assert_eq!(times, want, "{source} names {it} {times} times");
    }
    assert_eq!(widened.len() + narrowed.len(), TYPES.len() - 1, "{source}: {widened:?} {narrowed:?}");
    for it in truncated {
        assert!(narrowed.contains(it), "{source} -> {it} truncates but is no narrowing");
    }
}

#[test]
#[should_panic(expected = "the u64 5000000000 does not fit in u32")]
fn narrow_or_stop_names_the_value_and_both_types() {
    5_000_000_000u64.narrow_or_stop::<u32>();
}

#[test]
#[should_panic(expected = "a i32 value does not fit in u8")]
fn const_narrow_or_stop_names_both_types() {
    Cast::<i32, u8>::narrow_or_stop(-1);
}

fn assert_message(error: Narrowed, expected: &str) {
    struct Remaining<'a>(&'a str);
    impl Write for Remaining<'_> {
        fn write_str(&mut self, part: &str) -> fmt::Result {
            self.0 = self.0.strip_prefix(part).ok_or(fmt::Error)?;
            Ok(())
        }
    }
    let mut remaining = Remaining(expected);
    assert!(write!(remaining, "{error}").is_ok(), "unexpected message {error}");
    assert_eq!(remaining.0, "");
}

#[test]
fn conversions_are_const() {
    const NARROWED: u32 = Cast::<u64, u32>::narrow_or_stop(7);
    const WIDE: u64 = Cast::<u32, u64>::widen(u32::MAX);
    const SIGNED: i128 = Cast::<i64, i128>::widen(i64::MIN);
    const UNSIGNED: i128 = Cast::<u64, i128>::widen(u64::MAX);
    assert_eq!(SIGNED, -9_223_372_036_854_775_808);
    assert_eq!(UNSIGNED, 18_446_744_073_709_551_615);
    const LOW: u8 = Cast::<u32, u8>::truncate(0x1234);
    const CLAMPED: i8 = Cast::<i64, i8>::saturate(-1000);
    assert_eq!((NARROWED, WIDE, LOW, CLAMPED), (7, 4_294_967_295, 0x34, -128));
    #[cfg(any(target_pointer_width = "32", target_pointer_width = "64"))]
    {
        const INDEX: usize = crate::idx(u32::MAX);
        const LENGTH: u64 = Cast::<usize, u64>::widen(INDEX);
        const OFFSET: isize = Cast::<i32, isize>::widen(i32::MIN);
        assert_eq!(LENGTH, 4_294_967_295);
        assert_eq!(OFFSET, -2_147_483_648);
    }
    const MAX_LEN: Result<u32, Narrowed> = len32(usize::MAX);
    #[cfg(target_pointer_width = "64")]
    {
        let Err(e) = MAX_LEN else { panic!("usize::MAX is longer than u32::MAX") };
        assert_eq!(e, Narrowed { value: Value::Unsigned(u128::from(u64::MAX)), from: "usize", to: "u32" });
        assert_message(e, "the usize 18446744073709551615 does not fit in u32");
    }
    #[cfg(not(target_pointer_width = "64"))]
    {
        let Ok(max_u32) = u32::try_from(usize::MAX) else { panic!("usize::MAX should fit in u32") };
        assert_eq!(MAX_LEN, Ok(max_u32));
    }
    assert_eq!(len32(5), Ok(5));
    let Err(negative) = (-3i64).narrow::<u16>() else { panic!("-3 is not a u16") };
    assert_message(negative, "the i64 -3 does not fit in u16");
    let Err(min) = i64::MIN.narrow::<u64>() else { panic!("i64::MIN is negative") };
    assert_message(min, "the i64 -9223372036854775808 does not fit in u64");
}

/// What `as` does in one step across a sign and a width is two named steps: sign-extend then
/// reinterpret, or reinterpret then zero-extend.
#[test]
fn a_cast_across_sign_and_width_is_two_steps() {
    for (v, signed, unsigned) in [
        (i32::MIN, 0xffff_ffff_8000_0000u64, 0x8000_0000u64),
        (-1, u64::MAX, 0xffff_ffff),
        (0, 0, 0),
        (1, 1, 1),
        (i32::MAX, 0x7fff_ffff, 0x7fff_ffff),
    ] {
        assert_eq!(u64::from_ne_bytes(v.widen_to::<i64>().to_ne_bytes()), signed);
        assert_eq!(u32::from_ne_bytes(v.to_ne_bytes()).widen_to::<u64>(), unsigned);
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
    assert_eq!(Deadline::NEVER.left(now), Nanos::MAX);
    assert_eq!(Deadline::NEVER.left(Nanos::MAX), Nanos::MAX);
    assert_eq!(Deadline::after(Nanos::MAX, Nanos(1)).left(Nanos::MAX), Nanos::MAX);
    assert_eq!(Deadline::at(Nanos(u64::MAX - 1)).left(Nanos::MAX), Nanos::ZERO);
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
