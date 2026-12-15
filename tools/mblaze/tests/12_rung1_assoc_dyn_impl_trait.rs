// Rung-1 test 12: associated types & consts, impl Trait arg/return, Fn closures, and dyn Trait vtables.

trait Measure {
    const SCALE: i64 = 1i64;
    fn score(&self) -> i64;
}

trait Container {
    type Item;
    fn first(&self) -> Self::Item;
}

struct Rect {
    w: i64,
    h: i64,
}

struct Circle {
    r: i64,
}

impl Measure for Rect {
    const SCALE: i64 = 2i64;
    fn score(&self) -> i64 {
        self.w * self.h * Self::SCALE
    }
}

impl Measure for Circle {
    const SCALE: i64 = 3i64;
    fn score(&self) -> i64 {
        self.r * self.r * Self::SCALE
    }
}

struct PairI64 {
    a: i64,
    b: i64,
}

impl Container for PairI64 {
    type Item = i64;
    fn first(&self) -> Self::Item {
        self.a
    }
}

fn read_first<C: Container>(c: &C) -> <C as Container>::Item {
    c.first()
}

fn apply_twice(x: i64, f: impl Fn(i64) -> i64) -> i64 {
    f(f(x))
}

fn make_rect(w: i64, h: i64) -> impl Measure {
    Rect { w, h }
}

fn checked_rect(w: i64, h: i64) -> Result<(impl Measure, i64), u8> {
    if w == 0 {
        return Err(1);
    }
    Ok((make_rect(w, h), w))
}

fn score_dyn(m: &dyn Measure) -> i64 {
    m.score()
}

struct Measured<'a> {
    value: &'a dyn Measure,
}

fn circle_ref(c: &Circle) -> &Circle {
    c
}

fn record_call(calls: &mut u32) -> Result<(), core::convert::Infallible> {
    *calls += 1;
    Ok(())
}

enum Counts {
    Pair(u32, u32),
}

fn record_pair(calls: &mut u32) -> Counts {
    *calls += 1;
    Counts::Pair(*calls, *calls + 1)
}

struct Filter<'a> {
    predicate: &'a dyn Fn(&str) -> bool,
}

impl Filter<'_> {
    fn accepts(&self, name: Option<&str>) -> bool {
        name.is_some_and(self.predicate)
    }
}

fn main() {
    let predicate = |s: &str| s.len() == 2;
    let filter = Filter { predicate: &predicate };
    assert!(filter.accepts(Some("hi")));
    assert!(!filter.accepts(Some("nope")));
    assert!(!filter.accepts(None));
    // A destructuring let evaluates its initializer once, regardless of the binding count.
    let mut calls = 0u32;
    let Ok(()) = record_call(&mut calls);
    assert_eq!(calls, 1);
    let Counts::Pair(first, second) = record_pair(&mut calls);
    assert_eq!(calls, 2);
    assert_eq!(first, 2);
    assert_eq!(second, 3);

    let r = Rect { w: 3i64, h: 4i64 };
    let c = Circle { r: 5i64 };
    let p = PairI64 { a: 77i64, b: 88i64 };

    let d1 = score_dyn(&r);
    // Only this field coercion requests Circle's vtable, after the borrow.
    let measured = Measured { value: circle_ref(&c) };
    let d2 = score_dyn(measured.value);
    let first_val = read_first(&p);
    let delta = 5i64;
    let applied = apply_twice(10i64, |v: i64| v + delta);
    let built = make_rect(2i64, 6i64);
    let built_score = built.score();
    let (checked, width) = checked_rect(2, 6).unwrap();
    assert_eq!(checked.score(), built_score);
    assert_eq!(width, 2);
    assert_eq!(checked_rect(0, 6).err(), Some(1u8));

    println!("dyn={} {}", d1, d2);
    println!("assoc={}", first_val);
    println!("impl_fn={}", applied);
    println!("impl_ret={}", built_score);
}
