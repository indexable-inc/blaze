#[derive(Clone, Copy)]
struct Alloc<'a> { id: &'a u32 }

fn read() -> u32 using alloc: Alloc<'_> { *alloc.id }
fn borrow() -> u32 using alloc: &Alloc<'_> { *alloc.id }
fn forward() -> u32 using Alloc<'_> { read() }

fn visit(f: impl Fn() -> u32) -> u32 { f() }

fn closures(other: Alloc<'_>) using alloc: Alloc<'_> {
    fn local() -> u32 using alloc: Alloc<'_> { read() }
    let captured = || visit(|| local());
    let supplied = || using alloc: Alloc<'_> { local() };
    let bound = read;
    let raw: fn(Alloc<'_>) -> u32 = read;
    assert_eq!(raw(other), 7u32);
    let mixed = || {
        let before = *alloc.id;
        let during = with alloc = other { visit(|| read()) };
        before * 100u32 + during * 10u32 + read()
    };
    with alloc = other {
        assert_eq!(bound(), 2u32);
        assert_eq!(captured(), 2u32);
        assert_eq!(supplied(), 7u32);
        assert_eq!(mixed(), 272u32);
    }
}

fn next() -> u32 using count: &mut u32 {
    *count += 1u32;
    *count
}

fn mark(visits: &mut u32) -> u32 {
    *visits += 1u32;
    *visits
}

fn pair() -> u32 using first: u32, second: u32 { first * 10u32 + second }
fn digits(a: u32, b: u32) -> u32 { a * 10u32 + b }
fn increment() using { mut value: u32 } -> u32 {
    value += 1u32;
    value
}
fn base() -> u32 using {} { 4u32 }
fn using(x: u32) -> u32 { x }

fn main() {
    let identity = || using(3u32);
    let using = identity();
    let with = true;
    if with { assert_eq!(using, 3u32); }
    let masked = || using & 1u32;
    assert_eq!(masked(), 1u32);
    with value = base() {
        assert_eq!(increment(), 5u32);
        assert_eq!(value, 4u32);
    }
    let mut visits = 0u32;
    let ordered = with (second = mark(&mut visits), first = mark(&mut visits)) { pair() };
    assert_eq!(ordered, 21u32);
    assert_eq!(visits, 2u32);
    let x = 2u32;
    let y = 7u32;
    let first = Alloc { id: &x };
    let second = Alloc { id: &y };
    let using alloc: Alloc<'_> = first;
    let using mut count = 0u32;
    let above = |b: u32| x | b > y;
    assert!(above(8u32));
    assert!(!above(4u32));
    let mut calls = 0u32;
    let composed = mark(&mut calls) + read() |> digits(4u32) |> digits(5u32, _);
    assert_eq!(calls, 1u32);
    assert_eq!(composed, 84u32);
    let matched = read().match { 2 => 1u32, _ => 0u32 }
        |> match { 1 => read(), _ => 0u32 };
    assert_eq!(matched, 2u32);
    closures(second);
    {
        let using alloc = second;
        assert_eq!(read(), 7u32);
        let result = with alloc: Alloc<'_> = first {
            let inner = with alloc = second { borrow() };
            forward() * 10u32 + inner
        };
        assert_eq!(result, 27u32);
        assert_eq!(read(), 7u32);
    }
    let mut sum = 0u32;
    for _ in 0..2 {
        let n = next();
        sum += match n {
            1 => with alloc = second { read() },
            _ => if n == 2u32 { with alloc = first { read() } } else { 0u32 },
        };
    }
    assert_eq!(count, 2u32);
    assert_eq!(next() * 10u32 + next(), 34u32);
    assert!(count == 4u32 || next() == 5u32);
    assert_eq!(count, 4u32);
    assert_eq!(count * 10u32 + next(), 45u32);
    assert_eq!(digits(count, next()), 56u32);
    assert_eq!(count, 6u32);
    assert_eq!(sum, 9u32);
    assert_eq!(read(), 2u32);
}
