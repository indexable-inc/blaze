use core::hint::spin_loop;

struct Pair<A, B> {
    first: A,
    second: B,
}

impl<A, B> Pair<A, B> {
    fn get_first(&self) -> A {
        self.first
    }
}

fn identity<T>(x: T) -> T {
    x
}

fn swap<A, B>(p: Pair<A, B>) -> Pair<B, A> {
    Pair { first: p.second, second: p.first }
}

fn checked_div(a: i64, b: i64) -> Result<i64, i64> {
    if b == 0 {
        return Err(-1);
    }
    Ok(a / b)
}

fn find_pos(x: i64) -> Option<Pair<i64, bool>> {
    if x > 0 {
        Some(Pair { first: x, second: true })
    } else {
        None
    }
}

fn remap_divisor(b: i64) -> Result<(), bool> {
    let n = checked_div(4, b).or(Err(false))?;
    assert_eq!(n, 2i64);
    Ok(())
}

fn main() {
    let absent: Option<u32> = None;
    assert!(absent.max(Some(7u32)).max(Some(3u32)).unwrap() == 7u32);
    assert!(Some(4u32).min(absent).is_none());
    let good: Result<u32, u8> = Ok(9u32);
    assert!(good.max(Err(2u8)).is_err());
    assert_eq!(remap_divisor(0).err(), Some(false));
    assert!(remap_divisor(2).is_ok());
    let alternate: Result<u32, i64> = Err(-2);
    assert_eq!(checked_div(1, 0).and(alternate).err(), Some(-1i64));
    let success: Result<u32, i64> = checked_div(4, 2).and(Ok(7u32));
    assert_eq!(success.ok(), Some(7u32));
    let fallback: Result<i64, bool> = checked_div(1, 0).or(Err(false));
    assert_eq!(fallback.err(), Some(false));
    let present: Result<Option<u32>, bool> = Ok(Some(7u32));
    let missing: Result<Option<u32>, bool> = Ok(None);
    let failed: Result<Option<u32>, bool> = Err(true);
    assert!(matches!(present.transpose(), Some(Ok(7u32))));
    assert!(missing.transpose().is_none());
    assert!(matches!(failed.transpose(), Some(Err(true))));
    spin_loop();
    let pass: fn(i32) -> i32 = core::convert::identity;
    assert_eq!(pass(-3).abs(), 3);
    assert_eq!(core::convert::identity((-17i128).abs()), 17i128);
    assert!('Σ'.is_cased() && !'中'.is_cased());
    assert!('\u{301}'.is_case_ignorable() && !'Σ'.is_case_ignorable());
    assert!(!'\u{301}'.is_alphanumeric());
    let a: i64 = identity(42);
    let b: u32 = identity::<u32>(7u32);
    let p: Pair<i64, u32> = Pair { first: a, second: b };
    let sp: Pair<u32, i64> = swap(p);
    let r1: i64 = match checked_div(20, 4) {
        Ok(v) => v,
        Err(e) => e,
    };
    let r2: i64 = match checked_div(20, 0) {
        Ok(v) => v,
        Err(e) => e,
    };
    let o1: i64 = match find_pos(9) {
        Some(pr) => pr.get_first(),
        None => 0,
    };
    let o2: i64 = match find_pos(-3) {
        Some(pr) => pr.get_first(),
        None => 0,
    };
    println!("swap = ({}, {}), res = ({}, {}), opt = ({}, {})", sp.first, sp.second, r1, r2, o1, o2);
}
