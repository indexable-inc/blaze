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

fn main() {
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
