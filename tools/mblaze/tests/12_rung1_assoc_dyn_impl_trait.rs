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

fn score_dyn(m: &dyn Measure) -> i64 {
    m.score()
}

fn main() {
    let r = Rect { w: 3i64, h: 4i64 };
    let c = Circle { r: 5i64 };
    let p = PairI64 { a: 77i64, b: 88i64 };

    let d1 = score_dyn(&r);
    let d2 = score_dyn(&c);
    let first_val = read_first(&p);
    let delta = 5i64;
    let applied = apply_twice(10i64, |v: i64| v + delta);
    let built = make_rect(2i64, 6i64);
    let built_score = built.score();

    println!("dyn={} {}", d1, d2);
    println!("assoc={}", first_val);
    println!("impl_fn={}", applied);
    println!("impl_ret={}", built_score);
}
