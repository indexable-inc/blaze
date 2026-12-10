trait Measure {
    fn size(&self) -> i64;
    fn doubled(&self) -> i64 {
        self.size() * 2
    }
}

struct Circle {
    r: i64,
}

struct Square {
    side: i64,
}

struct Wrap<T> {
    inner: T,
}

impl Measure for Circle {
    fn size(&self) -> i64 {
        self.r * 3
    }
}

impl Measure for Square {
    fn size(&self) -> i64 {
        self.side * self.side
    }

    fn doubled(&self) -> i64 {
        self.size() * 2 + 1
    }
}

impl Measure for i64 {
    fn size(&self) -> i64 {
        *self
    }
}

impl<T: Measure> Measure for Wrap<T> {
    fn size(&self) -> i64 {
        self.inner.size() + 10
    }
}

fn total_score<T: Measure>(x: &T) -> i64 {
    x.size() + x.doubled()
}

fn main() {
    let c: Circle = Circle { r: 4 };
    let s: Square = Square { side: 5 };
    let n: i64 = 7;
    let w: Wrap<Circle> = Wrap { inner: Circle { r: 2 } };
    println!("c = {}, s = {}, n = {}, w = {}",
             total_score(&c), total_score(&s), total_score(&n), total_score(&w));
}
