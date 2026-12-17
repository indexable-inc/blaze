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

// The final arm constrains both endpoints of the first arm.
fn count(n: u32) -> u32 {
    let range = match n {
        0 => 0..0,
        _ => 0..n,
    };
    let mut total = 0u32;
    for i in range { total += i; }
    total
}

trait Decode: Sized {
    fn read(input: &mut u32) -> Option<Self>;
}

impl Decode for Circle {
    fn read(input: &mut u32) -> Option<Self> {
        Some(Self { r: *input as i64 })
    }
}

impl Decode for Square {
    fn read(input: &mut u32) -> Option<Self> {
        Some(Self { side: *input as i64 })
    }
}

fn decode(input: &mut u32) -> Option<(Circle, Square)> {
    let circle: Circle = Decode::read(input)?;
    let square: Square = Decode::read(input)?;
    Some((circle, square))
}

fn main() {
    let mut input = 4u32;
    if let Some((circle, square)) = decode(&mut input) {
        assert!(circle.size() == 12 && square.size() == 16);
    } else {
        assert!(false);
    }
    let c: Circle = Circle { r: 4 };
    let s: Square = Square { side: 5 };
    let n: i64 = 7;
    let w: Wrap<Circle> = Wrap { inner: Circle { r: 2 } };
    verify_bound();
    assert!(count(4) == 6);
    println!("c = {}, s = {}, n = {}, w = {}",
             total_score(&c), total_score(&s), total_score(&n), total_score(&w));
}

// The concrete methods have different signatures. Calls through T must
// select the bound, including on a field and a destructured return.
trait ScaledMeasure {
    fn size(&self, scale: u32) -> u32;
    fn width(&self) -> u64;
}

struct Concrete { n: u32 }

impl Concrete {
    fn size(&self) -> u32 { self.n }
    fn width(&self) -> u8 { 1 }
}

impl ScaledMeasure for Concrete {
    fn size(&self, scale: u32) -> u32 { self.n * scale }
    fn width(&self) -> u64 { 2 }
}

struct Wrapper<T: ScaledMeasure> { inner: T }

impl<T: ScaledMeasure> Wrapper<T> {
    fn parts(&self) -> (u32, &T) { (2, &self.inner) }
    fn scaled(&self) -> u32 {
        let (scale, t) = self.parts();
        t.size(scale)
    }
    fn wide(&self) -> u64 { self.inner.width() }
}

fn verify_bound() {
    let c = Concrete { n: 3 };
    assert!(c.size() == 3);
    assert!(c.width() == 1);
    let w = Wrapper { inner: c };
    assert!(w.scaled() == 6);
    assert!(w.wide() == 2);
}
