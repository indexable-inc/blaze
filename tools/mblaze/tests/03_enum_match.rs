enum Shape {
    Empty,
    Circle(i64),
    Rect { w: i64, h: i64 },
}

fn area_approx(s: Shape) -> i64 {
    match s {
        Shape::Empty => 0,
        Shape::Circle(r) => 3 * r * r,
        Shape::Rect { w, h } => w * h,
    }
}

fn classify(x: i64) -> &str {
    match x {
        0 => "zero",
        1 => "one",
        _ => "many",
    }
}

fn main() {
    let a: Shape = Shape::Empty;
    let b: Shape = Shape::Circle(4);
    let c: Shape = Shape::Rect { w: 5, h: 7 };
    println!("empty = {}", area_approx(a));
    println!("circle = {}", area_approx(b));
    println!("rect = {}", area_approx(c));
    println!("cls = {}, {}, {}", classify(0), classify(1), classify(9));
}
