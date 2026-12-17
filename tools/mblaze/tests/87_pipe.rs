fn step(value: &mut u32) -> u32 {
    *value += 1;
    *value
}

fn digits(a: u32, b: u32, c: u32) -> u32 {
    a * 100 + b * 10 + c
}

struct Prefix(u32);

impl Prefix {
    fn join(self, b: u32, c: u32) -> u32 {
        digits(self.0, b, c)
    }
}

fn main() {
    let mut n = 0u32;
    let mb_pipe = 7u32;
    let mb_pipe_ = 8u32;
    let middle = step(&mut n) |> digits(step(&mut n), _, mb_pipe);
    assert_eq!(middle, 217u32);
    let last = step(&mut n) |> digits(n, mb_pipe_, _);
    assert_eq!(last, 383u32);
    let method = step(&mut n) |> Prefix(step(&mut n)).join(_, 6u32);
    assert_eq!(method, 546u32);
    assert_eq!(n, 5u32);
    let literal = 2 |> digits(step(&mut n), _, 3u32);
    assert_eq!(literal, 623u32);
    let snapshot = n |> digits(_, step(&mut n), 8u32);
    assert_eq!(snapshot, 678u32);
    let first = 1u32 |> digits(_, 2u32, 3u32) |> match { 123 => true, _ => false };
    assert!(first);
}
