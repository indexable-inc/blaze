#![allow(unused)]

pub(crate) const BIAS: i64 = 5;

#[inline]
pub fn add(a: i64, b: i64) -> i64 {
    a + b + BIAS
}

pub struct Pair {
    pub x: i64,
    pub y: i64,
}

impl Pair {
    pub fn sum(&self) -> i64 {
        self.x + self.y
    }
}

#[cfg(test)]
fn must_be_skipped() {
    let bad: UnknownType = 0;
}
