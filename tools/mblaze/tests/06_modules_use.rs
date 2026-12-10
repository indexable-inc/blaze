#![allow(dead_code)]

mod m06_math;
mod m06_geo;

#[cfg(test)]
mod nonexistent_test_module;

#[cfg(all(test, not(blaze_check)))]
mod also_skipped_tests;

use crate::m06_math::{add, Pair as NumPair};
use m06_geo::Rect;

const ROOT_BASE: i64 = 100;

mod local_ops {
    pub fn with_root(v: i64) -> i64 {
        super::ROOT_BASE + crate::m06_math::BIAS + v
    }
}

fn main() {
    let p: NumPair = NumPair { x: 10, y: 20 };
    let r: Rect = Rect { w: 4, h: 9 };
    let s: i64 = add(3, 4);
    let lr: i64 = local_ops::with_root(7);
    println!("add = {}, pair = {}, area = {}, root = {}", s, p.sum(), r.area(), lr);
}
