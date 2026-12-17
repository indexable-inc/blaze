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

mod defaults {
    pub struct Config { pub value: i64 }
    impl Config {
        pub fn new(value: i64) -> Self { Config { value } }
    }
    pub const DEFAULT: Config = Config { value: 17 };
    pub use self::DEFAULT as Config;
}
// This import also outranks the built-in Hasher trait.
use defaults::Config as Hasher;

mod local_ops {
    pub fn with_root(v: i64) -> i64 {
        super::ROOT_BASE + crate::m06_math::BIAS + v
    }
}

fn main() {
    let default: Hasher = Hasher;
    let custom: defaults::Config = Hasher::new(23);
    assert_eq!(default.value, 17);
    assert_eq!(custom.value, 23);
    let p: NumPair = NumPair { x: 10, y: 20 };
    let r: Rect = Rect { w: 4, h: 9 };
    let s: i64 = add(3, 4);
    let lr: i64 = local_ops::with_root(7);
    println!("add = {}, pair = {}, area = {}, root = {}", s, p.sum(), r.area(), lr);
}
