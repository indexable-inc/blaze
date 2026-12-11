mod arithmetic {
    pub const fn adjust(n: u32) -> u32 { n + 4 }
}

mod weights {
    pub const fn adjust(n: u32) -> u32 { n + 100 }
}

use arithmetic::adjust as adjust_arithmetic;
use weights::adjust as adjust_weight;

struct Pair(u32, u32);

const ITEM: Pair = Pair(adjust_arithmetic(8), adjust_weight(3));

fn main() -> i32 {
    if ITEM.0 == 12 && ITEM.1 == 103 { 0 } else { 1 }
}
