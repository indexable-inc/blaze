//! Regression test for Lane C-2:
//! 1. Rust 2018+ non-`mod.rs` submodule path precedence (`outer.rs` -> `outer/shared.rs`, NOT sibling `shared.rs`)
//! 2. Match-arm block-expanding `macro!(...) as Type` casts (+ chained `as` / binary tail + comma-less block arms)
//! 3. `blaze_sys_c99.rs` (`mb_sys_clock_gettime` & `mb_sys_mmap` raw `*mut` casts) via `--extern blaze_sys`

mod m24_shared;
mod m24_outer;
#[path = "m24_outer/m24_shared.rs"]
mod m24_by_path;

macro_rules! block_val {
    ($v:expr) => {{
        let tmp: i32 = $v;
        tmp
    }};
}

struct Node(i64);

impl m24_outer::Expand for Node {
    fn expand(&self) -> i64 {
        self.0 + m24_outer::m24_shared::SUB_VAL
    }
}

fn classify(x: i32) -> i64 {
    match x {
        0 => {
            let a = 10;
            a
        }
        -1 => block_val!(-7) as i64,
        1 => block_val!(21) as isize as i64,
        2 => block_val!(15) as i64 + 5,
        _ => if x > 10 { 99 } else { 3 } as i64,
    }
}

fn main() {
    let sib = m24_shared::SIBLING_VAL;
    let sub = m24_outer::m24_shared::SUB_VAL;
    let by_p = m24_by_path::SUB_VAL;
    let n = Node(8);
    let exp = n.expand();
    let c0 = classify(0);
    let cm1 = classify(-1);
    let c1 = classify(1);
    let c2 = classify(2);
    let c99 = classify(42);
    println!("mod2018={} {} {} {} match={} {} {} {} {}", sib, sub, by_p, exp, c0, cm1, c1, c2, c99);
}
