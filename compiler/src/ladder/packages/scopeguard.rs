//! scopeguard = "=1.2.0"
use scopeguard::{ScopeGuard, defer, defer_on_success, defer_on_unwind, guard, guard_on_unwind};
fn main() {
    defer! { println!("last"); }
    let mut g = guard(vec![1], |v| println!("drop {v:?}"));
    g.push(2);
    let kept = ScopeGuard::into_inner(guard(5, |_| println!("never")));
    let r = std::panic::catch_unwind(|| {
        defer_on_unwind! { println!("unwinding"); }
        defer_on_success! { println!("not reached"); }
        let _g = guard_on_unwind("held", |s| println!("lost {s}"));
        panic!("stop");
    });
    println!("{kept} {} {}", r.is_err(), g.len());
}
