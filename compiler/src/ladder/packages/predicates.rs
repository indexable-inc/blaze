//! predicates = { version = "=3.1.4", default-features = false }
use predicates::{Predicate, prelude::PredicateBooleanExt, constant::always, function, ord::{gt, lt}, iter::{in_hash, in_iter}};
fn main() { let p = gt(5).and(lt(10)).or(predicates::ord::eq(0)); for x in [0, 5, 7, 10] { print!("{} ", p.eval(&x)); } println!("{p}"); println!("{} {}", function::function(|x: &i32| x % 2 == 0).not().eval(&3), always().eval(&())); let _ = (in_iter(vec![1]), in_hash(vec![1])); println!("{:?}", p.find_case(false, &5).map(|c| c.result())); }
