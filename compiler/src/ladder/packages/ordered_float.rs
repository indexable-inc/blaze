//! ordered-float = "=5.5.1"
use ordered_float::{FloatIsNan, NotNan, OrderedFloat};
use std::collections::{BTreeMap, BTreeSet};
fn main() {
    let mut v: Vec<OrderedFloat<f64>> = [3.5, f64::NAN, -0.0, 0.0, f64::NEG_INFINITY, 1e-300, f64::INFINITY].map(OrderedFloat).to_vec(); v.sort(); println!("{v:?}");
    println!("{} {}", OrderedFloat(f32::NAN) == OrderedFloat(-f32::NAN), OrderedFloat(0.0) == OrderedFloat(-0.0));
    let s: BTreeSet<_> = [2.0f32, 1.0, 2.0, 1.5].into_iter().map(|x| NotNan::new(x).unwrap()).collect(); println!("{s:?}");
    println!("{:?} {}", NotNan::new(f64::NAN), FloatIsNan);
    let a = NotNan::new(1.5f64).unwrap(); println!("{} {} {:?} {:?}", a + 2.0, -a * a, "2.5".parse::<NotNan<f64>>(), "nan".parse::<NotNan<f64>>().map_err(|e| e.to_string()));
    let m: BTreeMap<OrderedFloat<f32>, &str> = [(OrderedFloat(2.0), "b"), (OrderedFloat(-1.0), "a")].into(); println!("{m:?} {:?}", v.iter().max());
}
