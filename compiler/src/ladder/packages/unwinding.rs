//! hashbrown = "=0.17.1"
//! smallvec = "=1.16.7"
//! indexmap = "=2.14.2"
//! regex = "=1.12.2"
//! once_cell = "=1.21.4"
//! itertools = "=0.16.0"
use std::{cell::Cell, panic::{catch_unwind, AssertUnwindSafe}, rc::Rc};
struct D(u32, Rc<Cell<u32>>, bool);
impl Drop for D { fn drop(&mut self) { self.1.set(self.1.get() * 3 + self.0); if self.2 && !std::thread::panicking() { panic!("drop {}", self.0) } } }
impl Clone for D { fn clone(&self) -> D { if self.0 == 7 { panic!("clone") } D(self.0 + 100, self.1.clone(), false) } }
fn run<R>(what: &str, c: &Rc<Cell<u32>>, f: impl FnOnce() -> R) { let r = catch_unwind(AssertUnwindSafe(f)); println!("{what} {:?} {} {}", r.map(|_| ()).map_err(|e| e.downcast_ref::<String>().cloned().or(e.downcast_ref::<&str>().map(|s| s.to_string()))), c.get(), Rc::strong_count(c)); c.set(0); }
fn main() {
    std::panic::set_hook(Box::new(|_| ())); let c = Rc::new(Cell::new(0)); let d = |i| D(i, c.clone(), false);
    run("vec clone", &c, || (5..10).map(d).collect::<Vec<_>>().clone()); run("smallvec clone", &c, || (5..10).map(d).collect::<smallvec::SmallVec<[D; 2]>>().clone()); run("retain", &c, || (0..9).map(d).collect::<Vec<_>>().retain(|x| if x.0 == 5 { panic!("r") } else { x.0 % 2 == 0 })); run("smallvec extend", &c, || smallvec::SmallVec::<[D; 4]>::new().extend((0..9).map(|i| if i == 6 { panic!("e") } else { d(i) }))); run("array", &c, || std::array::from_fn::<_, 6, _>(|i| if i == 4 { panic!("a") } else { d(i as u32) }));
    run("map entry", &c, || { let mut m = indexmap::IndexMap::new(); for i in 0..6 { m.insert(i, d(i)); } m.entry(9).or_insert_with(|| panic!("o")); }); run("map sort", &c, || { let mut m: indexmap::IndexMap<_, _> = (0..30).map(|i| (i * 7 % 30, d(1))).collect(); m.sort_by(|a, _, b, _| if *a == 11 && *b != 11 { panic!("s") } else { a.cmp(b) }); }); run("one bad drop", &c, || drop(vec![D(1, c.clone(), false), D(2, c.clone(), true), D(3, c.clone(), true), D(4, c.clone(), false)])); run("box dyn", &c, || drop(Box::new(D(4, c.clone(), true)) as Box<dyn std::any::Any>));
    let mut h = hashbrown::HashMap::new(); for i in 0..20 { h.insert(i, i); } run("retain map", &c, || h.retain(|k, _| if *k == 3 { panic!("h") } else { true })); println!("{} {}", h.len(), (0..20).filter(|k| h.contains_key(k)).count()); let o = once_cell::sync::OnceCell::<u8>::new(); run("once", &c, || { o.get_or_init(|| panic!("init")); }); println!("{:?}", o.get_or_init(|| 4)); let re = regex::Regex::new(r"\d+").unwrap(); run("replace", &c, || re.replace_all("a1 b22 c333", |m: &regex::Captures| if m[0].len() == 3 { panic!("m") } else { format!("<{}>", &m[0]) }).into_owned()); println!("{}", re.replace_all("a1 b22", "#")); run("sorted", &c, || itertools::Itertools::sorted_by(vec![3, 1, 2].into_iter(), |_, _| panic!("cmp")).count()); run("fine", &c, || (0..3).map(d).collect::<std::collections::VecDeque<_>>()); run("btree", &c, || { let mut m: std::collections::BTreeMap<u32, D> = (0..40).map(|i| (i, d(i))).collect(); m.retain(|k, _| if *k == 30 { panic!("b") } else { k % 3 == 0 }); });
}
