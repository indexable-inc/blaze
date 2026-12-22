// Methods of object types as function pointers: their code is known only to the vtable.
use std::fmt::Debug;
use std::panic::Location;
trait Named { fn name(&self) -> String; }
trait Op: Named + Debug + 'static {
    fn step(&self, x: &mut u32) -> Option<u32>;
    fn double(&self, x: &mut u32) -> Option<u32> { self.step(x)?; self.step(x) }
    fn wide(&self, a: [u64; 5], b: f32, c: (u8, String)) -> ([u64; 5], String) { (a, format!("{b} {} {}", c.0, c.1)) }
    fn consume(self: Box<Self>, end: &str) -> String;
    unsafe fn raw(&self) -> usize { 7 }
    #[track_caller]
    fn place(&self) -> (bool, u32) { let l = Location::caller(); (l.line() == 13, self.name().len() as u32) }
}
#[derive(Debug)] struct Add(u32);
#[derive(Debug)] struct Stop;
impl Named for Add { fn name(&self) -> String { format!("add{}", self.0) } }
impl Named for Stop { fn name(&self) -> String { "stop".into() } }
impl Op for Add {
    fn step(&self, x: &mut u32) -> Option<u32> { *x += self.0; Some(*x) }
    fn consume(self: Box<Self>, end: &str) -> String { format!("{}{end}", self.0) }
}
impl Op for Stop {
    fn step(&self, _: &mut u32) -> Option<u32> { None }
    fn double(&self, x: &mut u32) -> Option<u32> { Some(*x) }
    fn consume(self: Box<Self>, end: &str) -> String { format!("stop{end}") }
    unsafe fn raw(&self) -> usize { 8 }
}
impl Drop for Add { fn drop(&mut self) { println!("drop {}", self.0); } }
type Step = fn(&dyn Op, &mut u32) -> Option<u32>;
static STEPS: [(&str, Step); 3] = [("step", Op::step), ("double", <dyn Op>::double), ("closure", |o, x| Op::step(o, x))];
struct Pass(&'static str, Step);
trait Run { fn run(&self, o: &dyn Op, x: &mut u32) -> Option<u32>; }
impl Run for Pass { fn run(&self, o: &dyn Op, x: &mut u32) -> Option<u32> { (self.1)(o, x) } }
fn apply<T: ?Sized, R>(x: &T, f: impl Fn(&T) -> R) -> R { f(x) }
fn main() {
    let ops: [Box<dyn Op>; 2] = [Box::new(Add(3)), Box::new(Stop)];
    let mut x = 4;
    for (n, f) in &STEPS { for o in &ops { println!("{n} {o:?} {:?} {x}", f(&**o, &mut x)); } }
    let passes: Vec<Box<dyn Run>> = vec![Box::new(Pass("a", Op::step)), Box::new(Pass("b", Op::double))];
    for p in &passes { for o in &ops { println!("{:?}", p.run(&**o, &mut x)); } }
    let wide: fn(&dyn Op, [u64; 5], f32, (u8, String)) -> ([u64; 5], String) = Op::wide;
    let raw: unsafe fn(&dyn Op) -> usize = Op::raw;
    let place: fn(&dyn Op) -> (bool, u32) = Op::place;
    for o in &ops {
        println!("{:?} {} {:?}", wide(&**o, [1, 2, 3, 4, 5], 1.5, (6, "seven".into())), unsafe { raw(&**o) }, place(&**o));
        println!("{}", apply(&**o, Named::name));
    }
    let consume: fn(Box<dyn Op>, &str) -> String = Op::consume;
    for o in ops { println!("{}", consume(o, "!")); }
}
