// A `for` over these iterators runs in the place of the loop. Behind `dyn` the same iterator is asked for each value. Both
// must call, yield and end the same things in the same order, however the loop is left.
use std::{cell::RefCell, fmt::Debug, rc::Rc};
type Log = Rc<RefCell<Vec<String>>>;
#[derive(Clone)] struct Loud(i32, Log);
impl Drop for Loud { fn drop(&mut self) { self.1.borrow_mut().push(format!("end {}", self.0)); } }
impl Debug for Loud { fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "Loud {}", self.0) } }
// It goes on after a `None`, so one call too many shows.
struct Asked(i32, i32, Loud, Log);
impl Iterator for Asked { type Item = Loud; fn next(&mut self) -> Option<Loud> { self.3.borrow_mut().push("next".into()); self.0 += 1; if self.0 % self.1 == 0 { None } else { Some(Loud(self.0, self.3.clone())) } } }
fn asked(l: &Log, n: i32) -> Asked { Asked(0, n, Loud(100 + n, l.clone()), l.clone()) }
fn given<T: Debug>(l: &Log, leave: usize, all: impl Iterator<Item = T>) { let mut seen = 0; for x in all { l.borrow_mut().push(format!("{x:?}")); seen += 1; if seen == leave { break; } } }
fn dynamic<'a, T: Debug + 'a>(l: &Log, leave: usize, all: Box<dyn Iterator<Item = T> + 'a>) { let mut seen = 0; for x in all { l.borrow_mut().push(format!("{x:?}")); seen += 1; if seen == leave { break; } } }
macro_rules! same { ($n:ident, $name:literal, |$l:ident| $made:expr) => { for leave in 0..6 {
    let here = Log::default(); { let $l = &here; let mut seen = 0; for x in $made { $l.borrow_mut().push(format!("{x:?}")); seen += 1; if seen == leave { break; } } }
    let arg = Log::default(); { let $l = &arg; given($l, leave, $made); }
    let right = Log::default(); { let $l = &right; dynamic($l, leave, Box::new($made)); }
    if here != right { println!("{} in place, left after {leave}: {here:?}, asked {right:?}", $name); }
    if arg != right { println!("{} given, left after {leave}: {arg:?}, asked {right:?}", $name); }
    $n += right.borrow().len();
} } }
macro_rules! by { ($l:ident, |$x:ident $(: $t:ty)?| $b:expr) => { { let held = Loud(200, $l.clone()); let log = $l.clone(); move |$x $(: $t)?| { let _ = &held; log.borrow_mut().push("call".into()); $b } } } }
fn main() {
    let mut n = 0;
    for len in 1..5 { for k in 0..5usize {
        let ki = k as i32;
        same!(n, "map", |l| asked(l, len).map(by!(l, |x| (x, 1))));
        same!(n, "filter", |l| asked(l, len).filter(by!(l, |x: &Loud| x.0 % 2 == ki % 2)));
        same!(n, "map filter", |l| asked(l, len).filter(by!(l, |x: &Loud| x.0 % 2 == ki % 2)).map(by!(l, |x| (x, 1))));
        same!(n, "filter_map", |l| asked(l, len).filter_map(by!(l, |x: Loud| (x.0 % 2 == ki % 2).then_some(x))));
        same!(n, "enumerate", |l| asked(l, len).enumerate());
        same!(n, "take", |l| asked(l, len).take(k));
        same!(n, "skip", |l| asked(l, len).skip(k));
        same!(n, "take_while", |l| asked(l, len).take_while(by!(l, |x: &Loud| x.0 < ki)));
        same!(n, "skip_while", |l| asked(l, len).skip_while(by!(l, |x: &Loud| x.0 < ki)));
        same!(n, "map_while", |l| asked(l, len).map_while(by!(l, |x: Loud| (x.0 < ki).then_some(x))));
        same!(n, "chain", |l| asked(l, len).chain(asked(l, ki + 1)));
        same!(n, "inspect", |l| asked(l, len).inspect(by!(l, |_x: &Loud| ())));
        same!(n, "flat_map", |l| { let m = l.clone(); (0..len).flat_map(move |i| vec![Loud(i * 10, m.clone()), Loud(i * 10 + 1, m.clone())]) });
        same!(n, "flatten", |l| { let m = l.clone(); asked(l, len).map(move |x| asked(&m, x.0 + 1)).flatten() });
        same!(n, "flatten from both ends", |l| { let m = l.clone(); let mut f = (0..len).map(move |i| vec![Loud(i * 10, m.clone()), Loud(i * 10 + 1, m.clone())]).flatten(); for _ in 0..k % 3 { f.next(); } for _ in 0..k / 2 { f.next_back(); } f });
        let data: Vec<i32> = (0..len).collect(); let d = &data[..]; let none = vec![(); k];
        same!(n, "iter", |_l| d.iter());
        same!(n, "iter of nothing", |_l| none.iter());
        same!(n, "rev", |_l| d.iter().rev());
        same!(n, "copied rev enumerate", |_l| d.iter().rev().copied().enumerate());
        same!(n, "iter_mut", |_l| data.clone().leak().iter_mut().map(|x| { *x += 1; *x }));
        same!(n, "cloned", |l| vec![Loud(1, l.clone()), Loud(2, l.clone())].leak().iter().cloned());
        same!(n, "windows", |_l| d.windows(k + 1));
        same!(n, "chunks", |_l| d.chunks(k + 1));
        same!(n, "chunks_exact", |_l| d.chunks_exact(k + 1));
    } }
    let pieces = ["a", "\n", "\r", "é", "𝄞"]; let mut texts = vec![String::new()]; let mut last = texts.clone();
    for _ in 0..3 { last = last.iter().flat_map(|s| pieces.iter().map(move |p| format!("{s}{p}"))).collect(); texts.extend(last.clone()); }
    for s in &texts { for front in 0..2 { for back in 0..2 {
        same!(n, "lines", |_l| { let mut x = s.lines(); for _ in 0..front { x.next(); } for _ in 0..back { x.next_back(); } x });
        same!(n, "char_indices", |_l| { let mut x = s.char_indices(); for _ in 0..front { x.next(); } for _ in 0..back { x.next_back(); } x });
        same!(n, "chars", |_l| { let mut x = s.chars(); for _ in 0..front { x.next(); } for _ in 0..back { x.next_back(); } x });
        same!(n, "bytes", |_l| { let mut x = s.bytes(); for _ in 0..front { x.next(); } for _ in 0..back { x.next_back(); } x });
    } } }
    println!("{n} steps, {} texts", texts.len());
}
