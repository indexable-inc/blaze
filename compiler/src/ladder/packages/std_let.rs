struct D(&'static str); impl Drop for D { fn drop(&mut self) { println!("drop {}", self.0) } }
struct P(D, u8); fn p(n: &'static str) -> P { P(D(n), 1) } fn ix() -> usize { let _d = D("ix"); 0 }
struct N { _p: () } static NAME: N = N { _p: () }; static F: for<'a> fn(&'a u8) = { fn f(_: &u8) {} f };
thread_local!(static T: u8 = 3);
fn main() {
    let _ = NAME; let _ = F; println!("a"); let _ = p("b").1; println!("c"); let _ = p("d").0; println!("e");
    let a = [p("f")]; let _ = a[ix()].0; println!("g"); let _ = a[p("h").1 as usize - 1].0; println!("i"); let _ = &p("j").1; println!("k");
    let _ = T; match NAME { _ => {} } _ = NAME;
    let s = ""; let m: &mut str = Default::default(); let t = || m as &mut str != s; let mut t = t; println!("{}", t());
    let mut u = || (m as &mut str).len(); println!("{}", u()); println!("{}", m.len()); { let mut b = 1; let mut r = &mut b; let rr = &mut r; let mut v = || *(rr as &mut i32) += 1; v(); **rr += 1; } let o = String::from("x"); let q = &o; let w = || (q as &str).len(); println!("{} {}", w(), q);
}
