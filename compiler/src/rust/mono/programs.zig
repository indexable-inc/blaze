//! Programs over the real library, smallest first. The run rung builds each
//! with the pinned sources and with rustc and compares every output.
pub const Program = struct { name: []const u8, body: []const u8 };

/// What `all` uses beyond stable Rust.
pub const features =
    "#![feature(specialization, c_variadic, const_raw_ptr_comparison, core_intrinsics, extern_types, ptr_metadata, never_type, f16, f128)]\n#![allow(incomplete_features, internal_features)]\n";
/// Whole programs as a person writes them, with std's own start.
pub const whole = [_]Program{
    .{ .name = "stringify", .body =
    \\macro_rules! show { ($($t:tt)*) => { println!("{}", stringify!($($t)*)) } }
    \\macro_rules! types { ($($n:ident : $t:ty),*) => { $(println!("{}", stringify!($n (a) $t $n.x));)* } }
    \\macro_rules! each { ($m:ident) => { $m! { a : B<X>, b : U<V, W>, c : &'a [u8; 4], d : Box<dyn X+Send> } } }
    \\macro_rules! parts { ($i:ident, $e:expr, $l:literal, $lt:lifetime, $b:block) => {
    \\    println!("{}", stringify!($e; $e.x() $e+$e [$l; $l] $lt $lt: $b $b.y));
    \\    println!("{}", stringify!($i(a,b) $i.c [u8;4]; { a:b } {a} #[x] !x ( x ) let (a) fn(b)));
    \\    println!("{}", stringify!(pub(c) Self(d) r#if(e) -x ..y a..=b x::<Y>() &&z 'a: loop{}));
    \\    println!("{}", stringify!($i,$i;$i.$i $i:$i "s".x 1.0 a!(b) a![b] a!{b} m! {} -> => |x| x? *p));
    \\    println!("{}", stringify!({b }{ c}{} (a)(b)[c](d) x.(a) x. {a} "s"("t") 5(x) self(a) gen(a) union(a)));
    \\    show!($i(a,b) a::b < c > {d} () {} []; #[x] a!(b));
    \\} }
    \\macro_rules! cut { ($t:ty = $e:expr) => { println!("{}", stringify!($t)); show!($t = $e); } }
    \\macro_rules! rest { ($($n:tt : $t:ty)*) => { println!("{}", stringify!($($n$t)*)); } }
    \\fn main() {
    \\    each!(types);
    \\    types!(a: B<X>, b: U<V,W>, c: &'a [u8;4]);
    \\    parts!(q, 1+2, 5, 'x, {1});
    \\    show!(a(b , c) .d [ x ;4 ] {e}{f} x:y);
    \\    println!("{}", stringify!(a . b , c ; d ( e ) # [ f ] $ x $crate # ! [x] . 5));
    \\    println!("{}", stringify!(-x ! x :: a <B > ( q ) { a } {b} { c} {} { }));
    \\    cut!(dyn Send+=1); cut!(dyn Send +=1); cut!(dyn Send + = 1); cut!(Vec<u8>=1); cut!(Vec<Vec<u8>>= 1);
    \\    rest!(x : Vec<u8>=:u8); rest!(x : dyn Send+=:u8); rest!(x : Vec<Vec<u8>>= : u8); rest!(x : u8 =:u8);
    \\}
    },
    .{ .name = "hello", .body = "fn main() { println!(\"hello\"); }\n" },
    // A crate's own code, what the library takes from the program, and what the library does by itself.
    .{ .name = "overflow", .body =
    \\use std::{hint::black_box as b, panic::catch_unwind as c};
    \\fn add<T: std::ops::Add<Output = T>>(x: T, y: T) -> T { x + y }
    \\const fn square(x: u8) -> u8 { x * x }
    \\const NINE: u8 = square(3);
    \\struct Last(u8);
    \\impl Drop for Last { fn drop(&mut self) { println!("drop {}", c(|| b(self.0) + 1).is_err()); } }
    \\macro_rules! each { ($($e:expr;)*) => { $(println!("{} {:?}", stringify!($e), c(|| $e).ok());)* } }
    \\fn main() {
    \\    std::panic::set_hook(Box::new(|p| { let l = p.location().unwrap();
    \\        // The library that rustc ships has other line numbers.
    \\        let own = l.file().starts_with("src").then(|| (l.line(), l.column())); println!("{:?} {own:?}", p.payload_as_str()); }));
    \\    each! { b(200u8) + 55; b(200u8) + 56; b(0u16) - 1; b(i32::MIN) * -1; -b(i8::MIN); b(1u32) << b(32); b(1i64) >> b(64); b(1u32) << b(-1i8);
    \\        b(u128::MAX) + 1; { let mut x = b(255u8); x += 1; x }; (|x: u8| x + 1)(b(255)); square(b(16)); NINE;
    \\        add(b(250u8), 10); [b(200u8), 100].iter().sum::<u8>(); [b(20i8), 100].into_iter().product::<i8>(); b(i32::MIN).abs(); b(3u8).pow(6);
    \\        (b(254u8)..).take(3).count(); b(u64::MAX).wrapping_add(2); &b(255u8) + &b(1); std::time::Duration::MAX.checked_add(std::time::Duration::MAX);
    \\        cfg!(debug_assertions); }
    \\    let _ = c(|| { let _x = Last(b(255)); b(0usize) - 1 });
    \\}
    },
    // An argument of a macro reports its own place, what a macro adds reports the outermost call,
    // and an expression of both is the macro's.
    .{ .name = "caller_macro", .body =
    \\use std::panic::Location;
    \\#[track_caller] fn line() -> String { let l = Location::caller(); format!("{}:{}", l.line(), l.column()) }
    \\#[track_caller] fn with(_: u8) -> String { line() }
    \\struct Unit;
    \\impl Unit { #[track_caller] fn at(&self) -> String { line() } }
    \\impl std::ops::Add<u8> for Unit { type Output = String; #[track_caller] fn add(self, _: u8) -> String { line() } }
    \\impl std::ops::Index<u8> for Unit { type Output = str; #[track_caller] fn index(&self, _: u8) -> &str { line().leak() } }
    \\macro_rules! pass { ($e:expr) => { $e } }
    \\macro_rules! tokens { ($($t:tt)*) => { $($t)* } }
    \\macro_rules! twice { ($e:expr) => { pass!(pass!($e)) } }
    \\macro_rules! made { () => { pass!(line()) } }
    \\macro_rules! call { ($f:expr) => { $f() } }
    \\macro_rules! name { ($f:ident, $x:expr) => { $f($x) } }
    \\macro_rules! method { ($e:expr) => { $e.at() } }
    \\macro_rules! chosen { ($e:expr, $m:ident) => { $e.$m() } }
    \\macro_rules! add { ($a:expr, $b:expr) => { $a + $b } }
    \\macro_rules! index { ($a:expr, $b:expr) => { $a[$b] } }
    \\macro_rules! numbers { () => { (line!(), column!()) } }
    \\fn main() {
    \\    println!("{} {} {}", line(), Unit.at(), with(1));
    \\    println!("{}", { let x = Unit; x
    \\        .at() });
    \\    let _ = (println!("{}", pass!(line())), println!("{}", tokens!(line())), println!("{}", twice!(with(2))));
    \\    println!("{} {}", made!(), pass!(made!()));
    \\    println!("{} {}", call!(line), name!(with, 3));
    \\    println!("{} {}", method!(Unit), chosen!(Unit, at));
    \\    println!("{} {} {}", add!(Unit, 1), Unit + 1, pass!(Unit + 1));
    \\    println!("{} {} {}", &index!(Unit, 1), &Unit[1], &pass!(Unit[1]));
    \\    println!("{} {}", &(Unit)  [1], & Unit
    \\        [1]);
    \\    println!("{} {} {:?} {:?}", line!(), pass!(column!()), numbers!(), tokens!((line!(), column!())));
    \\    std::panic::set_hook(Box::new(|p| println!("{} {:?}", p.location().unwrap(), p.payload().downcast_ref::<&str>())));
    \\    let n = std::env::args().count();
    \\    let all: [fn(usize); 10] = [|_| panic!(), |_| panic!("plain"), |n| panic!("gone {n}"), |n| panic!("gone {}", n), |n| std::panic::panic_any(n),
    \\        |n| assert!(n == 0), |n| assert!(n == 0, "said"), |n| assert!(n == 0, "said {n}"), |_| unreachable!(), |n| unreachable!("at {}", n)];
    \\    for f in all { let _ = std::panic::catch_unwind(|| f(n)); }
    \\    let _ = std::panic::catch_unwind(|| tokens!(panic!("through {}", n)));
    \\    let _ = std::panic::catch_unwind(|| pass!(assert!(n == 0, "through")));
    \\    let _ = std::panic::catch_unwind(|| { if n == 1 { todo!("later") } });
    \\    let _ = std::panic::catch_unwind(|| assert_ne!(n, 1));
    \\    let _ = std::panic::take_hook();
    \\    assert_eq!(line(), "x", "{}", line());
    \\}
    },
    .{
        .name = "panics",
        .body = "fn check(x: usize) { if x == 1 { panic!(\"stopped at {x}\"); } }\nfn main() { println!(\"before\"); check(std::env::args().count()); println!(\"after\"); }\n",
    },
    .{ .name = "tasks", .body =
    \\use std::{cell::{Cell, RefCell}, collections::VecDeque, future::{poll_fn, Future}, pin::{pin, Pin}, rc::Rc, sync::{atomic::{AtomicU32, Ordering}, Arc}, task::{Context, Poll, Wake, Waker}};
    \\struct Loud(&'static str);
    \\impl Drop for Loud { fn drop(&mut self) { println!("drop {}", self.0); } }
    \\struct Count(AtomicU32);
    \\impl Wake for Count { fn wake(self: Arc<Self>) { self.0.fetch_add(1, Ordering::Relaxed); } }
    \\fn block_on<F: Future>(f: F) -> F::Output {
    \\    let count = Arc::new(Count(AtomicU32::new(0)));
    \\    let waker = Waker::from(count.clone());
    \\    let mut f = pin!(f);
    \\    loop { if let Poll::Ready(v) = f.as_mut().poll(&mut Context::from_waker(&waker)) { println!("woken {}", count.0.load(Ordering::Relaxed)); return v; } }
    \\}
    \\async fn yields() { let mut first = true; poll_fn(move |c| if std::mem::take(&mut first) { c.waker().wake_by_ref(); Poll::Pending } else { Poll::Ready(()) }).await }
    \\async fn fetch(name: &str, n: usize) -> Result<String, std::num::ParseIntError> {
    \\    let _g = Loud("fetch");
    \\    let mut parts = Vec::new();
    \\    for i in 0..n { yields().await; parts.push(format!("{name}{i}")); }
    \\    let k: usize = parts.join("").trim_start_matches(char::is_alphabetic).parse()?;
    \\    Ok(format!("{}:{k}", parts.len()))
    \\}
    \\fn walk(n: u32) -> Pin<Box<dyn Future<Output = u32>>> { Box::pin(async move { if n == 0 { return 0; } yields().await; n + walk(n - 1).await }) }
    \\trait Service { async fn call(&self, x: u32) -> u32; fn both(&self, x: u32) -> impl Future<Output = u32> where Self: Sync { async move { self.call(x).await + self.call(x + 1).await } } }
    \\struct Twice(u32);
    \\impl Service for Twice { async fn call(&self, x: u32) -> u32 { yields().await; x * self.0 } }
    \\async fn apply<S: Service, F: Future<Output = u32>>(s: &S, f: impl Fn(u32) -> F) -> u32 { let a = s.call(3).await; f(a).await }
    \\fn main() {
    \\    println!("{:?} {:?}", block_on(fetch("a", 1)), block_on(fetch("b", 2)).is_err());
    \\    println!("{}", block_on(walk(5)));
    \\    println!("{}", block_on(async { let t = Twice(7); apply(&t, |x| async move { yields().await; x + 1 }).await }));
    \\    // What waits ends with what it holds, innermost first.
    \\    let mut c = Context::from_waker(Waker::noop());
    \\    let outer = async { let _a = Loud("outer"); let x = async { let _b = Loud("inner"); yields().await; 1 }.await; println!("never {x}"); };
    \\    let mut waits = Box::pin(outer);
    \\    println!("{}", waits.as_mut().poll(&mut c).is_pending());
    \\    drop(waits);
    \\    let owned = Loud("captured");
    \\    drop(async move { let _o = owned; });
    \\    let log = Rc::new(RefCell::new(Vec::new()));
    \\    let mut queue: VecDeque<Pin<Box<dyn Future<Output = ()>>>> = VecDeque::new();
    \\    for id in 0..3u32 { let log = log.clone(); queue.push_back(Box::pin(async move { for step in 0..=id { log.borrow_mut().push((id, step)); yields().await; } })); }
    \\    while let Some(mut t) = queue.pop_front() { if t.as_mut().poll(&mut c).is_pending() { queue.push_back(t); } }
    \\    println!("{:?} {}", log.borrow(), Rc::strong_count(&log));
    \\    // A panic poisons it, and it drops only what it still held.
    \\    let seen = Cell::new(0);
    \\    let mut bad = Box::pin(async { let _k = Loud("kept"); yields().await; seen.set(1); if seen.get() == 1 { panic!("in a task"); } });
    \\    for _ in 0..3 { println!("{:?}", std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| bad.as_mut().poll(&mut c).is_pending())).map_err(|e| e.downcast_ref::<&str>().map(|s| s.to_string()))); }
    \\    let mut done = Box::pin(yields());
    \\    let _ = done.as_mut().poll(&mut c);
    \\    for _ in 0..2 { println!("{:?}", std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| done.as_mut().poll(&mut c).is_ready())).is_ok()); }
    \\}
    },
    .{ .name = "guard_let", .body =
    \\struct Loud(&'static str, u32);
    \\impl Drop for Loud { fn drop(&mut self) { println!("drop {}", self.0); } }
    \\impl Loud { fn half(&self) -> Option<Loud> { println!("half {}", self.1); if self.1 % 2 == 0 { Some(Loud("half", self.1 / 2)) } else { None } } }
    \\fn pick(x: Option<Loud>, y: u32) -> u32 {
    \\    match x {
    \\        Some(a) if let Some(h) = a.half() && h.1 > y => { println!("first {} {}", a.1, h.1); h.1 }
    \\        Some(Loud(name, n)) if let Some(m) = n.checked_sub(y) => { println!("second {name} {m}"); m }
    \\        Some(b) if b.1 == 1 => 100,
    \\        None if let Ok(v) = "17".parse::<u32>() && let w @ 1..=40 = v + y => w,
    \\        _ => 0,
    \\    }
    \\}
    \\fn main() {
    \\    for (n, y) in [(8, 3), (8, 5), (7, 9), (1, 4)] { println!("= {}", pick(Some(Loud("whole", n)), y)); }
    \\    println!("= {} {}", pick(None, 5), pick(None, 50));
    \\}
    },
    // What a matched value lends from lives as long as the statement around the match.
    .{ .name = "match_temporaries", .body =
    \\struct Loud(&'static str);
    \\impl Drop for Loud { fn drop(&mut self) { println!("drop {}", self.0); } }
    \\impl Loud {
    \\    fn lend(&self) -> Result<&str, u32> { if self.0.len() > 2 { Ok(self.0) } else { Err(3) } }
    \\    fn part(&self) -> Option<Loud> { Some(Loud("part")) }
    \\}
    \\fn note(x: usize, name: &str) -> usize { println!("note {name}"); x }
    \\fn length(name: &'static str) -> Result<usize, u32> { let n = note(Loud(name).lend()?.len(), "asked"); println!("asked"); Ok(n) }
    \\fn tail(name: &'static str) -> usize { let _kept = Loud("kept"); match Loud(name).part() { Some(p) if p.0.len() == 4 => p.0.len(), _ => 0 } }
    \\fn main() {
    \\    println!("= {:?} {:?}", length("long"), length("no"));
    \\    let n = note(match Loud("one").lend() { Ok(s) => s, Err(_) => "none" }.len(), "first") + note(match Loud("two").part() { Some(p) => p.0.len(), None => 0 }, "second");
    \\    println!("= {n} {}", tail("tail"));
    \\    match Loud("alone").lend() { Ok(s) => println!("arm {s}"), Err(_) => {} }
    \\    for i in match Loud("range").lend() { Ok(s) => 0..s.len() - 3, Err(_) => 0..1 } { println!("turn {i}"); }
    \\    if match Loud("test").lend() { Ok(s) => s.len() == 4, Err(_) => false } { println!("then"); }
    \\}
    },
    // One of each kind of operand, which only this processor has.
    .{ .name = "vendor", .body =
    \\#[cfg(target_arch = "aarch64")] mod vendor {
    \\    use core::arch::aarch64::*;
    \\    fn sum(x: uint8x16_t) -> i32 { let b: [u8; 16] = unsafe { core::mem::transmute(x) }; let mut n = 7i32; for v in b { n = n.wrapping_mul(31).wrapping_add(v as i32); } n }
    \\    #[target_feature(enable = "neon,aes,sha2,crc")]
    \\    pub unsafe fn run() { unsafe {
    \\        let bytes: [u8; 64] = core::array::from_fn(|i| (i * 37 + 11) as u8);
    \\        let (a, b) = (vld1q_u8(bytes.as_ptr()), vld1q_u8(bytes.as_ptr().add(16)));
    \\        let (h, w, k) = (vreinterpretq_s16_u8(a), vreinterpretq_u32_u8(b), vreinterpretq_u32_u8(a));
    \\        let f = vcvtq_f32_s32(vreinterpretq_s32_u8(a));
    \\        let mut all = [0i32; 16];
    \\        all[0] = sum(vpmaxq_u8(a, b));
    \\        all[1] = sum(vaeseq_u8(a, b));
    \\        all[2] = sum(vreinterpretq_u8_u32(vsha1cq_u32(w, 77, k)));
    \\        all[3] = sum(vreinterpretq_u8_u32(vsha256hq_u32(w, k, w)));
    \\        all[4] = sum(vreinterpretq_u8_p128(vmull_p64(0x1234_5678_9abc_def0, 0xfedc_ba98_7654_3211)));
    \\        all[5] = sum(vqrshrun_high_n_s16::<3>(vqrshrun_n_s16::<5>(h), h));
    \\        all[6] = sum(vsliq_n_u8::<3>(a, b));
    \\        all[7] = sum(vqtbx2q_u8(a, uint8x16x2_t(b, a), vshrq_n_u8::<2>(b)));
    \\        all[8] = __crc32cd(__crc32b(5, 9), 0x0102_0304_0506_0708) as i32;
    \\        all[9] = (vaddlvq_s8(vreinterpretq_s8_u8(b)) as i32) << 8 ^ vaddlvq_u8(a) as i32;
    \\        all[10] = vmaxnmvq_f32(f) as i32 ^ vcvtns_s32_f32(-2.5) ^ vcvts_n_s32_f32::<4>(vgetq_lane_f32::<1>(f) / 1e6);
    \\        all[11] = sum(vreinterpretq_u8_f32(vcvtq_n_f32_u32::<7>(w)));
    \\        let three = vld3q_u8(bytes.as_ptr());
    \\        all[12] = sum(three.0) ^ sum(three.1).rotate_left(3) ^ sum(three.2).rotate_left(9);
    \\        let two = vld2q_lane_u32::<2>(bytes.as_ptr().add(8) as *const u32, uint32x4x2_t(w, k));
    \\        all[13] = sum(vreinterpretq_u8_u32(two.0)) ^ sum(vreinterpretq_u8_u32(two.1)).rotate_left(5);
    \\        let mut out = [0u8; 64];
    \\        vst4q_u8(out.as_mut_ptr(), uint8x16x4_t(a, b, three.0, three.1));
    \\        vst3q_lane_u8::<9>(out.as_mut_ptr().add(20), uint8x16x3_t(a, b, three.0));
    \\        all[14] = sum(vld1q_u8(out.as_ptr().add(5))) ^ sum(vld1q_u8(out.as_ptr().add(48))).rotate_left(7);
    \\        all[15] = sum(vreinterpretq_u8_u16(vqshluq_n_s16::<4>(h)));
    \\        for x in all { println!("{x}"); }
    \\        // Chains, where the result of one is an operand of the next, and an operand is read again after it was written over.
    \\        let (mut s, mut t, mut m, mut n) = (w, k, vaddq_u32(w, k), veorq_u32(w, k));
    \\        let (mut e, mut c) = (13u32, 0u32);
    \\        for i in 0..40u32 {
    \\            let old = s;
    \\            let more = vaddq_u32(m, vdupq_n_u32(i));
    \\            s = vsha256hq_u32(s, t, more);
    \\            t = vsha256h2q_u32(t, old, more);
    \\            let next = vsha256su1q_u32(vsha256su0q_u32(m, n), s, n);
    \\            m = n;
    \\            n = next;
    \\            let hash = vsha1pq_u32(old, e, m);
    \\            e = vsha1h_u32(vgetq_lane_u32::<0>(hash));
    \\            let mixed = vaesmcq_u8(vaeseq_u8(vreinterpretq_u8_u32(hash), vreinterpretq_u8_u32(old)));
    \\            let table = vqtbl1q_u8(mixed, vandq_u8(vreinterpretq_u8_u32(s), vdupq_n_u8(31)));
    \\            n = veorq_u32(n, vreinterpretq_u32_u8(vqtbx1q_u8(table, mixed, vreinterpretq_u8_u32(old))));
    \\            if i % 3 == 0 { t = vreinterpretq_u32_p128(vmull_p64(vgetq_lane_u64::<1>(vreinterpretq_u64_u32(t)), e as u64 | 1 << 40)); }
    \\            c = __crc32w(__crc32cd(__crc32h(c, i as u16), vgetq_lane_u64::<0>(vreinterpretq_u64_u8(table))), e);
    \\        }
    \\        println!("{} {} {} {} {e} {c}", sum(vreinterpretq_u8_u32(s)), sum(vreinterpretq_u8_u32(t)), sum(vreinterpretq_u8_u32(m)), sum(vreinterpretq_u8_u32(n)));
    \\        // Vectors of eight bytes, and scalars in vector registers.
    \\        let (p, q) = (vget_low_s16(h), vget_high_s16(h));
    \\        let narrow = vqrshrun_n_s16::<2>(vcombine_s16(vqdmulh_s16(p, q), vrshl_s16(q, p)));
    \\        println!("{narrow:?} {} {} {}", vqaddd_u64(u64::MAX - 5, i64::MAX as u64), vqshld_s64(3, 61), vrecpes_f32(3.25));
    \\    } }
    \\}
    \\#[cfg(target_arch = "aarch64")] fn main() { unsafe { vendor::run() } }
    \\#[cfg(not(target_arch = "aarch64"))] fn main() {}
    },
    // A constructor that takes private fields is not imported, so its name is free for a parameter.
    .{ .name = "private_constructor", .body =
    \\mod half { #[allow(non_camel_case_types)] #[derive(Clone, Copy, Debug)] pub struct h16(u16); pub fn one() -> h16 { h16(1) } }
    \\mod other { #[allow(non_snake_case)] pub fn h16() -> u8 { 7 } }
    \\mod user { use super::half::*; use super::other::*; #[derive(Debug)] pub enum S { F(h16) } pub fn a(h16: h16) -> S { S::F(h16) } pub fn b() -> u8 { h16() } }
    \\fn main() { println!("{:?} {}", user::a(half::one()), user::b()); }
    },
    // The integer of an enum is the type that a macro was given.
    .{ .name = "repr_fragment", .body =
    \\macro_rules! e { ($t:ty, $n:ident) => { #[repr($t)] #[derive(Clone, Copy)] enum $n { A = 3, B = 5 } } }
    \\e!(u8, Small); e!(u64, Large);
    \\fn main() { println!("{} {} {} {}", size_of::<Small>(), size_of::<Large>(), Small::A as u8, Large::B as u64); }
    },
    // A pattern's constant comes from a trait that only the function's own block imports.
    .{ .name = "block_trait", .body =
    \\mod props {
    \\    pub trait P { const N: &'static [u8]; const M: &'static [u8]; }
    \\    pub struct A;
    \\    impl P for A { const N: &'static [u8] = "a".as_bytes(); const M: &'static [u8] = b"bc"; }
    \\}
    \\fn find(p: &[u8]) -> Option<u8> { use self::props::*; Some(match p { A::N | A::M => 1, _ => return None }) }
    \\fn main() { println!("{:?} {:?} {:?} {}", find(b"a"), find(b"bc"), find(b"b"), 0x7F as char <= 'z'); }
    },
    .{ .name = "default_const", .body =
    \\struct V<T, P = [u8; { 1 + 1 }], const MIN: usize = { usize::MIN }, const MAX: usize = { usize::MAX - 1 }>(Vec<T>, core::marker::PhantomData<P>);
    \\type W<T, const MIN: usize = 3, const MAX: usize = { u8::MAX as usize }> = V<T, (), MIN, MAX>;
    \\impl<T, P, const MIN: usize, const MAX: usize> V<T, P, MIN, MAX> {
    \\    fn new(v: Vec<T>) -> Self { V(v, core::marker::PhantomData) }
    \\    fn say(&self) -> (usize, usize, usize, usize) { (self.0.len(), size_of::<P>(), MIN, MAX) }
    \\}
    \\impl<T, P, const MIN: usize, const MAX: usize> core::ops::Deref for V<T, P, MIN, MAX> { type Target = Vec<T>; fn deref(&self) -> &Vec<T> { &self.0 } }
    \\struct S { v: V<u8>, w: W<u16> }
    \\fn main() {
    \\    let s = S { v: V::new(vec![1, 2]), w: V::new(vec![4]) };
    \\    println!("{:?} {:?} {}", s.v.say(), s.w.say(), s.v.iter().count() + s.w.iter().count());
    \\}
    },
    .{ .name = "record_alias", .body =
    \\trait Okay<F: ?Sized> { type Mark; }
    \\struct Here { n: u8 }
    \\struct S;
    \\impl Okay<str> for S { type Mark = Here; }
    \\impl<'a, F: ?Sized, T: Okay<F>> Okay<&'a F> for &'a T { type Mark = T::Mark; }
    \\type Mark<F, T> = <T as Okay<F>>::Mark;
    \\fn main() { let m = Mark::<&str, &S> { n: 7 }; println!("{}", m.n); }
    },
    // The reference has a niche, so it is first in memory: an address of the pair must agree.
    .{ .name = "niche_pair", .body =
    \\struct A { n: u64, m: u64 }
    \\#[inline(never)]
    \\fn look(p: &(usize, &A)) -> bool { p.1.m == 7 }
    \\#[inline(never)]
    \\fn check<T>(x: T, f: impl Fn(&T) -> bool) -> Option<T> { if f(&x) { Some(x) } else { None } }
    \\#[inline(never)]
    \\fn read(x: (usize, &A)) -> u64 { x.0 as u64 * 100 + x.1.n }
    \\fn main() {
    \\    let v = vec![A { n: 1, m: 2 }, A { n: 3, m: 7 }];
    \\    println!("{} {}", read((5, &v[0])), check((9, &v[1]), look).map_or(0, |t| t.0));
    \\    println!("{:?}", v.iter().enumerate().find(|&(_, a)| a.m == 7).map(|t| t.0));
    \\}
    },
    // An object type with a lifetime of its own, from a function item and from a closure.
    .{ .name = "boxed_hook", .body =
    \\struct Info<'a> { a: &'a str }
    \\fn plain(i: &Info<'_>) { println!("plain {}", i.a); }
    \\enum Hook { Default, Custom(Box<dyn Fn(&Info<'_>) + 'static + Sync + Send>) }
    \\impl Hook {
    \\    fn into_box(self) -> Box<dyn Fn(&Info<'_>) + 'static + Sync + Send> {
    \\        match self { Hook::Default => Box::new(plain), Hook::Custom(h) => h }
    \\    }
    \\}
    \\fn main() {
    \\    Hook::Default.into_box()(&Info { a: "one" });
    \\    Hook::Custom(Box::new(|i| println!("custom {}", i.a))).into_box()(&Info { a: "two" });
    \\    drop(std::panic::take_hook());
    \\}
    },
    // `stringify!` shows how a doc comment is spelled as an attribute.
    .{ .name = "doc_spelling", .body =
    \\macro_rules! shown { ($($t:tt)*) => { stringify!($($t)*) }; }
    \\fn main() {
    \\    println!("{}", shown!(
    \\        /// a \\ b
    \\        struct S;
    \\    ));
    \\    println!("{}", shown!(
    \\        /// "quotes" and "#hashes"##
    \\        struct S;
    \\    ));
    \\}
    },
};
pub const all = [_]Program{
    .{ .name = "object_impls", .body =
    \\use core::fmt::{self, Display, Write};
    \\trait Animal { fn legs(&self) -> i32; fn kind(&self) -> i32 where Self: Sized { 9 } }
    \\trait Named { fn name(&self) -> i32; fn twice(&self) -> i32 { self.name() * 2 } }
    \\struct Dog; struct Bird(i32);
    \\impl Animal for Dog { fn legs(&self) -> i32 { 4 } }
    \\impl Animal for Bird { fn legs(&self) -> i32 { self.0 } }
    \\impl<'a> Named for dyn Animal + 'a { fn name(&self) -> i32 { self.legs() + 10 } }
    \\impl<T: Animal> Named for T { fn name(&self) -> i32 { self.kind() } }
    \\impl Display for dyn Animal { fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(if self.legs() == 4 { "four" } else { "two" }) } }
    \\impl dyn Animal { fn own(&self) -> i32 { self.legs() * 3 } }
    \\struct Count(i32);
    \\impl Write for Count { fn write_str(&mut self, s: &str) -> fmt::Result { for b in s.bytes() { self.0 = self.0.wrapping_mul(7).wrapping_add(b as i32); } Ok(()) } }
    \\fn show<T: Display>(x: T) -> i32 { let mut c = Count(0); let _ = write!(c, "{x}"); c.0 & 1023 }
    \\fn run() -> i32 {
    \\    let all: [&'static dyn Animal; 2] = [&Dog, &Bird(2)];
    \\    let mut sum = 0;
    \\    for a in all { sum = sum * 31 + a.name() + a.twice() + a.own() + show(a); }
    \\    (sum + Dog.name()) % 251
    \\}
    },
    .{ .name = "foreign_items", .body =
    \\unsafe extern "C" { static environ: *const *const u8; static mut optind: i32; #[link_name = "opterr"] static mut errors: i32; fn getopt(n: i32, v: *const *const u8, o: *const u8) -> i32; }
    \\static HELD: i32 = 5;
    \\fn run() -> i32 { unsafe {
    \\    let before = optind; let at = &raw mut optind;
    \\    let v = [c"p".as_ptr().cast::<u8>(), c"-a".as_ptr().cast(), c"-b".as_ptr().cast(), core::ptr::null()];
    \\    errors = 0;
    \\    let first = getopt(3, v.as_ptr(), c"ab".as_ptr().cast());
    \\    let second = getopt(3, v.as_ptr(), c"ab".as_ptr().cast());
    \\    (first - 97) + (second - 97) * 2 + *at * 10 + before * 50 + HELD + errors + environ.is_null() as i32
    \\} }
    },
    .{ .name = "foreign_carriers", .body =
    \\use core::num::NonZero;
    \\#[repr(transparent)] #[derive(Clone, Copy)] struct In<T>(T);
    \\#[repr(transparent)] #[derive(Clone, Copy)] struct Out<T>((), In<In<T>>);
    \\fn new<T>(x: T) -> Out<T> { Out((), In(In(x))) }
    \\#[allow(clashing_extern_declarations)] unsafe extern "C" {
    \\    fn abs(x: Out<i32>) -> Option<NonZero<i32>>; fn toupper(x: NonZero<i32>) -> Out<i32>; fn fabsf(x: Out<f32>) -> Out<f32>;
    \\    fn ldexp(x: Out<f64>, n: Out<i32>) -> Out<f64>; fn labs(x: Out<i64>) -> Out<i64>;
    \\}
    \\extern "C" fn less(a: In<&i8>, b: In<&i8>) -> Out<i32> { new(*a.0 as i32 - *b.0 as i32) }
    \\extern "C" fn small(a: Out<i8>, b: Out<u16>, c: Out<bool>, d: Out<f32>) -> NonZero<u32> { NonZero::new((a.1.0.0 as i32 + b.1.0.0 as i32 + c.1.0.0 as i32) as u32 + d.1.0.0 as u32).unwrap() }
    \\fn run() -> i32 { unsafe {
    \\    let (x, y) = (-3i8, 4i8);
    \\    let mut n = abs(new(-20)).unwrap().get() + abs(new(0)).is_none() as i32 + toupper(NonZero::new(97).unwrap()).1.0.0;
    \\    n += fabsf(new(-2.5)).1.0.0 as i32 + ldexp(new(1.5), new(3)).1.0.0 as i32 + labs(new(-7)).1.0.0 as i32;
    \\    n + less(In(&x), In(&y)).1.0.0 + small(new(-5), new(40), new(true), new(3.5)).get() as i32
    \\} }
    },
    .{ .name = "never_values", .body =
    \\trait Report { fn report(self) -> i32; }
    \\impl Report for ! { fn report(self) -> i32 { self } }
    \\impl Report for u8 { fn report(self) -> i32 { self as i32 } }
    \\struct Held(!);
    \\impl Held { fn join(self) { self.0 } fn text(&self) -> &'static str { self.0 } }
    \\fn all<T: Report>(x: Result<T, i32>) -> i32 { match x { Ok(v) => v.report(), Err(e) => e } }
    \\fn either(x: Result<i32, !>) -> i32 { match x { Ok(v) => v, Err(e) => e } }
    \\fn run() -> i32 {
    \\    let held: Option<Held> = None; let text = held.as_ref().map_or("abc", Held::text);
    \\    if let Some(h) = held { h.join(); }
    \\    all::<!>(Err(30)) + all(Ok(4u8)) + either(Ok(7)) + text.len() as i32
    \\}
    },
    .{
        .name = "constant_checks",
        .body = "const ON: (bool, bool) = (core::intrinsics::overflow_checks(), core::intrinsics::ub_checks()); const HEX: u8 = { let mut n = 0u8; let mut i = 0; while i < 9 { n += i; i += 1; } n }; fn run() -> i32 { ON.0 as i32 + ON.1 as i32 * 2 + HEX as i32 }",
    },
    .{ .name = "wide_tags", .body =
    \\#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)] #[repr(u128)] enum Far { A = 5, B = 5 | 1 << 100, C = 9 << 64, D }
    \\#[derive(Clone, PartialEq)] #[repr(i128)] enum Deep { Low(u8) = -(1 << 90), Mid { a: u64, b: u16 } = -1, High([u8; 3]) = 1 << 70 }
    \\const fn number(x: Far) -> u8 { match x { Far::A => 1, Far::B => 2, Far::C => 4, Far::D => 8 } }
    \\const HELD: ([Far; 2], u8, u128) = ([Far::D, Far::B], number(Far::B) + number(Far::D), Far::D as u128);
    \\#[inline(never)] fn sum(x: &Deep) -> u64 { match x { Deep::Low(n) => *n as u64, Deep::Mid { a, b } => a ^ *b as u64, Deep::High([_, n, _]) => *n as u64 + 100 } }
    \\#[inline(never)] fn pick(n: usize) -> Far { [Far::A, Far::B, Far::C, Far::D][n & 3] }
    \\fn run() -> i32 {
    \\    let mut h = 0u64; let mut n = 0;
    \\    while n < 4 {
    \\        let x = pick(n); let y = x as u128;
    \\        h = h.wrapping_mul(1_000_003) ^ y as u64 ^ ((y >> 64) as u64).rotate_left(9) ^ number(x) as u64 ^ ((x < Far::C) as u64) << 5 ^ ((x == HELD.0[n & 1]) as u64) << 6;
    \\        n += 1;
    \\    }
    \\    let mut all = [Deep::Low(3), Deep::Mid { a: u64::MAX, b: 7 }, Deep::High([1, 2, 3])]; all.swap(0, 2);
    \\    for x in &all { h = h.wrapping_mul(1_000_003) ^ sum(x) ^ (*x == Deep::Low(3)) as u64; }
    \\    let held: Option<Far> = Some(pick(2)); let none: Option<Far> = None;
    \\    h ^= size_of::<Deep>() as u64 ^ (held.is_some() as u64) << 8 ^ (none.is_none() as u64) << 9 ^ HELD.1 as u64 ^ (HELD.2 >> 60) as u64;
    \\    ((h ^ h >> 32 ^ h >> 48) & 255) as i32
    \\}
    },
    // Loops far past one million statements, and large tables that take no loop at all.
    .{ .name = "long_constants", .body =
    \\const fn mix(x: u32) -> u32 { let mut c = x; let mut k = 0; while k < 8 { c = if c & 1 != 0 { c >> 1 ^ 0xEDB88320 } else { c >> 1 }; k += 1; } c }
    \\static WIDE: [[u32; 256]; 16] = {
    \\    let mut t = [[0u32; 256]; 16]; let mut i = 0;
    \\    while i < 256 { t[0][i] = mix(i as u32); i += 1; }
    \\    let mut j = 1;
    \\    while j < 16 { let mut i = 0; while i < 256 { let p = t[j - 1][i]; t[j][i] = (p >> 8) ^ t[0][(p & 255) as usize]; i += 1; } j += 1; }
    \\    t
    \\};
    \\static SUM: u64 = { let mut n = 0u64; let mut i = 0u64; while i < 300000 { n = n.wrapping_mul(31).wrapping_add(i ^ (n >> 7)); i += 1; } n };
    \\static ZERO: [u8; 4 << 20] = [0; 4 << 20];
    \\static PAIRS: [(u8, u16); 100000] = [(7, 300); 100000];
    \\fn run() -> i32 {
    \\    let h = WIDE[15][255] as u64 ^ SUM ^ ZERO[ZERO.len() - 1] as u64 ^ (PAIRS[99999].0 as u64) << 1 ^ PAIRS[50000].1 as u64;
    \\    ((h ^ h >> 32 ^ h >> 48) & 255) as i32
    \\}
    },
    .{ .name = "foreign_types", .body =
    \\unsafe extern "C" { type Opaque; }
    \\#[repr(C)] struct Head { size: i32, rest: Opaque }
    \\fn both(p: *const Opaque) -> usize { p.to_raw_parts().0 as usize }
    \\fn run() -> i32 {
    \\    let x = [30i32, 7];
    \\    let p = x.as_ptr() as *const Opaque; let () = core::ptr::metadata(p);
    \\    let h = unsafe { &*(x.as_ptr() as *const Head) };
    \\    let back: *const Opaque = core::ptr::from_raw_parts(x.as_ptr(), ());
    \\    h.size + (both(p) == x.as_ptr() as usize) as i32 + (back == p) as i32 * 2 + size_of::<&Head>() as i32
    \\}
    },
    .{
        .name = "unwrap_or",
        .body = "fn get(x: Option<i32>) -> i32 { x.unwrap_or(3) } fn run() -> i32 { get(Some(40)) - get(None) }",
    },
    .{
        .name = "wrapping",
        .body = "fn run() -> i32 { (u32::MAX.wrapping_add(8).wrapping_mul(3) ^ 5u32.wrapping_sub(6)) as i32 & 127 }",
    },
    .{
        .name = "swap",
        .body = "fn run() -> i32 { let mut a = 9; let mut b = 4; core::mem::swap(&mut a, &mut b); core::mem::replace(&mut a, 70) * 10 + b + a - 70 }",
    },
    .{ .name = "inline_const", .body =
    \\struct Of<T, const N: usize>(T);
    \\const fn add(a: usize, b: usize) -> usize { a * 3 + b }
    \\fn pass(x: usize) -> usize { x }
    \\impl<T, const N: usize> Of<T, N> {
    \\    fn both<U>(&self) -> usize {
    \\        let held = const { add(size_of::<T>(), size_of::<U>()) + N };
    \\        held ^ pass(const { add(size_of::<U>(), N) }) << 1
    \\    }
    \\}
    \\fn run() -> i32 {
    \\    (Of::<u32, 5>(1).both::<u8>() ^ Of::<u8, 2>(1).both::<u64>() << 1) as i32 & 127
    \\}
    },
    .{ .name = "nested_const_fn", .body =
    \\struct Of<T>(T);
    \\impl<T> Of<T> {
    \\    fn split<U>(&self) -> usize {
    \\        const fn gcd(a: usize, b: usize) -> usize { if b == 0 { a } else { gcd(b, a % b) } }
    \\        let gcd: usize = const { gcd(size_of::<T>(), size_of::<U>()) };
    \\        gcd
    \\    }
    \\}
    \\fn run() -> i32 {
    \\    let (a, b, c) = unsafe { [1u8; 40].align_to::<u64>() };
    \\    (Of([0u32; 3]).split::<u64>() * 3 ^ a.len() + b.len() * 8 + c.len()) as i32
    \\}
    },
    .{
        .name = "checked",
        .body = "fn get(x: Option<u32>) -> i32 { match x { Some(v) => v as i32, None => 50 } } fn run() -> i32 { get(7u32.checked_add(8)) + get(u32::MAX.checked_add(1)) }",
    },
    .{ .name = "str_len", .body = "fn run() -> i32 { \"twelve bytes\".len() as i32 }" },
    .{
        .name = "size_of",
        .body = "fn run() -> i32 { (size_of::<Option<Box<u8>>>() + size_of::<Result<u32, u8>>() * 2 + size_of::<Option<core::num::NonZeroI32>>() * 4 + size_of::<Option<core::time::Duration>>()) as i32 }",
    },
    .{
        .name = "valued_enum",
        .body = "#[repr(u8)] #[derive(Clone, Copy, PartialEq)] enum Load<V, const N: usize> { Clear([V; N]) = 3, Keep = 4, Any = 10 } fn tag<V: Copy, const N: usize>(x: &Load<V, N>) -> i32 { unsafe { *(x as *const _ as *const u8) as i32 } } fn run() -> i32 { let c: Load<u16, 2> = Load::Clear([1, 2]); let k: Load<Box<u8>, 0> = Load::Keep; let k = std::mem::discriminant(&k) == std::mem::discriminant(&Load::Keep); tag(&c) + tag(&Load::<u8, 1>::Any) + size_of_val(&c) as i32 + k as i32 }",
    },
    .{
        .name = "enum_values_from_its_variants",
        .body = "#[repr(i8)] #[derive(Clone, Copy, PartialEq)] enum E { A = -3, B, C = E::A as i8 * 4 + E::B as u8 as i8, D = Self::C as i8 + 9, F } #[derive(Clone, Copy)] enum N { Z, Y = N::Z as isize + 5 } fn run() -> i32 { let e = [E::A, E::B, E::C, E::D, E::F]; let mut h = 0; for x in e { h = h * 3 + x as i32; } h ^ E::F as i32 ^ (N::Y as i32) << 3 ^ N::Z as i32 ^ (e[2] == E::C) as i32 }",
    },
    .{
        .name = "deref_seventy_five_times",
        .body = "struct W<T>(T); impl<T> std::ops::Deref for W<T> { type Target = T; fn deref(&self) -> &T { &self.0 } } type A<T> = W<W<W<W<W<T>>>>>; type B<T> = A<A<A<A<A<T>>>>>; trait Make { fn make() -> Self; } impl<T: Make> Make for W<T> { fn make() -> Self { W(T::make()) } } struct Last { v: i32 } impl Make for Last { fn make() -> Self { Last { v: 5 } } } impl Last { fn seen(&self) -> i32 { self.v + 1 } } fn at(x: &Last) -> i32 { x.v } fn run() -> i32 { let x: B<B<B<Last>>> = Make::make(); x.seen() * 100 + x.v * 10 + at(&x) }",
    },
    // Only `Fail<R>` says what R is, and `R::Done` beside it waits for that.
    .{
        .name = "role_from_a_closures_error",
        .body = "trait Role { type Done; type Io; fn code(self) -> i32; } struct Fail<R: Role>(R); struct Left; struct Right; impl Role for Left { type Done = i32; type Io = u8; fn code(self) -> i32 { 3 } } impl Role for Right { type Done = (); type Io = u16; fn code(self) -> i32 { 5 } } trait Small {} impl Small for u8 {} impl Small for u16 {} trait Step { type Out; fn step(self) -> Self::Out; } struct Start<F>(F); impl<R, F> Step for Start<F> where R: Role, R::Io: Small, F: FnOnce(u8) -> Result<R::Done, Fail<R>> { type Out = Result<R::Done, Fail<R>>; fn step(self) -> Self::Out { (self.0)(7) } } fn drive<S: Step>(s: S) -> S::Out { s.step() } fn run() -> i32 { let n = 4; let a = drive(Start(move |x: u8| -> Result<i32, Fail<Left>> { Ok(x as i32 * n) })); let b = drive(Start(|_: u8| -> Result<(), Fail<Right>> { Err(Fail(Right)) })); let a = match a { Ok(v) => v, Err(f) => f.0.code() }; let b = match b { Ok(()) => 0, Err(f) => f.0.code() }; a * 2 + b }",
    },
    .{ .name = "caller", .body =
    \\use core::panic::Location;
    \\#[track_caller] fn line() -> &'static Location<'static> { Location::caller() }
    \\#[track_caller] fn through() -> &'static Location<'static> { line() }
    \\struct Unit;
    \\impl Unit { #[track_caller] fn at(&self) -> &'static Location<'static> { Location::caller() } }
    \\macro_rules! here { () => { line() } }
    \\fn hash(l: &Location<'static>) -> u32 { l.line().wrapping_mul(31) ^ l.column() }
    \\fn call(f: fn() -> &'static Location<'static>) -> u32 { hash(f()) }
    \\fn run() -> i32 {
    \\    let mut h = hash(line());
    \\    h = h.wrapping_mul(7) ^ hash(/* é */ through());
    \\    h = h.wrapping_mul(7) ^ hash(Unit
    \\        .at());
    \\    h = h.wrapping_mul(7) ^ hash(here!());
    \\    h = h.wrapping_mul(7) ^ call(line);
    \\    ((h ^ h >> 8 ^ h >> 16) & 255) as i32
    \\}
    },
    .{ .name = "caller_const", .body =
    \\use core::panic::Location;
    \\type L = &'static Location<'static>;
    \\#[track_caller] const fn line() -> L { Location::caller() }
    \\#[track_caller] const fn through(_: u8) -> L { line() }
    \\const fn own() -> L { line() }
    \\struct Unit;
    \\impl Unit { #[track_caller] const fn at(&self) -> L { Location::caller() } }
    \\macro_rules! here { () => { line() } }
    \\const A: L = line();
    \\const B: [L; 3] = [ through(1),
    \\    Unit
    \\      .at(), here!()];
    \\static C: (L, L) = (own(), Location::caller());
    \\const LINE: u32 = line().line() * 100 + line().column();
    \\const FILE: usize = line().file().len();
    \\fn hash(l: L) -> u32 { l.line().wrapping_mul(31) ^ l.column() }
    \\fn run() -> i32 {
    \\    let mut h = LINE;
    \\    for l in [A, B[0], B[1], B[2], C.0, C.1, const { line() }] { h = h.wrapping_mul(7) ^ hash(l); }
    \\    assert_eq!(FILE, A.file().len());
    \\    ((h ^ h >> 8 ^ h >> 16) & 255) as i32
    \\}
    },
    .{ .name = "special", .body =
    \\trait Rank { const N: i32 = 1; fn own(&self) -> i32 { 2 } fn general(&self) -> i32 { 4 } fn base(&self) -> i32 { 8 } }
    \\impl<T> Rank for T { const N: i32 = 16; default fn own(&self) -> i32 { 32 } fn general(&self) -> i32 { 64 } }
    \\impl Rank for u8 { fn own(&self) -> i32 { 1 } }
    \\struct Both;
    \\impl Both { fn pick(&self) -> i32 { 2 } }
    \\trait Pick { fn pick(&self) -> i32; }
    \\impl Pick for Both { fn pick(&self) -> i32 { 100 } }
    \\fn run() -> i32 { let b = &Both; 3u8.own() + 3u8.general() + 3u8.base() + <u8 as Rank>::N + b.pick() + (3u16.own() >> 1) }
    },
    .{ .name = "caller_dyn", .body =
    \\use core::panic::Location;
    \\fn hash(l: &Location<'static>) -> u32 { l.line().wrapping_mul(31) ^ l.column() }
    \\trait Declared { #[track_caller] fn at(&self) -> u32; #[track_caller] fn default(&self) -> u32 { hash(Location::caller()) } }
    \\impl Declared for u8 { fn at(&self) -> u32 { hash(Location::caller()) } }
    \\trait Plain { fn at(&self) -> u32; }
    \\impl Plain for u16 {
    \\    #[track_caller]
    \\    fn at(&self) -> u32 { hash(Location::caller()) }
    \\}
    \\#[track_caller] fn item(x: u32) -> u32 { x ^ hash(Location::caller()) }
    \\fn run() -> i32 {
    \\    let (a, b): (&dyn Declared, &dyn Plain) = (&5u8, &5u16);
    \\    let mut h = a.at();
    \\    h = h.wrapping_mul(7) ^ a.default();
    \\    h = h.wrapping_mul(7) ^ b.at();
    \\    h = h.wrapping_mul(7) ^ 5u8.at() ^ 5u16.at().rotate_left(9);
    \\    h = h.wrapping_mul(7) ^ { let f = item; f(9) };
    \\    ((h ^ h >> 8 ^ h >> 16) & 255) as i32
    \\}
    },
    .{ .name = "caught", .body =
    \\#[repr(C)] struct Raised { class: u64, cleanup: usize, private: [u64; 6], code: i32 }
    \\unsafe extern "C-unwind" { fn _Unwind_RaiseException(x: *mut Raised) -> i32; }
    \\unsafe extern "C" { fn putchar(c: i32) -> i32; }
    \\struct Say(u8);
    \\impl Drop for Say { fn drop(&mut self) { unsafe { putchar(self.0 as i32); } } }
    \\fn raise(x: *mut Raised) { unsafe { _Unwind_RaiseException(x); putchar(33); } }
    \\fn deep(n: u8, x: *mut Raised) -> i32 {
    \\    let _a = Say(97u8.wrapping_add(n));
    \\    if n == 4 { raise(x); return 1 }
    \\    let r = deep(n.wrapping_add(1), x);
    \\    let _b = Say(65);
    \\    r ^ unsafe { putchar(66) }
    \\}
    \\struct Job { x: *mut Raised, kept: [u64; 9], got: i32 }
    \\fn attempt(data: *mut u8) { let job = unsafe { &mut *(data as *mut Job) }; job.got = deep(0, job.x); }
    \\fn caught(data: *mut u8, x: *mut u8) { let job = unsafe { &mut *(data as *mut Job) }; job.got = unsafe { (*(x as *mut Raised)).code }; }
    \\fn once(seed: u64) -> i32 {
    \\    let mut x = Raised { class: seed, cleanup: 0, private: [0; 6], code: 42 };
    \\    let mut job = Job { x: &mut x, kept: [seed; 9], got: 0 };
    \\    let f = seed as f64 * 0.5;
    \\    let hit = unsafe { core::intrinsics::catch_unwind(attempt, &mut job as *mut Job as *mut u8, caught) };
    \\    unsafe { putchar(if hit as i32 == 1 { 67 } else { 45 }); putchar(10); }
    \\    (job.got ^ job.kept[8] as i32 ^ f as i32) & 127
    \\}
    \\fn run() -> i32 { once(8) ^ once(70) << 1 }
    },
    .{ .name = "resumed", .body =
    \\struct Say(u8);
    \\unsafe extern "C" { fn putchar(c: i32) -> i32; }
    \\impl Drop for Say { fn drop(&mut self) { unsafe { putchar(self.0 as i32); } } }
    \\fn run() -> i32 {
    \\    let r = std::panic::catch_unwind(|| { let _a = Say(97); std::panic::resume_unwind(Box::new(7i32)); });
    \\    match r { Ok(()) => 1, Err(x) => match x.downcast::<i32>() { Ok(n) => *n, Err(_) => 2 } }
    \\}
    },
    .{ .name = "panicked", .body =
    \\struct Say(u8);
    \\unsafe extern "C" { fn putchar(c: i32) -> i32; }
    \\impl Drop for Say { fn drop(&mut self) { unsafe { putchar(self.0 as i32); } } }
    \\fn run() -> i32 {
    \\    let r = std::panic::catch_unwind(|| { let _a = Say(97); let n = std::env::args().count(); panic!("gone {}", n); });
    \\    match r { Ok(()) => 1, Err(x) => match x.downcast::<String>() { Ok(s) => s.len() as i32, Err(_) => 2 } }
    \\}
    },
    .{ .name = "formats", .body =
    \\macro_rules! nine { () => { 9 } }
    \\macro_rules! nest { ($($t:tt)*) => { format_args!($($t)*) } }
    \\fn show(a: std::fmt::Arguments) { println!("{:?} {}", a.as_str(), a) }
    \\fn payload(f: fn()) -> i32 {
    \\    let x = std::panic::catch_unwind(f).unwrap_err();
    \\    if let Some(s) = x.downcast_ref::<&'static str>() { println!("str {s}"); 1 } else { println!("String {}", x.downcast_ref::<String>().unwrap()); 2 }
    \\}
    \\fn run() -> i32 {
    \\    let x = 1; let w = 5usize;
    \\    show(format_args!(""));
    \\    show(format_args!("plain {{}}"));
    \\    show(format_args!("A {} {} {} {}", 3, 0xffu8, "s{}\n", r"raw"));
    \\    show(format_args!("B {} {} {}", -1, 'c', true));
    \\    show(format_args!("D {:?} {:?} {:5}", 3, "s", 3));
    \\    show(format_args!("E {0} {0:?} {0}", 7));
    \\    show(format_args!("F {} {}", &8, (&(&"z"))));
    \\    show(format_args!("G {} {}", nine!(), concat!("a", 1)));
    \\    show(format_args!("H {:w$} {}", x, w));
    \\    show(format_args!("I {} {}", format_args!("n{}{x}", x), nest!("m{:?}", x)));
    \\    show(format_args!("J {0} {0}", format_args!("n{}", x)));
    \\    show(format_args!("K {:?} {:9}", format_args!("n{}", x), format_args!("{:1$}", x, w)));
    \\    show(format_args!("N {} {}", &mut 8, {8}));
    \\    show(format_args!("O {} {}", 340282366920938463463374607431768211455u128, 1_0i8));
    \\    show(format_args!("P {n} {n} {}", 1, n = 4));
    \\    show(format_args!("Q {} {:1$}", x, 5));
    \\    show(format_args!("R {:1$} {:.*} {0:.3$}", x, &w, 2.5, &mut &w));
    \\    show(format_args!("S {} {}", &format_args!("n{}", x), format_args!("lit")));
    \\    payload(|| panic!("plain")) | payload(|| panic!("gone {}", 3)) << 2 | payload(|| { let n = std::env::args().count(); panic!("gone {}", n) }) << 4
    \\}
    },
    .{ .name = "raw_compare", .body =
    \\trait Speak { fn id(&self) -> u8; }
    \\impl Speak for u8 { fn id(&self) -> u8 { *self } }
    \\fn same<T: ?Sized>(a: *const T, b: *const T) -> i32 { (a == b) as i32 * 2 + (a != b) as i32 }
    \\fn run() -> i32 {
    \\    let mut a = [1u8, 2, 3];
    \\    let end = a.as_ptr().wrapping_add(3);
    \\    let mut p = a.as_ptr();
    \\    let mut n = 0;
    \\    while p < end { n += 1; p = p.wrapping_add(1); }
    \\    let m = a.as_mut_ptr();
    \\    let one: *const [u8] = &a[..1];
    \\    let two: *const [u8] = &a[..2];
    \\    let s: *const dyn Speak = &a[0];
    \\    n + 4 * same(one, two) + 16 * same(m as *const u8, one as *const u8) + 64 * same(s, s) / 2
    \\        + ((one < two) as i32 + (two > one) as i32 + (m >= m) as i32 + (one >= two) as i32) * 8
    \\}
    },
    .{ .name = "caller_generic", .body =
    \\use core::panic::Location;
    \\#[track_caller] fn item(x: u32) -> u32 { let l = Location::caller(); x ^ l.line().wrapping_mul(31) ^ l.column() }
    \\struct S(u32);
    \\impl From<u32> for S { #[track_caller] fn from(x: u32) -> S { S(item2(x)) } }
    \\#[track_caller] fn item2(x: u32) -> u32 { item(x) }
    \\fn once<F: FnOnce(u32) -> u32>(f: F) -> u32 { f(9) }
    \\fn many<F: FnMut(u32) -> u32>(mut f: F) -> u32 { f(9) ^ f(4) << 3 }
    \\fn by<F: Fn(u32) -> u32>(f: &F) -> u32 { f(9) ^ f(2) << 5 }
    \\fn run() -> i32 {
    \\    let mut h = once(item);
    \\    h = h.wrapping_mul(7) ^ many(item);
    \\    h = h.wrapping_mul(7) ^ by(&item);
    \\    h = h.wrapping_mul(7) ^ once(item as fn(u32) -> u32);
    \\    h = h.wrapping_mul(7) ^ match Some(9u32).map(item) { Some(x) => x, None => 0 };
    \\    let s: Option<S> = Some(8u32).map(S::from);
    \\    h = h.wrapping_mul(7) ^ match s { Some(S(x)) => x, None => 0 };
    \\    ((h ^ h >> 8 ^ h >> 16) & 255) as i32
    \\}
    },
    .{ .name = "callable", .body =
    \\fn item(x: u32) -> u32 { x ^ 5 }
    \\fn two(x: u32, y: u64) -> u64 { x as u64 ^ y << 3 }
    \\fn seven() -> u32 { 7 }
    \\fn wide(x: u128, y: u8) -> u128 { x ^ (y as u128) << 90 }
    \\struct W(u32);
    \\struct Bump<'a>(&'a mut u32, u32);
    \\impl Drop for Bump<'_> { fn drop(&mut self) { *self.0 = *self.0 * 3 + self.1; } }
    \\fn once<F: FnOnce(u32) -> u32>(f: F) -> u32 { f(9) }
    \\fn many<F: FnMut(u32) -> u32>(mut f: F) -> u32 { f(9) ^ f(4) << 3 }
    \\fn by<F: Fn(u32) -> u32>(f: F) -> u32 { f(9) ^ f(2) << 5 }
    \\fn by2<F: Fn(u32, u64) -> u64>(f: F) -> u64 { f(9, 70) }
    \\fn zero<F: Fn() -> u32>(f: &F) -> u32 { f() }
    \\fn big<F: Fn(u128, u8) -> u128>(f: F) -> u128 { f(1 << 91 | 5, 3) }
    \\fn object(d: &dyn Fn(u32) -> u32) -> u32 { d(8) ^ by(d) << 2 }
    \\fn run() -> i32 {
    \\    let mut h = by(item);
    \\    let mut mix = |x: u32| h = h.wrapping_mul(31) ^ x;
    \\    mix(many(item)); mix(by2(two) as u32); mix(zero(&seven)); mix(by(&item)); mix(once(&item));
    \\    let p = item as fn(u32) -> u32;
    \\    mix(once(p)); mix(by(p)); mix(by(&p)); mix(by2(two as fn(u32, u64) -> u64) as u32);
    \\    let k = 6u32;
    \\    let c = |x: u32| x ^ k;
    \\    mix(by(&c)); mix(once(&c)); mix(many(c)); mix(object(&c)); mix(object(&item)); mix(object(&p));
    \\    let d: &dyn Fn(u32) -> u32 = &item;
    \\    mix(d(3));
    \\    let mut n = 3u32;
    \\    let mut add = |x: u32| { n = n.wrapping_add(x); n };
    \\    mix(many(&mut add));
    \\    let e: &mut dyn FnMut(u32) -> u32 = &mut add;
    \\    mix(e(4)); mix(many(&mut *e));
    \\    mix(n);
    \\    let mut dropped = 1u32;
    \\    { let b = Bump(&mut dropped, 5); mix(once(move |x| x ^ b.1)); }
    \\    { let b = Bump(&mut dropped, 9); let f = move |x: u32| x ^ b.1; mix(object(&f)); }
    \\    mix(dropped);
    \\    mix(match Some(9u32).map(W) { Some(x) => x.0, None => 0 });
    \\    let v = big(wide);
    \\    mix((v >> 90) as u32 ^ v as u32);
    \\    ((h ^ h >> 8 ^ h >> 16) & 255) as i32
    \\}
    },
    .{ .name = "variadic_definition", .body = @embedFile("variadic_definition.rs") },
    .{ .name = "variadic", .body =
    \\use core::ffi::{c_char, c_double, c_int};
    \\unsafe extern "C" {
    \\    fn snprintf(b: *mut c_char, n: usize, f: *const c_char, ...) -> c_int;
    \\    fn sscanf(b: *const c_char, f: *const c_char, ...) -> c_int;
    \\    fn strcmp(a: *const c_char, b: *const c_char) -> c_int;
    \\    fn abs(x: c_int) -> c_int;
    \\}
    \\type Print = unsafe extern "C" fn(*mut c_char, usize, *const c_char, ...) -> c_int;
    \\fn text<const N: usize>(b: &'static [u8; N]) -> *const c_char { b as *const [u8; N] as *const c_char }
    \\fn run() -> i32 {
    \\    let mut a = [0u8; 64];
    \\    let to: *mut c_char = a.as_mut_ptr().cast();
    \\    let print: Print = snprintf;
    \\    let magnitude: unsafe extern "C" fn(c_int) -> c_int = abs;
    \\    let half: c_double = 0.5;
    \\    let (mut x, mut y) = (0i32, 0f64);
    \\    unsafe {
    \\        let n = snprintf(to, 64, text(b"%d %s %.3f %lld %d %d %d %d %.1f\0"), -5, text(b"ab\0"), 2.5, 1i64 << 40, 1, 2, 3, 4, 9.5);
    \\        let first = strcmp(to, text(b"-5 ab 2.500 1099511627776 1 2 3 4 9.5\0")) == 0;
    \\        let m = print(to, 64, text(b"%x-%.1f\0"), 77u32, half);
    \\        let second = strcmp(to, text(b"4d-0.5\0")) == 0;
    \\        let read = sscanf(to, text(b"%x-%lf\0"), &mut x, &mut y);
    \\        (n ^ m << 1 ^ (first as i32) << 5 ^ (second as i32) << 6 ^ magnitude(-x) ^ read << 3 ^ ((y == 0.5) as i32) << 7) & 255
    \\    }
    \\}
    },
    .{ .name = "library_file", .body =
    \\use core::panic::Location;
    \\/// The part below the library's root: rustc names the root by its own installation.
    \\fn below(f: &str) -> u32 {
    \\    let (p, n) = (f.as_ptr(), f.len());
    \\    let (mut i, mut last, mut h) = (0usize, 0u64, 0u32);
    \\    while i < n {
    \\        let c = unsafe { *p.wrapping_add(i) };
    \\        h = h.wrapping_mul(31) ^ c as u32;
    \\        last = last << 8 | c as u64;
    \\        if last == u64::from_be_bytes(*b"library/") { h = 0; }
    \\        i = i.wrapping_add(1);
    \\    }
    \\    h ^ h >> 9 ^ h >> 18
    \\}
    \\#[track_caller] fn seen(_: u32) -> u32 { below(Location::caller().file()) }
    \\fn once<F: FnOnce(u32) -> u32>(f: F) -> u32 { f(9) }
    \\fn run() -> i32 { (once(seen) ^ match Some(9u32).map(seen) { Some(x) => x << 1, None => 0 }) as i32 & 127 }
    },
    .{ .name = "wide_flag", .body =
    \\fn hash(x: u128) -> u32 { (x ^ x >> 64) as u32 ^ (x >> 32 ^ x >> 96) as u32 }
    \\fn both(r: (u128, bool)) -> u32 { hash(r.0) ^ if r.1 { 77 } else { 5 } }
    \\fn twice<F: Fn(u128, u128) -> (u128, bool)>(f: F, x: u128, y: u128) -> (u128, bool) { let (v, c) = f(x, y); let (w, d) = f(v, y); (w, c != d) }
    \\struct Held { small: u8, sum: (u128, bool) }
    \\fn run() -> i32 {
    \\    let big = u128::MAX - 9;
    \\    let mut h = both(twice(u128::overflowing_add, big, 7));
    \\    h = h.wrapping_mul(7) ^ both(twice(u128::overflowing_mul, 1 << 70, 1 << 40));
    \\    h = h.wrapping_mul(7) ^ both(u128::overflowing_sub(3, 4));
    \\    let s = (i128::MIN).overflowing_sub(1);
    \\    h = h.wrapping_mul(7) ^ hash(s.0 as u128) ^ s.1 as u32;
    \\    let mut held = Held { small: 3, sum: big.overflowing_add(12) };
    \\    held.sum.0 ^= 1 << 90;
    \\    h = h.wrapping_mul(7) ^ both(held.sum) ^ held.small as u32;
    \\    h = h.wrapping_mul(7) ^ match big.checked_add(10) { Some(x) => hash(x), None => 9 };
    \\    h = h.wrapping_mul(7) ^ match big.checked_mul(1) { Some(x) => hash(x), None => 9 };
    \\    (h ^ h >> 7 ^ h >> 14 ^ h >> 21) as i32 & 127
    \\}
    },
    .{ .name = "c_literal", .body =
    \\use core::ffi::{CStr, c_char};
    \\unsafe extern "C" { fn strlen(s: *const c_char) -> usize; }
    \\const HELD: &CStr = c"held";
    \\fn at(s: &CStr, i: usize) -> u32 { unsafe { *s.as_ptr().wrapping_add(i) as u8 as u32 } }
    \\fn size(s: &CStr) -> u32 { (s as *const CStr as *const [u8]).len() as u32 }
    \\fn run() -> i32 {
    \\    let short = c"ab\xffd";
    \\    let n = unsafe { strlen(short.as_ptr()) + strlen(c"".as_ptr()) * 3 + strlen(HELD.as_ptr()) } as u32;
    \\    (at(short, 2) ^ at(short, 4) ^ at(HELD, 3) << 1 ^ n << 2 ^ size(short) << 3 ^ size(c"") << 5 ^ size(HELD)) as i32 & 127
    \\}
    },
    .{ .name = "bits", .body =
    \\macro_rules! mix { ($h:ident: $($t:ty),*) => { $({
    \\    let mut x = 1 as $t;
    \\    let mut n = 0u32;
    \\    while n < 40 {
    \\        $h = $h.wrapping_mul(31).wrapping_add(x.count_ones() | x.leading_zeros() << 8 | x.trailing_zeros() << 16);
    \\        $h = $h.wrapping_mul(31) ^ x.swap_bytes() as u32 ^ x.reverse_bits() as u32;
    \\        $h = $h.wrapping_mul(31) ^ x.rotate_left(n) as u32 ^ x.rotate_right(n * 3) as u32;
    \\        $h = $h.wrapping_mul(31) ^ x.saturating_add(x) as u32 ^ (x ^ 77).saturating_sub(x) as u32;
    \\        x = x.wrapping_mul(-59i8 as $t).wrapping_add(7);
    \\        n += 1;
    \\    }
    \\    $h = $h.wrapping_mul(31) ^ (0 as $t).leading_zeros() ^ (0 as $t).trailing_zeros() << 9;
    \\})* } }
    \\const fn hash() -> u32 { let mut h = 7u32; mix!(h: u8, i8, u16, i16, u32, i32, u64, i64, usize, u128, i128); h }
    \\const EVALUATED: u32 = hash();
    \\fn run() -> i32 { let h = hash(); if h != EVALUATED { return 1; } ((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 255) as i32 }
    },
    .{ .name = "pointer_equal", .body =
    \\#[repr(align(4))] struct Four([u8; 8]);
    \\static HELD: Four = Four([1; 8]);
    \\const fn seen(p: *const u8, q: *const u8) -> i32 { match p.guaranteed_eq(q) { Some(true) => 1, Some(false) => 0, None => 2 } }
    \\const fn known() -> i32 {
    \\    let (p, null) = (&raw const HELD as *const u8, core::ptr::null());
    \\    let mut n = p.is_null() as i32 + null.is_null() as i32 * 10;
    \\    n += seen(p, p) * 100 + seen(p, p.wrapping_add(1)) * 200 + seen(p.wrapping_add(8), null) * 400;
    \\    n + seen(p.wrapping_add(12), null) * 1000 + seen(p, 3usize as *const u8) * 4000
    \\}
    \\const KNOWN: i32 = known();
    \\fn run() -> i32 {
    \\    let made = Box::new(5u8);
    \\    // Each answer is known in the running program.
    \\    (KNOWN - 2110) + (known() - 110) + made.as_ref().eq(&4) as i32 + seen(&*made, &*made) * 7
    \\}
    },
    .{ .name = "raw_equal", .body =
    \\use core::intrinsics::raw_eq;
    \\/// Counts the bytes whose change is seen.
    \\const fn seen<const N: usize>() -> i32 {
    \\    let (mut x, y) = ([7u8; N], [7u8; N]);
    \\    let mut n = if unsafe { raw_eq(&x, &y) } { 1 } else { 0 };
    \\    let mut i = 0;
    \\    while i < N {
    \\        unsafe { *x.as_mut_ptr().add(i) = 9; }
    \\        if unsafe { !raw_eq(&x, &y) } { n += 1; }
    \\        unsafe { *x.as_mut_ptr().add(i) = 7; }
    \\        i += 1;
    \\    }
    \\    n
    \\}
    \\const KNOWN: i32 = seen::<0>() + seen::<7>() + seen::<64>() + seen::<77>();
    \\fn run() -> i32 {
    \\    let live = seen::<0>() + seen::<7>() + seen::<64>() + seen::<77>() + seen::<80>();
    \\    let arrays = [1u32, 2, 3] == [1, 2, 3] && [1u64; 3] != [1, 1, 2];
    \\    (live ^ KNOWN << 1 ^ arrays as i32) & 127
    \\}
    },
    .{ .name = "wide_constants", .body =
    \\const WORDS: &[u16] = &[300, 5, 70];
    \\const RAW: *const [u16] = WORDS;
    \\const SHOWN: &dyn Fn(u32) -> u32 = &twice;
    \\fn twice(x: u32) -> u32 { x * 2 + 1 }
    \\fn run() -> i32 {
    \\    let bytes = "wide" as *const str as *const [u8];
    \\    let words = WORDS as *const [u16];
    \\    let thin = WORDS as *const [u16] as *const u16;
    \\    let sum = unsafe { (&*bytes).len() as u32 ^ (*thin) as u32 ^ (*words)[2] as u32 };
    \\    ((sum ^ SHOWN(9) ^ (RAW.len() + size_of_val(WORDS)) as u32) & 127) as i32
    \\}
    },
    .{ .name = "hidden", .body =
    \\trait Weigh { fn weigh(&self) -> u32; }
    \\static mut ENDED: u32 = 0;
    \\struct Held(u32);
    \\impl Weigh for Held { fn weigh(&self) -> u32 { self.0 * 3 } }
    \\impl Drop for Held { fn drop(&mut self) { unsafe { ENDED += self.0; } } }
    \\struct Two<A, B>(A, B);
    \\impl<A: Weigh, B: Weigh> Weigh for Two<A, B> { fn weigh(&self) -> u32 { self.0.weigh() ^ self.1.weigh() << 1 } }
    \\fn held(n: u32) -> impl Weigh { Held(n) }
    \\/// Hides a type that another function hides, beside one of its own parameter.
    \\fn two<T: Weigh>(n: u32, x: T) -> impl Weigh { Two(held(n), x) }
    \\fn steps(n: u32) -> impl Iterator<Item = u32> { (0..n).step_by(2) }
    \\fn pairs(n: u32) -> impl Iterator<Item = (u32, u32)> { steps(n).zip((0..n).skip(1).step_by(2)) }
    \\fn run() -> i32 {
    \\    let mut n = { let x = two(2, two(5, Held(1))); held(4); x.weigh() };
    \\    for (a, b) in pairs(9) { n = n.wrapping_mul(5) ^ a ^ b << 2; }
    \\    ((n ^ n >> 9 ^ unsafe { ENDED } << 1) & 127) as i32
    \\}
    },
    .{ .name = "atomics", .body =
    \\use core::intrinsics::{self as raw, AtomicOrdering as AO};
    \\trait Word: Copy { fn of(n: i32) -> Self; fn bits(self) -> u32; }
    \\macro_rules! words { ($($t:ty),*) => { $(impl Word for $t { fn of(n: i32) -> $t { n as $t } fn bits(self) -> u32 { self as u32 } })* } }
    \\words!(u8, i8, u16, i16, u32, i32, u64, isize);
    \\fn mix<T: Word>(h: &mut u32) {
    \\    let mut x = T::of(100);
    \\    let p = &raw mut x;
    \\    unsafe {
    \\        *h = h.wrapping_mul(31) ^ raw::atomic_xadd::<T, T, { AO::Relaxed }>(p, T::of(90)).bits();
    \\        *h = h.wrapping_mul(31) ^ raw::atomic_xsub::<T, T, { AO::Acquire }>(p, T::of(7)).bits();
    \\        *h = h.wrapping_mul(31) ^ raw::atomic_xor::<T, T, { AO::Release }>(p, T::of(93)).bits();
    \\        *h = h.wrapping_mul(31) ^ raw::atomic_or::<T, T, { AO::AcqRel }>(p, T::of(8)).bits();
    \\        *h = h.wrapping_mul(31) ^ raw::atomic_and::<T, T, { AO::SeqCst }>(p, T::of(125)).bits();
    \\        *h = h.wrapping_mul(31) ^ raw::atomic_nand::<T, T, { AO::SeqCst }>(p, T::of(27)).bits();
    \\        *h = h.wrapping_mul(31) ^ raw::atomic_load::<T, { AO::SeqCst }, false>(p).bits();
    \\        raw::atomic_store::<T, { AO::Release }, false>(p, T::of(33));
    \\        let (old, hit) = raw::atomic_cxchg::<T, { AO::SeqCst }, { AO::Relaxed }>(p, T::of(33), T::of(34));
    \\        *h = h.wrapping_mul(31) ^ old.bits() ^ (hit as u32) << 9;
    \\        let (old, hit) = raw::atomic_cxchg::<T, { AO::AcqRel }, { AO::Acquire }>(p, T::of(33), T::of(35));
    \\        *h = h.wrapping_mul(31) ^ old.bits() ^ (hit as u32) << 9;
    \\        while !raw::atomic_cxchgweak::<T, { AO::Relaxed }, { AO::Relaxed }>(p, T::of(34), T::of(-36)).1 {}
    \\        *h = h.wrapping_mul(31) ^ raw::atomic_xchg::<T, { AO::SeqCst }>(p, T::of(37)).bits();
    \\    }
    \\    *h = h.wrapping_mul(31) ^ x.bits();
    \\}
    \\fn run() -> i32 {
    \\    let mut h = 7u32;
    \\    mix::<u8>(&mut h); mix::<i8>(&mut h);
    \\    mix::<u16>(&mut h); mix::<i16>(&mut h);
    \\    mix::<u32>(&mut h); mix::<i32>(&mut h);
    \\    mix::<u64>(&mut h); mix::<isize>(&mut h);
    \\    let (mut small, mut wide) = (-3i8, 250u8);
    \\    unsafe {
    \\        raw::atomic_max::<i8, { AO::Relaxed }>(&raw mut small, -2); raw::atomic_min::<i8, { AO::AcqRel }>(&raw mut small, 4);
    \\        raw::atomic_umin::<u8, { AO::Relaxed }>(&raw mut wide, 240); raw::atomic_umax::<u8, { AO::SeqCst }>(&raw mut wide, 9);
    \\    }
    \\    h = h.wrapping_mul(31) ^ small as u32 ^ (wide as u32) << 8;
    \\    let row = [3u32, 5, 9];
    \\    let mut at = &raw const row as *const u32;
    \\    unsafe {
    \\        raw::atomic_xadd::<*const u32, usize, { AO::AcqRel }>(&raw mut at, 8);
    \\        h = h.wrapping_mul(31) ^ *raw::atomic_load::<*const u32, { AO::Acquire }, false>(&raw const at);
    \\        let (old, hit) = raw::atomic_cxchg::<*const u32, { AO::AcqRel }, { AO::Acquire }>(&raw mut at, at, &raw const row as *const u32);
    \\        h = h.wrapping_mul(31) ^ *old ^ *at << 8 ^ (hit as u32) << 16;
    \\        raw::atomic_fence::<{ AO::SeqCst }>();
    \\        raw::atomic_singlethreadfence::<{ AO::Acquire }>();
    \\    }
    \\    ((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 255) as i32
    \\}
    },
    .{ .name = "supertraits", .body =
    \\trait Root { fn root(&self) -> i32; fn twice(&self) -> i32 { self.root() * 2 } }
    \\trait Left: Root { fn left(&self) -> i32 { self.root() + 1 } }
    \\trait Pick<T> { fn pick(&self, x: T) -> T; }
    \\trait Leaf: Left + Pick<u8> + Pick<i32> + Root { fn leaf(&self) -> i32; }
    \\impl Root for i32 { fn root(&self) -> i32 { *self } }
    \\impl Left for i32 {}
    \\impl Pick<u8> for i32 { fn pick(&self, x: u8) -> u8 { x ^ *self as u8 } }
    \\impl Pick<i32> for i32 { fn pick(&self, x: i32) -> i32 { x - *self } }
    \\impl Leaf for i32 { fn leaf(&self) -> i32 { *self ^ 21 } }
    \\impl Root for u8 { fn root(&self) -> i32 { 7 } fn twice(&self) -> i32 { *self as i32 } }
    \\impl Left for u8 { fn left(&self) -> i32 { 3 } }
    \\impl Pick<u8> for u8 { fn pick(&self, x: u8) -> u8 { x & *self } }
    \\impl Pick<i32> for u8 { fn pick(&self, x: i32) -> i32 { x | *self as i32 } }
    \\impl Leaf for u8 { fn leaf(&self) -> i32 { 11 } }
    \\fn sum(x: &dyn Leaf) -> i32 { x.root() + x.twice() * 3 + x.left() * 5 + x.leaf() * 7 + Pick::<u8>::pick(x, 90) as i32 * 9 + Pick::<i32>::pick(x, 60) * 11 }
    \\fn run() -> i32 { (sum(&9i32) * 13 + sum(&6u8)) & 255 }
    },
    .{ .name = "object_casts", .body =
    \\trait First { fn one(&self) -> i32; fn two(&self) -> i32; }
    \\trait Second: First { fn three(&self) -> i32; }
    \\impl First for u8 { fn one(&self) -> i32 { *self as i32 } fn two(&self) -> i32 { *self as i32 * 3 } }
    \\impl First for u16 { fn one(&self) -> i32 { 1 } fn two(&self) -> i32 { 2 } }
    \\impl Second for u8 { fn three(&self) -> i32 { *self as i32 * 7 } }
    \\fn plain(x: &(dyn First + Send + Sync)) -> &dyn First { x }
    \\fn up(x: &dyn Second) -> &dyn First { x }
    \\const SIZE: usize = { let x: &(dyn First + Send) = &5u16; let p = x as *const (dyn First + Send) as *const dyn First; let y: &dyn First = x; unsafe { size_of_val(&*p) + align_of_val(y) } };
    \\fn run() -> i32 {
    \\    let mut n = 6u8;
    \\    let near = plain(&9u8);
    \\    let raw = &mut n as *mut u8 as *mut (dyn First + Send) as *const (dyn First + Send) as *const dyn First;
    \\    let far = up(&4u8);
    \\    near.one() ^ unsafe { (*raw).two() * 2 } ^ (far.two() * 5) ^ SIZE as i32
    \\}
    },
    .{ .name = "upcasts", .body =
    \\trait Root { fn root(&self) -> i32; }
    \\trait Left: Root { fn left(&self) -> i32; }
    \\trait Pick<T> { fn pick(&self, x: T) -> T; }
    \\trait Right: Root + Pick<i32> { fn right(&self) -> i32; }
    \\trait Leaf: Left + Right { fn leaf(&self) -> i32; }
    \\trait Marked: Send + Leaf {}
    \\struct Item(i32, u64);
    \\impl Root for Item { fn root(&self) -> i32 { self.0 } }
    \\impl Left for Item { fn left(&self) -> i32 { self.0 ^ 3 } }
    \\impl Pick<i32> for Item { fn pick(&self, x: i32) -> i32 { x ^ self.0 << 1 } }
    \\impl Right for Item { fn right(&self) -> i32 { self.0 ^ 5 } }
    \\impl Leaf for Item { fn leaf(&self) -> i32 { self.0 ^ 9 } }
    \\impl Marked for Item {}
    \\impl Drop for Item { fn drop(&mut self) { unsafe { DROPPED = DROPPED * 5 + self.0 } } }
    \\static mut DROPPED: i32 = 0;
    \\fn root(x: &dyn Root) -> i32 { x.root() + size_of_val(x) as i32 }
    \\fn pick(x: &dyn Pick<i32>) -> i32 { x.pick(33) + align_of_val(x) as i32 }
    \\fn right(x: &dyn Right) -> i32 { x.right() * 3 + root(x) * 5 + pick(x) * 7 }
    \\fn left(x: &(dyn Left + Sync)) -> i32 { x.left() * 11 + root(x) * 13 }
    \\fn end(x: *mut dyn Right) { unsafe { core::ptr::drop_in_place(x as *mut dyn Pick<i32>) } }
    \\fn run() -> i32 {
    \\    let mut item = core::mem::ManuallyDrop::new(Item(6, 1));
    \\    let x: &(dyn Marked + Sync) = &*item;
    \\    let mut h = right(x) * 17 + x.leaf();
    \\    h = h * 3 + right(x as &dyn Leaf) + pick(x) + root(x);
    \\    let y: &(dyn Left + Sync) = &*item;
    \\    h = h * 3 + left(y);
    \\    let z: &mut dyn Marked = &mut *item;
    \\    end(z);
    \\    (h ^ unsafe { DROPPED }) & 255
    \\}
    },
    .{ .name = "boxed_calls", .body =
    \\struct Loud<'a>(&'a core::cell::Cell<u32>, u32);
    \\impl Drop for Loud<'_> { fn drop(&mut self) { self.0.set(self.0.get().wrapping_mul(31) ^ self.1); } }
    \\struct Wide([u64; 5], u8);
    \\fn twice(x: u32) -> u32 { x.wrapping_mul(2) }
    \\fn once(f: Box<dyn FnOnce(u32) -> u32 + '_>, x: u32) -> u32 { f(x) }
    \\fn many(f: &dyn Fn(u32) -> u32, x: u32) -> u32 { f(f(x)) }
    \\fn change(mut f: Box<dyn FnMut(u32) + '_>) { f(3); f(4); (*f)(5); }
    \\fn wide(f: Box<dyn FnOnce(Wide, u8) -> Wide>) -> u64 { let w = f(Wide([1, 2, 3, 4, 5], 6), 7); w.0[0] ^ w.0[4] << 8 ^ (w.1 as u64) << 16 }
    \\fn run() -> i32 {
    \\    let log = core::cell::Cell::new(7u32);
    \\    let mut h = 0u32;
    \\    let loud = Loud(&log, 5);
    \\    // The call consumes what the closure owns and frees the box.
    \\    h = h.wrapping_mul(31) ^ once(Box::new(move |x| { let l = loud; x ^ l.1 << 4 }), 9);
    \\    h = h.wrapping_mul(31) ^ log.get();
    \\    { let kept = Loud(&log, 11); let _f: Box<dyn FnOnce(u32) -> u32 + '_> = Box::new(move |x| x ^ kept.1); }
    \\    h = h.wrapping_mul(31) ^ log.get();
    \\    // Without captures, the box owns no memory.
    \\    h = h.wrapping_mul(31) ^ once(Box::new(|x| x.wrapping_add(40)), 1) ^ once(Box::new(twice), 21) << 3;
    \\    let k = 6; let boxed: Box<dyn Fn(u32) -> u32 + '_> = Box::new(|x| x ^ k << 5);
    \\    h = h.wrapping_mul(31) ^ many(&*boxed, 2) ^ many(&twice, 3) ^ boxed(1);
    \\    let mut sum = 1u32; change(Box::new(|x| sum = sum.wrapping_mul(7) ^ x));
    \\    h = h.wrapping_mul(31) ^ sum;
    \\    let seed = [9u64, 8]; h = h.wrapping_mul(31) ^ wide(Box::new(move |mut w, b| { w.0[4] ^= seed[0] ^ b as u64; w.1 = b; w })) as u32;
    \\    let unit: Box<dyn FnOnce()> = Box::new(|| ()); unit();
    \\    let row: [Box<dyn FnOnce(u32) -> u32>; 2] = [Box::new(|x| x ^ 3), Box::new(move |x| x ^ h)];
    \\    let mut out = 5; for f in row { out = f(out); }
    \\    ((out ^ out >> 8 ^ out >> 16 ^ out >> 24) & 255) as i32
    \\}
    },
    .{ .name = "carriers", .body =
    \\// The pointer types differ, and Rust promises that each pair is called alike.
    \\#[repr(transparent)] #[derive(Clone, Copy)] struct In<T>(T);
    \\#[repr(transparent)] #[derive(Clone, Copy)] struct Out<T>((), In<In<T>>);
    \\#[repr(u32)] #[derive(Clone, Copy)] enum Kind { One = 1, Many = 0x90000000 }
    \\fn new<T>(x: T) -> Out<T> { Out((), In(In(x))) }
    \\fn small(a: Out<i8>, b: Out<i32>, c: Out<bool>) -> Out<i8> { new(a.1.0.0 ^ b.1.0.0 as i8 ^ c.1.0.0 as i8) }
    \\fn float(a: Out<f32>, b: Out<f64>) -> Out<f64> { new(a.1.0.0 as f64 * b.1.0.0) }
    \\fn text(a: Out<&'static str>, b: Out<u128>) -> Out<&'static str> { new(&a.1.0.0[b.1.0.0 as usize..]) }
    \\fn wide(a: Out<u128>) -> Out<u128> { new(a.1.0.0 >> 60) }
    \\fn boxed(a: Option<Box<u32>>, b: Option<core::ptr::NonNull<u32>>) -> Option<Box<u32>> { a.map(|x| Box::new(*x ^ unsafe { *b.unwrap().as_ptr() })) }
    \\fn count(a: Option<core::num::NonZeroI32>, b: Out<Option<core::num::NonZeroI32>>) -> Option<core::num::NonZeroI32> { if a.is_none() { b.1.0.0 } else { a } }
    \\fn kind(a: Out<Kind>) -> Out<Kind> { new(if a.1.0.0 as u32 == 1 { Kind::Many } else { Kind::One }) }
    \\fn maybe(a: core::mem::MaybeUninit<Out<bool>>, b: core::mem::MaybeUninit<In<u16>>) -> core::mem::MaybeUninit<In<u16>> { if unsafe { a.assume_init() }.1.0.0 { b } else { core::mem::MaybeUninit::new(In(3)) } }
    \\fn row(a: Out<(u32, bool)>, b: core::mem::MaybeUninit<Out<(u8, u64)>>) -> Out<(u32, bool)> { let b = unsafe { b.assume_init() }.1.0.0; new((a.1.0.0.0 ^ b.0 as u32 ^ b.1 as u32, !a.1.0.0.1)) }
    \\extern "C" fn far(a: Out<usize>, b: Option<Box<u32>>, _: usize, _: usize, _: usize, _: usize, _: usize, _: usize, c: u8, d: Out<core::ptr::NonNull<u32>>) -> Out<usize> { new(a.1.0.0 ^ b.map_or(0, |x| *x as usize) ^ c as usize ^ unsafe { *d.1.0.0.as_ptr() } as usize) }
    \\fn run() -> i32 {
    \\    use core::mem::transmute;
    \\    let mut h = 0u32;
    \\    let s: fn(i8, i32, bool) -> i8 = unsafe { transmute(small as fn(Out<i8>, Out<i32>, Out<bool>) -> Out<i8>) };
    \\    h = h.wrapping_mul(31) ^ s(-5, 300, true) as i32 as u32 ^ small(new(100), new(-7), new(false)).1.0.0 as u32;
    \\    let f: fn(f32, f64) -> f64 = unsafe { transmute(float as fn(Out<f32>, Out<f64>) -> Out<f64>) };
    \\    h = h.wrapping_mul(31) ^ f(1.5, -8.0) as i32 as u32;
    \\    let t: fn(&'static str, u128) -> &'static str = unsafe { transmute(text as fn(Out<&'static str>, Out<u128>) -> Out<&'static str>) };
    \\    h = h.wrapping_mul(31) ^ t("carrier", 4).len() as u32 ^ (t("carrier", 5).as_bytes()[0] as u32) << 8;
    \\    let w: fn(u128) -> u128 = unsafe { transmute(wide as fn(Out<u128>) -> Out<u128>) };
    \\    h = h.wrapping_mul(31) ^ w(0x123456789 << 64) as u32;
    \\    let mut cell = 77u32;
    \\    let b: fn(Option<Box<u32>>, *mut u32) -> *mut u32 = unsafe { transmute(boxed as fn(Option<Box<u32>>, Option<core::ptr::NonNull<u32>>) -> Option<Box<u32>>) };
    \\    let p = b(Some(Box::new(5)), &mut cell);
    \\    h = h.wrapping_mul(31) ^ *unsafe { Box::from_raw(p) } ^ b(None, core::ptr::null_mut()).is_null() as u32;
    \\    let c: fn(i32, i32) -> i32 = unsafe { transmute(count as fn(Option<core::num::NonZeroI32>, Out<Option<core::num::NonZeroI32>>) -> Option<core::num::NonZeroI32>) };
    \\    h = h.wrapping_mul(31) ^ (c(0, -9) as i64 >> 1) as u32 ^ c(6, 0) as u32 ^ c(0, 0) as u32;
    \\    let k: fn(Kind) -> Kind = unsafe { transmute(kind as fn(Out<Kind>) -> Out<Kind>) };
    \\    h = h.wrapping_mul(31) ^ k(Kind::One) as u32 ^ k(Kind::Many) as u32;
    \\    let m: fn(bool, u16) -> u16 = unsafe { transmute(maybe as fn(core::mem::MaybeUninit<Out<bool>>, core::mem::MaybeUninit<In<u16>>) -> core::mem::MaybeUninit<In<u16>>) };
    \\    h = h.wrapping_mul(31) ^ m(true, 65000) as u32 ^ m(false, 1) as u32;
    \\    let r: fn((u32, bool), (u8, u64)) -> (u32, bool) = unsafe { transmute(row as fn(Out<(u32, bool)>, core::mem::MaybeUninit<Out<(u8, u64)>>) -> Out<(u32, bool)>) };
    \\    let (r0, r1) = r((70000, false), (9, 1 << 20)); h = h.wrapping_mul(31) ^ r0 ^ (r1 as u32) << 30;
    \\    let g: extern "C" fn(usize, *mut u32, usize, usize, usize, usize, usize, usize, u8, *mut u32) -> usize = unsafe { transmute(far as extern "C" fn(Out<usize>, Option<Box<u32>>, usize, usize, usize, usize, usize, usize, u8, Out<core::ptr::NonNull<u32>>) -> Out<usize>) };
    \\    h = h.wrapping_mul(31) ^ g(1 << 20, Box::into_raw(Box::new(900)), 0, 0, 0, 0, 0, 0, 3, &mut cell) as u32;
    \\    ((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 255) as i32
    \\}
    },
    .{ .name = "c_enums", .body =
    \\#[repr(i32)] #[derive(Clone, Copy)] enum Order { Less = -1, Same, More }
    \\#[repr(u8)] #[derive(Clone, Copy)] enum Small { Low = 3, High = 250 }
    \\#[repr(i8)] #[derive(Clone, Copy)] enum Signed { Down = -7, Up = 7 }
    \\type Compare = extern "C" fn(*const i32, *const i32) -> Order;
    \\unsafe extern "C" { fn qsort(base: *mut i32, count: usize, size: usize, by: Option<Compare>); }
    \\extern "C" fn down(a: *const i32, b: *const i32) -> Order {
    \\    let (a, b) = unsafe { (*a, *b) };
    \\    if a > b { Order::Less } else if a == b { Order::Same } else { Order::More }
    \\}
    \\type Many = extern "C" fn(i64, i64, i64, i64, i64, i64, i64, Small, Signed, Small, Order, Option<&i32>, Signed) -> Signed;
    \\extern "C" fn many(a: i64, _: i64, _: i64, _: i64, _: i64, _: i64, _: i64, h: Small, i: Signed, j: Small, k: Order, l: Option<&i32>, m: Signed) -> Signed {
    \\    let n = a ^ h as i64 ^ (i as i64) << 3 ^ (j as i64) << 5 ^ (k as i64) << 7 ^ *l.unwrap_or(&9) as i64 ^ (m as i64) << 11;
    \\    if n == 9827 { Signed::Down } else { Signed::Up }
    \\}
    \\type Plain = extern "C" fn(i64, i64, i64, i64, i64, i64, i64, u8, i8, u8, i32, *const i32, i8) -> i8;
    \\fn run() -> i32 {
    \\    let mut row = [4, 9, -3, 9, 1];
    \\    unsafe { qsort(&raw mut row as *mut i32, 5, 4, Some(down)) };
    \\    let [p, q, r, s, t] = row;
    \\    let h = p ^ q << 1 ^ r << 2 ^ s << 3 ^ t << 4;
    \\    let x = 400;
    \\    let f: Many = many;
    \\    let g: Plain = unsafe { core::mem::transmute(f) };
    \\    let a = f(1, 2, 3, 4, 5, 6, 7, Small::High, Signed::Down, Small::High, Order::Less, Some(&x), Signed::Up);
    \\    let b = g(1, 2, 3, 4, 5, 6, 7, 3, 7, 250, -1, core::ptr::null(), -7);
    \\    (h ^ (a as i32) << 3 ^ b as i32) & 127
    \\}
    },
    // The library's personality reads our tables, the system's unwinder walks our frames.
    .{ .name = "wide_floats", .body =
    \\extern "C" fn pass(a: f128, b: f64, c: f128) -> f128 { a - c * b as f128 }
    \\fn mix(h: u64, x: u64) -> u64 { (h ^ x).wrapping_mul(0x100000001b3) }
    \\fn quad(mut h: u64, a: f128, b: f128) -> u64 {
    \\    for x in [a + b, a - b, a * b, a / b, a % b, -a, pass(a, 0.75, b)] { let n = x.to_bits(); h = mix(mix(h, n as u64), (n >> 64) as u64); }
    \\    h = mix(h, (a < b) as u64 | ((a == b) as u64) << 1 | ((a >= b) as u64) << 2 | ((a != a) as u64) << 3);
    \\    mix(mix(mix(h, a as i32 as u64), a as u64), (a as f64).to_bits() ^ (b as f32).to_bits() as u64)
    \\}
    \\fn half(mut h: u64, a: f16, b: f16) -> u64 {
    \\    for x in [a + b, a - b, a * b, a / b, a % b, -a] { h = mix(h, x.to_bits() as u64); }
    \\    h = mix(h, (a < b) as u64 | ((a == b) as u64) << 1 | ((a > b) as u64) << 2);
    \\    mix(mix(mix(h, a as i32 as u64), a as u8 as u64), (a as f64).to_bits() ^ (b as f128).to_bits() as u64)
    \\}
    \\fn run() -> i32 {
    \\    let mut h = 7;
    \\    for i in 1..9i32 {
    \\        let x = i as f128 * 1.375e9 - 3.0e9; let y = (i * 7 - 20) as f128 / 3.0;
    \\        h = quad(h, x, y);
    \\        h = half(h, i as f16 * 12.5 - 40.0, y as f16);
    \\        h = mix(h, ((u64::MAX - i as u64) as f128).to_bits() as u64);
    \\    }
    \\    ((h ^ h >> 32 ^ h >> 48) & 255) as i32
    \\}
    },
};
