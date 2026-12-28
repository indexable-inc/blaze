const std = @import("std");
const rust = @import("../mod.zig");
const audit = @import("../flow/drops/audit.zig");
const mono = rust.mono;
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;

const linear_drop = "linear_drop";
const unhandled = "unhandled";
const conflict = "conflict";
const dangling = "dangling";
const linear_context = "linear_context";
const lifetime = "lifetime";
const accepted = "accepted";

const header = mono.reduced[0..mem.indexOf(u8, mono.reduced, "pub const fn identity").?] ++
    \\#[lang="drop"] trait D { fn drop(&mut self); } #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
    \\#[lang="manually_drop"] struct Keep<T> { value: T }
    \\#[lang="phantom_data"] struct Owns<T>;
    \\enum Option<T> { #[lang="None"] None, #[lang="Some"] Some(T) }
    \\enum Result<T, E> { #[lang="Ok"] Ok(T), #[lang="Err"] Err(E) }
    \\use Option::{None, Some}; use Result::{Ok, Err};
    \\#[blaze::linear] struct Token(i32);
    \\#[blaze::linear] struct Guard(i32);
    \\impl D for Guard { fn drop(&mut self) {} }
    \\#[blaze::must_handle] enum E { Lost, Busy(i32) }
    \\struct Wrap { t: Token, n: i32 }
    \\struct Pair { a: Token, b: Token }
    \\#[blaze::consumes] fn consume(_t: Token) {}
    \\#[blaze::consumes] fn close(_t: Guard) {}
    \\fn open() -> Token { Token(1) }
    \\fn end(t: Token) -> i32 { let Token(n) = t; n }
    \\fn fails(b: bool) -> Result<(), E> { if b { Ok(()) } else { Err(E::Busy(2)) } }
    \\fn drop<T>(_x: T) {}
    \\
;
const entry = "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 ";

const either = "enum B { P(Token, bool), Q(Token, bool) } ";

/// Null accepts every instance. A name is the one fault or error reported.
const Case = struct { ?[]const u8, []const u8, []const u8 };
const cases = [_]Case{
    .{ null, "", "let t = Token(1); consume(t); 0" },
    .{ null, "fn pass(t: Token)->Token { t }", "consume(pass(Token(2))); 0" },
    .{
        null,
        "fn choose(t: Token, b: bool) { if b { consume(t); } else { consume(t); } }",
        "choose(Token(3), true); 0",
    },
    .{ linear_drop, "", "let _t = Token(1); 0" },
    .{ linear_drop, "", "let _ = open(); 0" },
    .{ linear_drop, "fn choose(t: Token, b: bool) { if b { consume(t); } }", "choose(Token(3), true); 0" },
    .{ linear_drop, "", "let mut t = Token(1); t = Token(2); consume(t); 0" },
    .{ null, "", "let mut t = Token(1); consume(t); t = Token(2); consume(t); 0" },
    .{ linear_drop, "", "let t = Token(1); let mut i = 0; loop { if i == 3 { return 0; } i += 1; }" },
    // Destructuring ends the value; only `..` leaves something unsaid.
    .{ null, "", "end(open())" },
    .{ null, "", "let Wrap { t, n } = Wrap { t: open(), n: 2 }; consume(t); n" },
    .{ linear_drop, "", "let Wrap { n, .. } = Wrap { t: open(), n: 2 }; n" },
    .{ linear_drop, "", "let Wrap { t: _, n } = Wrap { t: open(), n: 2 }; n" },
    // Held in structs, tuples and arrays, and moved out in parts.
    .{ linear_drop, "", "let _w = Wrap { t: open(), n: 2 }; 0" },
    .{ null, "", "let w = Wrap { t: open(), n: 2 }; consume(w.t); w.n" },
    .{ linear_drop, "", "let p = Pair { a: open(), b: open() }; consume(p.a); 0" },
    .{ null, "", "let p = Pair { a: open(), b: open() }; consume(p.a); consume(p.b); 0" },
    .{ linear_drop, "", "let p = (open(), 3); p.1" },
    .{ null, "", "let p = (open(), 3); consume(p.0); p.1" },
    .{ linear_drop, "", "let _a = [open()]; 0" },
    // The variant decides what is owed.
    .{ null, "", "match Some(open()) { Some(t) => consume(t), None => {} } 0" },
    .{ linear_drop, "", "match Some(open()) { Some(_) => {}, None => {} } 0" },
    .{ linear_drop, "", "if let None = Some(open()) { 1 } else { 0 }" },
    .{ null, "fn maybe(o: Option<Token>)->i32 { if let Some(t) = o { end(t) } else { 0 } }", "maybe(Some(open()))" },
    .{ null, "", "let _n: Option<Token> = None; 0" },
    .{ null, "", "let mut o: Option<Token> = None; o = Some(open()); match o { Some(t) => end(t), None => 0 }" },
    // So does each side of a `|`, also when a part next to the value has a test of its own.
    .{
        null,
        either ++ "fn f(b: B)->i32 { match b { B::P(t, true) | B::Q(t, _) => end(t), B::P(t, _) => 9 + end(t) } }",
        "f(B::P(open(), false)) + f(B::P(open(), true)) + f(B::Q(open(), false))",
    },
    .{
        linear_drop,
        either ++ "fn f(b: B)->i32 { if let B::P(t, true) | B::Q(t, _) = b { end(t) } else { 0 } }",
        "f(B::Q(open(), false))",
    },
    .{
        null,
        either ++
            "fn f(b: B, c: bool)->i32 { match (b, c) { (B::P(t, true) | B::Q(t, _), true) => end(t), (B::P(t, _) | B::Q(t, _), _) => end(t) } }",
        "f(B::P(open(), true), false)",
    },
    .{
        null,
        either ++
            "fn f(x: (B, B))->i32 { match x { (B::P(a, _) | B::Q(a, _), B::P(b, _) | B::Q(b, _)) => end(a) + end(b) } }",
        "f((B::P(open(), true), B::Q(open(), true)))",
    },
    .{
        linear_drop,
        either ++ "fn f(b: B)->i32 { match b { B::P(t, true) | B::Q(t, _) => end(t), B::P(_, _) => 0 } }",
        "f(B::P(open(), false))",
    },
    // More ways than get a block of their own, with a value to end and without one.
    .{
        null,
        either ++
            "type Four = (B, B, B, B); fn f(x: Four)->i32 { match x { (B::P(a, _) | B::Q(a, _), B::P(b, _) | B::Q(b, _), B::P(c, _) | B::Q(c, _), B::P(d, _) | B::Q(d, _)) => end(a) + end(b) + end(c) + end(d) } }",
        "f((B::P(open(), true), B::Q(open(), true), B::P(open(), true), B::Q(open(), true)))",
    },
    .{
        null,
        "enum N { A(i32), B(i32), C(i32), D(i32), E(i32), F(i32), G(i32), H(i32), I(i32), J } fn f(n: &N)->i32 { if let N::A(x) | N::B(x) | N::C(x) | N::D(x) | N::E(x) | N::F(x) | N::G(x) | N::H(x) | N::I(x) = n { *x } else { 1 } }",
        "f(&N::I(0)) + f(&N::A(0))",
    },
    // Errors are matched by variant, passed up, or refused.
    .{ null, "", "match fails(true) { Ok(_) => 1, Err(E::Lost) => 0, Err(E::Busy(n)) => n }" },
    .{ null, "", "match fails(true) { Ok(_) => 1, Err(E::Lost | E::Busy(_)) => 0 }" },
    .{ null, "", "match fails(true) { Ok(_) | Err(E::Busy(_)) => 1, Err(E::Lost) => 0 }" },
    .{ null, "", "match fails(true) { Err(E::Lost) | Err(E::Busy(_)) => 1, Ok(_) => 0 }" },
    .{ unhandled, "", "match fails(true) { Ok(_) => 1, Err(_) => 0 }" },
    .{ unhandled, "", "match fails(true) { Ok(_) => 1, Err(E::Lost) => 0, Err(_) => 1 }" },
    .{ unhandled, "", "match fails(true) { Ok(_) => 1, Err(E::Lost) | Err(_) => 1 }" },
    .{ unhandled, "", "let _ = fails(true); 0" },
    .{ unhandled, "", "fails(true); 0" },
    .{
        null,
        "fn up(b: bool)->Result<(), E> { match fails(b) { Ok(_) => {}, Err(e) => return Err(e) } Ok(()) }",
        "match up(true) { Ok(_) => 1, Err(E::Lost | E::Busy(_)) => 0 }",
    },
    // An error exit may end a value whose author wrote a destructor, no other.
    .{
        null,
        "fn f(b: bool)->Result<(), i32> { let g = Guard(1); if b { return Err(1); } close(g); Ok(()) }",
        "match f(true) { Ok(_) => 1, Err(n) => n }",
    },
    .{
        linear_drop,
        "fn f(b: bool)->Result<(), i32> { let g = Guard(1); if b { return Ok(()); } close(g); Ok(()) }",
        "match f(true) { Ok(_) => 1, Err(n) => n }",
    },
    .{
        linear_drop,
        "fn f(b: bool)->Result<(), i32> { let g = Token(1); if b { return Err(1); } consume(g); Ok(()) }",
        "match f(true) { Ok(_) => 1, Err(n) => n }",
    },
    // A place that does not own its contents would lose the value.
    .{ linear_drop, "", "let _k = Keep { value: open() }; 0" },
    .{ "linear_overwrite", "fn set(p: &mut Token) { *p = Token(2); }", "let mut t = open(); set(&mut t); end(t)" },
    .{ null, "fn peek(p: &Token)->i32 { p.0 }", "let t = open(); let n = peek(&t); consume(t); n" },
    .{ linear_drop, "struct V<T> { p: *const T, o: Owns<T> } fn ends(v: V<Token>)->i32 { 0 }", "0" },
    // A closure body is its own flow.
    .{ linear_drop, "", "let _f = |x: i32| { let _t = Token(x); 0 }; 0" },
    .{ null, "", "let _f = |x: i32| { consume(Token(x)); 0 }; 0" },
    .{ "LinearCopy", "#[blaze::linear] struct Bad(i32); impl Duplicable for Bad {}", "let _b = Bad(1); 0" },
};

/// Each instance is judged with its own types, so generics need no mark.
const instances = [_]Case{
    .{ null, "", "drop(1); 0" },
    // Only substitution reveals the exclusive borrow at the end of f.
    .{
        conflict,
        contexts ++ "fn f<T>(h: &mut Heap, value: T) -> &i32 { &h.0 }",
        "let mut h = Heap(0); *f(&mut h, Buf(1))",
    },
    // Both bounds are about `Hd` here, with a lifetime each.
    .{
        null,
        contexts ++
            alike ++
            "fn f<B: Al, V: Al>(b: &B, v: &V) -> i32 { let e = Er::new(b); let h = e.lend(); let _t = Txt(1); may(); 1 }",
        "let x = 1; f(&Hd(&x), &Hd(&x))",
    },
    .{
        conflict,
        contexts ++
            alike ++
            "fn f<'r, T, B: Al, V: Al>(h: &'r mut Heap, value: T, b: &B, v: &V) -> &'r i32 { let _e = Er::new(b); &h.0 }",
        "let x = 1; let mut h = Heap(0); *f(&mut h, Buf(1), &Hd(&x), &Hd(&x))",
    },
    // What ends the value is a local `Hd`, and the bound of `B` is about one that the caller has.
    .{ null, contexts ++ alike ++ "impl<'a> Long for Hd<'a> {}" ++ ends, "f(Both(Hd(&1), 2), Slow(1))" },
    .{ dangling, contexts ++ alike ++ "impl Long for Hd<'static> {}" ++ ends, "f(Both(Hd(&1), 2), Slow(1))" },
    // The impl makes the local lifetime the caller's.
    .{
        dangling,
        contexts ++
            alike ++
            pairs ++
            "impl<'a> Long for Two<'a, 'a> {}" ++
            mixed ++
            "let k = Two(tie(&n), r); let _v = value; 2 }",
        "let x = 1; f(Both(Two(tie(&x), tie(&x)), 2), tie(&x), Slow(1))",
    },
    .{
        null,
        contexts ++
            alike ++
            pairs ++
            "impl<'a, 'b> Long for Two<'a, 'b> {}" ++
            mixed ++
            "let k = Two(tie(&n), r); let _v = value; 2 }",
        "let x = 1; f(Both(Two(tie(&x), tie(&x)), 2), tie(&x), Slow(1))",
    },
    // Here the local one would have to outlive the caller's.
    .{
        dangling,
        contexts ++
            alike ++
            pairs ++
            "impl<'a: 'b, 'b> Long for Two<'a, 'b> {}" ++
            mixed ++
            "let k = Two(tie(&n), r); let _v = value; 2 }",
        "let x = 1; f(Both(Two(tie(&x), tie(&x)), 2), tie(&x), Slow(1))",
    },
    // A loss: this one is right. The impl has a condition, so only the bound of `B` is asked, and it is about the
    // caller's lifetimes.
    .{
        dangling,
        contexts ++
            alike ++
            pairs ++
            "impl<'a: 'b, 'b> Long for Two<'a, 'b> {}" ++
            mixed ++
            "let k = Two(r, tie(&n)); let _v = value; 2 }",
        "let x = 1; f(Both(Two(tie(&x), tie(&x)), 2), tie(&x), Slow(1))",
    },
    // The instance knows the value of `impl Walk`, and the signature of `walk` does not say which lifetimes are in it.
    .{
        null,
        contexts ++
            walks ++
            "fn keys<A>(t: &Table<A>, h: &mut Heap) -> i32 { let mut w = t.walk(); let mut e = Bag(0, w.step()); e.1 = w.step(); e.end(h); 1 }",
        "let mut h = Heap(0); keys(&Table(2, 3), &mut h)",
    },
    // The loan behind that value is still there when the argument ends.
    .{
        null,
        contexts ++ walks ++ "fn f<T>(h: &mut Heap, value: T) -> &i32 { let mut w = h.walk(); w.step() }",
        "let mut h = Heap(0); *f(&mut h, 1)",
    },
    // The function around the closure proved `&'a &'b i32` well formed for it, and the impl of `Show` asks that.
    .{ null, contexts ++ calls ++ "fn go<T: Show>(x: T) -> i32 { text(|| { let _y = x; }) }", "let n = 1; go(&&n)" },
    .{
        null,
        contexts ++ calls ++ "fn item<T: Show>() {} fn go<T: Show>(_x: T) -> i32 { text(item::<T>) }",
        "let n = 1; go(&&n)",
    },
    .{
        "unproved_loan",
        contexts ++ walks ++ "fn f<T>(h: &mut Heap, value: T) -> &i32 { let mut w = h.walk(); w.step() }",
        "let mut h = Heap(0); *f(&mut h, Buf(1))",
    },
    .{ linear_drop, "", "drop(open()); 0" },
    .{ linear_drop, "", "drop(Wrap { t: open(), n: 1 }); 0" },
    .{ linear_drop, "fn forget<T>(x: T) { let _k = Keep { value: x }; }", "forget(open()); 0" },
    .{ null, "fn pass<T>(x: T)->T { let y = x; y }", "end(pass(open()))" },
    // What a trait names is known only in each instance. The function that ends it says nothing of a linear value.
    .{ null, race ++ plain ++ "impl Branch for One { type Out = i32; fn poll(self)->i32 { 1 } }", "either(One, One)" },
    .{
        linear_drop,
        race ++ plain ++ "impl Branch for One { type Out = Token; fn poll(self)->Token { open() } }",
        "either(One, One)",
    },
    // Its author can take the debt over, and is trusted.
    .{
        null,
        race ++
            "#[blaze::consumes] fn lose<#[blaze::linear] T>(value: T) { let _ = value; } impl Branch for One { type Out = Token; fn poll(self)->Token { open() } }",
        "either(One, One)",
    },
};
const race =
    "trait Branch { type Out; fn poll(self)->Self::Out; } struct One; fn either<A: Branch, B: Branch>(a: A, b: B)->i32 { lose(a.poll()); lose(b.poll()); 0 } ";
const plain = "fn lose<T>(value: T) { let _ = value; } ";

const calls =
    \\#[lang="tuple_trait"] trait Tuple {}
    \\#[lang="fn_once"] #[rustc_paren_sugar] trait FnOnce<A: Tuple> { #[lang="fn_once_output"] type Output; extern "rust-call" fn call_once(self, a: A) -> Self::Output; }
    \\trait Show {} impl Show for i32 {} impl<X: Show> Show for &X {}
    \\fn text<F: FnOnce()>(write: F) -> i32 { let mut h = Heap(0); let b = Buf(1); write(); b.end(&mut h); h.0 }
    \\
;
const alike =
    \\trait Al { fn give(&self) -> i32; }
    \\struct Hd<'a>(&'a i32);
    \\impl<'a> Al for Hd<'a> { fn give(&self) -> i32 { *self.0 } }
    \\impl<'a, X: Al> Al for &'a X { fn give(&self) -> i32 { 1 } }
    \\struct Lent<'a>(&'a i32);
    \\struct Er<A>(A, i32);
    \\impl<A: Al> Er<A> { fn new(a: A) -> Er<A> { Er(a, 1) } fn lend(&self) -> Lent<'_> { Lent(&self.1) } }
    \\#[blaze::linear] struct Txt(i32);
    \\impl<'a, 'b> With<&'a Lent<'b>> for Txt { fn end(self, _h: &'a Lent<'b>) { let Txt(_) = self; } }
    \\fn may() {}
    \\trait Long {}
    \\struct Both<B>(B, i32);
    \\#[blaze::linear] struct Slow(i32);
    \\impl<'a, C: Long> With<&'a C> for Slow { fn end(self, _h: &'a C) { let Slow(_) = self; } }
    \\
;
const ends = " fn f<T, B: Long>(b: Both<B>, value: T) -> i32 { let n = 1; let k = Hd(&n); let _v = value; 2 }";
/// `Tie` keeps its lifetime exact, so none of the two in `Two` can become shorter.
const pairs =
    \\struct Tie<'a>(*mut &'a i32);
    \\fn tie<'a>(_x: &'a i32) -> Tie<'a> { Tie(0 as *mut &'a i32) }
    \\struct Two<'a, 'b>(Tie<'a>, Tie<'b>);
    \\
;
const mixed = " fn f<'r, T, B: Long>(b: Both<B>, r: Tie<'r>, value: T) -> i32 { let n = 1; ";
const walks =
    \\trait Walk { type Item; fn step(&mut self) -> Self::Item; }
    \\struct By<'a, A>(&'a A);
    \\impl<'a, A> Walk for By<'a, A> { type Item = &'a A; fn step(&mut self) -> &'a A { self.0 } }
    \\struct Table<A>(A, i32);
    \\impl<A> Table<A> { fn walk(&self) -> impl Walk<Item = &A> + '_ { By(&self.0) } }
    \\impl Heap { fn walk(&self) -> impl Walk<Item = &i32> + '_ { By(&self.0) } }
    \\#[blaze::linear] struct Bag<T>(i32, T);
    \\impl<T> With<&mut Heap> for Bag<T> { fn end(self, h: &mut Heap) { let Bag(n, _t) = self; h.0 = n; } }
    \\
;
/// Teardown by the one binding in scope that provides the context.
const contexts =
    \\#[blaze::drop_with] trait With<C> { #[blaze::consumes] fn end(self, cx: C); }
    \\struct Heap(i32);
    \\#[blaze::linear] struct Buf(i32);
    \\impl With<&mut Heap> for Buf { fn end(self, h: &mut Heap) { let Buf(n) = self; h.0 = h.0 * 10 + n; } }
    \\fn free(b: Buf, h: &mut Heap) { b.end(h) }
    \\#[blaze::linear] struct Slot(i32);
    \\impl With<&Heap> for Slot { fn end(self, _h: &Heap) { let Slot(_) = self; } }
    \\
;
const both =
    "#[blaze::linear] struct Both { a: Buf, b: i32 } impl With<&mut Heap> for Both { fn end(self, h: &mut Heap) { let Both { a, b: _ } = self; a.end(h); } } ";
/// `In` ends with a value that has to end itself.
const nested =
    "#[blaze::linear] struct Mid(i32); impl With<&mut Heap> for Mid { fn end(self, h: &mut Heap) { let Mid(n) = self; h.0 = n; } } " ++
    "#[blaze::linear] struct In(i32); impl With<&mut Mid> for In { fn end(self, m: &mut Mid) { let In(n) = self; m.0 = n; } } ";
/// It cannot panic: an unwind path would show the divided value before the ways join.
const calm = "#[blaze::nopanic] #[blaze::consumes] fn calm(b: Buf) { let Buf(_) = b; } ";
const pool =
    "struct Pool<T>(T); #[blaze::linear] struct Own<T>(T); impl<T> With<&mut Pool<T>> for Own<T> { fn end(self, _p: &mut Pool<T>) { let Own(_) = self; } } ";
const brands = "struct Dev<'a>(*mut &'a i32); #[blaze::linear] struct Mem<'a>(*mut &'a i32); ";
const bounded = brands ++
    "impl<'a: 'b, 'b> With<&Dev<'b>> for Mem<'a> { fn end(self, _d: &Dev<'b>) { let Mem(_) = self; } } ";
const teardowns = [_]Case{
    .{ null, "", "let mut h = Heap(0); let _b = Buf(1); 0" },
    .{ null, "fn f(h: &mut Heap) { let _b = Buf(1); }", "0" },
    .{ null, "fn f(_b: Buf, h: &mut Heap) {}", "0" },
    .{ null, "fn f(h: &Heap) { let _s = Slot(1); }", "0" },
    .{ null, "fn f(h: &mut Heap) { let _s = Slot(1); }", "0" },
    .{ null, "fn f(h: &mut Heap, b: bool) -> i32 { let x = Buf(1); if b { return 1; } free(x, h); 2 }", "0" },
    .{ null, "", "let h = Heap(0); let mut i = 0; loop { let _s = Slot(i); if i == 3 { return 0; } i += 1; }" },
    // Nothing in scope provides it, or it cannot be borrowed so.
    .{ linear_drop, "", "let _b = Buf(1); 0" },
    .{ linear_drop, "", "let _b = Buf(1); let mut h = Heap(0); 0" },
    .{ linear_drop, "", "let h = Heap(0); let _b = Buf(1); 0" },
    .{ linear_drop, "fn f(h: &Heap) { let _b = Buf(1); }", "0" },
    // A panic alone loses it. Its caller ends it otherwise.
    .{
        null,
        "fn other() {} fn f() -> Buf { let b = Buf(1); other(); b }",
        "let mut h = Heap(0); let b = f(); free(b, &mut h); 0",
    },
    .{
        null,
        "fn other() -> i32 { 1 } struct Two { a: Buf, n: i32 } fn f() -> Two { Two { a: Buf(1), n: other() } }",
        "let mut h = Heap(0); let t = f(); free(t.a, &mut h); 0",
    },
    .{ linear_drop, "fn other() {} fn f() { let b = Buf(1); other(); }", "f(); 0" },
    // Two could, and none is preferred.
    .{ linear_context, "", "let mut g = Heap(0); let mut h = Heap(0); let _b = Buf(1); 0" },
    .{ linear_context, "fn f(g: &Heap, h: &Heap) { let _s = Slot(1); }", "0" },
    // A hidden binding is no second choice.
    .{ null, "fn f(h: &Heap) { let h = h; let _s = Slot(1); }", "f(&Heap(0)); 0" },
    .{ null, "", "let mut g = Heap(0); let mut g = Heap(0); let _b = Buf(1); 0" },
    .{ linear_context, "fn f(g: &Heap, h: &Heap, k: &Heap) { let g = h; let _s = Slot(1); }", "0" },
    .{ null, "fn f(g: &Heap, h: &Heap) { let g = h; let _s = Slot(1); }", "0" },
    .{ null, "fn f(g: &mut Heap, h: &mut Heap) { let b = Buf(1); free(b, g); }", "0" },
    // The context is used where the value ends, and only if it is still owed.
    .{ "moved", "fn eat(_h: Heap) {}", "let mut h = Heap(0); let _b = Buf(1); eat(h); 0" },
    .{ null, "fn eat(_h: Heap) {}", "let mut h = Heap(0); let b = Buf(1); free(b, &mut h); eat(h); 0" },
    // An assignment ends the old value first. If that panics, what is ended next finds its context gone.
    .{
        "moved",
        nested ++ "fn mid() -> Mid { Mid(1) }",
        "let mut h = Heap(0); let mut m = Mid(1); let _i = In(2); m = mid(); 0",
    },
    .{ "moved", nested, "let mut h = Heap(0); let mut m = Mid(1); let _i = In(2); m = Mid(3); 0" },
    // That end takes nothing that was not there.
    .{
        "uninitialized",
        nested,
        "let mut h = Heap(0); let mut m; let _i = In(2); if end(open()) == 1 { m = Mid(1); } m = Mid(3); 0",
    },
    // A call that panics ends what is owed there, whatever a later call finds.
    .{
        null,
        "fn eat(_h: Heap) {} fn other() {}",
        "let mut h = Heap(0); let b = Buf(1); other(); free(b, &mut h); other(); eat(h); other(); 0",
    },
    .{
        null,
        "fn eat(_h: Heap) {} fn other() {}",
        "let mut g = Heap(0); let a = Slot(1); let mut h = Heap(0); other(); 0",
    },
    .{
        "moved",
        "fn eat(_h: Heap) {} fn other() {}",
        "let mut h = Heap(0); let _b = Buf(1); other(); eat(h); other(); 0",
    },
    .{ null, "fn other() {} fn f(h: &mut Heap) -> &i32 { let b = Buf(1); other(); free(b, h); other(); &h.0 }", "0" },
    .{ conflict, "fn f(h: &mut Heap) -> &i32 { let _b = Buf(1); &h.0 }", "0" },
    .{ null, "fn f(h: &mut Heap) -> &i32 { let b = Buf(1); free(b, h); &h.0 }", "0" },
    // One with a teardown ends as a whole or is taken apart as a whole, also where the rest is only numbers.
    .{ null, both ++ "fn f(p: Both, h: &mut Heap) { let Both { a, b: _ } = p; free(a, h); }", "0" },
    .{ "linear_divided", both ++ "fn f(p: Both, h: &mut Heap) { let Both { a, .. } = p; free(a, h); }", "0" },
    .{ "linear_divided", both ++ "fn f(p: Both, h: &mut Heap) { free(p.a, h); }", "0" },
    // Also where another way ends the whole value, or never sets it.
    .{
        "linear_divided",
        both ++ calm ++ "fn f(c: bool, p: Both, h: &mut Heap) { if c { calm(p.a); } else { p.end(h); } }",
        "0",
    },
    .{
        "linear_divided",
        both ++ calm ++ "fn f(c: bool, h: &mut Heap) { let p; if c { p = Both { a: Buf(1), b: 2 }; calm(p.a); } }",
        "0",
    },
    // A struct or tuple without a teardown ends field by field.
    .{ null, "struct Two { a: Buf, b: i32 }", "let mut h = Heap(0); let _t = Two { a: Buf(1), b: 2 }; 0" },
    .{ null, "struct Two { a: Buf, b: Slot }", "let mut h = Heap(0); let _t = (Two { a: Buf(1), b: Slot(2) }, 3); 0" },
    .{
        null,
        "struct Two { a: Buf, b: Buf }",
        "let mut h = Heap(0); let t = Two { a: Buf(1), b: Buf(2) }; free(t.a, &mut h); 0",
    },
    .{ null, "struct Two { a: Buf, b: Buf } fn f(h: &mut Heap, t: Two) { let Two { a, .. } = t; }", "0" },
    .{
        linear_drop,
        "struct Two { a: Buf, b: Token }",
        "let mut h = Heap(0); let _t = Two { a: Buf(1), b: Token(2) }; 0",
    },
    .{
        linear_context,
        "struct Two { a: Buf, b: i32 }",
        "let mut g = Heap(0); let mut h = Heap(0); let _t = Two { a: Buf(1), b: 2 }; 0",
    },
    // The author who marks the struct decides how it ends.
    .{
        linear_drop,
        "#[blaze::linear] struct Two { a: Buf, b: i32 }",
        "let mut h = Heap(0); let _t = Two { a: Buf(1), b: 2 }; 0",
    },
    // Neither an element nor the payload of a variant has a drop of its own.
    .{ linear_drop, "", "let mut h = Heap(0); let _t = [Buf(1)]; 0" },
    .{ linear_drop, "", "let mut h = Heap(0); let _t = Some(Buf(1)); 0" },
    .{
        null,
        "struct Dev<'a>(&'a i32); #[blaze::linear] struct Mem<'a>(&'a i32); impl<'a> With<&Dev<'a>> for Mem<'a> { fn end(self, _d: &Dev<'a>) { let Mem(_) = self; } } fn f<'a>(d: &Dev<'a>, m: Mem<'a>) {}",
        "0",
    },
    .{ null, pool ++ "fn f<'a>(p: &mut Pool<&'a i32>, value: Own<&'a i32>) {}", "0" },
    .{ lifetime, pool ++ "fn f<'a, 'b>(p: &mut Pool<&'a i32>, value: Own<&'b i32>) {}", "0" },
    .{
        lifetime,
        brands ++
            "impl<'a> With<&Dev<'a>> for Mem<'a> { fn end(self, _d: &Dev<'a>) { let Mem(_) = self; } } fn f<'a, 'b>(d: &Dev<'a>, value: Mem<'b>) {}",
        "0",
    },
    .{ null, bounded ++ "fn f<'a: 'b, 'b>(d: &Dev<'b>, value: Mem<'a>) {}", "0" },
    .{ lifetime, bounded ++ "fn f<'a, 'b>(d: &Dev<'b>, value: Mem<'a>) {}", "0" },
    .{
        conflict,
        "#[blaze::linear] struct Loan<'a>(&'a i32); impl<'a> With<&mut Heap> for Loan<'a> { fn end(self, _h: &mut Heap) { let Loan(_) = self; } } fn f(h: &mut Heap) { let value = Loan(&h.0); }",
        "0",
    },
    .{
        null,
        "trait Allocator {} #[blaze::linear] struct Block<A>(A); impl<A: Allocator + Duplicable> With<A> for Block<A> { fn end(self, _a: A) { let Block(_) = self; } } fn f<A: Allocator + Duplicable>(a: A, value: Block<A>) {}",
        "0",
    },
    .{
        lifetime,
        "#[blaze::linear] struct Block<A>(A); impl<A: Duplicable + 'static> With<A> for Block<A> { fn end(self, _a: A) { let Block(_) = self; } } fn f<A: Duplicable>(a: A, value: Block<A>) {}",
        "0",
    },
    .{
        linear_drop,
        "#[blaze::linear] struct Mem(i32); impl With<&'static Heap> for Mem { fn end(self, _d: &'static Heap) { let Mem(_) = self; } } fn f(d: &Heap) { let _m = Mem(1); }",
        "0",
    },
    .{ conflict, "fn f(h: &mut Heap) -> &i32 { let _b = Buf(1); let r = &h.0; r }", "0" },
    .{ null, "fn f(h: &Heap) -> &i32 { let _s = Slot(1); &h.0 }", "0" },
    // A value that has moved holds no borrow at the end that it shares with another way out.
    .{
        null,
        view ++
            "fn f(h: &Heap, b: bool) { let mut n = 1; let v = View(&n); if b { return; } see(v, h); n = 2; if b { return; } }",
        "0",
    },
    .{
        null,
        view ++
            "fn f(h: &Heap, b: bool) { let mut n = 1; let mut v = View(&n); loop { see(v, h); n = 2; if b { return; } v = View(&n); } }",
        "0",
    },
    .{
        "borrowed_assign",
        view ++ "fn f(h: &Heap, b: bool) { let mut n = 1; let v = View(&n); if b { return; } n = 2; }",
        "0",
    },
    .{
        "borrowed_assign",
        view ++ "fn f(h: &Heap, b: bool) { let mut n = 1; let v = View(&n); if b { see(v, h); } n = 2; }",
        "0",
    },
};
const view =
    "#[blaze::linear] struct View<'a>(&'a i32); impl<'a> With<&Heap> for View<'a> { fn end(self, _h: &Heap) { let View(_) = self; } } fn see(v: View<'_>, h: &Heap) { v.end(h) } ";

const grows = "fn push(b: &mut Buf) using h: &mut Heap { b.0 += 1; } fn tick() {} ";

/// The digits are the order in which values ended.
const orders = [_]struct { i32, []const u8, []const u8 }{
    // The nearer provider has the same type, but never received the request.
    .{
        7,
        "fn make(h: &mut Heap) -> Buf { Buf(7) }",
        "let mut outer = Heap(0); let mut inner = Heap(0); with alloc = &mut inner { let x = make(&mut outer); } outer.0 + inner.0 * 10",
    },
    .{
        5,
        "fn make() -> Buf using h: &mut Heap { Buf(5) }",
        "let mut outer = Heap(0); let mut inner = Heap(0); with alloc = &mut outer { let x = make(); } outer.0 + inner.0 * 10",
    },
    // Nothing says who made it: the end takes what a call here would take.
    .{
        70,
        "",
        "let mut other = Heap(0); let mut inner = Heap(0); with alloc = &mut inner { let x = Buf(7); } other.0 + inner.0 * 10",
    },
    // What came with `&mut m` made it, wherever `m` ends.
    .{
        7,
        grows,
        "let mut a = Heap(0); let mut b = Heap(0); { let mut m = Buf(6); with alloc = &mut a { push(&mut m); } with alloc = &mut b { tick(); } } a.0 + b.0 * 10",
    },
    .{
        7,
        grows,
        "let mut a = Heap(0); let mut c = Heap(0); with alloc = &mut c { let mut m = Buf(6); with alloc = &mut a { push(&mut m); } } a.0 + c.0 * 10",
    },
    // Fields in declaration order, each at most once.
    .{
        123,
        "struct Two { a: Buf, b: Buf }",
        "let mut h = Heap(0); { let _c = Buf(3); let _t = Two { a: Buf(1), b: Buf(2) }; } h.0",
    },
    .{
        21,
        "struct Two { a: Buf, b: Buf }",
        "let mut h = Heap(0); { let t = Two { a: Buf(1), b: Buf(2) }; free(t.b, &mut h); } h.0",
    },
    .{
        21,
        "struct Two { a: Buf, b: Buf } fn f(h: &mut Heap, c: bool) { let t = Two { a: Buf(1), b: Buf(2) }; if c { free(t.b, h); } }",
        "let mut h = Heap(0); f(&mut h, true); h.0",
    },
    .{
        12,
        "struct Two { a: Buf, b: Buf } fn f(h: &mut Heap, c: bool) { let t = Two { a: Buf(1), b: Buf(2) }; if c { free(t.b, h); } }",
        "let mut h = Heap(0); f(&mut h, false); h.0",
    },
    .{
        12,
        "struct One { a: Buf, n: i32 }",
        "let mut h = Heap(0); { let mut t = One { a: Buf(1), n: 5 }; t = One { a: Buf(2), n: 6 }; t.n = 7; } h.0",
    },
    .{
        1,
        "struct One { a: Buf, n: i32 }",
        "let mut h = Heap(0); { let t = One { a: Buf(1), n: 5 }; let One { a: Buf(_), n } = t; h.0 = 1; } h.0",
    },
    .{ 12, "", "let mut h = Heap(0); { let _t = (Buf(1), Buf(2)); } h.0" },
    .{ 21, "", "let mut h = Heap(0); { let _a = Buf(1); let _b = Buf(2); } h.0" },
    .{ 3, "", "let mut h = Heap(0); { let a = Buf(3); free(a, &mut h); } h.0" },
    .{ 12, "", "let mut h = Heap(0); { let mut a = Buf(1); a = Buf(2); } h.0" },
    .{
        57,
        "fn f(h: &mut Heap, b: bool) { let x = Buf(5); if b { free(x, h); } else {} let _y = Buf(7); }",
        "let mut h = Heap(0); f(&mut h, true); h.0",
    },
    .{
        75,
        "fn f(h: &mut Heap, b: bool) { let x = Buf(5); if b { free(x, h); } else {} let _y = Buf(7); }",
        "let mut h = Heap(0); f(&mut h, false); h.0",
    },
    .{ 1234, "", "let mut h = Heap(0); let mut i = 1; loop { let _b = Buf(i); if i == 4 { break; } i += 1; } h.0" },
};

threadlocal var source: ?[]const u8 = null;

fn read(_: mem.Allocator, file: []const u8) ![]const u8 {
    return if (mem.eql(u8, file, "entry.rs")) source.? else error.GapAdditionalModule;
}

/// Flow alone. The instance queue wants the layout of every signature first,
/// and a gap there would leave the body unchecked.
fn bodies(a: mem.Allocator, session: *rust.session.Session, c: *const rust.names.Crate) !?[]const u8 {
    var db = try session.queries(1);
    var q = db.worker(db.types.allocator(), 0);
    q.current = c.options.id;
    try q.buildIndex();
    const local = try a.create(rust.ty.Types.Local);
    try local.init(a);
    const ts: rust.ty.Types = .{ .global = db.types.global, .local = local };
    const cache = try a.create(rust.flow.Cache);
    cache.* = .{};
    var verdict: ?[]const u8 = null;
    for (c.rows.items(.kind), 0..) |kind, i| {
        if (kind != .fn_ and kind != .assoc_fn) continue;
        const d = try rust.ids.Def.init(c.options.id, @intCast(i));
        if (q.node(d) != .item_fn or
            q.node(d).item_fn.body == .none or
            (kind == .assoc_fn and (try q.generics(d)).count() != 0))
        {
            continue;
        }
        const h = try rust.body.lower(a, c, d, c.symbols);
        const t = try rust.body.check(a, ts, &q, &h);
        if (t.faults.len != 0) return @tagName(t.faults[0].code);
        const list = ts.items(ts.get((try q.signature(d)).sig).sig.tys);
        const result = rust.flow.runWithItems(
            a,
            ts,
            &q,
            cache,
            &h,
            &t,
            list[list.len - 1].term(),
            .rust2024,
            false,
        ) catch |err| return @errorName(err);
        if (result == .fault) {
            if (verdict != null) return "a second fault";
            if (result.fault.code == .lifetime) {
                for (h.locals) |binding| {
                    if (binding.name != .empty and
                        binding.name == result.fault.through and
                        mem.eql(u8, c.symbols.get(binding.name), "value") and
                        std.meta.eql(binding.origin, result.fault.origin))
                    {
                        break;
                    }
                } else return "lifetime fault missed the value";
            }
            verdict = @tagName(result.fault.code);
        }
    }
    return verdict;
}

pub fn run(table: []const Case, comptime generic: bool) !void {
    var failed: usize = 0;
    for (table) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        source = try mem.concat(a, u8, &.{ header, case[1], "\n", entry, "{ ", case[2], " }" });
        defer source = null;
        var out: mono.Product = .{};
        const actual = if (generic) blk: {
            break :blk if (rust.compile.single(a, source.?, null, &out))
                null
            else |err| if (err == error.FlowFault)
                out.fault.?
            else
                @errorName(err);
        } else blk: {
            var session = try rust.session.Session.init(a, &.{});
            const c = try session.add(.{
                .id = @fromBackingInt(0),
                .symbols = session.symbols,
                .edition = .rust2024,
                .name = "entry",
                .file = "entry.rs",
                .read = read,
            });
            if (c.faults().len != 0) break :blk @tagName(c.faults()[0].code);
            break :blk try bodies(a, &session, c);
        };
        if (mem.eql(u8, case[0] orelse accepted, actual orelse accepted)) continue;
        failed += 1;
        debug.print("{s}\n{s}\n  want {s}, got {s}\n", .{
            case[1],
            case[2],
            case[0] orelse accepted,
            actual orelse accepted,
        });
    }
    try testing.expectEqual(0, failed);
}

test "rust.ext_effects linear values and errors end exactly once" {
    try run(&cases, false);
}

test "rust.ext_effects a refused instance names its types and who called it" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var session = try rust.session.Session.init(a, &.{});
    var out: mono.Product = .{};
    const text = header ++
        "fn forget<T>(x: T) { let _k = Keep { value: x }; } fn both() { forget(1); forget(open()); }\n" ++
        entry ++
        "{ both(); 0 }";
    const root = try rust.compile.add(&session, text, &out, .rust2024, &.{});
    var db = try session.queries(1);
    var coverage: mono.Coverage = .{ .root = root.options.id, .ways = true };
    try mono.fromDatabase(a, &db, root, null, &out, .{
        .backing = testing.allocator,
        .coverage = &coverage,
        .from = .entry,
    });
    try testing.expectEqual(1, coverage.failures.items.len);
    const way = coverage.failures.items[0].way;
    try testing.expectEqualStrings("entry::forget<entry::Token>", way.instance);
    for ([_][]const u8{ "both", "main" }, way.callers) |name, caller| try testing.expectEqualStrings(name, caller.name);
}

test "rust.ext_effects drop_with takes the only binding that provides its context" {
    var table = teardowns;
    for (&table) |*case| case[1] = try mem.concat(testing.allocator, u8, &.{ contexts, case[1] });
    defer for (table) |case| testing.allocator.free(case[1]);
    try run(&table, false);
    try audit.expect(.{ .drop_with = 24 });
}

/// Runs a program whose items stand after `contexts`.
fn expectValue(expected: i32, items: []const u8, body: []const u8) !void {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out: mono.Product = .{};
    errdefer debug.print("{s}\n{s}\n fault {?s}\n", .{ items, body, out.fault });
    const text = try mem.concat(a, u8, &.{ header, contexts, items, "\n", entry, "{ ", body, " }" });
    try rust.compile.single(a, text, null, &out);
    var code = try @import("../../codegen/tests/calling.zig").publish(a, &out.module);
    defer code.deinit();
    const main = try code.getFn(*const fn () callconv(.c) i32, out.entry);
    try testing.expectEqual(expected, main());
}

test "rust.ext_effects drop_with ends each value once, in reverse order" {
    for (orders) |case| {
        try expectValue(case[0], case[1], case[2]);
    }
    try audit.expect(.{ .drop_with = 16 });
}

test "rust.ext_effects linear obligations are judged in each instance" {
    try run(&instances, true);
    try audit.expect(.{ .drop_with = 10 });
}

test "rust.ext_effects the borrow of an opaque walk is distinct from the lifetime inside its item" {
    // Ending T in the heap makes the instance check the concrete walk again.
    const walk = contexts ++ walks ++
        \\impl<A> Table<A> { fn borrow(&mut self) -> impl Walk<Item = &A> + '_ { By(&self.0) } }
        \\fn first<'a, A, T>(t: &'a mut Table<A>, h: &mut Heap, value: T) -> &'a A {
        \\    let mut w = t.borrow();
        \\    w.step()
        \\}
    ;
    try run(&.{
        .{ null, walk, "let n = 3; let mut t = Table(&n, 0); let mut h = Heap(0); **first(&mut t, &mut h, Buf(1))" },
        .{
            "dangling",
            walk,
            "let n = 3; let mut h = Heap(0); let x = { let mut t = Table(&n, 0); first(&mut t, &mut h, Buf(1)) }; **x",
        },
    }, true);
    try audit.expect(.{ .drop_with = 1 });
}

test "rust.ext_effects drop_with transfers glue on return, residual and unwind" {
    const unwind = @import("unwinding.zig");
    const fixture =
        \\#[blaze::drop_with] trait With<C> { #[blaze::consumes] fn end(self, cx:C); }
        \\struct H(*mut i32);
        \\struct Field(*mut i32);
        \\impl Dispose for Field { fn drop(&mut self) { log(self.0,3); } }
        \\#[blaze::linear] struct Value(Field);
        \\impl Dispose for Value { fn drop(&mut self) { log((self.0).0,2); } }
        \\enum Route { #[lang="Continue"] Value(i32), #[lang="Break"] Stop(i32) }
        \\#[lang="branch"] fn split(x:i32)->Route { if x==0 { Route::Stop(x) } else { Route::Value(x) } }
        \\#[lang="from_residual"] fn failure(x:i32)->i32 { x }
        \\impl With<&mut H> for Value { fn end(self,h:&mut H) { log(h.0,1);
    ;
    const start = "} } fn run(p:*mut i32){let mut h=H(p); let v=Value(Field(p)); ";
    // 1 end, 2 receiver destructor, 3 field destructor. A caught panic adds a million.
    for ([_]struct { []const u8, i32 }{
        .{ fixture ++ start ++ "}", 123 },
        .{ fixture ++ start ++ "raise()}", 1000123 },
        .{
            fixture ++
                "} } fn make(h:&mut H,p:*mut i32)->Value{Value(Field(p))} fn run(p:*mut i32){let mut other=0; let mut first=H(p); let mut second=H(&raw mut other); let v=make(&mut first,p); raise()}",
            1000123,
        },
        .{ fixture ++ "raise()" ++ start ++ "}", 1000123 },
        .{
            fixture ++
                "} } fn work(p:*mut i32,x:i32)->i32{let mut h=H(p); let v=Value(Field(p)); let y=x?; log(p,4); y} fn run(p:*mut i32){work(p,0);}",
            123,
        },
    }) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        try unwind.run(arena.allocator(), case[0], case[1], false);
        if (!unwind.no_runtime) try audit.expect(.{ .drop_with = 1 });
    }
    var cleanup = heap.ArenaAllocator.init(testing.allocator);
    defer cleanup.deinit();
    try unwind.run(cleanup.allocator(), fixture ++ "raise()" ++ start ++ "raise()}", error.InCleanup, false);
    if (!unwind.no_runtime) try audit.expect(.{ .drop_with = 1 });
}

test "rust.ext_effects drop_with leaves ordinary fields to the consumer" {
    const unwind = @import("unwinding.zig");
    const fixture =
        \\#[blaze::drop_with] trait With<C> { #[blaze::consumes] fn end(self, cx:C); }
        \\struct H(*mut i32);
        \\#[blaze::linear] struct Value(D);
        \\impl With<&mut H> for Value { fn end(self,h:&mut H) { log(h.0,1); } }
        \\fn run(p:*mut i32){let mut h=H(p); let v=Value(D(p,2));
    ;
    // The context ends the value where the scope or a panic does. Ended by hand with no call before it, only the field
    // is left.
    for ([_]struct { []const u8, i32, u32 }{
        .{ fixture ++ "}", 12, 1 },
        .{ fixture ++ "v.end(&mut h);}", 12, 0 },
        .{ fixture ++ "log(p,3); v.end(&mut h);}", 312, 1 },
        .{ fixture ++ "raise()}", 1000012, 1 },
    }) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        errdefer debug.print("{s}\n", .{case[0]});
        try unwind.run(arena.allocator(), case[0], case[1], false);
        if (!unwind.no_runtime) try audit.expect(.{ .drop_with = case[2] });
    }
}

test "rust.ext_effects a run of no elements leaves the value around the array to its context" {
    const fixture =
        \\#[lang="owned_box"] struct Box<T>(*mut T); impl<T> D for Box<T> { fn drop(&mut self) {} }
        \\struct Plain(i32); struct Noisy(*mut i32, i32);
        \\impl D for Noisy { fn drop(&mut self) { unsafe { *self.0 = *self.0 * 10 + self.1; } } }
        \\struct In<T>(T);
        \\#[blaze::linear] struct Val<T> { a: T, b: i32 }
        \\impl<T> With<&mut Heap> for Val<T> { fn end(self, h: &mut Heap) { let Val { a: _, b } = self; h.0 = h.0 * 10 + b; } }
        \\
    ;
    inline for (.{
        // The type of the field, a statement before it, its value, the place of the array, and the digits of the
        // elements that drop after the value ended.
        .{ "[Plain; 2]", "", "[Plain(1), Plain(2)]", "v.a", 0 },
        .{ "In<[Plain; 2]>", "", "In([Plain(1), Plain(2)])", "v.a.0", 0 },
        .{
            "Box<[Plain; 2]>",
            "let mut k = Keep { value: [Plain(1), Plain(2)] }; ",
            "Box(&raw mut k.value)",
            "*v.a",
            0,
        },
        .{ "[Noisy; 2]", "", "[Noisy(p, 1), Noisy(p, 2)]", "v.a", 12 },
        .{ "In<[Noisy; 2]>", "", "In([Noisy(p, 1), Noisy(p, 2)])", "v.a.0", 12 },
        .{
            "Box<[Noisy; 2]>",
            "let mut k = Keep { value: [Noisy(p, 1), Noisy(p, 2)] }; ",
            "Box(&raw mut k.value)",
            "*v.a",
            12,
        },
    }) |row| {
        const make = row[1] ++ "let v = Val { a: " ++ row[2] ++ ", b: 3 }; ";
        inline for (.{ "", "ref " }) |mode| {
            inline for (.{
                "[" ++ mode ++ "r @ .., _, _]",
                "[_, " ++ mode ++ "r @ .., _]",
                "[_, _, " ++ mode ++ "r @ ..]",
            }) |pattern| {
                const take = "let " ++ pattern ++ " = " ++ row[3] ++ "; ";
                try expectValue(3000 + row[4], fixture ++
                    "fn f(h: &mut Heap, p: *mut i32) { " ++
                    make ++
                    take ++
                    "}", "let mut h = Heap(0); let mut n = 0; f(&mut h, &raw mut n); h.0 * 1000 + n");
                try run(&.{
                    .{ linear_drop, contexts ++ fixture ++ "fn f(v: Val<" ++ row[0] ++ ">) { " ++ take ++ "}", "0" },
                }, false);
            }
        }
    }
    try audit.expect(.{ .drop_with = 36 });
}

test "rust.ext_effects a linear value taken apart after a call may not leave a field that needs drop" {
    const taken = contexts ++
        "struct Field(i32); impl D for Field { fn drop(&mut self) {} } #[blaze::linear] struct Value(i32, Field); " ++
        "impl With<&mut Heap> for Value { fn end(self, h: &mut Heap) { let Value(n, f) = self; h.0 = n; } } fn loud() {} ";
    try run(&.{
        // A panic in the call ends the whole value, so one flag stands for it and the field has none.
        .{ "GapTeardownPart", taken, "let mut h=Heap(0); let v=Value(1,Field(2)); loud(); let Value(n,_)=v; n" },
        // Here nothing ends the whole value. The field ends with the scope, and the audit counts that.
        .{ null, taken, "let mut h=Heap(0); let v=Value(1,Field(2)); let Value(n,_)=v; n" },
    }, false);
}

test "rust.ext_effects glue cannot settle an ambiguous context" {
    const value = contexts ++ "impl With<&mut Heap> for Guard { fn end(self,h:&mut Heap) {} } ";
    try run(&.{
        .{ "linear_context", value, "let mut g=Heap(0); let mut h=Heap(0); let v=Guard(1); 0" },
        .{
            "linear_context",
            value ++ "fn call() {}",
            "let mut g=Heap(0); let mut h=Heap(0); let v=Guard(1); call(); v.end(&mut h); 0",
        },
    }, false);
}

test "rust.ext_effects nothing is owed where a call cannot panic" {
    const setup = contexts ++
        \\#[blaze::nopanic] fn calm() {}
        \\fn loud() {}
        \\trait Says { #[blaze::nopanic] fn say(&self); } impl Says for i32 { fn say(&self) {} }
        \\
    ;
    const two = "let mut g=Heap(0); let mut h=Heap(0); let v=Buf(1); ";
    const guard =
        "struct Latch(i32); impl D for Latch { fn drop(&mut self) {} } #[blaze::nopanic] fn unlock(_l: Latch) -> Buf { Buf(1) } ";
    try run(&.{
        .{ null, setup, two ++ "calm(); v.end(&mut h); 0" },
        .{ "linear_context", setup, two ++ "calm(); loud(); v.end(&mut h); 0" },
        .{ "linear_context", setup, two ++ "5i32.say(); v.end(&mut h); 0" },
        // The end of the scope is still an end.
        .{ "linear_context", setup, two ++ "calm(); 0" },
        // The same for what a new value or a `let` took, also with a part that ends itself.
        .{
            null,
            setup ++ guard,
            "let mut g=Heap(0); let mut h=Heap(0); let p=(Latch(1), Buf(1)); let (l, v)=p; v.end(&mut h); 0",
        },
        .{
            null,
            setup ++ guard,
            "struct Both { l: Latch, v: Buf } let mut g=Heap(0); let mut h=Heap(0); let p=Both { l: Latch(1), v: Buf(1) }; let Both { l, v }=p; v.end(&mut h); 0",
        },
        .{
            "linear_context",
            setup ++ guard,
            "let mut g=Heap(0); let mut h=Heap(0); let p=(Latch(1), Buf(1)); loud(); let (l, v)=p; v.end(&mut h); 0",
        },
        // What a call took is not ended after it, also where the call is the tail of a block.
        .{
            null,
            setup ++ guard,
            "let mut g=Heap(0); let mut h=Heap(0); let l=Latch(1); let v=if true { unlock(l) } else { Buf(2) }; v.end(&mut h); 0",
        },
        .{
            "linear_context",
            setup ++ guard,
            "let mut g=Heap(0); let mut h=Heap(0); let l=Latch(1); let v=if true { let _l=l; Buf(1) } else { Buf(2) }; v.end(&mut h); 0",
        },
    }, false);
}

test "rust.ext_effects a borrowed rollback handle leaves one by-value unwind context" {
    const setup = contexts ++
        \\impl Duplicable for Heap {}
        \\impl With<Heap> for Token { fn end(self, _h: Heap) { consume(self); } }
        \\fn call() {}
    ;
    try run(&.{
        .{ null, setup, "let h = Heap(0); with alloc = h { let t = open(); call(); } 0" },
        .{ null, setup, "let rollback = &Heap(0); let alloc = *rollback; let t = open(); call(); t.end(alloc); 0" },
        // Two names for one value leave nothing to choose, unless one of them can change.
        .{ null, setup, "let rollback = Heap(0); let alloc = rollback; let t = open(); call(); t.end(alloc); 0" },
        .{
            null,
            setup,
            "let first = Heap(0); let scratch = Heap(1); { let first = scratch; let t = open(); call(); t.end(first); } 0",
        },
        .{
            "linear_context",
            setup,
            "let mut rollback = Heap(0); let alloc = rollback; rollback = Heap(1); let t = open(); call(); t.end(alloc); 0",
        },
        .{
            "linear_context",
            setup,
            "let first = Heap(0); let scratch = Heap(1); let alloc = scratch; let t = open(); call(); t.end(alloc); 0",
        },
    }, false);
    try audit.expect(.{ .drop_with = 4 });
}

test "rust.ext_effects the maker selects the end provider across moves and joins" {
    const make = contexts ++
        "fn make(h: &mut Heap) -> Buf { Buf(h.0) } fn relay(h: &mut Heap) -> Buf { make(h) } fn tick() {} ";
    try run(&.{
        .{ null, make ++ "fn f(a: &Heap) { let b = &*a; let c = b; let v = Slot(1); }", "0" },
        .{
            "wrong_provider",
            make ++ "fn wrapped(a: &mut Heap) -> Option<Buf> { Some(make(a)) }",
            "let mut a = Heap(1); let mut b = Heap(2); if let Some(v) = wrapped(&mut a) { v.end(&mut b); } 0",
        },
        // Which of two it was matters only where both could end the value.
        .{
            null,
            make ++ "fn choose(a: &mut Heap, b: &mut Heap) -> Buf { make(a) }",
            "let mut a = Heap(1); let mut b = Heap(2); let x = choose(&mut a, &mut b); x.end(&mut a); 0",
        },
        .{
            "linear_context",
            make ++ "fn choose(a: &mut Heap, b: &mut Heap) -> Buf { make(a) }",
            "let mut a = Heap(1); let mut b = Heap(2); let x = choose(&mut a, &mut b); 0",
        },
        // The provider goes with the value.
        .{
            null,
            make ++
                "struct Both(Heap, Buf); fn both() -> Both { let mut a = Heap(1); let x = make(&mut a); Both(a, x) }",
            "let Both(mut a, x) = both(); x.end(&mut a); 0",
        },
        .{ null, make, "let mut h = Heap(1); let mut a = h; let v = Buf(2); 0" },
        .{
            null,
            make ++ "struct Boxed(Buf);",
            "let mut a = Heap(1); let mut b = Heap(2); let x = relay(&mut a); let y = Boxed(x); tick(); 0",
        },
        .{
            null,
            make,
            "let mut a = Heap(1); let mut b = Heap(2); loop { let x = make(&mut a); tick(); if b.0 == 2 { break; } } 0",
        },
        .{
            "wrong_provider",
            make ++ "struct PairOfHeaps(Heap, Heap);",
            "let mut p = PairOfHeaps(Heap(1), Heap(2)); let a = &mut p.0; let b = &mut p.1; let x = make(a); x.end(b); 0",
        },
        .{ "wrong_provider", make, "let mut a = Heap(1); let mut b = Heap(2); let x = make(&mut a); x.end(&mut b); 0" },
        .{ "provider_gone", make, "let mut b = Heap(2); let x = { let mut a = Heap(1); make(&mut a) }; 0" },
        .{
            "linear_context",
            make ++ "fn f(a: &mut Heap, b: &mut Heap, c: bool) { let x = if c { make(a) } else { make(b) }; }",
            "0",
        },
    }, false);
    try audit.expect(.{ .drop_with = 4 });
}

test "rust.ext_effects a written lifetime chooses a provider before erasure" {
    const setup = contexts ++
        \\#[blaze::linear] struct Lease<'a>(&'a i32);
        \\impl<'a> With<&Heap> for Lease<'a> { fn end(self, h: &Heap) { let Lease(_) = self; } }
        \\fn lease<'a>(a: &'a Heap, b: &Heap) -> Lease<'a> { Lease(&a.0) }
        \\
    ;
    try run(&.{
        .{ null, setup ++ "fn f<'a>(v: Lease<'a>, a: &'a Heap, b: &Heap) {}", "0" },
        // Two shared borrows can be two handles to one provider.
        .{ null, setup, "let a = Heap(0); let b = Heap(0); let v = lease(&a, &b); v.end(&b); 0" },
    }, false);
    try audit.expect(.{ .drop_with = 1 });
}

test "rust.ext_effects handles that calls and copies give may name one provider" {
    const setup = contexts ++
        \\struct Handle<'a>(&'a i32); impl<'a> Duplicable for Handle<'a> {}
        \\#[blaze::linear] struct List(i32);
        \\impl<'a> With<Handle<'a>> for List { fn end(self, _h: Handle<'a>) { let List(_) = self; } }
        \\struct Arena(i32); #[blaze::nopanic] fn handle(a: &Arena) -> Handle<'_> { Handle(&a.0) }
        \\fn list(h: Handle<'_>) -> List { List(1) } fn empty() -> List using h: Handle<'_> { List(1) }
        \\struct Erased<'a>(&'a Arena); impl<'a> Erased<'a> { fn handle(&self) -> Handle<'a> { handle(self.0) } }
        \\
    ;
    try run(&.{
        .{
            null,
            setup ++ "fn f(a: &Arena) -> List { let h = handle(a); list(h) }",
            "let a = Arena(0); let x = f(&a); x.end(handle(&a)); 0",
        },
        .{ null, setup, "let a = Arena(0); let x = list(handle(&a)); x.end(handle(&a)); 0" },
        .{
            null,
            setup ++ "fn f(h: Handle<'_>, scratch: Handle<'_>) -> List { list(h) }",
            "let a = Arena(0); let x = f(handle(&a), handle(&a)); x.end(handle(&a)); 0",
        },
        .{ null, setup, "let a = Arena(0); let x = list(handle(&a)); let h = handle(&a); x.end(h); 0" },
        // The provider is made here and goes, and what it stands on belongs to the caller.
        .{
            null,
            setup ++ "fn f(a: &Arena) -> List { let own = Erased(a); with alloc = own.handle() { empty() } }",
            "let a = Arena(0); let x = f(&a); x.end(handle(&a)); 0",
        },
        // One of two that come in. The caller cannot see which.
        .{
            null,
            setup ++ "fn f(scratch: Handle<'_>) -> List using alloc: Handle<'_> { empty() }",
            "let a = Arena(0); let x = with alloc = handle(&a) { f(handle(&a)) }; x.end(handle(&a)); 0",
        },
        .{
            null,
            setup ++ "fn f(scratch: Handle<'_>) -> List using alloc: Handle<'_> { list(scratch) }",
            "let a = Arena(0); let x = with alloc = handle(&a) { f(handle(&a)) }; x.end(handle(&a)); 0",
        },
        // Both could end it, and one of them made it.
        .{ null, setup, "let a = Arena(0); let mine = handle(&a); with alloc = handle(&a) { let x = empty(); } 0" },
        .{
            "linear_context",
            setup,
            "let a = Arena(0); let mine = handle(&a); let other = handle(&a); let x = list(handle(&a)); 0",
        },
    }, false);
    try audit.expect(.{ .drop_with = 1 });
}

test "rust.ext_effects a value that nobody made ends with what a call would take" {
    const setup = contexts ++
        \\struct Handle<'a>(&'a i32); impl<'a> Duplicable for Handle<'a> {}
        \\struct Bump<'a>(&'a i32); impl<'a> Duplicable for Bump<'a> {}
        \\#[blaze::linear] struct List(i32);
        \\impl<'a> With<Handle<'a>> for List { fn end(self, _h: Handle<'a>) { let List(_) = self; } }
        \\impl<'a> With<Bump<'a>> for List { fn end(self, _h: Bump<'a>) { let List(_) = self; } }
        \\fn new() -> List { List(0) } fn push(_l: &mut List) using _h: Handle<'_> {} fn tick() {}
        \\
    ;
    try run(&.{
        // A call can panic here, and then the list ends with the handle of the `with`.
        .{
            null,
            setup,
            "let n = 0; let bump = Bump(&n); with alloc = Handle(&n) { let mut x = new(); tick(); push(&mut x); x.end(bump); } 0",
        },
        .{ null, setup, "let n = 0; let bump = Bump(&n); with alloc = Handle(&n) { let x = new(); } 0" },
        .{ null, setup ++ "fn f(n: &i32) using alloc: Handle<'_> { let bump = Bump(n); let x = new(); }", "0" },
        // The inner scope decides, as for a call.
        .{ null, setup, "let n = 0; with bump = Bump(&n) { with alloc = Handle(&n) { let x = new(); } } 0" },
        .{ "linear_context", setup, "let n = 0; with bump = Bump(&n), alloc = Handle(&n) { let x = new(); } 0" },
        .{ "linear_context", setup, "let n = 0; let bump = Bump(&n); let alloc = Handle(&n); let x = new(); 0" },
        // From `push` on it has a maker, and these are two.
        .{
            null,
            setup,
            "let n = 0; let a = Handle(&n); let b = Handle(&n); let mut m = new(); with alloc = a { push(&mut m); } with alloc = b { tick(); } 0",
        },
        .{
            "linear_context",
            setup,
            "let n = 0; let a = Handle(&n); let b = Handle(&n); let mut m = new(); with alloc = a { push(&mut m); } with alloc = b { push(&mut m); } 0",
        },
        // What `take` leaves behind is new, and what it gives is not.
        .{
            null,
            setup ++ "fn take(l: &mut List) -> List { let x = List(l.0); l.0 = 0; x }",
            "let n = 0; let a = Handle(&n); let b = Handle(&n); let mut m = new(); with alloc = a { push(&mut m); } let x = take(&mut m); 0",
        },
        // The caller of `f` knows who made it, and `f` does not.
        .{ "linear_context", setup ++ "fn f(m: List, other: Handle<'_>) using alloc: Handle<'_> {}", "0" },
    }, false);
    try audit.expect(.{ .drop_with = 6 });
}

test "rust.ext_effects two unique borrows are two providers" {
    const setup = contexts ++ "fn make() -> Buf using h: &mut Heap { Buf(h.0) } ";
    try run(&.{
        .{
            "wrong_provider",
            setup ++ "fn f(a: &mut Heap, b: &mut Heap) { let x = with h = &mut *a { make() }; x.end(b); }",
            "0",
        },
        .{
            "provider_gone",
            setup ++ "fn f(b: &mut Heap) -> Buf { let mut a = Heap(1); with h = &mut a { make() } }",
            "0",
        },
        .{ null, setup ++ "fn f(a: &mut Heap, b: &mut Heap) { let x = with h = &mut *a { make() }; x.end(a); }", "0" },
        // To grow a value with another provider mixes the two as well.
        .{
            "wrong_provider",
            contexts ++ grows,
            "let mut a = Heap(0); let mut b = Heap(0); let mut m = Buf(6); with alloc = &mut a { push(&mut m); } with alloc = &mut b { push(&mut m); } m.end(&mut a); 0",
        },
    }, false);
    try audit.expect(.{});
}

test "rust.ext_effects nested slots return once to their own heaps on every exit" {
    const unwind = @import("unwinding.zig");
    // Each heap has one slot. Log its number on allocation and again on free.
    // A wrong heap or a duplicate release writes 9 instead.
    const fixture =
        \\#[blaze::drop_with] trait With<C> { #[blaze::consumes] fn end(self, cx:C); }
        \\struct Heap(*mut i32,i32,bool);
        \\#[blaze::linear] struct Slot(i32,bool);
        \\struct Inner(Slot);
        \\struct Outer(Inner,Slot);
        \\fn alloc(h:&mut Heap,bomb:bool)->Slot {
        \\    log(h.0,if h.2 {9} else {h.1}); h.2=true; Slot(h.1,bomb)
        \\}
        \\impl With<&mut Heap> for Slot {
        \\    fn end(self,h:&mut Heap) {
        \\        let Slot(id,bomb)=self;
        \\        log(h.0,if h.2 && h.1==id {id} else {9}); h.2=false;
        \\        if bomb {raise()}
        \\    }
        \\}
        \\enum Route { #[lang="Continue"] Value(i32), #[lang="Break"] Stop(i32) }
        \\#[lang="branch"] fn split(x:i32)->Route { if x==0 { Route::Stop(x) } else { Route::Value(x) } }
        \\#[lang="from_residual"] fn failure(x:i32)->i32 { x }
        \\fn step(at:i32,n:i32){if at==n {raise()}}
        \\fn work(p:*mut i32,take:bool,at:i32,x:i32)->i32 {
        \\    let mut a=Heap(p,1,false); let mut b=Heap(p,2,false);
        \\    loop {
        \\        step(at,1);
        \\        let first=Inner(alloc(&mut a,at==6));
        \\        step(at,2);
        \\        let pair=Outer(first,alloc(&mut b,at==7));
        \\        step(at,3);
        \\        let y=x?;
        \\        step(at,4);
        \\        if take { let moved=pair.0; }
        \\        step(at,5);
        \\        break;
        \\    }
        \\    1
        \\}
    ;
    for ([_]bool{ false, true }) |take| {
        for (0..8) |at| {
            for (0..2) |x| {
                var arena = heap.ArenaAllocator.init(testing.allocator);
                defer arena.deinit();
                const a = arena.allocator();
                const program = try std.fmt.allocPrint(a, "{s}fn run(p:*mut i32){{work(p,{},{d},{d});}}", .{
                    fixture,
                    take,
                    at,
                    x,
                });
                const digits: i32 = if (at == 1) 0 else if (at == 2) 11 else 1212;
                const caught = at != 0 and (at <= 3 or x != 0 or at >= 6);
                errdefer debug.print("take={} at={d} x={d}\n", .{ take, at, x });
                try unwind.run(a, program, digits + @as(i32, if (caught) 1000000 else 0), false);
                if (!unwind.no_runtime) try audit.expect(.{ .drop_with = 1 });
            }
        }
    }
}
