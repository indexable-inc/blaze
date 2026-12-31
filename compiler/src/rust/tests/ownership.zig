//! packages/site-web/guides/ownership.md. Every pair shares its inputs and expected result.
const std = @import("std");
const rust = @import("../mod.zig");
const programs = @import("programs.zig");
const S = []const u8;

const closure = rust.mono.closure_fixture;
const virtual = rust.mono.virtual_fixture;
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;
// Keep the language items in a Rust dependency. In particular Fn and Drop have Rust receivers.
const base = closure[0..mem.indexOf(u8, closure, "#[unsafe(no_mangle)]").?] ++
    \\impl Duplicable for bool {}
    \\impl Duplicable for u8 {}
    \\impl Duplicable for usize {}
    \\impl<T:PointeeSized> Duplicable for &T {}
    \\#[lang="drop"] pub trait Drop { fn drop(&mut self); }
    \\#[lang="drop_glue"] pub fn glue<T:PointeeSized>(_: &mut T) {}
    \\#[lang="Option"] pub enum Option<T> { #[lang="Some"] Some(T), #[lang="None"] None }
    \\pub use Option::*;
    \\pub enum Result<T,E> { #[lang="Ok"] Ok(T), #[lang="Err"] Err(E) }
    \\pub use Result::*;
    \\#[lang="iterator"] pub trait Iterator { type Item; #[lang="next"] fn next(&mut self) -> Option<Self::Item>; }
    \\#[lang="panic_const_add_overflow"] fn add_overflow()->!{loop{}}
    \\#[lang="panic_const_sub_overflow"] fn sub_overflow()->!{loop{}}
    \\pub fn sum(a:i32,b:i32)->i32 { a+b }
    \\pub fn tick(n:&mut i32)->i32 { *n = *n+1; *n }
    \\
;
const entry =
    \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32 { f() }
;
const imports = "#![no_main] use dep::*;\n";
const coercions = virtual[mem.indexOf(u8, virtual, "#[lang = \"unsize\"]").?..mem.indexOf(u8, virtual, "trait Get").?];
const cart =
    \\struct Item(i32);
    \\struct Cart { item: Item }
    \\
;
const parser =
    \\fn f()->i32 {
    \\    let text = "pear";
    \\    let mut p = Parser { text, used:false };
    \\    let first = p.word();
    \\    let second = p.word();
    \\    if first as *const str == text as *const str && second as *const str != first as *const str { 1 } else { 0 }
    \\}
;
const parseBody = " { if self.used { return \"\"; } self.used = true; self.text } }\n" ++ parser;

const Pair = struct {
    expected: i32,
    blaze: S,
    ordinary: S,
    library: S = "",
};

/// `src` may declare data as the older editions do.
fn inEdition(library: S, src: S, edition: rust.ids.Edition, expected: i32) !void {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    return programs.expectAcross(
        library,
        try @import("../syntax/spelled.zig").spelled(arena.allocator(), edition, src),
        .{ .rust2024, edition },
        expected,
    );
}

fn runPair(rows: *programs.Rows, comptime pair: Pair) void {
    inline for (.{ rust.ids.Edition.blaze2027, rust.ids.Edition.rust2024, rust.ids.Edition.blaze }) |edition| {
        const src = comptime imports ++ (if (edition == .blaze2027) pair.blaze else pair.ordinary) ++ entry;
        rows.check(inEdition(base ++ pair.library, src, edition, pair.expected));
    }
}

test "rust.ownership an upstream generic copies a caller-defined type during instance flow" {
    // A linear type in the dependency enables instance checks, as in blaze_runtime.
    const library = base ++
        \\#[blaze::linear] pub struct Token(pub i32);
        \\pub fn copied<T: Duplicable>(value: &T) -> T { *value }
    ;
    const caller = imports ++
        \\struct Id(i32);
        \\impl Duplicable for Id {}
        \\fn f() -> i32 {
        \\    let Token(n) = Token(37);
        \\    let id = Id(n);
        \\    copied(&id).0
        \\}
    ;
    try programs.expectAcross(library, caller ++ entry, .{ .rust2024, .rust2024 }, 37);
}

test "rust.ownership an upstream generic ends a caller-defined value with a borrowed context" {
    const library = base ++
        \\#[blaze::drop_with] pub trait With<C> { #[blaze::consumes] fn end(self, cx: C); }
        \\pub struct Context<'a>(pub &'a i32);
        \\impl Duplicable for Context<'_> {}
        \\pub fn finish<T>(cx: Context<'_>, value: T) {}
    ;
    const caller = imports ++
        \\#[blaze::linear] struct Ticket<'a>(&'a mut i32);
        \\impl With<Context<'_>> for Ticket<'_> {
        \\    fn end(self, cx: Context<'_>) {
        \\        let Ticket(out) = self;
        \\        *out = *out + *cx.0;
        \\    }
        \\}
        \\fn f() -> i32 {
        \\    let delta = 7;
        \\    let mut total = 30;
        \\    finish(Context(&delta), Ticket(&mut total));
        \\    total
        \\}
    ;
    try programs.expectAcross(library, caller ++ entry, .{ .rust2024, .rust2024 }, 37);
    // Only finish<Ticket> needs contextual drop. Its effect is checked by the returned total.
    try @import("../flow/drops/audit.zig").expect(.{ .drop_with = 1 });
}

test "rust.ownership a package that stands twice in a program ends each copy's values by its own trait" {
    const twice =
        \\#[blaze::drop_with] pub trait With<C> { #[blaze::consumes] fn end(self, cx: C); }
        \\
    ;
    const library = base ++ twice ++
        \\#[blaze::linear] pub struct Owed(pub i32);
        \\impl With<&mut i32> for Owed { fn end(self, cx: &mut i32) { let Owed(n) = self; *cx = *cx + n; } }
    ;
    const caller = imports ++ "mod mine { use dep::*; " ++ twice ++
        \\#[blaze::linear] pub struct Mine(pub i32);
        \\impl With<&mut i32> for Mine { fn end(self, cx: &mut i32) { let Mine(n) = self; *cx = *cx + n + n; } }
        \\}
        \\fn f() -> i32 {
        \\    let mut total = 7;
        \\    { let _a = Owed(10); let _b = mine::Mine(10); }
        \\    total
        \\}
    ;
    try programs.expectAcross(library, caller ++ entry, .{ .rust2024, .rust2024 }, 37);
    // One body, `f`, ends both.
    try @import("../flow/drops/audit.zig").expect(.{ .drop_with = 1 });
}

test "rust.ownership cart and a parser whose result survives the next call" {
    var rows: programs.Rows = .{};
    runPair(&rows, .{
        .expected = 37,
        .blaze = cart ++
            \\fn add(mut cart: Cart, move item: Item) { cart.item = item; }
            \\fn total(cart: Cart) -> i32 { cart.item.0 }
            \\fn f()->i32 {
            \\    let mut cart = Cart { item: Item(0) };
            \\    let item = Item(37);
            \\    add(mut cart, move item);
            \\    let n = total(cart);
            \\    n
            \\}
        ,
        .ordinary = cart ++
            \\fn add(cart: &mut Cart, item: Item) { cart.item = item; }
            \\fn total(cart: &Cart) -> i32 { cart.item.0 }
            \\fn f()->i32 {
            \\    let mut cart = Cart { item: Item(0) };
            \\    let item = Item(37);
            \\    add(&mut cart, item);
            \\    let n = total(&cart);
            \\    n
            \\}
        ,
    });
    runPair(&rows, .{
        .expected = 1,
        .blaze = "struct Parser { text: &str, used: bool } impl Parser { fn word(mut self) -> &str from self.text" ++
            parseBody,
        .ordinary = "struct Parser<'a> { text: &'a str, used: bool } impl<'a> Parser<'a> { fn word(&mut self) -> &'a str" ++ parseBody,
    });
    try rows.end();
}

test "rust.ownership pass a place on, or lend an owned value" {
    var rows: programs.Rows = .{};
    runPair(&rows, .{
        .expected = 37,
        .blaze = "struct X(i32);" ++
            \\fn read(x: X) -> i32 { x.0 }
            \\fn look(x: X) -> i32 { read(x) }
            \\fn reset(mut x: X) { x = X(37); }
            \\fn change(mut x: X) { reset(mut x); }
            \\fn keep(move x: X) -> i32 { look(x) }
            \\fn f()->i32 { let mut x = X(1); change(mut x); if read(x) == 37 { keep(move x) } else { 0 } }
        ,
        .ordinary = "struct X(i32);" ++
            \\fn read(x: &X) -> i32 { x.0 }
            \\fn look(x: &X) -> i32 { read(x) }
            \\fn reset(x: &mut X) { *x = X(37); }
            \\fn change(x: &mut X) { reset(x); }
            \\fn keep(x: X) -> i32 { look(&x) }
            \\fn f()->i32 { let mut x = X(1); change(&mut x); if read(&x) == 37 { keep(x) } else { 0 } }
        ,
    });
    try rows.end();
}

test "rust.ownership match mut changes the next node in a linked list" {
    // The stack supplies the box's storage. Only the box owns the node.
    const list =
        \\struct Node { value:i32, next:Option<Box<Node>> }
        \\fn f()->i32 {
        \\    let mut storage = Storage(Node { value:1, next:None });
        \\    let mut head = Node { value:2, next:Some(Box(&mut storage.0 as *mut Node)) };
        \\
    ;
    const read = " { Some(node) => node.value, None => 0 } }";
    var rows: programs.Rows = .{};
    runPair(&rows, .{
        .library =
        \\#[lang="owned_box"] pub struct Box<T>(pub *mut T);
        \\#[lang="manually_drop"] pub struct Storage<T>(pub T);
        ,
        .expected = 37,
        .blaze = list ++
            "match mut head.next { Some(node) => node.value = 37, None => return 0 } match head.next" ++
            read,
        .ordinary = list ++
            "match &mut head.next { Some(node) => node.value = 37, None => return 0 } match &head.next" ++
            read,
    });
    try rows.end();
}

test "rust.ownership Ord and a generic largest borrow a slice" {
    const order =
        \\#[lang="Ordering"] pub enum Ordering { Less, Equal, Greater }
        \\pub trait Ord { fn cmp(&self, other:&Self) -> Ordering; }
    ;
    const compare =
        \\ { if self.0 < other.0 { Ordering::Less } else if self.0 > other.0 { Ordering::Greater } else { Ordering::Equal } } }
        \\
    ;
    const decide =
        \\    match first.cmp(best) {
        \\        Ordering::Less => best,
        \\        Ordering::Equal => best,
        \\
    ;
    var rows: programs.Rows = .{};
    runPair(&rows, .{
        .library = order ++ coercions,
        .expected = 37,
        .blaze = "struct Rank(i32); impl Ord for Rank { fn cmp(self, other: Self) -> Ordering" ++ compare ++
            \\fn largest<T: Ord>(items: [T]) -> &T {
            \\    match items {
            \\        [] => loop {},
            \\        [only] => &only,
            \\        [first, rest @ ..] => {
            \\            let best = largest(rest);
            \\
        ++ decide ++ "Ordering::Greater => &first } } } } fn f()->i32 { let items = [Rank(9),Rank(37),Rank(2)]; largest(items).0 }",
        .ordinary = "struct Rank(i32); impl Ord for Rank { fn cmp(&self, other: &Self) -> Ordering" ++ compare ++
            \\fn largest<T: Ord>(items: &[T]) -> &T {
            \\    match items {
            \\        [] => loop {},
            \\        [only] => only,
            \\        [first, rest @ ..] => {
            \\            let best = largest(rest);
            \\
        ++ decide ++ "Ordering::Greater => first } } } } fn f()->i32 { let items = [Rank(9),Rank(37),Rank(2)]; largest(&items).0 }",
    });
    try rows.end();
}

test "rust.ownership Iterator changes self and Add consumes both operands" {
    var rows: programs.Rows = .{};
    const next =
        \\ { if self.0 { None } else { self.0 = true; Some(37) } } }
        \\fn f()->i32 {
        \\    let mut it = Once(false);
        \\    let first = it.next();
        \\    match it.next() { Some(n) => 0, None => match first { Some(n) => n, None => 0 } }
        \\}
    ;
    const once = "struct Once(bool); impl Iterator for Once { type Item = i32; ";
    runPair(&rows, .{
        .expected = 37,
        .blaze = once ++ "fn next(mut self) -> Option<i32>" ++ next,
        .ordinary = once ++ "fn next(&mut self) -> Option<i32>" ++ next,
    });
    const plus = "struct Count(i32); impl Add for Count { type Output = Count; ";
    const body = " { Count(sum(self.0, other.0)) } } fn f()->i32 { let a = Count(12); let b = Count(25); (a+b).0 }";
    runPair(&rows, .{
        .library = "#[lang=\"add\"] pub trait Add<Rhs=Self> { type Output; fn add(self, other:Rhs)->Self::Output; }",
        .expected = 37,
        .blaze = plus ++ "fn add(move self, move other: Self) -> Count" ++ body,
        .ordinary = plus ++ "fn add(self, other: Self) -> Count" ++ body,
    });
    try rows.end();
}

test "rust.ownership Drop counts each moved value separately" {
    var rows: programs.Rows = .{};
    const counters =
        \\fn f()->i32 {
        \\    let mut a = 0;
        \\    let mut b = 0;
        \\    {
        \\        let x = Watch(&mut a);
        \\        let y = Watch(&mut b);
        \\
    ;
    const result = " } if a == 1 && b == 1 { 37 } else { 0 } }";
    runPair(&rows, .{
        .expected = 37,
        .blaze =
        \\type Watch(&mut i32)
        \\impl Drop for Watch { fn drop(mut self) { tick(mut *self.0); } }
        \\fn finish(move x: Watch) {}
        \\
        ++ counters ++ "finish(move x); let z = y;" ++ result,
        .ordinary =
        \\struct Watch<'a>(&'a mut i32);
        \\impl Drop for Watch<'_> { fn drop(&mut self) { tick(self.0); } }
        \\fn finish(x: Watch<'_>) {}
        \\
        ++ counters ++ "finish(x); let z = y;" ++ result,
    });
    try rows.end();
}

test "rust.ownership stored closure, trait object and callback" {
    var rows: programs.Rows = .{};
    const stored =
        \\struct Filter<F> { accept:F }
        \\fn f()->i32 {
        \\    let limit = 5;
        \\    let filter = Filter { accept: |x:i32| x > limit };
        \\    if (filter.accept)(6) && !(filter.accept)(4) { 37 } else { 0 }
        \\}
    ;
    runPair(&rows, .{ .expected = 37, .blaze = stored, .ordinary = stored });
    // A call through an object is `given`, which `blaze-2026.11` asks to be written. Who made the object answers for
    // the rest, here nothing.
    inline for (.{
        .{ rust.ids.Edition.blaze2027, "self", "dyn Shape", "x", "" },
        .{ rust.ids.Edition.blaze, "&self", "&dyn Shape", "&x", " / {given}" },
        .{ rust.ids.Edition.rust2024, "&self", "&dyn Shape", "&x", "" },
    }) |x| rows.check(inEdition(base ++ coercions, imports ++
        "trait Shape { fn size(" ++
        x[1] ++
        ") -> i32; } struct Square(i32); impl Shape for Square { fn size(" ++
        x[1] ++
        ") -> i32 { self.0 } } " ++
        "fn area(x: " ++
        x[2] ++
        ") -> i32" ++
        x[4] ++
        " { x.size() } fn f()->i32" ++
        x[4] ++
        " { let x = Square(37); area(" ++
        x[3] ++
        ") } " ++
        "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32" ++
        x[4] ++
        " { f() }", x[0], 37));
    const row = "struct Row(i32); ";
    runPair(&rows, .{
        .expected = 37,
        .blaze = row ++
            \\fn select(row: Row, f: impl Fn(&Row) -> bool) -> bool { f(row) }
            \\fn f()->i32 { let row = Row(37); if select(row, |r| r.0 > 30) { row.0 } else { 0 } }
        ,
        .ordinary = row ++
            \\fn select(row: &Row, f: &impl Fn(&Row) -> bool) -> bool { f(row) }
            \\fn f()->i32 { let row = Row(37); if select(&row, &|r| r.0 > 30) { row.0 } else { 0 } }
        ,
    });
    try rows.end();
}

// A one-element collection makes the three IntoIterator impls observable without an allocator.
const iteration =
    \\pub struct Items(pub i32);
    \\pub struct Single<T>(pub Option<T>);
    \\impl<T> Iterator for Single<T> {
    \\    type Item = T;
    \\    fn next(&mut self)->Option<T> { self.0.take() }
    \\}
    \\impl<T> Option<T> {
    \\    fn take(&mut self)->Option<T> {
    \\        // Exclusive access. Restore a valid value before anything can observe the slot.
    \\        unsafe { let v = read_via_copy(self); write_via_move(self, None); v }
    \\    }
    \\}
    \\#[rustc_intrinsic] unsafe fn read_via_copy<T>(p:*const T)->T;
    \\#[rustc_intrinsic] unsafe fn write_via_move<T>(p:*mut T,v:T);
    \\pub trait IntoIterator {
    \\    type Item;
    \\    type IntoIter:Iterator<Item=Self::Item>;
    \\    #[lang="into_iter"] fn into_iter(self)->Self::IntoIter;
    \\}
    \\impl<'a> IntoIterator for &'a Items {
    \\    type Item=&'a i32; type IntoIter=Single<&'a i32>;
    \\    fn into_iter(self)->Self::IntoIter { Single(Some(&self.0)) }
    \\}
    \\impl<'a> IntoIterator for &'a mut Items {
    \\    type Item=&'a mut i32; type IntoIter=Single<&'a mut i32>;
    \\    fn into_iter(self)->Self::IntoIter { Single(Some(&mut self.0)) }
    \\}
    \\impl IntoIterator for Items {
    \\    type Item=i32; type IntoIter=Single<i32>;
    \\    fn into_iter(self)->Self::IntoIter { Single(Some(self.0)) }
    \\}
;

test "rust.ownership for looks, changes and consumes" {
    var rows: programs.Rows = .{};
    runPair(&rows, .{
        .library = iteration,
        .expected = 37,
        .blaze =
        \\fn f()->i32 {
        \\    let mut items = Items(7);
        \\    let mut before = 0;
        \\    for x in items { before = *x; }
        \\    for x in mut items { *x = 30; }
        \\    for x in move items { return sum(before, x); }
        \\    0
        \\}
        ,
        .ordinary =
        \\fn f()->i32 {
        \\    let mut items = Items(7);
        \\    let mut before = 0;
        \\    for x in &items { before = *x; }
        \\    for x in &mut items { *x = 30; }
        \\    for x in items { return sum(before, x); }
        \\    0
        \\}
        ,
    });
    try rows.end();
}

test "rust.ownership is binds in conditions and guards" {
    var rows: programs.Rows = .{};
    runPair(&rows, .{
        .expected = 37,
        .blaze =
        \\fn f()->i32 {
        \\    let mut opt = Some(37);
        \\    if opt is Some(n) && n > 30 {
        \\        while opt is Some(v) {
        \\            let old = v;
        \\            opt = None;
        \\            match old { 37 if opt is Some(_) => return 0, 37 if opt is None => return old, _ => return 0 }
        \\        }
        \\    }
        \\    0
        \\}
        ,
        .ordinary =
        \\fn f()->i32 {
        \\    let mut opt = Some(37);
        \\    if let Some(n) = &opt && *n > 30 {
        \\        while let Some(v) = &opt {
        \\            let old = *v;
        \\            opt = None;
        \\            match old { 37 if match &opt { Some(_) => false, None => true } => return old, _ => return 0 }
        \\        }
        \\    }
        \\    0
        \\}
        ,
    });
    try rows.end();
}

test "rust.ownership lazy defaults evaluate once on None and Err only" {
    var rows: programs.Rows = .{};
    const library =
        \\pub enum ControlFlow<B,C> { #[lang="Continue"] Continue(C), #[lang="Break"] Break(B) }
        \\pub trait Try { type Output; type Residual; #[lang="branch"] fn branch(self)->ControlFlow<Self::Residual,Self::Output>; }
        \\impl<T> Try for Option<T> { type Output=T; type Residual=(); fn branch(self)->ControlFlow<(),T> { match self { Some(x)=>ControlFlow::Continue(x), None=>ControlFlow::Break(()) } } }
        \\impl<T,E> Try for Result<T,E> { type Output=T; type Residual=E; fn branch(self)->ControlFlow<E,T> { match self { Ok(x)=>ControlFlow::Continue(x), Err(e)=>ControlFlow::Break(e) } } }
    ;
    const start = "fn f()->i32 { let mut calls = 0; ";
    const finish = "if a==7 && b==1 && c==9 && d==2 { calls } else { 0 } }";
    runPair(&rows, .{
        .library = library,
        .expected = 2,
        .blaze = start ++
            \\let a = Some(7) ?? tick(mut calls);
            \\let b = None::<i32> ?? tick(mut calls);
            \\let c = Ok::<i32,i32>(9) ?? tick(mut calls);
            \\let d = Err::<i32,i32>(4) ?? tick(mut calls);
            \\
        ++ finish,
        .ordinary = start ++
            \\let a = match Some(7) { Some(x)=>x, None=>tick(&mut calls) };
            \\let b = match None::<i32> { Some(x)=>x, None=>tick(&mut calls) };
            \\let c = match Ok::<i32,i32>(9) { Ok(x)=>x, Err(e)=>tick(&mut calls) };
            \\let d = match Err::<i32,i32>(4) { Ok(x)=>x, Err(e)=>tick(&mut calls) };
            \\
        ++ finish,
    });
    try rows.end();
}

test "rust.ownership f-string passes an expression to format" {
    // The no_core fixture formats one decimal digit. Check both the template and the evaluated argument.
    const library =
        \\pub mod pre { pub mod rust_2024 {} }
        \\#[prelude_import] use crate::pre::rust_2024::*;
        \\pub struct String(pub u8);
        \\#[macro_export] #[rustc_diagnostic_item="format_macro"]
        \\macro_rules! format {
        \\    ("{}", $value:expr $(,)?) => { $crate::String($crate::sum(48, $value as i32) as u8) };
        \\}
    ;
    var rows: programs.Rows = .{};
    runPair(&rows, .{
        .library = library,
        .expected = 55,
        .blaze = "fn f()->i32 { let n = 6i32; let s:String = f\"{n + 1}\"; s.0 as i32 }",
        .ordinary = "fn f()->i32 { let n = 6i32; let s:String = dep::format!(\"{}\", n + 1); s.0 as i32 }",
    });
    try rows.end();
}

test "rust.ownership a row is a promise, and without one the effects are inferred" {
    const src = struct {
        fn of(comptime written: S) S {
            return "extern \"C\" fn g()->i32 { 37 } fn call(p: extern \"C\" fn()->i32) -> i32" ++
                written ++
                " { p() } fn f()->i32 { call(g) }";
        }
    };
    const Edition = rust.ids.Edition;
    for ([_]struct { Edition, S, bool }{
        .{ .blaze2027, src.of(""), true },
        // A call through a pointer is `given`, which a row has to list.
        .{ .blaze2027, src.of(" / {given}"), true },
        .{ .blaze2027, src.of(" / {panic}"), false },
        .{ .blaze2027, src.of(" / {}"), false },
        // `blaze-2026.11` asks only for a panic to be written. This call is `given`, and the maker's function does not
        // panic.
        .{ .blaze, src.of(""), true },
        .{ .blaze, src.of(" / {panic}"), false },
        .{ .rust2024, src.of(""), true },
    }) |case| {
        errdefer debug.print("{t} {s}\n", .{ case[0], case[1] });
        const source = try mem.concat(
            testing.allocator,
            u8,
            &.{ imports, case[1], "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { f() }" },
        );
        defer testing.allocator.free(source);
        const got = programs.expectAcross(base, source, .{ .rust2024, case[0] }, 37);
        if (case[2]) try got else try testing.expectError(error.EffectViolation, got);
    }
}

test "rust.ownership callers use their own edition in either direction" {
    const items = programs.items ++
        \\#[lang="copy"] pub trait Copy {}
        \\impl Copy for i32 {}
        \\#[lang="drop"] pub trait Drop {}
        \\#[lang="drop_glue"] pub fn glue<T>(_: &mut T) {}
        \\
    ;
    const old = items ++ "pub struct X(pub i32); pub fn put(x:&mut X,y:X){*x=y;} pub fn read(x:&X)->i32{x.0}";
    const new = items ++ "pub type X(pub i32) pub fn put(mut x:X,move y:X){x=y;} pub fn read(x:X)->i32{x.0}";
    const start = imports ++ "fn f()->i32{let mut x=X(2);let y=X(37);";
    const ordinary = start ++ "put(&mut x,y);read(&x)}" ++ entry;
    var rows: programs.Rows = .{};
    rows.check(programs.expectAcross(
        old,
        start ++ "put(mut x,move y);read(x)}" ++ entry,
        .{ .rust2024, .blaze2027 },
        37,
    ));
    rows.check(programs.expectAcross(new, ordinary, .{ .blaze2027, .rust2024 }, 37));
    rows.check(programs.expectAcross(old, ordinary, .{ .rust2024, .blaze }, 37));
    try rows.end();
}

const Refusal = struct { u16, S, S };

fn refused(case: Refusal) !void {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var session = try rust.session.Session.init(a, &.{});
    var product: rust.mono.Product = .{};
    const prefix = programs.items ++
        \\#[lang="copy"] trait Copy {}
        \\impl Copy for i32 {}
        \\#[lang="drop"] trait Drop {}
        \\type X(i32)
        \\
    ;
    errdefer debug.print("expected {d} on {s} in {s}\n", .{ case[0], case[1], case[2] });
    const c = try rust.compile.add(&session, try mem.concat(a, u8, &.{ prefix, case[2] }), &product, .blaze2027, &.{});
    var db = try session.queries(1);
    const report = try rust.check.program(a, testing.allocator, &db, &.{.{ .crate = c }}, .{}, null, .flow, null);
    errdefer for (report.faults) |fault| debug.print("{s} {any}\n", .{ fault.reason, fault.codes });
    var words = mem.splitScalar(u8, case[1], ' ');
    for (report.faults) |fault| {
        if (fault.cause == .cut) continue;
        try testing.expect(fault.codes.len != 0);
        try testing.expectEqual(case[0], fault.codes[0]);
        const at = fault.at orelse return error.MissingLocation;
        const tokens = at.crate.view(at.place.buffer).tokens;
        var i: usize = at.token orelse return error.MissingToken;
        // The diagnostic can start on the borrow or on the place itself.
        if (tokens.tags[i] == .amp or tokens.tags[i] == .kw_mut or tokens.tags[i] == .kw_move) i += 1;
        try testing.expectEqualStrings(words.next() orelse return error.OneFaultMore, at.crate.text(tokens.text.at(i)));
    }
    try testing.expectEqual(null, words.next());
}

test "rust.ownership each unmarked argument of a body is told" {
    var rows: programs.Rows = .{};
    const two =
        "fn reset(mut x: X, mut y: X) { x = X(1); } fn keep(move x: X, move y: X) -> i32 { x.0 } fn f(){ let mut x = X(1); let mut y = X(2); ";
    for ([_]Refusal{
        .{ @backingInt(rust.typed.Code.unmarked_change), "x y", two ++ "reset(x, y); }" },
        .{ @backingInt(rust.typed.Code.unmarked_keep), "x y", two ++ "keep(x, y); }" },
        // Nothing is known of an argument that is wrong already.
        .{ 609, "x", two ++ "reset(x.nope, mut y); }" },
        .{ 609, "x", two ++ "keep(mut x.nope, move y); }" },
        .{ 308, "true", two ++ "let z: X = true; reset(mut z, mut y); }" },
    }) |case| rows.check(refused(case));
    try rows.end();
}

test "rust.ownership each refusal identifies the offending place" {
    const x = "fn f(){ let mut x = X(1); ";
    const keep = "fn keep(move x: X) -> i32 { x.0 } ";
    const reset = "fn reset(mut x: X) { x = X(37); } ";
    const read = "fn read(x: X) -> i32 { x.0 } ";
    var rows: programs.Rows = .{};
    for ([_]Refusal{
        .{ 382, "x", keep ++ read ++ x ++ "keep(move x); read(x); }" },
        .{ @backingInt(rust.typed.Code.unmarked_change), "x", reset ++ x ++ "reset(x); }" },
        .{ @backingInt(rust.typed.Code.unmarked_keep), "x", keep ++ x ++ "keep(x); }" },
        .{ @backingInt(rust.typed.Code.needless_change), "x", read ++ x ++ "read(mut x); }" },
        .{ 507, "x", "fn take(x: X) -> X { x }" },
        .{ 515, "local", "fn bad(a: X) -> &X { let local = X(3); &local }" },
        .{ rust.check.lifetime, "return", "fn wrong(a: X, b: X) -> &X from a { return &b; }" },
        .{ 594, "x", "fn reset(x: X) { x = X(37); }" },
        .{ 499, "x", "fn both(mut a:X, mut b:X) {} " ++ x ++ "both(mut x, mut x); }" },
        .{
            597,
            "text",
            "type Parser(text: &X) fn f()->i32 { let p; { let text = X(3); p = Parser { text: &text }; } p.text.0 }",
        },
    }) |case| rows.check(refused(case));
    try rows.end();
}

test "rust.ownership callback parameters accept captures, items and pointers" {
    var rows: programs.Rows = .{};
    inline for (.{
        \\type Row(i32)
        \\impl Row { fn value(self)->i32 { self.0 } }
        \\fn map<T,U>(x:&T, g:fn(&T)->U)->U { g(x) }
        \\fn f()->i32 {
        \\    let x = Row(5);
        \\    let extra = 32i32;
        \\    let p:fn(&Row)->i32 = Row::value;
        \\    map(&x, |r| r.0 | extra) | map::<Row,i32>(&x, Row::value) | map(&x, p)
        \\}
        ,
        \\type Token(i32)
        \\fn take(move t:Token)->i32 { t.0 }
        \\fn once(move g:fn()->i32)->i32 { g() }
        \\fn f()->i32 { let t = Token(37); let g = move || take(move t); once(move g) }
        ,
        \\fn twice(mut g:impl FnMut()->i32)->i32 { g() | g() }
        \\fn f()->i32 {
        \\    let mut n = 5i32;
        \\    let mut next = || { n = n ^ 33; n };
        \\    twice(mut next)
        \\}
        ,
        \\fn run(g:fn()->i32)->i32 { g() }
        \\fn f()->i32 { let p:fn()->i32 = ||37; let address:fn(&fn()->i32)->i32 = run; address(&p) }
        ,
        \\trait Apply { fn run(self, g:fn(i32)->i32)->i32; }
        \\type N(i32)
        \\impl Apply for N { fn run(self, g:fn(i32)->i32)->i32 { g(self.0) } }
        \\fn twice(x:i32, g:fn(i32)->i32)->i32 { g(g(x)) }
        \\fn f()->i32 { let n = 32i32; N(5).run(|x| twice(x, |y| y | n)) }
        ,
    }) |src| rows.check(programs.expectAcross(base, imports ++ src ++ entry, .{ .rust2024, .blaze2027 }, 37));
    try rows.end();
}

test "rust.ownership stored, mutable and foreign signatures stay pointers" {
    try programs.expectAcross(base, imports ++
        \\type P = fn()->i32;
        \\type Slot(p: fn()->i32)
        \\fn store(move p:P)->Slot { Slot { p } }
        \\fn get(p:&fn()->i32)->fn()->i32 { *p }
        \\fn optional(move p:Option<fn()->i32>)->Option<P> { p }
        \\fn foreign(p:extern "C" fn()->i32)->extern "C" fn()->i32 { p }
        \\fn unchecked(p:unsafe fn()->i32)->unsafe fn()->i32 { p }
        \\extern "C" fn seven()->i32 { 33 }
        \\fn ten()->i32 { 4 }
        \\fn reset(mut p:fn()->i32) { p = ten; }
        \\fn f()->i32 {
        \\    let mut p:fn()->i32 = ||0;
        \\    reset(mut p);
        \\    let s = store(p);
        \\    let a = match optional(Some(s.p)) { Some(g) => g(), None => 0 };
        \\    a | get(&s.p)() | foreign(seven)() | unsafe(contract) { unchecked(ten)() }
        \\}
    ++ entry, .{ .rust2024, .blaze2027 }, 37);
    try programs.expectAcross(base, imports ++
        \\fn pass(p:fn()->i32)->fn()->i32 { p }
        \\fn f()->i32 { let address:fn(fn()->i32)->fn()->i32 = pass; address(||37)() }
    ++ entry, .{ .rust2024, .rust2021 }, 37);
}

test "rust.ownership callback errors name the bad result and the consumed callback" {
    const traits =
        \\#[lang="tuple_trait"] trait Tuple {}
        \\#[lang="fn_once"] #[rustc_paren_sugar] trait FnOnce<A:Tuple> {
        \\    #[lang="fn_once_output"] type Output;
        \\    fn call_once(move self, move args:A)->Self::Output;
        \\}
        \\#[lang="fn_mut"] #[rustc_paren_sugar] trait FnMut<A:Tuple>:FnOnce<A> {}
        \\#[lang="fn"] #[rustc_paren_sugar] trait Fn<A:Tuple>:FnMut<A> {}
    ;
    try refused(.{ 382, "g", traits ++ "fn twice(move g:fn()->i32)->i32 { g() | g() }" });
    try refused(.{
        382,
        "g",
        traits ++ "fn once(move g:fn()->i32)->i32 { g() } fn again(move g:fn()->i32)->i32 { once(move g) | g() }",
    });
    try refused(.{ 308, "wrong", traits ++ "fn run(g:fn(i32)->i32) {} fn f(){ let wrong = false; run(|x| wrong); }" });
    const dyn = programs.items ++ traits ++ "trait Run { fn run(self, g:fn(i32)->i32); } fn f(x:&dyn Run) {}";
    try testing.expectEqualStrings(
        "E0038 callback",
        (try @import("solve.zig").itemsIn(.blaze2027, dyn)) orelse return error.Accepted,
    );
}

test "rust.ownership a callback row checks the closure even without a row on the caller" {
    inline for (.{
        "fn run(g:pure fn()->i32)->i32 { g() } ",
        "fn run(g:fn()->i32 / {})->i32 { 37 } ",
    }) |run| {
        const source = imports ++ run;
        try programs.expectAcross(
            base,
            source ++ "fn f()->i32 { let x = 37; run(||x) }" ++ entry,
            .{ .rust2024, .blaze2027 },
            37,
        );
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var session = try rust.session.Session.init(a, &.{});
        var product: rust.mono.Product = .{};
        const dep = try rust.compile.add(&session, base, &product, .rust2024, &.{});
        // What a pointer does can change from one call to the next, so nobody may keep its answer.
        const held = source ++
            "type Held(g:extern \"C\" fn()->i32) extern \"C\" fn seven()->i32 { 37 } fn f()->i32 { let h = Held(g: seven); run(||(h.g)()) }" ++
            entry;
        try testing.expectError(
            error.EffectViolation,
            rust.compile.onTop(a, &session, held, null, &product, .blaze2027, &.{.{ .name = "dep", .crate = dep }}),
        );
        try testing.expectEqualStrings("Forbidden effect given in callback to run", product.said.fault.?);
        const bad = source ++
            "fn spin()->i32 { loop {} } fn f()->i32 { let x = true; run(||if x { spin() } else { 37 }) }" ++
            entry;
        try testing.expectError(
            error.EffectViolation,
            rust.compile.onTop(a, &session, bad, null, &product, .blaze2027, &.{.{ .name = "dep", .crate = dep }}),
        );
    }
}

test "rust.ownership a specialized callback has no indirect call after optimization" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var session = try rust.session.Session.init(a, &.{});
    var product: rust.mono.Product = .{};
    const dep = try rust.compile.add(&session, base, &product, .rust2024, &.{});
    const source = imports ++
        \\fn apply(g:fn(i32)->i32)->i32 { g(5) }
        \\#[unsafe(no_mangle)] pub extern "C" fn probe(x:i32)->i32 { apply(|y| y|x) }
        \\fn f()->i32 { probe(32) }
    ++ entry;
    try rust.compile.onTop(a, &session, source, null, &product, .blaze2027, &.{.{ .name = "dep", .crate = dep }});
    _ = try @import("../../ir/opt.zig").optimizeModule(a, &product.module);
    for (product.module.functions.items) |func| {
        for (func.insts.items(.op)) |op| try testing.expect(op != .call_indirect);
    }
}

test "rust.ownership a head releases its guards before the arm in 2027" {
    const library = base ++ iteration ++
        \\pub struct D(pub *mut i32, pub i32);
        \\impl Drop for D {
        \\    fn drop(&mut self) { unsafe { *self.0 = *self.0 * 10 + self.1; } }
        \\}
        \\pub fn digit(n:i32,d:i32)->i32 { n*10+d }
        \\pub fn both(a:&D,b:&D)->i32 { a.1+b.1 }
        \\pub fn one(d:&D)->Items { Items(d.1) }
        \\#[macro_export] macro_rules! choose { ($v:expr,$body:block)=>{match $v {1=>$body,_=>{}}} }
    ;
    const start = imports ++ "fn f()->i32 { let mut n=0; ";
    const end = " n }" ++ entry;
    var rows: programs.Rows = .{};
    rows.check(programs.expectAcross(
        library,
        start ++ "match move D(&raw mut n,1) {D(_,x) if n==x=>{n=digit(n,2);},_=>{}}" ++ end,
        .{ .rust2024, .blaze2027 },
        12,
    ));
    // The guard records 1 and the arm records 2. In the nested case the inner guard records 2.
    inline for (.{
        .{ "match D(&raw mut n,1).1 {1=>{n=digit(n,2);},_=>{}}", 21, 21, 12 },
        .{ "match D(&raw mut n,1) {_=>{n=digit(n,2);}}", 21, 21, 12 },
        .{ "match D(&raw mut n,1).1 {1 if n==1=>{n=digit(n,2);},_=>{}}", 1, 1, 12 },
        .{ "match D(&raw mut n,1) {D(_,1) if n==1=>{n=digit(n,2);},_=>{}}", 1, 1, 12 },
        .{ "match both(&D(&raw mut n,1),&D(&raw mut n,2)) {3=>{n=digit(n,3);},_=>{}}", 321, 321, 213 },
        .{ "if let 1=D(&raw mut n,1).1 {n=digit(n,2);}", 21, 21, 12 },
        .{ "if let 0=D(&raw mut n,1).1 {} else {n=digit(n,2);}", 21, 12, 12 },
        .{ "while let 1=D(&raw mut n,1).1 {n=digit(n,2);break;}", 21, 21, 12 },
        .{ "let 0=D(&raw mut n,1).1 else {return digit(n,2);};", 12, 12, 12 },
        .{ "match D(&raw mut n,1).1 {1=>{if let 2=D(&raw mut n,2).1 {n=digit(n,3);}},_=>{}}", 321, 321, 123 },
    }) |row| {
        inline for (.{
            rust.ids.Edition.rust2021,
            rust.ids.Edition.rust2024,
            rust.ids.Edition.blaze2027,
        }, .{ row[1], row[2], row[3] }) |edition, want| {
            rows.check(programs.expectAcross(library, start ++ row[0] ++ end, .{ .rust2024, edition }, want));
        }
    }
    const call = start ++ "dep::choose!(D(&raw mut n,1).1,{n=digit(n,2);});" ++ end;
    inline for (.{ rust.ids.Edition.rust2021, rust.ids.Edition.rust2024 }) |edition| {
        rows.check(programs.expectAcross(library, call, .{ .rust2024, edition }, 21));
    }
    try testing.expectError(error.NameFault, programs.expectAcross(library, call, .{ .rust2024, .blaze2027 }, 21));
    inline for (.{ rust.ids.Edition.rust2021, rust.ids.Edition.rust2024, rust.ids.Edition.blaze2027 }) |edition| {
        const mode = comptime if (edition == .blaze2027) "move " else "";
        rows.check(programs.expectAcross(
            library,
            start ++ "for x in " ++ mode ++ "one(&D(&raw mut n,1)) {n=digit(n,sum(x,1));}" ++ end,
            .{ .rust2024, edition },
            if (edition == .blaze2027) 12 else 21,
        ));
    }
    try rows.end();
}

test "rust.ownership a match arm can take the same lock again" {
    const library = base ++
        \\pub struct Guard(pub *mut i32, pub i32);
        \\impl Drop for Guard { fn drop(&mut self) { unsafe { *self.0=0; } } }
        \\pub fn lock(p:*mut i32)->Guard {
        \\    unsafe { while *p!=0 {} *p=1; }
        \\    Guard(p,37)
        \\}
    ;
    // Fail before the second lock would spin forever on a regression.
    try programs.expectAcross(library, imports ++
        \\fn f()->i32 {
        \\    let mut held=0;
        \\    match lock(&raw mut held).1 {
        \\        37 => {
        \\            if held!=0 { return -1; }
        \\            let again=lock(&raw mut held);
        \\            again.1
        \\        }
        \\        _ => 0
        \\    }
        \\}
    ++ entry, .{ .rust2024, .blaze2027 }, 37);
}

test "rust.ownership text keeps typed holes and a constant template without allocation" {
    const lib = base ++
        \\pub mod pre { pub mod rust_2024 {} }
        \\#[prelude_import] use crate::pre::rust_2024::*;
        \\#[macro_export] #[rustc_builtin_macro(format_args)] macro_rules! render {()=>{}}
        \\#[macro_export] #[rustc_diagnostic_item="format_macro"]
        \\macro_rules! format { ($($arg:tt)*) => { $crate::render!($($arg)*) } }
        \\#[rustc_intrinsic] const fn blaze_text_template<F>() -> &'static str;
        \\#[rustc_intrinsic] fn size_of_val<T: PointeeSized>(v: &T) -> usize;
        \\#[rustc_diagnostic_item="blaze_text"]
        \\pub trait Text { type Holes; const TEMPLATE: &'static str; fn holes(&self)->&Self::Holes; }
        \\impl<F,H> Text for (F,H) {
        \\    type Holes = H;
        \\    const TEMPLATE: &'static str = blaze_text_template::<F>();
        \\    fn holes(&self)->&H { &self.1 }
        \\}
        \\pub struct Id(pub i32);
        \\pub fn sql<'a,T:Text<Holes=(&'a Id,&'a i32)>>(t:T)->i32 {
        \\    let len = size_of_val(T::TEMPLATE);
        \\    if len != 17 { return 1; }
        \\    sum(t.holes().0.0, *t.holes().1)
        \\}
        \\pub fn print<'a,T:Text<Holes=(&'a i32,)>>(t:T)->i32 { *t.holes().0 }
        \\
    ;
    const src = imports ++
        \\fn f()->i32 / {panic} {
        \\    let x = 4;
        \\    if print(f"{x}") != 4 { return 2; }
        \\    let id = Id(32);
        \\    let answer = sql(f"id={id} and n={x | 1:>4}");
        \\    sum(answer, id.0 ^ 32)
        \\}
        \\
    ++ entry;
    try programs.expectAcross(lib, src, .{ .rust2024, .blaze2027 }, 37);
}

test "rust.ownership a code argument runs once and exposes its expression" {
    const lib = base ++
        \\#[rustc_intrinsic] const fn blaze_code_of<F>() -> &'static str;
        \\#[rustc_intrinsic] const fn blaze_source_of<F>() -> &'static str;
        \\#[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U;
        \\pub fn verify<F:FnOnce()->bool>(code check:F)->bool {
        \\    let result = check();
        \\    let (_,len): (*const u8,usize) = unsafe { transmute(blaze_source_of::<F>()) };
        \\    let (_,quoted): (*const u8,usize) = unsafe { transmute(blaze_code_of::<F>()) };
        \\    result && len == 6 && quoted > len
        \\}
        \\pub fn once(code check:fn()->bool)->bool { check() }
        \\
    ;
    const src = imports ++
        \\fn f()->i32 {
        \\    let mut x = 0;
        \\    if !once({ x ^= 1; true }) { return 1; }
        \\    if verify(x == 1) { 37 } else { 2 }
        \\}
        \\
    ++ entry;
    try programs.expectAcross(lib, src, .{ .rust2024, .blaze2027 }, 37);
}

test "rust.ownership omitted exits call the user's Try implementation" {
    var rows: programs.Rows = .{};
    const check =
        \\    sum(sum(done(0).0, done(1).0), sum(done(2).0, extra().0))
        \\}
    ;
    runPair(&rows, .{
        .expected = 37,
        .library =
        \\#[lang="Try"] pub trait Try { type Output; #[lang="from_output"] fn from_output(x:Self::Output)->Self; }
        \\pub struct Score(pub i32);
        \\impl Try for Score { type Output=(); fn from_output(_:())->Self { Score(10) } }
        ,
        .blaze =
        \\fn done(x:i32)->Score { if x == 0 { return; } if x == 1 { return Score(7); }; }
        \\fn f()->i32 { let extra = || -> Score {};
        ++ check,
        .ordinary =
        \\fn done(x:i32)->Score { if x == 0 { return Score::from_output(()); } if x == 1 { return Score(7); } Score::from_output(()) }
        \\fn f()->i32 { let extra = || -> Score { Score::from_output(()) };
        ++ check,
    });
    try rows.end();
}

/// Only Blaze 2027 has the mode `move`, and `type`.
fn tryTypes(comptime mode: S) S {
    return
    \\#[lang="sized"] trait Sized {}
    \\#[lang="copy"] trait Copy {}
    \\#[lang="drop"] trait Drop {}
    \\#[lang="future_trait"] trait Future { #[lang="future_output"] type Output; }
    \\#[lang="Try"] trait Try { type Output; #[lang="from_output"] fn from_output(
    ++ mode ++ "x:Self::Output)->Self; }" ++
        \\impl<E,T> Try for Exit<E,T> { type Output=T; fn from_output(
    ++ mode ++ "x:T)->Self { Exit::Done(x) } } " ++ if (mode.len == 0)
        \\enum Exit<E,T>{Stop(E), Done(T)} struct Other; struct A; struct B; #[lang="error_union"] struct U<M>(M);
    else
        \\type Exit<E,T> { Stop(E) | Done(T) } type Other() type A() type B() #[lang="error_union"] type U<M>(M)
    ;
}

test "rust.ownership only omitted exits with known Try and unit output succeed" {
    const check = @import("solve.zig").checkIn;
    const t = testing;
    const defs = comptime tryTypes("move ");
    inline for (.{
        "fn f()->Exit<i32,()>{}",
        "fn f()->Exit<A|B,()>{return;}",
        "fn f()->Exit<i32,()>{let x=1;}",
    }) |src| {
        errdefer debug.print("{s}\n", .{src});
        try t.expectEqual(null, try check(.blaze2027, src ++ defs));
    }
    inline for (.{
        "fn f()->Exit<i32,()>{1}",
        "fn f()->Exit<i32,()>{()}",
        "fn f()->Exit<i32,()>{return ();}",
        "fn f()->Exit<i32,()>{{}}",
        "fn f()->Exit<i32,()>{let x:Exit<i32,()> = {};x}",
        "fn f()->Exit<(),i32>{}",
        "fn f()->Other{}",
        "fn f<T:Try<Output=()>>()->T{}",
        "fn f<E>()->Exit<E,()>{}",
        "fn f(){let g:fn()->Exit<i32,()> = ||{};}",
    }) |src| {
        errdefer debug.print("{s}\n", .{src});
        try t.expectEqual(.mismatched_types, try check(.blaze2027, src ++ defs));
    }
    inline for (.{
        "fn f()->Other{return;}",
        "fn f()->Exit<(),i32>{return;}",
        "fn f<T:Try<Output=()>>()->T{return;}",
    }) |src| try t.expectEqual(.missing_return_value, try check(.blaze2027, src ++ defs));
    try t.expectEqual(.not_const, try check(.blaze2027, "const fn f()->Exit<i32,()>{}" ++ defs));
    try t.expectEqual(.not_const, try check(.blaze2027, "const fn f()->Exit<i32,()>{return;}" ++ defs));
    const old = comptime tryTypes("");
    for ([_]rust.ids.Edition{ .rust2024, .blaze }) |ed| {
        try t.expectEqual(.mismatched_types, try check(ed, "fn f()->Exit<i32,()>{}" ++ old));
        try t.expectEqual(.missing_return_value, try check(ed, "fn f()->Exit<i32,()>{return;}" ++ old));
    }
}

test "rust.ownership a returned value widens through Try on either exit" {
    const library = base ++
        \\pub enum Route<B,C> { #[lang="Break"] Stop(B), #[lang="Continue"] Go(C) }
        \\#[lang="Try"] pub trait Split {
        \\    type Output; type Residual;
        \\    #[lang="branch"] fn split(self)->Route<Self::Residual,Self::Output>;
        \\    #[lang="from_output"] fn done(x:Self::Output)->Self;
        \\}
        \\impl<T,E> Split for Result<T,E> {
        \\    type Output=T; type Residual=E;
        \\    fn split(self)->Route<E,T> {
        \\        match self { Ok(x)=>Route::Go(x), Err(e)=>Route::Stop(e) }
        \\    }
        \\    fn done(x:T)->Self { Ok(x) }
        \\}
        \\#[lang="error_union"] pub struct U<M:Members>(pub M::Repr);
        \\pub trait Members {type Repr;}
        \\pub enum Pair<X,Y>{First(X),Second(Y)}
        \\impl<X,Y> Members for (X,Y){type Repr=Pair<X,Y>;}
        \\pub trait StopWith<E> { #[lang="from_residual"] fn stop(e:E)->Self; }
        \\impl<T> StopWith<u8> for Result<T,U<(u8,u16)>> {
        \\    fn stop(e:u8)->Self { Err(U::<(u8,u16)>(Pair::First(e))) }
        \\}
        \\pub fn read(fail:bool)->Result<i32,u8> { if fail { Err(12) } else { Ok(25) } }
        \\pub fn score(r:Result<i32,U<(u8,u16)>>)->i32 {
        \\    match r { Ok(n)=>n, Err(u)=>match u.0 { Pair::First(e)=>e as i32, Pair::Second(_)=>0 } }
        \\}
    ;
    const source = imports ++
        \\fn get(fail:bool)->Result<i32,u8|u16> {
        \\    if fail { return read(true); }
        \\    read(false)
        \\}
        \\fn f()->i32 { sum(score(get(true)), score(get(false))) }
    ++ entry;
    try programs.expectAcross(library, source, .{ .rust2024, .blaze2027 }, 37);
}

const endingSupport =
    \\pub enum Route<B,C> { #[lang="Break"] Stop(B), #[lang="Continue"] Go(C) }
    \\#[lang="Try"] pub trait Try {
    \\    type Output;
    \\    type Residual;
    \\    #[lang="branch"] fn branch(self)->Route<Self::Residual,Self::Output>;
    \\    #[lang="from_output"] fn from_output(x:Self::Output)->Self;
    \\}
    \\pub trait Recover<R> { #[lang="from_residual"] fn recover(r:R)->Self; }
    \\impl<T,E> Try for Result<T,E> {
    \\    type Output=T;
    \\    type Residual=Result<!,E>;
    \\    fn branch(self)->Route<Result<!,E>,T> {
    \\        match self { Ok(x)=>Route::Go(x), Err(e)=>Route::Stop(Err(e)) }
    \\    }
    \\    fn from_output(x:T)->Self { Ok(x) }
    \\}
    \\impl<T,E> Recover<Result<!,E>> for Result<T,E> {
    \\    fn recover(r:Result<!,E>)->Self { match r { Err(e)=>Err(e), Ok(x)=>x } }
    \\}
    \\pub fn record(p:*mut i32,d:i32) { unsafe { *p=*p*10+d; } }
    \\
;

pub const ending = base ++
    \\impl<T:PointeeSized> Duplicable for *mut T {}
    \\#[lang="end"] pub trait End: Sized {
    \\    #[lang="end_error"] type Error = !;
    \\    #[lang="end_fn"] fn end(self)->Result<(),Self::Error>;
    \\    #[lang="abandon"] fn abandon(self);
    \\}
++ endingSupport;

pub const provided = base ++
    \\impl<T:PointeeSized> Duplicable for *mut T {}
    \\#[lang="end"] pub trait End: Sized {
    \\    #[lang="end_error"] type Error = !;
    \\    type With = ();
    \\    #[lang="end_fn"] fn end(self, cx:Self::With)->Result<(),Self::Error>;
    \\    #[lang="abandon"] fn abandon(self, cx:Self::With);
    \\}
++ endingSupport;

test "rust.ownership End takes a provider on both success and failure" {
    const library = provided;
    const source = imports ++
        \\type Ticket(i32)
        \\impl End for Ticket {
        \\    type Error=i32;
        \\    type With=*mut i32;
        \\    fn end(move self,move p:*mut i32)->Result<(),i32>{record(p,self.0);Err(self.0)}
        \\    fn abandon(move self,move p:*mut i32){record(p,sum(self.0,5));}
        \\}
        \\fn make(move p:*mut i32,move n:i32)->Ticket{Ticket(n)}
        \\fn work(move p:*mut i32,move other:*mut i32)->Result<(),i32>{
        \\    let pair=(make(p,1),make(p,2));
        \\    Ok(())
        \\}
        \\fn f()->i32{
        \\    let mut n=0;
        \\    let mut scratch=0;
        \\    match move work(&raw mut n,&raw mut scratch){Ok(())=>0,Err(e)=>{record(&raw mut n,e);n}}
        \\}
    ++ entry;
    try programs.expectAcross(library, source, .{ .rust2024, .blaze2027 }, 171);
}

// Each digit identifies a call. Abandon adds five to distinguish it from end.
pub const guard = imports ++
    \\type Guard(*mut i32,i32,bool)
    \\impl End for Guard {
    \\    type Error=i32;
    \\    fn end(move self)->Result<(),i32> {
    \\        record(self.0,self.1);
    \\        if self.2 { Err(self.1) } else { Ok(()) }
    \\    }
    \\    fn abandon(move self) { record(self.0,sum(self.1,5)); }
    \\}
    \\
;

test "rust.ownership Rust drops an End-only payload by abandoning it" {
    const library = ending ++
        \\pub struct Token(pub *mut i32);
        \\impl End for Token {
        \\    type Error=i32;
        \\    fn end(self)->Result<(),i32>{record(self.0,1); Err(1)}
        \\    fn abandon(self){record(self.0,2);}
        \\}
    ;
    try programs.expectAcross(library, imports ++
        \\fn f()->i32 {
        \\    let mut n=0;
        \\    { let token=Some(Token(&raw mut n)); }
        \\    n
        \\}
    ++ entry, .{ .rust2024, .rust2024 }, 2);
}

test "rust.ownership End runs once on each exit and the first error wins" {
    const start = guard ++ "fn work(move p:*mut i32,move take:bool)->Result<(),i32>{";
    const finish = "} fn f()->i32{let mut n=0; let p=&raw mut n; ";
    const read = "match move work(p,true){Ok(())=>n,Err(e)=>{record(p,e);n}}}" ++ entry;
    var rows: programs.Rows = .{};
    inline for (.{
        .{ "let a=Guard(p,1,false); let b=Guard(p,2,false); Ok(())", 21 },
        .{ "let a=Guard(p,1,false); {let b=Guard(p,2,false);} record(p,3); return Ok(());", 231 },
        .{ "let a=Guard(p,1,true); let b=Guard(p,2,true); return Ok(());", 262 },
        .{ "let a=Guard(p,1,true); let b=Guard(p,2,true); Err(4)", 764 },
        .{ "let a=Guard(p,1,true); let b=Guard(p,2,true); b.end()?; record(p,3); Ok(())", 262 },
        .{ "let a=Guard(p,1,false); a.end()?; record(p,2); Ok(())", 12 },
        .{ "let a=Guard(p,1,false); loop {let b=Guard(p,2,false); break;} record(p,3); Ok(())", 231 },
        .{
            "let mut go=true; loop {let a=Guard(p,1,false); if go {go=false;continue;} record(p,2);break;} Ok(())",
            121,
        },
        .{ "let mut a=Guard(p,1,false); a=Guard(p,2,false); record(p,3); Ok(())", 132 },
        .{ "let mut a=Guard(p,1,true); a=Guard(p,2,false); record(p,3); Ok(())", 171 },
    }) |case| {
        rows.check(programs.expectAcross(
            ending,
            start ++ case[0] ++ finish ++ read,
            .{ .rust2024, .blaze2027 },
            case[1],
        ));
    }
    rows.check(programs.expectAcross(ending, start ++
        "let a=Guard(p,1,false); if take {let b=a; b.end()?;} record(p,2); Ok(())" ++ finish ++
        "let _x=work(p,false);" ++ read, .{ .rust2024, .blaze2027 }, 2112));
    try rows.end();
}

test "rust.ownership End visits the active payload in field order and abandons the rest" {
    const source = guard ++
        \\type Pack<T>(T,Guard)
        \\type Slot<T>{Vacant | Full(T)}
        \\fn work(move p:*mut i32)->Result<(),i32>{
        \\    let a=Guard(p,4,false);
        \\    let b=Slot::Full(Pack(([Guard(p,1,false),Guard(p,2,true)],),Guard(p,3,false)));
        \\    Ok(())
        \\}
        \\fn f()->i32{
        \\    let mut n=0;
        \\    match move work(&raw mut n){Ok(())=>0,Err(e)=>{record(&raw mut n,e);n}}
        \\}
    ++ entry;
    try programs.expectAcross(ending, source, .{ .rust2024, .blaze2027 }, 12892);
}

test "rust.ownership a failed End abandons the value already made for return" {
    try programs.expectAcross(ending, guard ++
        \\fn work(move p:*mut i32)->Result<(Guard,Guard),i32> {
        \\    let a=Guard(p,1,true);
        \\    Ok((Guard(p,2,false),Guard(p,3,false)))
        \\}
        \\fn f()->i32 {
        \\    let mut n=0;
        \\    match move work(&raw mut n) { Ok((g,h))=>{g.abandon();h.abandon();0}, Err(e)=>{record(&raw mut n,e);n} }
        \\}
    ++ entry, .{ .rust2024, .blaze2027 }, 1781);
    try programs.expectAcross(ending, guard ++
        \\fn make(move p:*mut i32)->Guard { record(p,3); Guard(p,2,false) }
        \\fn work(move p:*mut i32)->Result<Guard,i32> {
        \\    let a=Guard(p,1,true);
        \\    return Ok(make(p));
        \\}
        \\fn f()->i32 {
        \\    let mut n=0;
        \\    match move work(&raw mut n) { Ok(g)=>{g.abandon();0}, Err(e)=>{record(&raw mut n,e);n} }
        \\}
    ++ entry, .{ .rust2024, .blaze2027 }, 3171);
}

test "rust.ownership End uses Try on a user return type" {
    const library = ending ++
        \\pub enum Exit { Done, Lost(i32) }
        \\impl Try for Exit {
        \\    type Output=();
        \\    type Residual=Result<!,i32>;
        \\    fn branch(self)->Route<Result<!,i32>,()> {
        \\        match self { Exit::Done=>Route::Go(()), Exit::Lost(e)=>Route::Stop(Err(e)) }
        \\    }
        \\    fn from_output(_:())->Self { Exit::Done }
        \\}
        \\impl Recover<Result<!,i32>> for Exit {
        \\    fn recover(r:Result<!,i32>)->Self { match r { Err(e)=>Exit::Lost(e), Ok(x)=>x } }
        \\}
    ;
    try programs.expectAcross(library, guard ++
        \\fn work(move p:*mut i32)->Exit { let a=Guard(p,1,true); Exit::Lost(4) }
        \\fn f()->i32 {
        \\    let mut n=0;
        \\    match move work(&raw mut n) { Exit::Done=>0, Exit::Lost(e)=>{record(&raw mut n,e);n} }
        \\}
    ++ entry, .{ .rust2024, .blaze2027 }, 64);
}

test "rust.ownership End errors join the inferred set and must fit a written set" {
    const check = @import("solve.zig").checkIn;
    const defs =
        \\#[lang="sized"] trait Sized {}
        \\#[lang="copy"] trait Copy {}
        \\#[lang="drop"] trait Drop {}
        \\#[lang="error_union"] type U<M>(M)
        \\type Result<T,E> { #[lang="Ok"] Ok(T) | #[lang="Err"] Err(E) }
        \\#[lang="end"] trait End {
        \\    #[lang="end_error"] type Error=!;
        \\    #[lang="end_fn"] fn end(move self)->Result<(),Self::Error>;
        \\    #[lang="abandon"] fn abandon(move self);
        \\}
        \\type Read() type Write() type Close() type Handle()
        \\impl End for Handle {
        \\    type Error=Close;
        \\    fn end(move self)->Result<(),Close>{ Result::Err(Close()) }
        \\    fn abandon(move self){}
        \\}
        \\fn yes()->bool{true}
        \\
    ;
    try testing.expectEqual(.fallible_static, try check(.blaze2027, "static H:(Handle,)=(Handle(),);" ++ defs));
    try testing.expectEqual(null, try check(.blaze2027, "static H:[Handle;0]=[];" ++ defs));
    inline for (.{
        "fn f(){ let h=Handle(); }",
        "fn f(move x:Envelope<(Handle,)>){ } type Envelope<T>{Empty | Full(T)}",
        "fn f(move x:Pair)->Result<(),Read|Write>{ Result::Ok(()) } type Pair([Handle;2])",
        "fn f(move x:(Handle,Handle))->Handle{x.0}",
        "fn f()->Result<(),Read|Write>{ let h=Handle(); Result::Ok(()) }",
    }) |body| try testing.expectEqual(.end_error, try check(.blaze2027, body ++ defs));
    inline for (.{
        "fn f()->Result<(),Read|Close>{ let h=Handle(); Result::Ok(()) }",
        "fn f(){ let h=Handle(); match move h.end(){ Result::Err(_)=>{},Result::Ok(())=>{} } }",
        "fn f()->Handle{ let h=Handle(); h }",
        "fn f(move x:[Handle;0]){}",
        "fn f(move x:(Handle,))->(Handle,){x}",
        "fn f(move x:(Handle,))->Handle{x.0}",
        "fn f(move x:Bundle)->Handle{x.h} type Bundle(h:Handle)",
        "fn f(move x:(Handle,)){match move x.0.end(){Result::Err(_)=>{},Result::Ok(())=>{}}}",
        "fn caller(){ let _:Result<(),Close>=f(Bundle(Handle())); } type Bundle(Handle) fn f(move x:Bundle)->Result<(),_>{Result::Ok(())}",
        "fn caller(){ let _:Result<(),Read|Close>=f(); } fn f()->Result<(),_>{ let h=Handle(); if yes(){return Result::Err(Read());} Result::Ok(()) }",
    }) |body| try testing.expectEqual(null, try check(.blaze2027, body ++ defs));
}

test "rust.ownership infallible End has the Drop graph including unwind edges" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var session = try rust.session.Session.init(a, &.{});
    var product: rust.mono.Product = .{};
    const dep = try rust.compile.add(&session, ending, &product, .rust2024, &.{});
    const src =
        \\fn dropping() { let a=D(); let b=D(); }
        \\fn ending_both() { let a=E(); let b=E(); }
        \\type D()
        \\impl dep::Drop for D { fn drop(mut self) {} }
        \\type E()
        \\impl dep::End for E {
        \\    type Error=!;
        \\    fn end(move self)->dep::Result<(),!>{ dep::Ok(()) }
        \\    fn abandon(move self){}
        \\}
    ;
    const c = try rust.compile.add(&session, src, &product, .blaze2027, &.{.{ .name = "dep", .crate = dep }});
    var db = try session.queries(1);
    var q = db.worker(a, 0);
    q.current = c.options.id;
    try q.buildIndex();
    const local = try a.create(rust.ty.Types.Local);
    try local.init(a);
    const ts: rust.ty.Types = .{ .global = db.types.global, .local = local };
    var cache: rust.flow.Cache = .{};
    var graphs: [2]rust.graph.Body = undefined;
    for (&graphs, c.children(c.table.root)[0..2]) |*graph, d| {
        const h = try rust.body.lower(a, c, d, c.symbols);
        const typed = try rust.body.check(a, ts, &q, &h);
        const result = try rust.flow.runWithItems(
            a,
            ts,
            &q,
            &cache,
            &h,
            &typed,
            typed.expr_ty[@backingInt(h.value)],
            .blaze2027,
            true,
        );
        try testing.expect(result == .body);
        graph.* = result.body;
    }
    try testing.expectEqual(graphs[0].blocks.len, graphs[1].blocks.len);
    var calls: usize = 0;
    for (graphs[0].blocks, graphs[1].blocks) |left, right| {
        try testing.expectEqual(left.cleanup, right.cleanup);
        const other = right.terminator;
        if (left.terminator == .drop) {
            calls += 1;
            const drop = left.terminator.drop;
            try testing.expect(other == .call);
            const callee = ts.get(other.call.callee.constant.ty).fn_def.def;
            try testing.expect(callee == (if (left.cleanup) q.lang(.abandon) else q.lang(.end_fn)));
            try testing.expectEqual(drop.target, other.call.target orelse return error.MissingSuccessor);
            try testing.expectEqualDeep(drop.unwind, other.call.unwind);
        } else try testing.expectEqualDeep(left.terminator, other);
    }
    try testing.expect(calls >= 2);
}

test "rust.ownership infallible End and Drop emit identical optimized arm64 instructions" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // A release with no payload has the same inputs under both receiver ABIs.
    const release = imports ++
        \\unsafe extern "C" { fn release(); }
        \\type Write()
        \\fn f()->i32 { let w=Write(); 0 }
    ++ entry;
    const identical = try cleanupWords(a, release, "unsafe(ffi){release();}");
    // Where the callee ends up in the image is no difference between the two.
    for (identical) |words| {
        for (words) |*word| {
            if (word.* & 0xfc00_0000 == 0x9400_0000) word.* = 0x9400_0000; // BL
        }
    }
    try testing.expectEqualSlices(u32, identical[0], identical[1]);
}

test "rust.ownership a moved End payload costs no extra arm64 instructions or calls" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const main = imports ++
        \\type Write(*mut i32,i32)
        \\#[unsafe(no_mangle)] pub extern "C" fn main(x:i32,_:*const u8)->i32 {
        \\    let mut n=0;
        \\    { let w=Write(&raw mut n,x); }
        \\    n
        \\}
    ;
    // Drop takes an address, whereas End can use the fields in registers.
    const words = try cleanupWords(arena.allocator(), main, "record(self.0,self.1);");
    try testing.expect(words[1].len <= words[0].len);
    for (words[1]) |word| {
        try testing.expect(word & 0xfc00_0000 != 0x9400_0000); // BL
        try testing.expect(word & 0xffff_fc1f != 0xd63f_0000); // BLR
    }
}

fn cleanupWords(a: mem.Allocator, main: S, comptime action: S) ![2][]u32 {
    var words: [2][]u32 = undefined;
    for ([_]S{
        "impl Drop for Write { fn drop(mut self){" ++ action ++ "} }",
        "impl End for Write { type Error=!; fn end(move self)->Result<(),!>{" ++
            action ++
            " Ok(())} fn abandon(move self){" ++
            action ++
            "} }",
    }, &words) |implementation, *instructions| {
        var session = try rust.session.Session.init(a, &.{});
        var out: rust.mono.Product = .{};
        const dep = try rust.compile.add(&session, ending, &out, .rust2024, &.{});
        try rust.compile.onTop(
            a,
            &session,
            try mem.concat(a, u8, &.{ main, implementation }),
            null,
            &out,
            .blaze2027,
            &.{.{ .name = "dep", .crate = dep }},
        );
        const image = (try @import("../../codegen/native.zig").emit(
            a,
            .aarch64_macos,
            &out.module,
            .speed,
        )).aarch64_macos;
        const offsets = image.fn_byte_offsets.items;
        const stop = if (out.entry + 1 < offsets.len) offsets[out.entry + 1] / 4 else image.code_words;
        instructions.* = try a.dupe(u32, image.words.items[offsets[out.entry] / 4 .. stop]);
        try testing.expect(instructions.len != 0);
    }
    return words;
}

test "rust.ownership a wait in a field's End counts against its owner's effect row" {
    const source = imports ++
        \\unsafe extern "C" { fn wait_for_device() / {block}; }
        \\type Ticket()
        \\type Owner(Ticket)
        \\impl End for Ticket {
        \\    type Error=!;
        \\    fn end(move self)->Result<(),!>{unsafe(ffi){wait_for_device();} Ok(())}
        \\    fn abandon(move self){}
        \\}
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32
    ;
    for ([_]S{ "/ {block}", "/ {}" }, 0..) |row, i| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var session = try rust.session.Session.init(a, &.{});
        var out: rust.mono.Product = .{ .audit_rows = true };
        const dep = try rust.compile.add(&session, ending, &out, .rust2024, &.{});
        const program = try mem.concat(a, u8, &.{ source, row, " {let owner=Owner(Ticket()); 0}" });
        const result = rust.compile.onTop(
            a,
            &session,
            program,
            null,
            &out,
            .blaze2027,
            &.{.{ .name = "dep", .crate = dep }},
        );
        if (i == 0) {
            try result;
            try testing.expectEqual(@import("../effect.zig").bit(.block), out.effects[out.entry]);
        } else {
            try testing.expectError(error.EffectViolation, result);
            try testing.expect(mem.startsWith(u8, out.said.fault.?, "Forbidden effect block"));
        }
    }
}

test "rust.ownership End after a wait can fail the body that waited" {
    const library = ending ++
        \\#[lang="pin"] pub struct Pin<P>(P);
        \\#[lang="Context"] pub struct Cx<'a>(&'a i32);
        \\pub enum Poll<T>{#[lang="Ready"] Ready(T),#[lang="Pending"] Pending}
        \\#[lang="future_trait"] pub trait Future {
        \\    #[lang="future_output"] type Output;
        \\    #[lang="poll"] fn poll(self:Pin<&mut Self>,c:&mut Cx<'_>)->Poll<Self::Output>;
        \\}
        \\pub trait Into {
        \\    type Output;
        \\    type IntoFuture:Future<Output=Self::Output>;
        \\    #[lang="into_future"] fn into_future(self)->Self::IntoFuture;
        \\}
        \\impl<F:Future> Into for F { type Output=F::Output; type IntoFuture=F; fn into_future(self)->F{self} }
        \\#[lang="panic_const_async_fn_resumed"] fn again()->!{loop{}}
        \\#[lang="panic_const_async_fn_resumed_panic"] fn after()->!{loop{}}
        \\pub struct Wait(pub bool);
        \\impl Future for Wait {
        \\    type Output=();
        \\    fn poll(self:Pin<&mut Self>,c:&mut Cx<'_>)->Poll<()> {
        \\        if self.0.0 { self.0.0=false; Poll::Pending } else { Poll::Ready(()) }
        \\    }
        \\}
        \\pub async fn pause() { Wait(true).await }
        \\#[lang="wait_future"] pub fn run<F:Future<Output=T>,T>(mut f:F)->T {
        \\    let n=0;
        \\    loop { match F::poll(Pin(&mut f),&mut Cx(&n)) { Poll::Ready(x)=>break x, Poll::Pending=>{} } }
        \\}
    ;
    try programs.expectAcross(library, guard ++
        \\fn work(move p:*mut i32)->Result<(),i32> {
        \\    let a=Guard(p,1,true);
        \\    pause();
        \\    record(p,3);
        \\    Ok(())
        \\}
        \\fn f()->i32 {
        \\    let mut n=0;
        \\    match move work(&raw mut n) { Ok(())=>0, Err(e)=>{record(&raw mut n,e);n} }
        \\}
    ++ entry, .{ .rust2024, .blaze2027 }, 311);
}

test "rust.ownership given operations use written field methods on the active variant" {
    const library = base ++
        \\#[blaze::given(duplicate)] pub trait Duplicate { fn duplicate(&self) -> Self; }
        \\#[blaze::given(compare)] pub trait Same<R> { fn same(&self, rhs: &R) -> bool; }
        \\pub struct Number(pub i32);
        \\impl Duplicate for Number { fn duplicate(&self) -> Self { Number(self.0 + 1) } }
        \\impl Same<Number> for Number { fn same(&self, rhs: &Number) -> bool { self.0 == rhs.0 } }
    ;
    try programs.expectAcross(library, imports ++
        \\type Pair<T>(first: T, second: T)
        \\type Event<T> { Empty | Data(Pair<T>) }
        \\fn f() -> i32 {
        \\    let before = Event::Data(Pair { first: Number(10), second: Number(25) });
        \\    let after = before.duplicate();
        \\    if after.same(before) { return -1; }
        \\    if after.same(Event::Empty) { return -2; }
        \\    if !after.same(Event::Data(Pair { first: Number(11), second: Number(26) })) { return -3; }
        \\    match after { Event::Empty => 0, Event::Data(p) => sum(p.first.0, p.second.0) }
        \\}
    ++ entry, .{ .rust2024, .blaze2027 }, 37);
}
