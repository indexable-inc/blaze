const std = @import("std");
const t = std.testing;
const rust = @import("../../mod.zig");
const solve = @import("../solve.zig");
const programs = @import("../programs.zig");
const debug = std.debug;

const parts =
    \\ #[lang="sized"] trait Sized {}
    \\ #[lang="copy"] trait Copy {}
    \\ #[lang="drop"] trait Drop {}
    \\ impl Path { #[blaze::literal] const fn parse(s:&'static str)->Self { Path(s) } }
    \\ fn ls(p:&Path) {}
    \\
;
const defs = parts ++ "type Path(&'static str) type Own(p:Path) type View(p:&'static Path) ";
const older_defs = parts ++ "struct Path(&'static str);";

test "rust.body literal only converts tokens with a known expectation" {
    inline for (.{
        "fn f(){ls(((\"src\")))}",
        "fn f(){take(\"src\")} fn take(move p:Path){}",
        "fn f(){let p:Path=\"src\";let q:&'static Path=\"lib\";}",
        "fn f(){let a=Own{p:\"src\"};let b=View{p:\"lib\"};}",
        "fn f()->Path{\"src\"}",
        "fn f()->&'static Path{return \"src\";}",
        "fn f(){let s=\"src\";let t:&str=s;let u:&str=\"lib\";}",
        "fn f(){let s=pass(\"src\");let t:&str=s;} fn pass<P>(move p:P)->P{p}",
        "fn f(){let s=read(\"src\");let t:&&str=s;} fn read<P>(p:P)->&P{&p}",
        "fn f(){let x:Tag<u8> =\"src\";} type Tag<T>{Text(&'static str) | Other(T)} impl<T> Tag<T>{#[blaze::literal] const fn tag(s:&'static str)->Self{Tag::Text(s)}}",
        "fn f(){let p:&'static Name=\"src\";} type Name() impl Name {#[blaze::literal] const fn name(_: &'static str)->&'static Self{&Name()}}",
    }) |source| {
        errdefer debug.print("{s}\n", .{source});
        try t.expectEqual(null, try solve.checkIn(.blaze2027, source ++ defs));
    }
    try t.expectEqual(null, try solve.withStd(
        \\#[macro_export] #[rustc_builtin_macro] macro_rules! concat {()=>{}}
        \\#[macro_export] #[rustc_builtin_macro] macro_rules! stringify {()=>{}}
    , "fn f(){ls(concat!(\"s\",\"rc\"));ls(stringify!(lib));}" ++ defs));
    inline for (.{
        "fn f(){let s=\"src\";ls(s)}",
        "fn f(){let s=\"src\";take(s)} fn take(move p:Path){}",
        "fn f(){let s=\"src\";let p:Path=s;}",
        "fn f(){let s=\"src\";let p:&Path=s;}",
        "fn f(){let s=\"src\";let a=Own{p:s};}",
        "fn f(){let s=\"src\";let a=View{p:s};}",
        "fn f()->Path{let s=\"src\";s}",
        "fn f()->&'static Path{let s=\"src\";return s;}",
        "fn f(){let p:&mut Path=\"src\";}",
        "fn f(){let p:Plain=\"src\";} type Plain()",
    }) |source| {
        errdefer debug.print("{s}\n", .{source});
        try t.expectEqual(.mismatched_types, try solve.checkIn(.blaze2027, source ++ defs));
    }
    for ([_]rust.ids.Edition{ .rust2024, .blaze }) |ed| {
        try t.expectEqual(.mismatched_types, try solve.checkIn(ed, "fn f(){ls(\"src\")}" ++ older_defs));
        try t.expectEqual(.mismatched_types, try solve.checkIn(ed, "fn f()->Path{\"src\"}" ++ older_defs));
    }
}

test "rust.body literal constructs a value and promotes a borrowed return" {
    try programs.expectSourceIn(.blaze2027,
        \\ #[lang="copy"] trait Copy {} impl Copy for i32 {} #[lang="drop"] trait Drop {}
        \\ type N(i32)
        \\ impl N { #[blaze::literal] const fn n(_: &'static str)->Self { N(37) } }
        \\ fn get()->&'static N { "src" }
        \\ fn take(move n:N)->i32 { n.0 }
        \\ fn f()->i32 { if take("lib") == 37 { get().0 } else { 0 } }
    , 37);
}

test "rust.items literal requires a unique inherent constructor per kind" {
    const method = "requires an inherent fn";
    const signature =
        "requires one &'static str, [T; N] with const N: usize, or integer and returns Self or &'static Self";
    inline for (.{
        .{
            "impl P{#[blaze::literal] const fn a(_: &'static str)->Self{P()}} impl P{#[blaze::literal] const fn b(_: &'static str)->Self{P()}}",
            "duplicate #[blaze::literal] for type",
        },
        .{ "#[blaze::literal] const fn a(_: &'static str)->P{P()}", "#[blaze::literal] " ++ method },
        .{ "impl P{#[blaze::literal] unsafe(ptr) fn a(_: &'static str)->Self{P()}}", "#[blaze::literal] " ++ method },
        .{ "impl P{#[blaze::literal] fn a(_: f32)->Self{P()}}", "#[blaze::literal] " ++ signature },
        .{ "impl P{#[blaze::literal] fn a(move x:[u8;2])->Self{P()}}", "#[blaze::literal] " ++ signature },
        .{
            "impl P{#[blaze::literal] fn a(_:u8)->Self{P()} #[blaze::literal] fn b(_:i32)->Self{P()}}",
            "duplicate #[blaze::literal] for type",
        },
        .{ "impl P{#[blaze::literal] const fn a(_: &str)->Self{P()}}", "#[blaze::literal] " ++ signature },
        .{ "impl P{#[blaze::literal] const fn a(_: &'static str)->u8{0}}", "#[blaze::literal] " ++ signature },
        .{ "impl P{#[blaze::literal] const fn a()->Self{P()}}", "#[blaze::literal] " ++ signature },
    }) |row| {
        errdefer debug.print("{s}\n", .{row[0]});
        try t.expectEqualStrings(
            row[1],
            (try solve.itemsIn(.blaze2027, programs.items ++ "type P()" ++ row[0])) orelse return error.Accepted,
        );
    }
}

test "rust.body literal reports a constant panic on the literal in an unused function" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var session = try rust.session.Session.init(a, &.{});
    var product: rust.mono.Product = .{};
    const source = programs.items ++
        \\ #[lang="copy"] trait Copy {} #[lang="drop"] trait Drop {}
        \\ #[lang="panic_display"] #[rustc_do_not_const_check] const fn fail<T>(_: &T)->! {loop{}}
        \\ type Path()
        \\ impl Path { #[blaze::literal] const fn parse(_: &'static str)->Self { fail(&"expected a relative path") } }
        \\ fn ls(p:&Path){}
        \\ fn unused(){ls("/etc")}
    ;
    const c = try rust.compile.add(&session, source, &product, .blaze2027, &.{});
    var db = try session.queries(1);
    const report = try rust.check.program(a, t.allocator, &db, &.{.{ .crate = c }}, .{}, null, .flow, null);
    errdefer for (report.faults) |fault| debug.print("{s} {any}\n", .{ fault.reason, fault.codes });
    var found = false;
    for (report.faults) |fault| {
        if (fault.cause == .cut) continue;
        try t.expect(!found and fault.certain);
        try t.expectEqualSlices(u16, &.{80}, fault.codes);
        try t.expect(std.mem.indexOf(u8, fault.reason, "expected a relative path") != null);
        const at = fault.at orelse return error.MissingLocation;
        const tokens = at.crate.view(at.place.buffer).tokens;
        try t.expectEqualStrings("\"/etc\"", at.crate.text(tokens.text.at(at.token orelse return error.MissingToken)));
        found = true;
    }
    try t.expect(found);
}

test "rust.body literal two panics and a wrong type in one body are each told" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var session = try rust.session.Session.init(a, &.{});
    var product: rust.mono.Product = .{};
    const source = programs.items ++
        \\ #[lang="copy"] trait Copy {} #[lang="drop"] trait Drop {}
        \\ #[lang="panic_display"] #[rustc_do_not_const_check] const fn fail<T>(_: &T)->! {loop{}}
        \\ type Path() type Name()
        \\ impl Path { #[blaze::literal] const fn parse(_: &'static str)->Self { fail(&"no path") } }
        \\ impl Name { #[blaze::literal] const fn parse(_: &'static str)->Self { fail(&"no name") } }
        \\ fn ls(p:&Path){} fn call(n:&Name){}
        \\ fn unused(){ls("/etc"); let x: i32 = true; call("");}
    ;
    const c = try rust.compile.add(&session, source, &product, .blaze2027, &.{});
    var db = try session.queries(1);
    const report = try rust.check.program(a, t.allocator, &db, &.{.{ .crate = c }}, .{}, null, .flow, null);
    errdefer for (report.faults) |fault| debug.print("{s} {any}\n", .{ fault.reason, fault.codes });
    var n: usize = 0;
    const said = [_]struct { u16, []const u8 }{ .{ 80, "no path" }, .{ 308, "mismatched_types" }, .{ 80, "no name" } };
    for (report.faults) |fault| {
        if (fault.cause == .cut) continue;
        try t.expect(n < said.len);
        try t.expectEqual(said[n][0], fault.codes[0]);
        try t.expectEqualStrings(said[n][1], fault.reason);
        n += 1;
    }
    try t.expectEqual(said.len, n);
}

test "rust.body literal uses the calling edition across crates" {
    try programs.expectAcross(programs.items ++
        \\ #[lang="copy"] pub trait Copy {}
        \\ impl Copy for i32 {}
        \\ #[lang="drop"] pub trait Drop {}
        \\ #[lang="drop_glue"] pub fn glue<T>(_: &mut T) {}
        \\ pub struct Path(i32);
        \\ impl Path { #[blaze::literal] pub const fn parse(_: &'static str)->Self { Path(37) } }
        \\ pub fn read(p:&Path)->i32{p.0}
    ,
        \\ #![no_main] use dep::*;
        \\ #[unsafe(no_mangle)] pub extern "C" fn main()->i32{read("src")}
    , .{ .rust2024, .blaze2027 }, 37);
}

test "rust.items literal belongs to the defining crate even for an allowed foreign impl" {
    const reason = try solve.itemsFrom(programs.items ++
        \\ #[rustc_has_incoherent_inherent_impls] pub struct P;
    ,
        \\ impl dep::P {
        \\     #[rustc_allow_incoherent_impl]
        \\     #[blaze::literal] pub const fn parse(_: &'static str)->Self { dep::P }
        \\ }
    );
    try t.expectEqualStrings("#[blaze::literal] requires a local type", reason orelse return error.Accepted);
}

const forms =
    \\ type Label()
    \\ impl Label {
    \\     #[blaze::literal] fn text(_: &'static str) -> Self { Label() }
    \\     #[blaze::literal] fn number(_: i8) -> Self { Label() }
    \\     #[blaze::literal] fn many<const N:usize>(move values:[Label;N]) -> Self { Label() }
    \\ }
    \\ type Small<T>(T)
    \\ impl<T> Small<T> {
    \\     #[blaze::literal] fn list<const N:usize>(move values:[T;N]) -> Self { loop {} }
    \\ }
;

test "rust.body literal selects by kind and passes the element expectation" {
    inline for (.{
        "fn f()->Label{[\"a\",-128,127]}",
        "fn f()->Small<Label>{[\"a\",\"b\"]}",
        "fn f()->Small<Small<Label>>{[[1],[],[\"a\"]]}",
        "fn f<T>(move x:T)->Small<T>{[x]}",
        "fn f()->Small<u8>{[]}",
        "fn f(){read(\"text\")} fn read(x:Label){}",
    }) |src| {
        errdefer debug.print("{s}\n", .{src});
        try t.expectEqual(null, try solve.checkIn(.blaze2027, src ++ defs ++ forms));
    }
    inline for (.{ "128", "-129" }) |number|
        try t.expectEqual(
            .integer_out_of_range,
            try solve.checkIn(.blaze2027, "fn f()->Label{" ++ number ++ "}" ++ defs ++ forms),
        );
    try t.expectEqual(.not_const, try solve.checkIn(.blaze2027, "const fn f()->Label{1}" ++ defs ++ forms));
    try t.expectEqual(.mismatched_types, try solve.checkIn(.blaze2027, "fn f()->Label{let a=[1];a}" ++ defs ++ forms));
}

test "rust.body literal integer limits include the sign and the full u128 range" {
    const bytes = "type Byte() impl Byte { #[blaze::literal] fn byte(_:u8)->Self {Byte()} }";
    inline for (.{ "-1", "256" }) |number|
        try t.expectEqual(
            .integer_out_of_range,
            try solve.checkIn(.blaze2027, "fn f()->Byte{" ++ number ++ "}" ++ defs ++ bytes),
        );
    try t.expectEqual(null, try solve.checkIn(.blaze2027, "fn f()->Byte{255}" ++ defs ++ bytes));
    try t.expectEqual(
        null,
        try solve.checkIn(
            .blaze2027,
            "fn f()->Wide{340282366920938463463374607431768211455} type Wide() impl Wide { #[blaze::literal] fn wide(_:u128)->Self {Wide()} }" ++ defs,
        ),
    );
}

test "rust.body literal evaluates elements before the list in source order" {
    try programs.expectAcross(programs.items ++
        \\ #[lang="copy"] pub trait Copy {} impl Copy for i32 {}
        \\ #[lang="drop"] pub trait Drop {}
        \\ #[lang="drop_glue"] pub fn glue<T>(_: &mut T) {}
        \\ static mut LOG:i32=0;
        \\ pub struct Step;
        \\ impl Step { #[blaze::literal] fn record(n:i32)->Self { unsafe {LOG=LOG*10+n;} Step } }
        \\ pub struct Trace(pub i32);
        \\ impl Trace { #[blaze::literal] fn finish<const N:usize>(_: [Step;N])->Self { Trace(unsafe{LOG}) } }
    ,
        \\ #![no_main] use dep::*;
        \\ #[unsafe(no_mangle)] pub extern "C" fn main()->i32 { let log:Trace=[3,7]; log.0 }
    , .{ .rust2024, .blaze2027 }, 37);
}

test "rust.body literal promotes numbers and lists with their inferred length" {
    try programs.expectSourceIn(.blaze2027,
        \\ #[lang="copy"] trait Copy {} impl Copy for i32 {} impl Copy for u8 {}
        \\ #[lang="drop"] trait Drop {}
        \\ type Score(i32)
        \\ impl Score {
        \\     #[blaze::literal] const fn number(n:i32)->Self { Score(n) }
        \\     #[blaze::literal] const fn size<const N:usize>(move xs:[u8;N])->Self { Score(N as i32) }
        \\ }
        \\ fn f()->i32 { let n:Score=32; let a:Score=[1,2,3,4]; let b:Score=[4;1]; n.0 ^ a.0 ^ b.0 }
    , 37);
    const known =
        "type Size() impl Size { #[blaze::literal] const fn count<const N:usize>(move xs:[u8;N])->Self {Size()} }";
    try t.expectEqual(.not_const, try solve.checkIn(.blaze2027, "fn f(n:u8)->Size{[n]}" ++ defs ++ known));
}

test "rust.body literal charges the caller for the constructor's effects" {
    const prefix = programs.items ++
        \\ #[lang="copy"] trait Copy {} impl Copy for i32 {} #[lang="drop"] trait Drop {}
        \\ type Code(i32)
        \\ #[unsafe(no_mangle)] pub extern "C" fn main()->i32 / {} { let n:Code=37; n.0 }
    ;
    inline for (.{ "Code(n)", "loop{}" }, 0..) |body, i| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        var product: rust.mono.Product = .{};
        const source = prefix ++ "impl Code {#[blaze::literal] fn make(n:i32)->Self{" ++ body ++ "}}";
        const result = rust.compile.singleEdition(arena.allocator(), source, null, &product, .blaze2027);
        if (i == 0) try result else try t.expectError(error.EffectViolation, result);
    }
}

test "rust.body literal checks constant list panics before code generation" {
    try t.expectEqual(.literal_panic, try solve.checkIn(.blaze2027,
        \\ fn unused()->Size { [1,2] }
        \\ #[lang="panic_display"] #[rustc_do_not_const_check] const fn fail<T>(_: &T)->! {loop{}}
        \\ type Size()
        \\ impl Size {
        \\     #[blaze::literal] const fn size<const N:usize>(move data:[u8;N])->Self { fail(&"bad list") }
        \\ }
    ++ defs ++ "impl Copy for u8{}"));
}
