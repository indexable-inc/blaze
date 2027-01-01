//! What check says of a constant or static that nothing uses.
const std = @import("std");
const check = @import("../../check.zig");
const Session = @import("../../session.zig").Session;
const S = []const u8;
const Rows = @import("../programs.zig").Rows;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;
const debug = std.debug;

threadlocal var text: S = "";

fn read(_: mem.Allocator, _: S) !S {
    return text;
}

const prelude = @import("../programs.zig").items ++
    \\#[lang="copy"] trait Copy {} #[lang="sync"] unsafe auto trait Sync {} #[lang="drop"] trait Drop { fn drop(&mut self); }
    \\#[lang="panic_fmt"] const fn stop() -> ! { loop {} }
    \\
;

fn report(a: mem.Allocator, more: S, source: S) !check.Report {
    text = try mem.concat(a, u8, &.{ prelude, more, source });
    var s: Session = try .init(a, &.{});
    const c = try s.add(.{
        .symbols = s.symbols,
        .id = @fromBackingInt(0),
        .name = "small",
        .file = "small.rs",
        .read = read,
        .edition = .rust2024,
    });
    var db = try s.queries(1);
    return check.program(a, testing.allocator, &db, &.{.{ .crate = c }}, .{}, null, .flow, null);
}

/// The codes, in the order of the reports.
fn expectCodes(a: mem.Allocator, more: S, source: S, want: []const u16) !void {
    const t = testing;
    errdefer debug.print("{s}\n", .{source});
    const found = try report(a, more, source);
    errdefer for (found.faults) |f| debug.print("{t} {s}\n", .{ f.cause, f.reason });
    var codes: std.ArrayList(u16) = .empty;
    // `cut` repeats that a body was refused.
    for (found.faults) |f| if (f.cause != .cut) try codes.appendSlice(a, if (f.codes.len == 0) &.{0} else f.codes);
    try t.expectEqualSlices(u16, want, codes.items);
}

test "rust.mono a failed associated constant names the dependency and cause" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const found = try report(
        arena.allocator(),
        "",
        "struct Root; impl Root { const SCHEMA: u8 = 1 / 0; } const TABLE: u8 = Root::SCHEMA;",
    );
    try testing.expectEqual(1, found.faults.len);
    const reason = found.faults[0].reason;
    try testing.expect(mem.startsWith(u8, reason, "E0080 "));
    try testing.expect(mem.endsWith(u8, reason, "while evaluating `SCHEMA`"));
}

test "rust.mono a called function whose value moves twice is named, and the constant that calls it" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const found = try report(
        arena.allocator(),
        "",
        "struct N; const fn two(a: N) -> u8 { let _b = a; let _c = a; 1 } " ++
            "struct R; impl R { const X: u8 = two(N); } static S: u8 = two(N); const C: u8 = R::X;",
    );
    var reasons: [2]bool = @splat(false);
    for (found.faults) |f| {
        const one = mem.eql(u8, f.reason, "moved while evaluating `two`");
        const both = mem.eql(u8, f.reason, "moved while evaluating `two` while evaluating `X`");
        if (one or both) try testing.expectEqual(.wrong, f.state);
        if (one) reasons[0] = true;
        if (both) reasons[1] = true;
    }
    try testing.expectEqual(.{ true, true }, .{ reasons[0], reasons[1] });
}

test "rust.mono an argument, a length and a number of a variant say what is wrong with a move in them, once" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const moves = "{ let a = N; let _b = a; let _c = a; 1 }";
    for ([_]struct { S, []const u16 }{
        .{ "fn f(_: K<" ++ moves ++ ">) {}", &.{382} },
        .{ "struct B { x: K<" ++ moves ++ "> }", &.{382} },
        .{ "struct B { x: [u8; " ++ moves ++ "] }", &.{382} },
        .{ "#[repr(u8)] enum E { V = " ++ moves ++ " }", &.{382} },
        .{ "const fn two(a: N) -> u8 { let _b = a; let _c = a; 1 } fn f(_: K<{ two(N) }>) {}", &.{ 382, 382 } },
        // A constant inside others, which do not say it again.
        .{ "fn f(_: [u8; { let _k: [u8; " ++ moves ++ "] = [0; 1]; 1 }]) {}", &.{382} },
        .{
            "struct B { x: [u8; { let _k: [u8; { let _k: [u8; " ++ moves ++ "] = [0; 1]; 1 }] = [0; 1]; 1 }] }",
            &.{382},
        },
        .{ "const A: u8 = { let _k: [u8; " ++ moves ++ "] = [0; 1]; 1 }; fn f(_: K<A>) {}", &.{382} },
        // One with a name inside such a constant, and a function.
        .{ "fn f(_: K<{ const B: u8 = " ++ moves ++ "; B }>) {}", &.{382} },
        .{ "fn f(_: K<{ const fn two(a: N) -> u8 { let _b = a; let _c = a; 1 } two(N) }>) {}", &.{382} },
        .{ "const A: u8 = { const B: u8 = { const C: u8 = " ++ moves ++ "; C }; B };", &.{382} },
        .{ "fn f(_: K<{ const B: u8 = " ++ moves ++ "; const Z: u8 = B; Z }>) {}", &.{382} },
        // In each of these the constant and something inside it have an error of their own, in the same words.
        .{ "const A: N<u8> = { const B: N<u8> = N; N };", &.{ 107, 107 } },
        .{ "impl N { const V: u8 = 1 / 0; } const A: u8 = { const B: u8 = 1 / 0; N::V };", &.{ 80, 80 } },
        .{ "impl N { const V: u8 = 1 / 0; } fn f(_: K<{ const B: u8 = 1 / 0; N::V }>) {}", &.{ 80, 80 } },
        .{ "const A: N<u8> = { impl N { fn a(_: N<u8>) {} } N };", &.{ 107, 107 } },
        .{ "trait Of<T> {} const A: N<u8> = { impl Of<N<u8>> for N {} N };", &.{ 107, 107 } },
        .{ "const A: u8 = { const B: u8 = { let z = 0u8; 1 / z }; let z = 0u8; 2 / z };", &.{ 80, 80 } },
        .{ "impl N { const B: u8 = 1 / 0; } const A: u8 = { const B: u8 = 1 / 0; N::B };", &.{ 80, 80 } },
        .{ "const A: N<u8> = { let _k: [u8; { let _v: N<u8> = N; 1 }] = [0; 1]; N };", &.{ 107, 107 } },
        // What is inside fails because of the constant around it, which has to say so.
        .{ "const A: N<u8> = { let _c = || { let _x = A; }; N };", &.{107} },
        .{ "impl N { const A: N<u8> = { let _c = || { let _x = Self::A; }; N }; }", &.{107} },
        .{ "static F: fn() -> N<u8> = || { let _g = F; N };", &.{107} },
        .{ "const A: N<u8> = { let _k: [u8; { let _x = &A; 1 }] = [0; 1]; N };", &.{ 107, 107 } },
    }) |case| try expectCodes(arena.allocator(), "struct N; struct K<const M: u8>;", case[0], case[1]);
}

test "rust.mono the error of a length names the type that needs it, and not a part of that" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const found = try report(
        arena.allocator(),
        "#[rustc_intrinsic] const fn size_of<T>() -> usize;",
        "struct T { inner: [u8; { let _v: u8 = 256; 3 }] } struct S { y: [u8; size_of::<T>()] } " ++
            "enum E { V { inner: [u8; { let _v: u8 = 256; 3 }] } } struct Q { y: [u8; size_of::<E>()] } " ++
            "struct P<const inner: u8 = { let _v: u8 = 256; 3 }>; struct R { y: [u8; size_of::<P>()] } " ++
            "struct G<inner = [u8; { let _v: u8 = 256; 3 }]>(inner); struct U { y: [u8; size_of::<G>()] }",
    );
    var named: [4]bool = @splat(false);
    for (found.faults) |f| {
        try testing.expect(!mem.endsWith(u8, f.reason, "`inner`"));
        for ([_]S{ "`T`", "`E`", "`P`", "`G`" }, &named) |name, *yes| {
            if (mem.endsWith(u8, f.reason, name)) yes.* = true;
        }
    }
    try testing.expectEqual(@as([4]bool, @splat(true)), named);
}

test "rust.mono an error in a called function names that, also from a closure or a block with items in it" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    for ([_]S{
        "let _c = [0u8; { 1 / 0 }];",
        "let _c = || [0u8; { 1 / 0 }];",
        "{ struct Q; let _c = [0u8; { 1 / 0 }]; }",
        "let _c = || { struct Q; [0u8; { 1 / 0 }] };",
    }) |body| {
        errdefer debug.print("{s}\n", .{body});
        const found = try report(
            arena.allocator(),
            "",
            try fmt.allocPrint(arena.allocator(), "const fn g() -> u8 {{ {s} 1 }} const A: u8 = g();", .{body}),
        );
        var named: usize = 0;
        for (found.faults) |f| named += @intFromBool(mem.endsWith(u8, f.reason, "while evaluating `g`"));
        try testing.expectEqual(1, named);
    }
}

test "rust.mono a number that no type can hold is told once" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const found = try report(
        arena.allocator(),
        "",
        "struct K<const N: u8>; type A = K<0x1_0000_0000_0000_0000_0000_0000_0000_0000>;",
    );
    try testing.expectEqual(1, found.faults.len);
    try testing.expectEqualStrings("overflowing integer constant", found.faults[0].reason);
}

test "rust.mono a constant of the wrong type in a type or an enum is told once" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const more = "struct K<const N: u8>; struct B<const N: bool>;";
    for ([_]S{
        // A literal at an item, which is also evaluated on its own.
        "struct A { x: K<1i16> }",
        "struct A { x: [u8; 'a'] }",
        "struct P<const N: u8 = 1i16>;",
        "enum E { V = 1u8 }",
        "#[repr(u8)] enum E { V = true }",
        "static A: K<-1i16> = K;",
        "fn f(_: K<-1i16>) {}",
        "fn f(_: K<-'a'>) {}",
        "fn f(_: B<-1>) {}",
        "fn f(_: K<\"a\">) {}",
        "fn f(_: K<b\"a\">) {}",
        "fn f(_: K<1.5>) {}",
        "fn f() { let _x: K<\"a\"> = K; }",
        // A length that is checked with the body around it.
        "fn f() { let _x = [0u8; { let _v: u8 = \"1\"; 1 }]; }",
        "fn f() { let _x = [0u8; { let _y = [0u8; { let _v: u8 = \"1\"; 1 }]; 1 }]; }",
        "fn f() { let _c = || [0u8; { let _y = [0u8; { let _v: u8 = \"1\"; 1 }]; 1 }]; }",
        "const A: usize = { let _x = [0u8; { let _v: u8 = \"1\"; 1 }]; 1 };",
        "fn f(_: K<{ const { let _v: u8 = \"1\"; } 1 }>) {}",
        "struct A { x: [u8; { let _x = [0u8; { let _y = [0u8; { let _v: u8 = \"1\"; 1 }]; 1 }]; 1 }] }",
    }) |source| try expectCodes(a, more, source, &.{308});
    // The body around a constant gives it its type. One that is right says nothing of another that is not.
    const method = "struct S; impl S { fn m<const N: u8>(&self) {} } impl S { const X: usize = 1 / 0; }";
    for ([_]struct { S, []const u16 }{
        .{ "fn f() { let _x = [0u8; { let a = S; let _b = a; let _c = a; 1 }]; S.m::<{ 2 + 3 }>(); }", &.{382} },
        .{ "fn f() { S.m::<{ let _v: u8 = \"1\"; 1 }>(); S.m::<{ 2 + 3 }>(); S.m::<{ 2 + 4 }>(); }", &.{308} },
        .{ "fn f() { let _c = || S.m::<{ let _v: u8 = \"1\"; 1 }>(); S.m::<{ 2 + 3 }>(); }", &.{308} },
        .{ "fn f() { let _x = [0u8; -1]; S.m::<{ 2 + 3 }>(); }", &.{600} },
        .{ "fn f() { let _x = [0u8; S::X]; S.m::<{ 2 + 3 }>(); }", &.{80} },
        .{ "fn f() { const A: u8 = 1 / 0; S.m::<{ A }>(); S.m::<{ 2 + 3 }>(); }", &.{80} },
        // What is wrong with the second is told once the first is right. rustc tells both.
        .{ "fn f() { S.m::<{ 1 / 0 }>(); S.m::<{ 2 / 0 }>(); }", &.{80} },
    }) |case| try expectCodes(a, method, case[0], case[1]);
    // In lengths, each error of its own is told.
    try expectCodes(
        a,
        more,
        "fn f() { let _x = [0u8; { let _y = [0u8; { let _v: u8 = \"1\"; 1 }]; let _v: u8 = \"2\"; 1 }]; let _v: u8 = \"3\"; }",
        &.{ 308, 308, 308 },
    );
}

test "rust.mono the lint for a number in a type is heard as rustc hears it" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const more = "struct K<const N: u8>; impl K<0> { fn same() {} }";
    // The greatest numbers of a type fit, and what is allowed wraps.
    for ([_]S{
        "#[repr(i128)] enum E { A = 170141183460469231731687303715884105727 } fn f() -> [u8; (E::A as i128 >> 126) as usize] { [0] }",
        "#[repr(u128)] enum E { A = 0xffffffff_ffffffff_ffffffff_ffffffff }",
        "#[allow(overflowing_literals)] #[repr(usize)] enum E { A = 0x1_0000_0000_0000_0005 } fn f() -> [u8; E::A as usize] { [0; 5] }",
        "#[allow(overflowing_literals)] #[repr(u8)] enum E { A = 0x105 } fn f() -> [u8; E::A as usize] { [0; 5] }",
        "mod m { #![allow(overflowing_literals)] fn f() -> [u8; 0x1_0000_0000_0000_0005] { [0; 5] } }",
        "mod m { #![allow(overflowing_literals)] struct P<const N: u8 = 256>; impl P<0> { fn same() {} } fn f() { <P>::same() } }",
        "fn f() { #[allow(overflowing_literals)] let _ = [0u8; 0x1_0000_0000_0000_0005]; }",
        "fn f() { #[allow(overflowing_literals)] <K<256>>::same(); }",
        "#[warn(unused, overflowing_literals, reason = \"range\")] fn f() { <K<256>>::same(); }",
        "fn f() { #[allow(unused, overflowing_literals)] let _: (K<256>, u8) = (K, 256); }",
        "fn f() { #[allow(overflowing_literals)] <K<{ 256 }>>::same(); }",
        "fn f() { #[deny(overflowing_literals)] { #[allow(overflowing_literals)] <K<256>>::same(); } }",
        "fn f() { #[cfg_attr(all(), allow(overflowing_literals))] let _: (K<256>, u8) = (K, 256); }",
        "fn f() { match 1u8 { #[allow(overflowing_literals)] 1 => <K<256>>::same(), _ => () } }",
        // A literal in such a field hears nothing: `tests/body/integers.zig`.
        "struct S { x: K<0>, y: u8 } fn f(s: S) { match s { S { #[allow(overflowing_literals)] x: K::<256> {}, y: _ } => {} } }",
        "fn f() { #[allow(overflowing_literals)] { static W: u8 = 256; fn g() { <K<256>>::same() } } }",
        "macro_rules! t { () => { <K<256>>::same() } } fn f() { #[allow(overflowing_literals)] { t!(); } }",
        "fn g(#[allow(overflowing_literals)] K::<256> {}: &K<0>) {}",
        "trait T { fn g(#[allow(overflowing_literals)] _x: K<256>, _y: K<256>) -> K<256>; }",
        "trait T { fn g(#[allow(unused)] _x: u8, #[allow(overflowing_literals)] _y: K<256>); }",
        "trait T { fn g(#[allow(overflowing_literals)] _x: K<256>, #[cfg(any())] _y: u8); }",
        "unsafe extern \"C\" { fn g(#[allow(overflowing_literals)] _x: *const K<256>); }",
        "unsafe extern \"C\" { fn g(#[allow(overflowing_literals)] _x: *const K<256>, #[allow(unused)] ...); }",
        "fn f() { let _x = 0 as *const fn(#[allow(overflowing_literals)] K<256>); }",
        "trait T { fn g(#[cfg_attr(all(), allow(overflowing_literals))] _x: K<256>, _y: K<0>); fn h(#[cfg_attr(all(), allow(overflowing_literals))] _x: K<256>, _y: K<0>); }",
        "struct P<#[allow(overflowing_literals)] const N: u8 = 256>;",
    }) |source| try expectCodes(a, more, source, &.{});
    for ([_]S{
        "#[repr(u8)] enum E { A = 0x105 }",
        "struct P<const N: u8 = 256>;",
        "type A = K<256>;",
        "#[forbid(unused, overflowing_literals)] #[allow(overflowing_literals)] type A = K<256>;",
        "fn f() { #[cfg_attr(any(), allow(overflowing_literals))] <K<256>>::same(); }",
        "fn f() { #[cfg_attr(all(), allow(clippy::overflowing_literals))] <K<256>>::same(); }",
        "fn f() { #[forbid(overflowing_literals)] { #[allow(overflowing_literals)] <K<256>>::same(); } }",
        "fn f() { let _: [u8; 0x1_0000_0000_0000_0005] = [0; 5]; }",
        "fn f() { let _ = [0u8; 0x1_0000_0000_0000_0005]; }",
        "fn f() { #[allow(overflowing_literals)] let _y = 1; <K<256>>::same(); }",
        "fn f() { #[allow(overflowing_literals)] { #[deny(overflowing_literals)] <K<256>>::same(); } }",
        "#[allow(overflowing_literals)] #[deny(overflowing_literals)] static W: u8 = 256;",
        "macro_rules! t { () => { <K<256>>::same() } } fn f() { #[allow(overflowing_literals)] t!(); }",
        "macro_rules! t { () => { <K<256>>::same() } } fn f() { #[allow(overflowing_literals)] t!() }",
        "macro_rules! u { () => { 256u8 } } fn f() { #[allow(overflowing_literals)] u!(); }",
        "macro_rules! u { () => { 256u8 } } fn f() { let _ = [#[allow(overflowing_literals)] u!()]; }",
        "fn g(#[allow(overflowing_literals)] _: K<256>) {}",
        "trait T { fn g(#[allow(overflowing_literals)] _x: u8, #[deny(overflowing_literals)] _y: K<256>); }",
        "trait T { fn g(#[allow(overflowing_literals)] _x: u8); fn h(_x: K<256>); }",
        "trait T { fn g(#[allow(overflowing_literals)] _x: K<256>, #[allow(unused)] _y: u8); }",
        "trait T { fn g(#[allow(overflowing_literals)] _x: u8, #[cfg(all())] _y: u8) -> K<256>; }",
        "trait T { fn g(#[allow(overflowing_literals)] _x: K<256>, #[cfg_attr(any(), allow(unused))] _y: u8); }",
        "type A = fn(#[allow(overflowing_literals)] K<256>, #[allow(unused)] u8);",
        "unsafe extern \"C\" { fn g(_: *const K<256>, #[allow(overflowing_literals)] ...); }",
        "struct P<#[allow(overflowing_literals)] T = K<256>>(T);",
    }) |source| {
        errdefer debug.print("{s}\n", .{source});
        var told: usize = 0;
        for ((try report(a, more, source)).faults) |f| {
            const code: check.BodyCode = switch (f.cause) {
                .cut => continue,
                .typed => |code| .{ .typed = code },
                else => if (f.within) |x| x.code else return error.OtherFault,
            };
            try testing.expectEqual(check.BodyCode{ .typed = .integer_out_of_range }, code);
            told += 1;
        }
        try testing.expectEqual(1, told);
    }
}

test "rust.mono every constant and static has a value, used or not" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    var rows: Rows = .{};
    for ([_]struct { []const u16, S }{
        .{
            &.{},
            "const A: u8 = 254 + 1; static B: u8 = A; const C: &u8 = &A; const D: (u8, bool) = (A, true); const E: fn() -> u8 = f; fn f() -> u8 { 1 }",
        },
        .{ &.{80}, "const A: u8 = 255 + 1;" },
        .{ &.{80}, "static A: u8 = 1 / 0;" },
        .{
            &.{80},
            "#[lang=\"begin_panic\"] #[rustc_do_not_const_check] const fn begin<M>(m: M) -> ! { report() } fn report() -> ! { loop {} } const A: u8 = begin(\"a\");",
        },
        .{ &.{80}, "const A: &u8 = &(255 + 1);" },
        .{ &.{80}, "const A: usize = [1usize, 2][3];" },
        .{ &.{80}, "const A: () = stop();" },
        .{ &.{80}, "fn f<T>() { const A: u8 = 255 + 1; }" },
        // The one that fails is told of, and not each that needs it.
        .{ &.{80}, "const A: u8 = B + 1; const B: u8 = 255 + 1;" },
        .{ &.{80}, "const B: u8 = 255 + 1; const A: u8 = B; static C: u8 = A;" },
        // Nobody judges an associated constant before it is used.
        .{ &.{80}, "struct Q; impl Q { const A: u8 = 255 + 1; } const C: u8 = Q::A;" },
        .{ &.{}, "struct Q; impl Q { const A: u8 = 255 + 1; }" },
        .{ &.{}, "const fn f() -> u8 { 255 + 1 } const A: fn() -> u8 = f;" },
        .{ &.{391}, "const A: i32 = B; const B: i32 = A;" },
        .{ &.{80}, "static A: i32 = A;" },
        .{ &.{391}, "static A: i32 = B; static B: i32 = C; static C: i32 = A;" },
        .{ &.{}, "const A: &[(u8, &[u8])] = &[(1, &[2, 3]), (4, &[])]; const B: &[u8] = &*A[0].1;" },
        .{ &.{80}, "const A: &[&[u8]] = &[&[1 / 0]];" },
        .{ &.{80}, "const fn r(n: u32) -> u32 { r(n + 1) } const A: u32 = r(0);" },
        .{ &.{}, "const fn r(n: u32) -> u32 { if n == 0 { 0 } else { r(n - 1) } } const A: u32 = r(120);" },
        .{
            &.{},
            "#[repr(u8)] enum E { A = 254, B, C = 0 } enum F { A = E::B as isize, B = -1 } struct S([u8; 2 + 1]); type T = [u8; 1 / 0];",
        },
        .{ &.{80}, "enum E { A = 1 / 0 }" },
        .{ &.{81}, "enum E { A = 1, B = 0, C }" },
        .{ &.{370}, "#[repr(u8)] enum E { A = 255, B }" },
        .{ &.{391}, "enum E { A = E::A as isize }" },
        .{ &.{80}, "struct S([u8; 1 / 0]);" },
        .{ &.{80}, "fn f() { let x = [0u8; 1 / 0]; }" },
        .{ &.{80}, "fn g<const N: u8>() {} fn f() { g::<{ 1 / 0 }>() }" },
        // An address is no value.
        .{ &.{}, "struct N(&'static N); static A: N = N(&B); static B: N = N(&A);" },
        .{
            &.{80},
            "#[rustc_intrinsic] const unsafe fn transmute<A, B>(a: A) -> B; const A: ! = unsafe { transmute(()) };",
        },
        .{
            &.{},
            "#[rustc_intrinsic] const fn mul_with_overflow<T: Copy>(a: T, b: T) -> (T, bool); const fn m(a: usize, b: usize) -> (usize, bool) { let (x, y) = mul_with_overflow(a as usize, b as usize); (x as usize, y) } const A: (usize, bool) = m(3, 4);",
        },
        .{ &.{}, "const A: u8 = if false { 255 + 1 } else { 0 };" },
        .{ &.{80}, "const A: u8 = if true { 255 + 1 } else { 0 };" },
    }) |case| {
        rows.check(expectCodes(arena.allocator(), "", case[1], case[0]));
        _ = arena.reset(.retain_capacity);
    }
    try rows.end();
}

test "rust.mono the memory of a constant or static is a value of its type" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    var rows: Rows = .{};
    const more =
        "#[rustc_intrinsic] const unsafe fn transmute<A, B>(a: A) -> B; union U<T: Copy> { a: (), b: T } impl Copy for u8 {} impl Copy for usize {}" ++
        "#[lang=\"unsize\"] trait Unsize<T: PointeeSized>: PointeeSized {} #[lang=\"coerce_unsized\"] trait CoerceUnsized<T> {} impl<'a, T: PointeeSized + Unsize<U>, U: PointeeSized> CoerceUnsized<&'a U> for &'a T {} " ++
        "#[lang=\"freeze\"] unsafe auto trait Freeze {} impl<T> !Freeze for Cell<T> {} #[lang=\"unsafe_cell\"] struct Cell<T>(T); #[lang=\"maybe_dangling\"] struct Md<T>(T); struct S<T>(T); unsafe impl<T> Sync for S<T> {} static mut M: u8 = 1; static I: u8 = 1; static T: u8 = 2; enum No {} " ++
        "#[repr(u8)] enum E { A = 1, B(No) = 2, C(bool) = 5 } struct P(u8, bool); trait O { fn m(&self); } impl O for bool { fn m(&self) {} } const fn w(x: &'static bool) -> &'static dyn O { x } ";
    for ([_]struct { u16, S, S }{
        .{ 0, "bool", "1u8" },
        .{ 80, "bool", "2u8" },
        .{ 0, "char", "0x10ffffu32" },
        .{ 80, "char", "0xd800u32" },
        .{ 0, "[bool; 3]", "[0u8, 1, 0]" },
        .{ 80, "[bool; 3]", "[0u8, 1, 2]" },
        .{ 0, "E", "[1u8, 9]" },
        .{ 80, "E", "[2u8, 0]" },
        .{ 0, "E", "[5u8, 1]" },
        .{ 80, "E", "[5u8, 7]" },
        .{ 80, "E", "[3u8, 0]" },
        .{ 80, "&'static u8", "0usize" },
        .{ 80, "&'static u8", "8usize" },
        .{ 80, "&'static u32", "&[1u8, 2, 3, 4]" },
        .{ 0, "&'static ()", "8usize" },
        .{ 80, "&'static ()", "0usize" },
        .{ 0, "*const u8", "0usize" },
        .{ 0, "*const u32", "&1u8" },
        .{ 80, "usize", "&1u8" },
        .{ 80, "(usize, bool)", "(&1u8, true)" },
        .{ 80, "fn()", "0usize" },
        .{ 80, "fn()", "&1u8" },
        .{ 0, "&'static bool", "&1u8" },
        .{ 80, "&'static bool", "&5u8" },
        .{ 80, "&'static P", "&[5u8, 5]" },
        .{ 80, "&'static [u8; 2]", "&1u8" },
        .{ 80, "&'static No", "f as fn()" },
        .{ 80, "S<&'static No>", "&1u8" },
        .{ 0, "&'static [u8]", "(&[1u8, 2], 2usize)" },
        .{ 80, "&'static [u8]", "(&[1u8, 2], 3usize)" },
        .{ 80, "&'static [bool]", "(&[1u8, 2], 2usize)" },
        .{ 80, "&'static [u8]", "(&1u8, 0usize - 1 + 1 + 0x8000_0000_0000_0000)" },
        .{ 0, "*const [u8]", "(1usize, 0x8000_0000_0000_0000usize)" },
        .{ 80, "&'static str", "(&[1u8, 2], 3usize)" },
        .{ 80, "&'static dyn O", "(&1u8, 0usize)" },
        .{ 80, "*const dyn O", "(&1u8, &1u8)" },
        .{ 0, "&'static dyn O", "w(&true)" },
        .{ 80, "&'static dyn O", "w(transmute(&3u8))" },
        .{ 80, "&'static Cell<u8>", "&1u8" },
        .{ 0, "S<Cell<u8>>", "1u8" },
        .{ 80, "&'static mut u8", "&1u8" },
        .{ 80, "&'static mut [u8; 0]", "&1u8" },
        .{ 0, "&'static mut [u8; 0]", "8usize" },
        .{ 80, "&'static mut ()", "&raw const I" },
        .{ 80, "&'static Cell<u8>", "&raw const I" },
        .{ 0, "&'static Cell<()>", "&raw const I" },
        .{ 0, "&'static mut ()", "&raw mut M" },
        .{ 0, "&'static bool", "&raw const M" },
        .{ 0, "&'static bool", "&raw const I" },
        .{ 80, "&'static bool", "&raw const T" },
        .{ 0, "Md<&'static u8>", "8usize" },
        .{ 80, "Md<&'static u8>", "0usize" },
        .{ 80, "S<u8>", "U::<u8> { a: () }" },
        .{ 0, "S<U<u8>>", "U::<u8> { a: () }" },
    }) |case| {
        const a = arena.allocator();
        const source = try fmt.allocPrint(a, "const A: {s} = unsafe {{ transmute({s}) }}; fn f() {{}}", .{
            case[1],
            case[2],
        });
        rows.check(expectCodes(a, more, source, if (case[0] == 0) &.{} else &.{case[0]}));
        _ = arena.reset(.retain_capacity);
    }
    for ([_]struct { u16, S }{
        // What a static holds is looked at once, by its own check, and one can point at itself.
        .{ 0, "struct N(&'static N, bool); static A: N = N(&B, true); static B: N = N(&A, false);" },
        .{
            0,
            "static A: S<&'static mut u8> = S(unsafe { &mut *(&raw mut M) }); static B: S<&'static u8> = S(unsafe { &*(&raw const M) });",
        },
        .{ 80, "static A: S<&'static mut u8> = S(unsafe { transmute(&raw const I) });" },
        .{ 0, "static mut A: &'static mut [u8] = &mut [1, 2];" },
        .{ 80, "static mut A: &'static mut u8 = unsafe { transmute(&5u8) };" },
        .{ 80, "static A: S<&'static Cell<u8>> = S(unsafe { transmute(&5u8) });" },
        // Only a constant looks behind a reference to a static, also when that static was found good.
        .{ 0, "static A: &'static bool = unsafe { transmute(&T) };" },
        .{ 80, "static A: &'static bool = unsafe { transmute(&T) }; const B: &'static &'static bool = &A;" },
        .{
            80,
            "static A: &'static &'static bool = &unsafe { transmute::<&'static u8, &'static bool>(&T) }; const B: &'static &'static &'static bool = &A;",
        },
        .{ 0, "static A: S<Cell<u8>> = S(Cell(1)); const B: &'static bool = unsafe { transmute(&raw const A) };" },
        .{ 391, "struct F(u8, &'static F); static A: F = F(1, B); const B: &'static F = &A;" },
        .{
            0,
            "struct F(u8, *const F); unsafe impl Sync for F {} static A: F = F(1, B); const B: *const F = &raw const A;",
        },
        .{
            0,
            "struct F(Cell<u8>, &'static F); unsafe impl Sync for F {} static A: F = F(Cell(1), B); const B: &'static F = &A;",
        },
        // An address of what can change is fine. Only a static reads it, and nobody writes to it before the program
        // does.
        .{
            0,
            "static A: S<*const u8> = S(&raw const M); const B: *const u8 = &raw const M; static C: u8 = unsafe { M };",
        },
        .{ 80, "const A: u8 = unsafe { M };" },
        .{ 80, "static A: () = unsafe { M = 2 };" },
        .{ 80, "static C: S<Cell<u8>> = S(Cell(1)); const A: u8 = unsafe { *(&raw const C as *const u8) };" },
        .{ 0, "static C: S<Cell<u8>> = S(Cell(1)); static A: u8 = unsafe { *(&raw const C as *const u8) };" },
        .{ 80, "static C: S<Cell<u8>> = S(Cell(1)); static A: () = unsafe { *(&raw const C as *mut u8) = 2 };" },
        // Told once, though both have it.
        .{ 80, "const A: S<bool> = S(unsafe { transmute(3u8) }); const B: &S<bool> = &A;" },
        .{ 0, "struct Q<T>(T); impl<T> Q<T> { const A: bool = unsafe { transmute(3u8) }; }" },
        .{ 80, "struct Q; impl Q { const A: bool = unsafe { transmute(3u8) }; } const B: bool = Q::A;" },
    }) |case| {
        rows.check(expectCodes(arena.allocator(), more, case[1], if (case[0] == 0) &.{} else &.{case[0]}));
        _ = arena.reset(.retain_capacity);
    }
    try rows.end();
}

test "rust.mono a constant keeps memory it asked for only when it makes it global" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    var rows: Rows = .{};
    const more =
        "#[rustc_intrinsic] const unsafe fn const_allocate(a: usize, b: usize) -> *mut u8 { loop {} } #[rustc_intrinsic] const unsafe fn const_deallocate(p: *mut u8, a: usize, b: usize) {} #[rustc_intrinsic] const unsafe fn const_make_global(p: *mut u8) -> *const u8 { p } " ++
        "impl Copy for u8 {} impl Copy for usize {} impl<T: PointeeSized> Copy for *mut T {} const B: &u8 = &3; static S: u8 = 1; fn g() {} " ++
        "const fn al(a: usize, b: usize) -> *mut u8 { unsafe { const_allocate(a, b) } } const unsafe fn de(p: *mut u8, a: usize, b: usize) { const_deallocate(p, a, b) } const unsafe fn mg(p: *mut u8) -> *const u8 { const_make_global(p) } ";
    for ([_]struct { ?u16, S, S }{
        .{ null, "&'static u8", "let p = al(1, 1); *p = 7; &*mg(p)" },
        .{ 0, "&'static u8", "let p = al(1, 1); *p = 7; &*p" },
        .{ 0, "*mut u8", "al(1, 1)" },
        .{ null, "u8", "let p = al(1, 1); *p = 7; *p" },
        .{ 80, "()", "al(1, 3);" },
        .{ 80, "()", "al(1, 0x4000_0000);" },
        .{ null, "()", "al(1, 0x2000_0000); al(1, 0);" },
        .{ null, "()", "let p = al(4, 4); de(p, 4, 4);" },
        .{ 80, "()", "let p = al(4, 4); de(p, 4, 4); de(p, 4, 4);" },
        .{ 80, "()", "let p = al(4, 4); de(p, 2, 4);" },
        .{ 80, "()", "let p = al(4, 4); de(p, 4, 2);" },
        .{ 80, "()", "let mut x = 1u8; de(&mut x, 1, 1);" },
        .{ 80, "()", "let p = al(4, 4); mg(p); de(p, 4, 4);" },
        .{ null, "()", "de(B as *const u8 as *mut u8, 1, 1);" },
        .{ 80, "()", "de(&raw const S as *mut u8, 1, 1);" },
        .{ 80, "()", "de(0usize as *mut u8, 1, 1);" },
        .{ 80, "()", "de(g as fn() as *mut u8, 0, 1);" },
        .{ 80, "()", "mg(0usize as *mut u8);" },
        .{ 80, "()", "let p = al(4, 4); mg(p); mg(p);" },
        .{ 80, "()", "let p = al(4, 4); mg(&raw mut (*(p as *mut [u8; 4]))[1]);" },
        .{ 80, "()", "let mut x = 1u8; mg(&mut x);" },
        .{ 80, "&'static u8", "&*mg(B as *const u8 as *mut u8)" },
        .{ 80, "&'static u8", "let p = al(1, 1); *p = 1; let q = mg(p); *p = 2; &*q" },
        .{ 80, "&'static u8", "let p = al(4, 4); de(p, 4, 4); &*p" },
        .{ 80, "&'static u8", "&*mg(al(1, 1))" },
        .{ null, "&'static [u8; 0]", "&*(mg(al(0, 4)) as *const [u8; 0])" },
    }) |case| {
        const a = arena.allocator();
        const source = try fmt.allocPrint(a, "const A: {s} = unsafe {{ {s} }};", .{ case[1], case[2] });
        rows.check(expectCodes(a, more, source, if (case[0]) |code| &.{code} else &.{}));
        _ = arena.reset(.retain_capacity);
    }
    try rows.end();
}

test "rust.mono a constant takes what the library computes with the C library, and nothing else that is not const" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    var rows: Rows = .{};
    const more =
        "impl Copy for f64 {} impl Copy for f32 {} unsafe extern \"C\" { safe fn slow(x: f64) -> f64; } trait Float: Copy { fn cut(self) -> Self; } impl Float for f64 { fn cut(self) -> f64 { slow(self) } } impl Float for f32 { fn cut(self) -> f32 { self } } " ++
        "#[rustc_intrinsic] #[rustc_do_not_const_check] const fn floor<T: Float>(x: T) -> T { x.cut() } #[rustc_intrinsic] #[rustc_do_not_const_check] const fn fma<T: Float>(x: T, y: T, z: T) -> T { x.cut() } ";
    for ([_]struct { []const u16, S }{
        .{
            &.{},
            "const A: [u8; floor(2.5f64) as usize] = [0; 2]; const B: [u8; fma(2.0f32, 1.5, 1.0) as usize] = [0; 4];",
        },
        .{ &.{15}, "const fn f(x: f64) -> f64 { x.cut() }" },
    }) |case| {
        rows.check(expectCodes(arena.allocator(), more, case[1], case[0]));
        _ = arena.reset(.retain_capacity);
    }
    try rows.end();
}

test "rust.mono nothing writes through a pointer that comes from a shared reference" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    var rows: Rows = .{};
    const more =
        "#[lang = \"freeze\"] unsafe auto trait Freeze {} #[lang = \"unsafe_cell\"] struct Cell<T: ?Sized>(T); impl<T: ?Sized> !Freeze for Cell<T> {} unsafe impl<T: PointeeSized> Freeze for *const T {} unsafe impl<T: PointeeSized> Freeze for *mut T {} unsafe impl<T: PointeeSized> Freeze for &T {} unsafe impl<T: PointeeSized> Freeze for &mut T {} " ++
        "impl Copy for i32 {} impl<T: PointeeSized> Copy for *mut T {} impl<T: PointeeSized> Copy for *const T {} impl<T: PointeeSized> Copy for &T {} struct S(i32); impl S { const fn p(&self) -> *mut i32 { &self.0 as *const i32 as *mut i32 } } ";
    for ([_]struct { bool, S }{
        .{ false, "let mut x = 0i32; let p = &x as *const i32 as *mut i32; *p = 1;" },
        .{ true, "let mut x = 0i32; let p = &raw const x as *mut i32; *p = 1;" },
        .{ false, "let mut x = 0i32; let p = &raw const *&x as *mut i32; *p = 1;" },
        .{ false, "let mut x = 0i32; let r = &mut x; let p = &*r as *const i32 as *mut i32; *p = 1;" },
        .{ false, "let mut x = 0i32; let r = &mut *(&x as *const i32 as *mut i32); *r = 1;" },
        .{ false, "let mut x = S(1); *x.p() = 2;" },
        .{ false, "let mut x = 0i32; let a = [&x as *const i32 as *mut i32; 2]; let b = a; *b[1] = 1;" },
        .{ false, "let mut x = [0i32; 2]; let p = &x as *const [i32; 2] as *mut [i32; 2]; (*p)[1] = 1;" },
        .{ true, "let mut x = 0i32; let m = &raw mut x; let r = &x; *m = 1;" },
        .{ true, "let x = Cell(0i32); let p = &x as *const Cell<i32> as *mut i32; *p = 1;" },
        .{ true, "let x = (0i32, Cell(1i32)); let p = &x as *const (i32, Cell<i32>) as *mut i32; *p = 1;" },
        .{ false, "let x = (0i32, Cell(1i32)); let p = &x.0 as *const i32 as *mut i32; *p = 1;" },
        .{ true, "let mut x = (); let p = &x as *const () as *mut (); *p = ();" },
    }) |case| {
        const a = arena.allocator();
        const source = try fmt.allocPrint(a, "const A: () = unsafe {{ {s} }};", .{case[1]});
        rows.check(expectCodes(a, more, source, if (case[0]) &.{} else &.{80}));
        _ = arena.reset(.retain_capacity);
    }
    try rows.end();
}

test "rust.mono a constant reads no value of a type that has none" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    var rows: Rows = .{};
    const more =
        "#[rustc_intrinsic] const unsafe fn transmute<A, B>(a: A) -> B; impl<T: PointeeSized> Copy for *const T {} enum No {} impl Copy for No {} struct H { n: No } impl Copy for H {} struct K { n: No, v: u8 } impl Copy for K {} impl Copy for u8 {} impl<T: Copy, const N: usize> Copy for [T; N] {} enum O { N, S(No) } impl Copy for O {} union U { a: H, b: (), c: No, d: [No; 0], e: [No; 2], f: O, g: u8, k: K } ";
    for ([_]struct { bool, S }{
        .{ false, "let x = u.a;" },
        .{ false, "let x = u.a.n;" },
        .{ false, "let x = u.c;" },
        .{ true, "let _ = u.a;" },
        .{ true, "let x = &u.a;" },
        .{ true, "let x = u.d;" },
        .{ false, "let x = u.e;" },
        .{ true, "let x = u.f;" },
        .{ true, "let x = U { g: 1 }; let y = x.k.v;" },
        .{ false, "let x = U { g: 1 }; let y = x.k;" },
        .{ false, "let x = &raw const u.c; let y = *x;" },
        .{ false, "let x: [No; 1] = transmute(());" },
        .{ false, "let x = (u.a, 1u8);" },
        .{ false, "let H { n } = u.a;" },
    }) |case| {
        const a = arena.allocator();
        const source = try fmt.allocPrint(a, "const A: () = unsafe {{ let u = U {{ b: () }}; {s} }};", .{case[1]});
        rows.check(expectCodes(a, more, source, if (case[0]) &.{} else &.{80}));
        _ = arena.reset(.retain_capacity);
    }
    try rows.end();
}

test "rust.mono a constant reads numbers only from memory that holds them" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    var rows: Rows = .{};
    const more =
        "impl Copy for i32 {} impl Copy for i64 {} impl Copy for u8 {} impl Copy for usize {} impl<T: PointeeSized> Copy for &T {} impl<T: PointeeSized> Copy for *const T {} union U { a: i32, b: i64, p: &'static u8, n: usize } ";
    for ([_]struct { bool, S }{
        .{ false, "let x = U { a: 1 }; let y = x.b;" },
        .{ true, "let x = U { a: 1 }; let _ = x.b;" },
        .{ true, "let x = U { a: 1 }; let y = x.a;" },
        .{ false, "let x = U { p: &1 }; let y = x.n;" },
        .{ true, "let x = U { p: &1 }; let y = x.p;" },
        .{ false, "let x = U { p: &1 }; let p = &raw const x as *const u8; let y = *p;" },
        .{ true, "let x = U { p: &1 }; let p = &raw const x as *const [usize; 1]; let y = *p;" },
        .{ true, "let x = U { a: 1 }; let p = &raw const x as *const [i64; 1]; let y = *p;" },
    }) |case| {
        const a = arena.allocator();
        const source = try fmt.allocPrint(a, "const A: () = unsafe {{ {s} }};", .{case[1]});
        rows.check(expectCodes(a, more, source, if (case[0]) &.{} else &.{80}));
        _ = arena.reset(.retain_capacity);
    }
    try rows.end();
}

// Every row was run through the pinned rustc.
test "rust.mono a constant inside the types of an item has a value, whatever parameters are in scope" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    var rows: Rows = .{};
    const more = "struct N<const X: usize>; struct W<T>(T); trait I<T> {} trait K { type X; } ";
    for ([_]struct { []const u16, S }{
        .{ &.{80}, "trait T { fn f(a: [(); 0usize - 1]); }" },
        .{ &.{80}, "trait T { fn f(a: N<{ 0usize - 1 }>); }" },
        .{ &.{308}, "trait T { fn f(a: N<{ 1u8 }>); }" },
        .{ &.{572}, "trait T { fn f(a: [(); return]); }" },
        .{ &.{80}, "trait T { const C: [u8; 0usize - 1]; }" },
        .{ &.{80}, "trait T { type X: I<[u8; 0usize - 1]>; }" },
        .{ &.{80}, "trait T where Self: I<[u8; 0usize - 1]> {}" },
        .{ &.{80}, "impl<T> W<T> where T: I<[u8; 0usize - 1]> {}" },
        .{ &.{80}, "impl K for u8 { type X = [u8; 0usize - 1]; }" },
        .{ &.{80}, "struct S<const M: usize = { 0usize - 1 }>;" },
        .{ &.{80}, "struct S<T = [u8; 0usize - 1]>(T);" },
        .{
            &.{},
            "trait T<X> { fn f(a: [X; 2 + 1]) -> N<{ 2 + 1 }>; } struct S<T, const M: usize = { 2 + 1 }>([T; M]);",
        },
        // A constant inside the constant has the same parameters in scope.
        .{
            &.{},
            "struct Kv<Q, const M: usize>(Q); impl<Q> K for Kv<Q, { const { 2 } }> { type X = u8; } impl<Q> K for Kv<Q, { const { 1 } }> { type X = u8; }",
        },
        .{
            &.{119},
            "struct Kv<Q, const M: usize>(Q); impl<Q> K for Kv<Q, { const { 2 - 1 } }> { type X = u8; } impl<Q> K for Kv<Q, { const { 1 } }> { type X = u8; }",
        },
        .{
            &.{},
            "trait Le { const L: usize; } unsafe trait Me<const L: usize>: Le {} const fn lol(n: usize) -> usize { if n < 56 { 1 } else { 1 + 8 - n / 8 } } unsafe impl Me<{ { lol(8) + 8 } }> for usize {} impl Le for usize { const L: usize = { lol(8) + 8 }; } unsafe impl Me<{ { <usize as Le>::L } }> for bool {} impl Le for bool { const L: usize = { <usize as Le>::L }; }",
        },
        // A borrow in the constant of a header does not ask for the header.
        .{
            &.{},
            "trait Le {} unsafe trait Me<const L: usize>: Le {} struct Us(usize); impl Us { const MAX: Us = Us(9); const fn tb(self) -> [u8; 4 + 4] { [0; 4 + 4] } } const fn ln(x: &[u8]) -> usize { 8 } const fn l8(x: &[u8; 8]) -> usize { 8 } impl Le for Us {} unsafe impl Me<{ { ln(&Us::MAX.tb()) + ln(&[0; 8]) } }> for Us {}",
        },
        .{
            &.{},
            "trait Le {} unsafe trait Me<const L: usize>: Le {} struct Us(usize); impl Us { const MAX: Us = Us(9); const fn tb(self) -> [u8; 4 + 4] { [0; 4 + 4] } } const fn ln(x: &[u8]) -> usize { 8 } const fn l8(x: &[u8; 8]) -> usize { 8 } impl Le for Us {} unsafe impl Me<{ { l8(&Us(9).tb()) } }> for Us {}",
        },
        .{
            &.{80},
            "trait Le {} unsafe trait Me<const L: usize>: Le {} struct Us(usize); impl Us { const MAX: Us = Us(9); const fn tb(self) -> [u8; 4 + 4] { [0; 4 + 4] } } const fn ln(x: &[u8]) -> usize { 8 } const fn l8(x: &[u8; 8]) -> usize { 8 } impl Le for Us {} unsafe impl Me<{ { l8(&Us(9).tb()) - 9 } }> for Us {}",
        },
        // An alias is not evaluated, but its types have to be right.
        .{ &.{}, "type A = [u8; 0usize - 1]; type B<T = [u8; 0usize - 1]> = T;" },
        .{ &.{308}, "type A = [u8; { let x: u8 = 1u16; 1 }];" },
        .{ &.{572}, "type A = [u8; return];" },
    }) |case| {
        const a = arena.allocator();
        rows.check(expectCodes(a, more, case[1], case[0]));
        _ = arena.reset(.retain_capacity);
    }
    try rows.end();
}

test "rust.mono generated tables can outlast the scalar budget but endless constants stop" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try expectCodes(a, "",
        \\const fn table() -> [u128; 342] {
        \\    let mut n = 0u128;
        \\    while n < 2000001 { n = n + 1; }
        \\    [n; 342]
        \\}
        \\const T: [u128; 342] = table();
        \\const CHECK: usize = 1 / ((T[341] == 2000001) as usize);
    , &.{});
    const endless = try report(a, "", "const FOREVER: () = loop {};");
    for (endless.faults) |f| if (mem.eql(u8, f.reason, "EvalLimit")) return;
    return error.MissingEvalLimit;
}
