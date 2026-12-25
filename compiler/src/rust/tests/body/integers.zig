const std = @import("std");
const debug = std.debug;
const fmt = std.fmt;
const mem = std.mem;
const testing = std.testing;

test "rust.ext_types integer literals and shadowing" {
    const check = @import("../solve.zig").check;
    const Case = struct { []const u8, ?@import("../../body/typed.zig").Code };
    for ([_]Case{
        .{ "fn f()->u1{1}", null },
        .{ "fn f()->u1{2}", .integer_out_of_range },
        .{ "fn f()->u7{0x7f_u7}", null },
        .{ "fn f()->u3{0b1000_u3}", .integer_out_of_range },
        .{ "fn f()->i3{-4i3}", null },
        .{ "fn f()->i3{-5}", .integer_out_of_range },
        .{ "fn f()->i3{4i3}", .integer_out_of_range },
        .{ "fn f()->u24{let x=16777216;x}", .integer_out_of_range },
        .{ "fn f()->u127{170141183460469231731687303715884105727u127}", null },
        .{ "fn f()->u128{340282366920938463463374607431768211455u128}", null },
        .{ "fn f()->u7{1u3}", .mismatched_types },
        .{ "fn f()->u7{true} type u7=bool;", null },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        try testing.expectEqual(case[1], try check(case[0]));
    }
}

/// The first number that a type of `bits` cannot hold, and the last one that it can.
fn edge(a: mem.Allocator, bits: u8, signed: bool, form: []const u8, over: u1) ![]const u8 {
    const n = (@as(u256, 1) << @intCast(bits - @intFromBool(signed))) - 1 + over;
    return mem.replaceOwned(u8, a, form, "N", try fmt.allocPrint(a, "{d}", .{n}));
}

test "rust.body a number is refused where its type cannot hold it" {
    const solve = @import("../solve.zig");
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]struct { []const u8, u8 }{
        .{ "8", 8 },
        .{ "16", 16 },
        .{ "32", 32 },
        .{ "64", 64 },
        .{ "128", 128 },
        .{ "size", 64 },
    }) |width| {
        for ([_]bool{ false, true }) |signed| {
            const name = try fmt.allocPrint(a, "{c}{s}", .{ @as(u8, if (signed) 'i' else 'u'), width[0] });
            // More digits than any type has are refused before there is a type.
            if (width[1] == 128 and !signed) continue;
            for ([_][]const u8{
                "fn f()->T{N}",               "fn f()->T{NT}",                   "const C:T=N;",
                "static S:T=N;",              "fn f(x:T){match x{N=>(),_=>()}}", "fn f(x:T){match x{0..=N=>(),_=>()}}",
                "fn f(){let x=N;let _:T=x;}", "fn f()->[T;1]{[N]}",              "fn f()->T{(N)}",
            }) |form| {
                const typed = try mem.replaceOwned(u8, a, form, "T", name);
                errdefer debug.print("{s} {s}\n", .{ name, form });
                try testing.expectEqual(null, try solve.check(try edge(a, width[1], signed, typed, 0)));
                try testing.expectEqual(
                    .integer_out_of_range,
                    try solve.check(try edge(a, width[1], signed, typed, 1)),
                );
            }
            // The least number has one more than the greatest.
            if (signed) {
                for ([_][]const u8{
                    "fn f()->T{-N}",   "fn f()->T{-NT}",
                    "const C:T=-(N);", "fn f(x:T){match x{-N=>(),_=>()}}",
                }) |form| {
                    const typed = try mem.replaceOwned(u8, a, form, "T", name);
                    errdefer debug.print("{s} {s}\n", .{ name, form });
                    try testing.expectEqual(null, try solve.check(try edge(a, width[1], signed, typed, 1)));
                    const least = (@as(u256, 1) << @intCast(width[1] - 1)) + 1;
                    try testing.expectEqual(
                        .integer_out_of_range,
                        try solve.check(try mem.replaceOwned(
                            u8,
                            a,
                            typed,
                            "N",
                            try fmt.allocPrint(a, "{d}", .{least}),
                        )),
                    );
                }
            }
        }
    }
}

test "rust.body the lint for numbers that do not fit is heard as rustc hears it" {
    const solve = @import("../solve.zig");
    const Case = struct { []const u8, bool };
    const wrong: ?@import("../../body/typed.zig").Code = .integer_out_of_range;
    for ([_]Case{
        .{ "#[allow(overflowing_literals)] fn f()->u8{256}", true },
        .{ "#[warn(overflowing_literals)] fn f()->u8{256}", true },
        .{ "#[allow(unused, overflowing_literals, reason=\"x\")] fn f()->u8{256}", true },
        .{ "#[allow(unused)] fn f()->u8{256}", false },
        .{ "#![allow(overflowing_literals)] fn f()->i32{0xffff_ffff}", true },
        .{ "#![allow(overflowing_literals)] #[deny(overflowing_literals)] fn f()->i32{0xffff_ffff}", false },
        .{ "#![deny(overflowing_literals)] #[allow(overflowing_literals)] fn f()->u8{256}", true },
        .{ "#![forbid(overflowing_literals)] #[allow(overflowing_literals)] fn f()->u8{256}", false },
        .{ "#[forbid(overflowing_literals)] fn f(){#[allow(overflowing_literals)] let _:u8=256;}", false },
        .{ "fn f(){#![forbid(overflowing_literals)] #[warn(overflowing_literals)] let _:u8=256;}", false },
        .{ "fn f(){#![deny(overflowing_literals)] #[allow(overflowing_literals)] let _:u8=256;}", true },
        .{ "#[allow(overflowing_literals)] fn f(){#[forbid(overflowing_literals)] let _:u8=1;let _:u8=256;}", true },
        .{
            "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{#[forbid(overflowing_literals)] 0=>1,_=>256}}",
            true,
        },
        .{
            "#![forbid(overflowing_literals)] #[deny(overflowing_literals)] fn f(){#[allow(overflowing_literals)] let _:u8=256;}",
            false,
        },
        .{ "fn f()->u8{#![allow(overflowing_literals)] 256}", true },
        .{ "fn f(){#[allow(overflowing_literals)] let _:u8=256;}", true },
        .{ "fn f(){#[allow(overflowing_literals)] let _:u8=1;let _:u8=256;}", false },
        .{ "#[allow(overflowing_literals)] fn f(){#[deny(overflowing_literals)] let _:u8=256;}", false },
        .{ "fn f(x:u8)->u8{match x{#[allow(overflowing_literals)] 0=>256,_=>0}}", true },
        .{ "fn f(x:u8)->u8{match x{#[allow(overflowing_literals)] 0=>1,_=>256}}", false },
        .{ "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{256=>1,_=>0}}", true },
        .{ "#[allow(clippy::overflowing_literals)] fn f()->u8{256}", false },
        // A range is not a matter of a lint.
        .{ "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{0..=256=>1,_=>0}}", false },
        .{ "macro_rules! big{()=>{256}} fn f()->u8{big!()}", false },
        .{ "macro_rules! big{()=>{256}} fn f()->u8{#[allow(overflowing_literals)] {big!()}}", true },
        // rustc does not listen to a macro call.
        .{ "macro_rules! big{()=>{256}} fn f()->u8{#[allow(overflowing_literals)] big!()}", false },
        .{ "macro_rules! big{()=>{256}} fn f()->u8{(#[allow(overflowing_literals)] big!())}", false },
        .{
            "macro_rules! big{()=>{256}} macro_rules! m{($e:expr)=>{{#[allow(overflowing_literals)] $e}}} fn f()->u8{m!(big!())}",
            false,
        },
        .{ "macro_rules! m{($e:expr)=>{{#[allow(overflowing_literals)] $e}}} fn f()->u8{m!(256)}", true },
        .{ "fn f()->S{S{#[allow(overflowing_literals)] x:256}} struct S{x:u8}", true },
        .{ "fn f(){#[cfg_attr(all(),allow(overflowing_literals))] let _:u8=256;}", true },
        .{ "fn f(){#[cfg_attr(any(),allow(overflowing_literals))] let _:u8=256;}", false },
        // Before an operator, a statement's attribute is of the first operand.
        .{ "fn f(){let mut _i=0u8;#[allow(overflowing_literals)] _i=256;}", false },
        .{ "#[allow(overflowing_literals)] fn f(){let mut _i=0u8;#[deny(overflowing_literals)] _i=256;}", true },
        .{ "fn f(){#[allow(overflowing_literals)] 256==1u8;}", true },
        .{ "fn f(){#[allow(overflowing_literals)] 1u8==256;}", false },
        .{ "fn f(){#[allow(overflowing_literals)] (1u8==256)==true;}", true },
        .{ "fn f(){#[allow(overflowing_literals)] (1u8==1)==(1u8==256);}", false },
        .{ "macro_rules! m{($e:expr)=>{{#[allow(overflowing_literals)] $e;}}} fn f(){m!(1u8==256);}", true },
        // A constant in a body hears what is around it.
        .{ "fn f(){#[allow(overflowing_literals)] let _=const{let y:u8=256;y};}", true },
        .{ "fn f(){let _=const{let y:u8=256;y};}", false },
        .{ "fn f(){#[allow(overflowing_literals)] {fn g(){} let _=const{let y:u8=256;y};}}", true },
        .{ "fn f(){#[allow(overflowing_literals)] let _=const{#[deny(overflowing_literals)] let y:u8=256;y};}", false },
        // What stands in the body of a loop is of the whole loop.
        .{ "fn f(){while 1u8==256{#![allow(overflowing_literals)]}}", true },
        .{ "fn f(){while 1u8==256{while 1u8==1{#![allow(overflowing_literals)]}}}", false },
        .{ "fn f(){while 1u8==1{#![allow(overflowing_literals)]} let _:u8=256;}", false },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        try testing.expectEqual(if (case[1]) null else wrong, try solve.check(case[0]));
        // Our language has no level for what is wrong.
        try testing.expectEqual(.integer_out_of_range, try solve.checkIn(.blaze, case[0]));
    }
    // A number of another crate's macro is that crate's. One that is handed to it is not.
    const dep = "#[macro_export] macro_rules! big{()=>{256};($x:expr)=>{$x}}";
    try testing.expectEqual(null, try solve.across(dep, "fn f()->u8{dep::big!()}"));
    try testing.expectEqual(.integer_out_of_range, try solve.across(dep, "fn f()->u8{dep::big!(256)}"));
}

test "rust.body a constant in a signature or a type hears the lint for numbers around it" {
    const solve = @import("../solve.zig");
    // The length of an array is a constant too. Where it is wrong the item is, and not a body.
    const length = "let _=[0u8;{let y:u8=256;y as usize}];}";
    try testing.expectEqual(null, try solve.check("fn f(){#[allow(overflowing_literals)] " ++ length));
    try testing.expectError(error.Reported, solve.check("fn f(){" ++ length));
    const parameter = "_x:[u8;{let y:u8=256;y as usize}]){";
    try testing.expectEqual(null, try solve.check("fn f(" ++ parameter ++ "#![allow(overflowing_literals)]}"));
    try testing.expectError(error.Reported, solve.check("fn f(#[allow(overflowing_literals)] " ++ parameter ++ "}"));
    // The pattern of a parameter hears its attribute, and the bounds and default of a type parameter do not.
    const lint = "#[allow(overflowing_literals)] ";
    try testing.expectEqual(null, try solve.check("fn f(" ++ lint ++ "(256|_):u8){}"));
    try testing.expectEqual(null, try solve.check("fn f(){let _=|" ++ lint ++ "(256|_):u8|{};}"));
    try testing.expectEqual(.integer_out_of_range, try solve.check("fn f((256|_):u8," ++ lint ++ "_:u8){}"));
    const bound = "#[lang=\"sized\"] trait Sized{} trait Tr<const N:u8>{} ";
    try testing.expectError(error.Reported, solve.check(bound ++ "fn f<" ++ lint ++ "T:Tr<256>>(_:T){}"));
    try testing.expectEqual(
        null,
        try solve.check(bound ++ lint ++ "fn f<#[deny(overflowing_literals)] T:Tr<256>>(_:T){}"),
    );
}

test "rust.body a number that wraps in a type is the number that is left" {
    const solve = @import("../solve.zig");
    for ([_]struct { []const u8, []const u8, []const u8, bool }{
        .{ "u8", "256", "0", true },
        .{ "u8", "256", "1", false },
        .{ "i8", "200", "-56", true },
        .{ "i8", "-129", "127", true },
        .{ "u128", "1", "1", true },
        .{ "usize", "0x1_0000_0000_0000_0001", "1", true },
        .{ "isize", "0xffff_ffff_ffff_ffff", "-1", true },
    }) |x| {
        errdefer debug.print("{s}: {s} {s}\n", .{ x[0], x[1], x[2] });
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const text = try fmt.allocPrint(arena.allocator(), "fn f(x:S<{s}>)->S<{s}>{{x}} struct S<const N:{s}>;", .{
            x[1],
            x[2],
            x[0],
        });
        const allows = try mem.concat(arena.allocator(), u8, &.{ "#![allow(overflowing_literals)] ", text });
        try testing.expectEqual(x[3], try solve.check(allows) == null);
        if (!mem.eql(u8, x[1], x[2])) try testing.expectError(error.Reported, solve.check(text));
    }
}

test "rust.ext_types scaled literals run natively" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    const rust = @import("../../mod.zig");
    const reduced = rust.mono.reduced;
    const header = reduced[0..mem.indexOf(u8, reduced, "pub const fn identity").?];
    const entry = "\n#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { ";
    const Case = struct { i32, []const u8, []const u8 };
    for ([_]Case{
        .{ 10_000, "", "10k" },
        .{ 1_500, "", "1.5k" },
        .{ 2_097_152, "", "let bytes: u64 = 2MiB; bytes as i32" },
        .{ 7, "", "match 4096 { 4KiB => 7, _ => 0 }" },
        // What the lint lets through keeps the low bits.
        .{ 0, "", "#[allow(overflowing_literals)] let x: u8 = 256; x as i32" },
        .{ -1, "", "#[allow(overflowing_literals)] let x: i32 = 0xffff_ffff; x" },
        .{ 56, "", "#[allow(overflowing_literals)] let x: i8 = -200; x as i32" },
        .{ -56, "", "#[allow(overflowing_literals)] let x: i8 = 200; x as i32" },
        .{ 7, "", "#![allow(overflowing_literals)] match 0u8 { 256 => 7, _ => 0 }" },
        .{ 7, "", "#![allow(overflowing_literals)] match -56i8 { 200 => 7, _ => 0 }" },
        .{ 7, "", "#![allow(overflowing_literals)] match 56i8 { -200 => 7, _ => 0 }" },
        .{ 1, "#[allow(overflowing_literals)] const N: usize = 0x1_0000_0000_0000_0001;", "N as i32" },
        .{ 1_000_000, "const N: i32 = 1_000k;", "N" },
        .{ 500, "#[rustc_intrinsic] const fn size_of<T>() -> usize;", "size_of::<[u8; 0.5k]>() as i32" },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const source = try mem.concat(a, u8, &.{ header, case[1], entry, case[2], " }" });
        var out: rust.mono.Product = .{};
        errdefer debug.print("{s} {s}: {?s}\n", .{ case[1], case[2], out.fault });
        try rust.compile.single(a, source, null, &out);
        const code = try @import("../../../codegen/tests/calling.zig").publish(a, &out.module);
        const main = try code.getFn(*const fn () callconv(.c) i32, out.entry);
        try testing.expectEqual(case[0], main());
    }
}
