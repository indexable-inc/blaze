const std = @import("std");
const debug = std.debug;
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
    return mem.replaceOwned(u8, a, form, "N", try std.fmt.allocPrint(a, "{d}", .{n}));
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
            const name = try std.fmt.allocPrint(a, "{c}{s}", .{ @as(u8, if (signed) 'i' else 'u'), width[0] });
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
                            try std.fmt.allocPrint(a, "{d}", .{least}),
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
        // What is left of a range must hold something.
        .{ "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{0..=256=>1,_=>0}}", true },
        .{ "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{256..=5=>1,_=>0}}", true },
        .{ "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{256.. =>1,_=>0}}", true },
        .{ "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{..=256=>1,_=>0}}", true },
        .{ "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{0..258=>1,_=>0}}", true },
        .{ "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{0..256=>1,_=>0}}", false },
        .{ "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{..256=>1,_=>0}}", false },
        .{ "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{3..=257=>1,_=>0}}", false },
        .{ "#[allow(overflowing_literals)] fn f(x:i8)->u8{match x{-129..=1=>1,_=>0}}", false },
        .{ "#[allow(overflowing_literals)] fn f(x:i8)->u8{match x{-129..=127=>1,_=>0}}", true },
        .{ "#[allow(overflowing_literals)] fn f(x:i8)->u8{match x{0..=255=>1,_=>0}}", false },
        .{ "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{C..=256=>1,_=>0}} const C:u8=5;", false },
        .{ "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{C..256=>1,_=>0}} const C:u8=0;", false },
        .{ "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{256..=C=>1,_=>0}} const C:u8=5;", true },
        .{ "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{C..=261=>1,_=>0}} const C:u8=5;", true },
        .{ "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{C..261=>1,_=>0}} const C:u8=5;", false },
        .{ "#[allow(overflowing_literals)] fn f(x:i8)->u8{match x{255..=C=>1,_=>0}} const C:i8=-1;", true },
        .{ "#[allow(overflowing_literals)] fn f(x:i8)->u8{match x{255..C=>1,_=>0}} const C:i8=-1;", false },
        .{ "#[allow(overflowing_literals)] fn f(x:usize)->u8{match x{0..=0x1_0000_0000_0000_0000=>1,_=>0}}", true },
        .{ "#[allow(overflowing_literals)] fn f(x:usize)->u8{match x{1..=0x1_0000_0000_0000_0000=>1,_=>0}}", false },
        .{ "#[allow(overflowing_literals)] fn f(x:isize)->u8{match x{..0x8000_0000_0000_0000=>1,_=>0}}", false },
        .{ "#[allow(overflowing_literals)] fn f(x:isize)->u8{match x{..=0x8000_0000_0000_0000=>1,_=>0}}", true },
        .{ "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{b'a'..=256=>1,_=>0}}", false },
        .{ "#[allow(overflowing_literals)] fn f(x:(u8,u8))->u8{match x{(1,3..=257)=>1,_=>0}}", false },
        .{ "#[allow(overflowing_literals)] fn f(x:u8)->u8{if let 7..=258=x{1}else{0}}", false },
        .{ "fn f(x:u8)->u8{match x{0..=256=>1,_=>0}}", false },
        .{ "macro_rules! big{()=>{256}} fn f()->u8{big!()}", false },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        try testing.expectEqual(if (case[1]) null else wrong, try solve.check(case[0]));
        // Our language has no level for what is wrong.
        try testing.expectEqual(.integer_out_of_range, try solve.checkIn(.blaze, case[0]));
    }
    // The first number that does not fit is the one that is wrong.
    for ([_]struct { []const u8, []const u8, []const u8 }{
        .{ "261", "u8", "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{261..=257=>1,_=>0}}" },
        .{ "257", "u8", "#[allow(overflowing_literals)] fn f(x:u8)->u8{match x{3..=257=>1,_=>0}}" },
        .{ "257", "u8", "#[allow(overflowing_literals)] fn f(x:&u8)->u8{match x{3..=257=>1,_=>0}}" },
        .{ "129", "i8", "#[allow(overflowing_literals)] fn f(x:i8)->u8{match x{-129..=1=>1,_=>0}}" },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[2]});
        try testing.expectEqual(wrong, try solve.checkAt(case[0], case[1], case[2]));
    }
    // A number of another crate's macro is that crate's. One that is handed to it is not.
    const dep = "#[macro_export] macro_rules! big{()=>{256};($x:expr)=>{$x}}";
    try testing.expectEqual(null, try solve.across(dep, "fn f()->u8{dep::big!()}"));
    try testing.expectEqual(.integer_out_of_range, try solve.across(dep, "fn f()->u8{dep::big!(256)}"));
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
