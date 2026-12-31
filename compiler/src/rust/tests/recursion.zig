//! `recursion_limit` decides how deep macros, the solver and auto-deref go. Expected results are those of the pinned
//! rustc (`dev rustc`): its default solver goes twice as deep as the one before it, which `-Znext-solver=no` asks for.
const std = @import("std");
const compile = @import("../compile.zig");
const mono = @import("../mono/mod.zig");
const programs = @import("programs.zig");
const t = std.testing;
const heap = std.heap;
const mem = std.mem;

fn run(comptime limit: []const u8, source: []const u8) !void {
    return programs.expectProgram(limit ++ programs.items, source, 7);
}

fn refused(comptime limit: []const u8, source: []const u8) !void {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{};
    const whole = try mem.concat(
        a,
        u8,
        &.{ limit ++ programs.items, source, "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{ f() }" },
    );
    if (compile.singleEdition(a, whole, null, &product, .rust2024)) {
        return error.DeeperThanTheLimit;
    } else |err| if (err == error.OutOfMemory) {
        return err;
    }
}

/// `W<W<..>>`, `n` deep.
fn nested(a: mem.Allocator, n: usize) ![]const u8 {
    var out: std.ArrayList(u8) = .empty;
    for (0..n) |_| try out.appendSlice(a, "W<");
    try out.appendSlice(a, "i32");
    try out.appendNTimes(a, '>', n);
    return out.items;
}

test "rust.recursion a proof goes as deep as rustc's" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const one =
        "struct W<T>(T); trait N { fn n() -> i32 { 7 } } impl N for i32 {} impl<T: N> N for W<T> {} fn f() -> i32 { <";
    // Two impls a level.
    const two =
        "struct W<T>(T); trait N { fn n() -> i32 { 7 } } trait M {} impl N for i32 {} impl<T: N> M for T {} impl<T: M> N for W<T> {} fn f() -> i32 { <";
    // A bound names an alias, whose value is no goal of its own.
    const alias =
        "struct W<T>(T); trait P {} impl P for i32 {} trait Q { type R; } trait N { fn n() -> i32 { 7 } } impl Q for i32 { type R = i32; } impl<T: Q> Q for W<T> where <T as Q>::R: P { type R = i32; } impl<T: Q> N for T {} fn f() -> i32 { <";
    inline for (.{
        .{ "", one, 256 },
        .{ "#![recursion_limit = \"50\"]", one, 100 },
        .{ "#![recursion_limit = \"300\"]", one, 600 },
        .{ "#![recursion_limit = \"50\"]", two, 50 },
        .{ "#![recursion_limit = \"50\"]", alias, 99 },
    }) |row| {
        const limit, const text, const deepest = row;
        try run(limit, try mem.concat(a, u8, &.{ text, try nested(a, deepest), " as N>::n() }" }));
        try refused(limit, try mem.concat(a, u8, &.{ text, try nested(a, deepest + 1), " as N>::n() }" }));
    }
    // The size of a last field is no goal.
    try run(
        "#![recursion_limit = \"20\"]",
        try mem.concat(
            a,
            u8,
            &.{ "struct W<T>(T); fn g<T>() -> i32 { 7 } fn f() -> i32 { g::<", try nested(a, 80), ">() }" },
        ),
    );
}

test "rust.recursion a function has as many instances inside each other as rustc allows" {
    // The call at `z` stops the program. The instances go on for as long as the types change.
    const grows =
        "trait N { const Z: bool; type D: N; } struct E; struct W<T>(T); impl N for E { const Z: bool = true; type D = E; } impl<T: N> N for W<T> { const Z: bool = false; type D = T; } ";
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const down = grows ++ "fn g<T: N>() -> i32 { if T::Z { 7 } else { g::<T::D>() } } fn f() -> i32 { g::<";
    // Another function between two of them does not count.
    const pair = grows ++
        "fn h<T: N>() -> i32 { g::<T>() } fn g<T: N>() -> i32 { if T::Z { 7 } else { h::<T::D>() } } fn f() -> i32 { g::<";
    inline for (.{ down, pair }) |text| {
        for ([_]usize{ 20, 21 }) |n| {
            const source = try mem.concat(
                a,
                u8,
                &.{ text, try mem.replaceOwned(u8, a, try nested(a, n), "i32", "E"), ">() }" },
            );
            if (n == 20) {
                try run("#![recursion_limit = \"20\"]", source);
            } else {
                try refused("#![recursion_limit = \"20\"]", source);
            }
        }
    }
}

test "rust.mono constants that each need the next go as deep as the list of types they are for" {
    // An impl of each element asks for the constant of the rest, which its trait names first.
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]usize{ 40, 120 }) |n| {
        var list: std.ArrayList(u8) = .empty;
        for (0..n) |_| try list.appendSlice(a, "One<");
        try list.appendSlice(a, "End");
        for (0..n) |_| try list.append(a, '>');
        const source = try std.fmt.allocPrint(a,
            \\struct End; struct One<R>(R);
            \\trait List {{ const LEN: i32; const SAME: bool; }}
            \\impl List for End {{ const LEN: i32 = 0; const SAME: bool = true; }}
            \\impl<R: List> List for One<R> {{ const LEN: i32 = R::LEN + 1; const SAME: bool = R::LEN >= 0 && R::SAME; }}
            \\const N: i32 = <{s} as List>::LEN; const S: bool = <{s} as List>::SAME;
            \\fn f() -> i32 {{ if S {{ N }} else {{ 0 }} }}
        , .{ list.items, list.items });
        try programs.expectSourceIn(.rust2024, source, @intCast(n));
    }
    // A chain without an end is refused before the stack ends.
    try refused(
        "",
        "struct One<R>(R); trait List { const LEN: i32; } impl<R> List for R { const LEN: i32 = <One<R> as List>::LEN; } fn f() -> i32 { <i32 as List>::LEN }",
    );
}

test "rust.names a call beyond the recursion limit leaves nothing to the next one" {
    const names = @import("../names/crate.zig");
    const Str = []const u8;
    const fixture = struct {
        threadlocal var source: Str = "";

        fn read(_: mem.Allocator, file: Str) !Str {
            return if (mem.eql(u8, file, "lib.rs")) source else "include!(\"again.rs\");";
        }
    };
    const include =
        \\#![no_core] #![recursion_limit="4"] #[rustc_builtin_macro] macro_rules! include {()=>{}}
        \\include!("again.rs");
        \\
    ;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]struct { Str, []const @import("../names/defs.zig").Code }{
        .{ include, &.{.recursion_limit} },
        .{ include ++ "macro_rules! item { () => { pub fn f() {} } } item!();", &.{.recursion_limit} },
        .{
            \\#![no_core] #![recursion_limit="4"]
            \\#[lang="Option"] pub enum Option<T> { #[lang="None"] None, #[lang="Some"] Some(T) }
            \\#[rustc_builtin_macro] macro_rules! option_env {()=>{}} macro_rules! last { () => { option_env!("X"); } }
            \\macro_rules! a { () => { b!(); } } macro_rules! b { () => { c!(); } }
            \\macro_rules! c { () => { last!(); } }
            \\macro_rules! next { () => { absent } }
            \\a!(); pub fn f() { let _ = next!(); }
            ,
            &.{ .recursion_limit, .unresolved_path },
        },
    }) |case| {
        fixture.source, const codes = case;
        errdefer std.debug.print("{s}\n", .{fixture.source});
        const symbols = try a.create(names.Symbols);
        try symbols.init(a);
        const c = try names.build(a, .{
            .symbols = symbols,
            .id = @fromBackingInt(0),
            .name = "demo",
            .file = "lib.rs",
            .read = fixture.read,
            .edition = .rust2024,
        });
        try t.expectEqual(codes.len, c.faults().len);
        for (codes, c.faults()) |code, fault| try t.expectEqual(code, fault.code);
        var texts = c.texts.keyIterator();
        while (texts.next()) |buffer| try t.expect(c.sources()[@backingInt(buffer.*)].tokens.starts != null);
    }
}
