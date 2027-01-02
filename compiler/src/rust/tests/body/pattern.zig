const std = @import("std");
const ty = @import("../../types/ty.zig");
const testing = std.testing;

test "rust.body source patterns bind borrowed payloads, records and slice prefixes" {
    const rust = @import("../../mod.zig");
    const t = testing;
    const fixture = struct {
        fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
            return
            \\enum Choice { A(bool), B }
            \\struct Point { a:u8,b:u8 }
            \\fn payload(x:&Choice)->bool { match x { Choice::A(v)=>*v, Choice::B=>false } }
            \\fn point(p:Point)->u8 { let Point { a, .. }=p; a }
            \\fn head(x:&[u8])->u8 { match x { []=>0, [a,..]=>*a } }
            \\fn pair(x:[u8;2])->u8 { let [a,b]=x; a+b }
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(@import("../../symbols.zig").Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const names = try rust.names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "lib.rs",
        .read = fixture.read,
        .edition = .rust2024,
    });
    try t.expectEqual(0, names.faults().len);
    var db = try rust.items.Database(rust.names.Crate).init(
        a,
        symbols,
        ts.global,
        &.{&names},
        &.{names.rows.len},
        1,
        &rust.mono.above,
    );
    var q = db.worker(a, 0);
    try q.buildIndex();
    var checked: usize = 0;
    for (db.definitions) |d| {
        if (q.kind(d) != .fn_) continue;
        errdefer std.debug.print("pattern fixture function {d}\n", .{checked});
        const b = try @import("../../body/lower/mod.zig").lower(a, &names, d, symbols);
        const result = try @import("../../body/check/mod.zig").check(a, ts, &q, &b);
        try t.expectEqual(0, result.faults.len);
        checked += 1;
    }
    try t.expectEqual(4, checked);
}

test "rust.body modes a look leaves each part available to the next use" {
    const mono = @import("../../mono/mod.zig");
    const defs =
        \\ #[lang="copy"] trait Copy{} impl Copy for i32{} #[lang="drop"] trait Drop{}
        \\ struct Row(i32); struct Pair{a:Row} enum Option<T>{Some(T),None} use Option::*;
        \\ #[unsafe(no_mangle)] pub extern "C" fn main()->i32{ f() }
    ;
    for ([_]struct { []const u8, ?[]const u8, ?[]const u8 }{
        .{
            "fn f()->i32{let x=Some(Row(1));if let Some(y)=x{let _=y.0;} match x{Some(y)=>y.0,None=>0}}",
            null,
            "moved",
        },
        .{ "fn f()->i32{let x=Pair{a:Row(1)};let Pair{a}=x;if a.0==1{x.a.0}else{0}}", null, "moved" },
        .{ "fn f()->i32{let x=[Row(1)];let [a]=x;if a.0==1{x[0].0}else{0}}", null, "moved" },
        .{
            "fn f()->i32{let x=Some(Some(Row(1)));match x{Some(Some(a))=>a.0,Some(None)=>0,None=>0};let z=x;0}",
            null,
            "moved",
        },
        .{ "fn f()->i32{let x=Row(1);let y=x;x.0}", "moved", "moved" },
        .{ "fn f()->i32{g(Row(1)).0} fn g(x:Row)->Row{x}", "borrowed_content", null },
    }) |row| {
        for ([_]@import("../../ids.zig").Edition{ .blaze2027, .rust2024, .blaze }) |ed| {
            var arena = std.heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var out: mono.Product = .{};
            errdefer std.debug.print("{t} {s} {?s}\n", .{ ed, row[0], out.said.fault });
            const older = try std.mem.concat(a, u8, &.{ @import("../programs.zig").items, defs, row[0] });
            const source = try @import("../../syntax/spelled.zig").spelled(a, ed, older);
            const result = @import("../../compile.zig").singleEdition(a, source, null, &out, ed);
            if (if (ed == .blaze2027) row[1] else row[2]) |want| {
                try testing.expectError(error.FlowFault, result);
                try testing.expectEqualStrings(want, out.said.fault orelse "no flow diagnostic");
            } else try result;
        }
    }
}

test "rust.body modes changing a nested pattern writes through to its scrutinee" {
    try @import("../programs.zig").expectSourceIn(.blaze2027,
        \\ #[lang="copy"] trait Copy{} impl Copy for i32{} #[lang="drop"] trait Drop{}
        \\ type Row(i32) type Option<T>{Some(T) | None} use Option::*;
        \\ fn f()->i32{let mut x=Some(Row(1));match mut x{Some(Row(n))=>n=8,None=>{}}
        \\ match x{Some(Row(n))=>n,None=>0}}
    , 8);
}

test "rust.body modes slice bindings look through the element only in 2027" {
    const check = @import("../solve.zig").checkIn;
    const source = "fn f(x:&[i32])->i32{match x{[head,..]=>head, []=>0}} #[lang=\"sized\"] trait Sized{}";
    try testing.expectEqual(null, try check(.blaze2027, source));
    inline for (.{ .rust2024, .blaze }) |ed| {
        try testing.expectEqual(@import("../../body/typed.zig").Code.mismatched_types, try check(ed, source));
    }
}
