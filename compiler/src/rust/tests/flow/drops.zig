const std = @import("std");
const g = @import("../../flow/graph.zig");
const ty = @import("../../types/ty.zig");
const A = std.mem.Allocator;

test "rust.flow consuming capture and partial struct move use field drop flags" {
    const rust = @import("../../mod.zig");
    const Input = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return
            \\fn f(x:Pair)->R {let take=move || x; let y=take(); y.0}
            \\fn invalid(x:Locked)->R {x.0}
            \\struct Locked(R);
            \\impl D for Locked {fn release(&mut self){}}
            \\#[lang="sized"] trait S {}
            \\#[lang="copy"] trait C {}
            \\#[lang="drop"] trait D {fn release(&mut self);}
            \\struct R(i32);
            \\struct Pair(R,R);
            \\impl D for R {fn release(&mut self){}}
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(rust.names.Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "flow.rs", .read = Input.read, .edition = .rust2024 });
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1, &rust.mono.above);
    var q = db.worker(a, 0);
    try q.buildIndex();
    const h = try rust.body.lower(a, &names, names.children(names.table.root)[0], symbols);
    const t = try rust.body.check(a, ts, &q, &h, .rust2024);
    var children: std.ArrayList(g.Body) = .empty;
    var cache: rust.flow.Cache = .{};
    const result = try rust.flow.family(a, ts, &q, &cache, &h, &t, t.expr_ty[@backingInt(h.value)], .rust2024, true, &children);
    try std.testing.expect(result == .body);
    try std.testing.expectEqual(1, children.items.len);
    for ([_]g.Body{ result.body, children.items[0] }) |body| {
        var calls: usize = 0;
        for (body.blocks) |bb| {
            try std.testing.expect(bb.terminator != .drop);
            if (bb.terminator == .call) calls += 1;
        }
        try std.testing.expect(calls >= 2);
    }
    const bad = try rust.body.lower(a, &names, names.children(names.table.root)[1], symbols);
    const typed = try rust.body.check(a, ts, &q, &bad, .rust2024);
    const rejected = try rust.flow.runWithItems(a, ts, &q, &cache, &bad, &typed, typed.expr_ty[@backingInt(bad.value)], .rust2024, true);
    try std.testing.expect(rejected == .fault);
    try std.testing.expectEqual(509, @backingInt(rejected.fault.code));
}
