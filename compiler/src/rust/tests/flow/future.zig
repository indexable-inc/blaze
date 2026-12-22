const std = @import("std");
const flow = @import("../../flow/mod.zig");
const g = @import("../../flow/graph.zig");
const hir = @import("../../body/hir.zig");
const ty = @import("../../types/ty.zig");
const ids = @import("../../ids.zig");
const A = std.mem.Allocator;
const T = ty.Ty;
const block = @import("../../flow/build/future.zig").block;
const context = @import("../../flow/build/future.zig").context;

test "rust.flow async context on initial poll and after pending" {
    const rust = @import("../../mod.zig");
    const Fixture = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return
            \\async fn f()->bool { true.await }
            \\async fn immediate()->bool {true}
            \\#[lang="sized"] trait S {}
            \\#[lang="copy"] trait C {}
            \\#[lang="drop"] trait D {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
            \\#[lang="future_trait"] trait F { #[lang="future_output"] type O; }
            \\#[lang="pin"] struct Holder<T>(T);
            \\#[lang="Context"] struct Task;
            \\enum Step { #[lang="Ready"] Done(bool), #[lang="Pending"] Wait }
            \\#[lang="into_future"] fn start(x:bool)->bool { x }
            \\#[lang="poll"] fn advance(x:Holder<&mut bool>,t:&mut Task)->Step {loop{}}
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
    const fixture = @import("../../items/fixture.zig");
    const names = try fixture.parse(a, symbols, try Fixture.read(a, ""));
    var db = try rust.items.Database(fixture.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.count()}, 1, null);
    var q = db.worker(a, 0);
    try q.buildIndex();
    for ([_]ids.Def{ names.named("f"), names.named("immediate") }, 0..) |owner, i| {
        const h = try rust.body.lower(a, &names, owner, symbols);
        const t = try rust.body.check(a, ts, &q, &h, .rust2024);
        const sig = try q.signature(owner);
        const output = ts.items(ts.get(sig.sig).sig.tys)[0].term();
        var children: std.ArrayList(g.Body) = .empty;
        var cache: flow.Cache = .{};
        const parent = try flow.family(a, ts, &q, &cache, &h, &t, output, .rust2024, true, &children, .whole);
        try std.testing.expect(parent == .body);
        try std.testing.expectEqual(0, parent.body.args);
        try std.testing.expectEqual(2, children.items.len);
        const resume_body = children.items[0];
        try std.testing.expectEqual(2, resume_body.args);
        try std.testing.expectEqual(1, children.items[1].args);
        try std.testing.expectEqual(@as(usize, 4) - i, resume_body.blocks[0].terminator.switch_int.targets.len);
        for (children.items) |child| try flow.validate(&child);
    }
}

test "rust.flow generator and async block own their captured inputs and machine graphs" {
    const rust = @import("../../mod.zig");
    const Fixture = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return
            \\fn f(x:i32) { let _g=move || {yield x;yield 2i32;}; let _f=move || {x}; let _empty=move || {}; }
            \\#[lang="sized"] trait S {}
            \\#[lang="Context"] struct Task;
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
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "flow.rs", .read = Fixture.read, .edition = .rust2024 });
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1, &rust.mono.above);
    var q = db.worker(a, 0);
    try q.buildIndex();
    const owner = names.children(names.table.root)[0];
    var h = try rust.body.lower(a, &names, owner, symbols);
    // Until names supplies block definitions, use closure owners
    // and give the type checker the block kinds produced by sugar.coroutine.
    const exprs = try a.dupe(hir.Node, h.exprs);
    h.exprs = exprs;
    var seen: usize = 0;
    for (exprs) |*node| if (node.* == .closure) {
        const cl = try a.create(hir.Closure);
        cl.* = node.closure.*;
        cl.kind = if (seen == 1) .async_block else .gen_block;
        node.closure = cl;
        seen += 1;
    };
    try std.testing.expectEqual(3, seen);
    const t = try rust.body.check(a, ts, &q, &h, .rust2024);
    var children: std.ArrayList(g.Body) = .empty;
    var cache: flow.Cache = .{};
    const parent = try flow.family(a, ts, &q, &cache, &h, &t, .unit, .rust2024, true, &children, .whole);
    try std.testing.expect(parent == .body);
    try std.testing.expectEqual(6, children.items.len);
    for (children.items, 0..) |child, i| {
        try flow.validate(&child);
        try std.testing.expectEqual(if (i % 2 == 0) @as(u32, 2) else 1, child.args);
        try std.testing.expectEqual(if (i < 2) @as(u32, 5) else 3, child.blocks[0].terminator.switch_int.targets.len);
    }
}
