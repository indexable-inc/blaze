const std = @import("std");
const ty = @import("../../types/ty.zig");
const types = @import("../../types/mod.zig");
const A = std.mem.Allocator;

test "rust.flow ordinary and default destructor receivers" {
    const rust = @import("../../mod.zig");
    const Input = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return
            \\fn f(_x:R,_y:U) {}
            \\#[lang="sized"] trait S {}
            \\#[lang="copy"] trait C {}
            \\#[lang="drop"] trait D {fn alternate(self: &Self){} fn release(&mut self){}}
            \\struct R;
            \\struct U;
            \\impl D for R {fn release(&mut self){}}
            \\impl D for U {fn alternate(self: &Self){}}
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
    var cache: rust.flow.Cache = .{};
    const result = try rust.flow.runWithItems(a, ts, &q, &cache, &h, &t, .unit, .rust2024, true);
    try std.testing.expect(result == .body);
    var kinds: u8 = 0;
    for (result.body.blocks) |bb| {
        if (bb.terminator != .call) continue;
        const id = ts.get(bb.terminator.call.callee.constant.ty).fn_def.def;
        try std.testing.expectEqualStrings("release", q.text(q.name(id)));
        kinds |= if (q.kind(q.parent(id).?) == .trait) @as(u8, 1) else 2;
    }
    try std.testing.expectEqual(3, kinds);
}
