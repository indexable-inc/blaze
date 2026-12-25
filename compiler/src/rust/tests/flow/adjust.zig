const ty = @import("../../types/ty.zig");
const method = @import("../../types/deref.zig").method;

test "rust.flow implicit dereference borrows through the trait method" {
    const std = @import("std");
    const rust = @import("../../mod.zig");
    const Input = struct {
        fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
            return
            \\fn project(x:&Wrap)->u32 {x.x}
            \\#[lang="sized"] trait S {}
            \\#[lang="copy"] trait C {}
            \\#[lang="drop"] trait D {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
            \\#[lang="deref"] trait Project { #[lang="deref_target"] type View; fn deref(&self)->&Self::View; }
            \\struct Pair { x:u32 }
            \\struct Wrap(Pair);
            \\impl Project for Wrap { type View=Pair; fn deref(&self)->&Pair {&self.0} }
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
    const names = try rust.names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "flow.rs",
        .read = Input.read,
        .edition = .rust2024,
    });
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
    const body = try rust.body.lower(a, &names, names.children(names.table.root)[0], symbols);
    const t = try rust.body.check(a, ts, &q, &body);
    var cache: rust.flow.Cache = .{};
    const result = try rust.flow.runWithItems(a, ts, &q, &cache, &body, &t, .prim(.u32), .rust2024, true);
    try std.testing.expect(result == .body);
    const call = result.body.blocks[0].terminator.call;
    try std.testing.expectEqual(try method(ts, &q, .not), ts.get(call.callee.constant.ty).fn_def.def);
}
