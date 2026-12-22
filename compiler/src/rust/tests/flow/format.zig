const std = @import("std");
const body = @import("../../body/mod.zig");
const hir = @import("../../body/hir.zig");
const ty = @import("../../types/ty.zig");
const A = std.mem.Allocator;
const T = ty.Ty;
const F = hir.Format;

test "rust.flow format uses the resolved constructor per piece and borrows its input once" {
    const rust = @import("../../mod.zig");
    const Fixture = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return
            \\fn f(x:i32,n:usize){x+n;}
            \\#[lang="sized"] trait S {}
            \\#[lang="copy"] trait C {}
            \\#[lang="drop"] trait D {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
            \\#[lang="format_argument"] struct Slot<'a>(&'a u8);
            \\#[lang="format_arguments"] struct Packet<'a>(&'a u8);
            \\impl<'a> Slot<'a> {
            \\    fn from_usize(x:&usize)->Slot<'_> {loop{}}
            \\    fn first<T>(x:&T)->Slot<'_> {loop{}}
            \\    fn second<T>(x:&T)->Slot<'_> {loop{}}
            \\}
            \\impl<'a> Packet<'a> {
            \\    unsafe fn new<const N:usize,const M:usize>(x:&'a [u8;N],y:&'a [Slot<'a>;M])->Packet<'a> {loop{}}
            \\}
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
    var h = try rust.body.lower(a, &names, names.children(names.table.root)[0], symbols);
    const exprs = try a.dupe(hir.Node, h.exprs);
    h.exprs = exprs;
    const binary = for (exprs) |*n| {
        if (n.* == .binary) break n;
    } else return error.MissingInput;
    const f: F = .{ .args = &.{ binary.binary.lhs, binary.binary.rhs }, .pieces = &.{
        .{ .arg = .{ .index = 0, .constructor = try q.symbol("first"), .options = .{ .width = .{ .arg = 1 } } } },
        .{ .text = try q.symbol(" ") },
        .{ .arg = .{ .index = 0, .constructor = try q.symbol("second"), .options = .{ .precision = .{ .arg = 1 } } } },
    } };
    binary.* = .{ .format = &f };
    const checked = try rust.body.check(a, ts, &q, &h, .rust2024);
    var cache: @import("../../flow/mod.zig").Cache = .{};
    const out = try @import("../../flow/mod.zig").runWithItems(a, ts, &q, &cache, &h, &checked, .unit, .rust2024, true);
    try std.testing.expect(out == .body);
    var calls: usize = 0;
    for (out.body.blocks) |block| {
        if (block.terminator != .call) continue;
        const callee = block.terminator.call.callee.constant;
        const def = ts.get(callee.ty).fn_def.def;
        const expected = [_][]const u8{ "first", "second", "from_usize", "new" };
        try std.testing.expect(calls < expected.len);
        try std.testing.expectEqualStrings(expected[calls], q.text(q.name(def)));
        calls += 1;
    }
    try std.testing.expectEqual(4, calls);
}
