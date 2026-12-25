const std = @import("std");
const body = @import("../../body/mod.zig");
const hir = @import("../../body/hir.zig");
const ty = @import("../../types/ty.zig");
const A = std.mem.Allocator;
const T = ty.Ty;
const F = hir.Format;
const testing = std.testing;

test "rust.flow format uses the resolved constructor per piece and borrows its input once" {
    const rust = @import("../../mod.zig");
    const Fixture = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return
            \\fn f(x:i32,n:usize){x+n;} fn g(){1;}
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
            \\    fn from_str(x:&'static str)->Packet<'a> {loop{}}
            \\    unsafe fn new<const N:usize,const M:usize>(x:&'a [u8;N],y:&'a [Slot<'a>;M])->Packet<'a> {loop{}}
            \\}
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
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
        .read = Fixture.read,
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
    var h = try rust.body.lower(a, &names, names.children(names.table.root)[0], symbols);
    const exprs = try a.dupe(hir.Node, h.exprs);
    h.exprs = exprs;
    const binary = for (exprs) |*n| {
        if (n.* == .binary) break n;
    } else return error.MissingInput;
    const f: F = .{ .written = true, .args = &.{ binary.binary.lhs, binary.binary.rhs }, .pieces = &.{
        .{ .arg = .{ .index = 0, .constructor = try q.symbol("first"), .options = .{ .width = .{ .arg = 1 } } } },
        .{ .text = try q.symbol(" ") },
        .{ .arg = .{ .index = 0, .constructor = try q.symbol("second"), .options = .{ .precision = .{ .arg = 1 } } } },
    } };
    const text: F = .{ .written = false, .args = &.{}, .pieces = &.{.{ .text = try q.symbol("ab") }} };
    binary.* = .{ .format = &f };
    try called(a, ts, &q, &h, &.{ "first", "second", "from_usize", "new" });
    var plain = try rust.body.lower(a, &names, names.children(names.table.root)[1], symbols);
    const nodes = try a.dupe(hir.Node, plain.exprs);
    plain.exprs = nodes;
    for (nodes) |*n| {
        if (n.* == .lit) {
            n.* = .{ .format = &text };
        }
    }
    try called(a, ts, &q, &plain, &.{"from_str"});
}

fn called(a: A, ts: ty.Types, q: anytype, h: *hir.Body, expected: []const []const u8) !void {
    const rust = @import("../../mod.zig");
    const checked = try rust.body.check(a, ts, q, h);
    var cache: @import("../../flow/mod.zig").Cache = .{};
    const out = try @import("../../flow/mod.zig").runWithItems(a, ts, q, &cache, h, &checked, .unit, .rust2024, true);
    try testing.expect(out == .body);
    var calls: usize = 0;
    for (out.body.blocks) |block| {
        if (block.terminator != .call) continue;
        const callee = block.terminator.call.callee.constant;
        const def = ts.get(callee.ty).fn_def.def;
        try testing.expect(calls < expected.len);
        try testing.expectEqualStrings(expected[calls], q.text(q.name(def)));
        calls += 1;
    }
    try testing.expectEqual(expected.len, calls);
}
