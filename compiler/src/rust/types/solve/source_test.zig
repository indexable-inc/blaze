const std = @import("std");
const rust = @import("../../mod.zig");
const ty = @import("../ty.zig");
const typed = @import("../../body/typed.zig");

pub fn check(source: []const u8) !?typed.Code {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(@import("../../symbols.zig").Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const Input = struct {
        threadlocal var text: []const u8 = "";
        fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
            return text;
        }
    };
    Input.text = source;
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "ui.rs", .read = Input.read, .edition = .rust2024 });
    try std.testing.expectEqual(0, names.faults().len);
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1);
    var q = db.worker(a, 0);
    try q.buildIndex();
    const body = try rust.body.lower(a, &names, names.children(names.table.root)[0], symbols);
    const out = try rust.body.check(a, ts, &q, &body, .rust2024);
    return if (out.faults.len == 0) null else out.faults[0].code;
}
