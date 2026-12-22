const std = @import("std");
const rust = @import("../../mod.zig");
const ty = @import("../ty.zig");
const typed = @import("../../body/typed.zig");

pub fn check(source: []const u8) !?typed.Code {
    return run(false, source);
}

/// The reason the first item is refused by its own checks, not its body's.
pub fn items(source: []const u8) !?[]const u8 {
    return run(true, source);
}

fn run(comptime coherence: bool, source: []const u8) !(if (coherence) ?[]const u8 else ?typed.Code) {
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
    if (coherence) {
        for (db.definitions) |d| {
            inline for (.{ rust.items.check.coherence, rust.items.check.wellFormed }) |pass| pass(&q, d) catch |err| switch (err) {
                error.Reported => return std.heap.page_allocator.dupe(u8, q.faults.items[q.faults.items.len - 1].reason) catch unreachable,
                else => return err,
            };
        }
        return null;
    }
    const body = try rust.body.lower(a, &names, names.children(names.table.root)[0], symbols);
    const out = try rust.body.check(a, ts, &q, &body, .rust2024);
    return if (out.faults.len == 0) null else out.faults[0].code;
}

test "rust.types.solve overlap depends on whether downstream impls are possible" {
    const t = std.testing;
    const decl = " #[lang=\"sized\"] trait S{} trait A{} trait B{} struct V<T>(T); impl<T:A>B for T{} ";
    try t.expect(try run(true, decl ++ "impl<T>B for V<T>{}") == null);
    try t.expectEqualStrings("E0119", (try run(true, decl ++ "impl A for V<u8>{} impl B for V<u8>{}")).?);
}
