const std = @import("std");
const ty = @import("../../types/ty.zig");

test "rust.body source patterns bind borrowed payloads, records and slice prefixes" {
    const rust = @import("../../mod.zig");
    const t = std.testing;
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
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "lib.rs", .read = fixture.read, .edition = .rust2024 });
    try t.expectEqual(0, names.faults().len);
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1, &rust.mono.above);
    var q = db.worker(a, 0);
    try q.buildIndex();
    var checked: usize = 0;
    for (db.definitions) |d| {
        if (q.kind(d) != .fn_) continue;
        errdefer std.debug.print("pattern fixture function {d}\n", .{checked});
        const b = try @import("../../body/lower/mod.zig").lower(a, &names, d, symbols);
        const result = try @import("../../body/check/mod.zig").check(a, ts, &q, &b, .rust2024);
        try t.expectEqual(0, result.faults.len);
        checked += 1;
    }
    try t.expectEqual(4, checked);
}
