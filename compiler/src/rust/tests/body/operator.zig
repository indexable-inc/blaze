const std = @import("std");
const ty = @import("../../types/ty.zig");
const index = @import("../../body/check/operator.zig").index;

test "rust.body operator dispatch records method, output projection and implicit loans" {
    const rust = @import("../../mod.zig");
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(@import("../../symbols.zig").Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const fixture = struct {
        fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
            return
            \\#[lang="sized"] trait S {}
            \\#[lang="add"] trait A<R> { type Value; fn add(self, r:R)->Self::Value; }
            \\#[lang="add_assign"] trait B<R> { fn add_assign(&mut self, r:R); }
            \\#[lang="index"] trait C<R> { type Elem; fn index(&self, i:R)->&Self::Elem; }
            \\struct V(u32);
            \\impl A<u32> for V { type Value=u32; fn add(self,r:u32)->u32 {self.0+r} }
            \\impl B<u32> for V { fn add_assign(&mut self,r:u32) {self.0+=r;} }
            \\impl C<u32> for V { type Elem=u32; fn index(&self,i:u32)->&u32 {&self.0} }
            \\fn f(mut x:V)->u32 {x+=1u32; let y=x[0u32]; x+y}
            ;
        }
    };
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "lib.rs", .read = fixture.read, .edition = .rust2024 });
    try t.expectEqual(0, names.faults().len);
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1, &rust.mono.above);
    var q = db.worker(a, 0);
    errdefer for (q.faults.items) |fault| std.debug.print("{s}\n", .{q.text(fault.reason)});
    try q.buildIndex();
    for (db.definitions) |d| {
        if (q.kind(d) != .fn_) continue;
        const b = try @import("../../body/lower/mod.zig").lower(a, &names, d, symbols);
        const result = try @import("../../body/check/mod.zig").check(a, ts, &q, &b, .rust2024);
        for (result.faults) |fault| std.debug.print("{t}\n", .{fault.code});
        try t.expectEqual(0, result.faults.len);
        var methods: usize = 0;
        for (result.resolution) |r| if (r == .item) {
            methods += 1;
        };
        try t.expectEqual(3, methods);
        try t.expectEqual(2, result.adjusts.len);
        try t.expect(result.adjusts[0].kind.borrow.two_phase);
        try t.expect(!result.adjusts[1].kind.borrow.two_phase);
        return;
    }
    return error.NoOperatorBody;
}
