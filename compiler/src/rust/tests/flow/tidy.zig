const std = @import("std");
const tidy = @import("../../flow/drops/tidy.zig");

test "rust.flow a drop that ends nothing takes its flag with it" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const made = try @import("../flow.zig").single(
        a,
        "fn f<T>(c:bool,x:T,y:T){if c {eat(x);} eat(y);} fn eat<T>(_:T){loop{}}" ++
            " #[lang=\"sized\"] trait S{} #[lang=\"copy\"] trait C{} #[lang=\"drop\"] trait D{fn drop(&mut self);}",
    );
    const body = (try made.out).body;
    const Answer = struct {
        yes: bool,

        pub fn owes(s: @This(), _: anytype) !bool {
            return s.yes;
        }
    };
    var had: [2]usize = @splat(0);
    for (body.blocks) |block| {
        had[0] += @intFromBool(block.terminator == .drop);
        had[1] += @intFromBool(block.terminator == .switch_int);
    }
    try t.expect(had[0] != 0 and had[1] > 1 and body.locals.len > body.owing);
    try t.expectEqual(body.blocks.ptr, (try tidy.settle(a, body, Answer{ .yes = true })).blocks.ptr);
    const out = try tidy.settle(a, body, Answer{ .yes = false });
    try @import("../../flow/validate.zig").validate(&out);
    try t.expectEqual(body.owing, out.locals.len);
    var switches: usize = 0;
    for (out.blocks) |block| {
        try t.expect(block.terminator != .drop);
        if (block.terminator == .call) try t.expect(block.terminator.call.unwind == .resume_);
        switches += @intFromBool(block.terminator == .switch_int);
    }
    // The one that the source wrote.
    try t.expectEqual(1, switches);
    // The start, both arms, the end of the first call, the second call and its end: none is there for a drop.
    try t.expectEqual(6, out.blocks.len);
}
