const std = @import("std");

test "a C main's result is the exit status on Linux" {
    const mono = @import("../mono/mod.zig");
    const prefix = mono.fixture[0..comptime std.mem.indexOf(u8, mono.fixture, "fn leaf").?];
    for ([_]struct { []const u8, u8 }{
        .{ "fn status()->i32 { 0 }", 0 },
        .{ "fn status()->i32 { let mut i=0; let mut n=0; while i<10 {i=i+1; n=n+i;} n }", 55 },
    }) |row| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{};
        try @import("../compile.zig").single(a, try std.mem.concat(a, u8, &.{ prefix, row[0], "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { status() }" }), null, &product);
        try @import("../../codegen/tests/linux.zig").expectRun(a, &product.module, product.entry, .{ .code = row[1] });
    }
}
