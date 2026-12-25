const std = @import("std");
const t = std.testing;
const fixture = @import("fixture.zig");
const native = @import("../native.zig");
const jit = @import("../jit.zig");
const ssa = @import("../../ir/ssa/mod.zig");

test "native parity across direct emission and cold and warm ARM64 builds" {
    const a = t.allocator;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    const home = try dir.dir.realPathFileAlloc(t.io, ".", a);
    defer a.free(home);
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var leaf = try fixture.builder("scale", &.{.u64});
    defer leaf.deinit();
    try leaf.ret(try leaf.mul(try leaf.param(0), try leaf.constU64(8)));
    const scale = try m.addFunction(a, try leaf.finish());
    m.functions.items[scale].attrs.inlining = .hint;
    var b = try fixture.builder("offset", &.{.u64});
    defer b.deinit();
    const scaled = try b.call(scale, .u64, &.{try b.param(0)});
    try b.ret(try b.add(scaled, try b.constU64(3)));
    const entry = try m.addFunction(a, try b.finish());

    for (std.enums.values(native.Goal)) |goal| {
        var direct = try native.emit(a, .aarch64_macos, &m, goal);
        defer direct.deinit(a);
        const expected = &direct.aarch64_macos;
        for ([_]bool{ false, true }) |warm| {
            var hits: usize = 0;
            var cached = try native.build(a, t.io, home, .aarch64_macos, &m, &hits, .{
                .name = "parity",
                .goal = goal,
            });
            defer cached.deinit(a);
            const actual = &cached.aarch64_macos;
            try t.expectEqual(warm, hits != 0);
            try t.expectEqualSlices(u32, expected.words.items, actual.words.items);
            try t.expectEqualSlices(u32, expected.fn_frame_sizes.items, actual.fn_frame_sizes.items);
            if (jit.arm_host) {
                var code = try jit.JitArena.load(a, actual);
                defer code.deinit();
                for ([_]u64{ 0, 19, std.math.maxInt(u64) }) |x| {
                    try t.expectEqual(x *% 8 +% 3, try code.call1(entry, x));
                }
            }
        }
    }
}
