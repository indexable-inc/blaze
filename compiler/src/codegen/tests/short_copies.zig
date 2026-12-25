//! Copies to where there is room, as machine code: every length around 32, every end of the source before memory that
//! is not there, and room for less than, for as much as and for more than 32 bytes.
const std = @import("std");
const builtin = @import("builtin");
const ssa = @import("../../ir/ssa/mod.zig");
const opt = @import("../../ir/opt.zig");
const jit = @import("../jit.zig");
const aarch64 = @import("../aarch64.zig");
const Island = @import("searches.zig").Island;
const t = std.testing;

/// `fn(dest, source, n, room)`, which gives back what the copy does.
fn program(a: std.mem.Allocator, m: *ssa.Module) !ssa.FnId {
    var b = try ssa.SsaBuilder.init(a, "append", &.{ .u64, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    var args: [4]ssa.ValueId = undefined;
    for (&args, 0..) |*arg, i| arg.* = try b.param(@intCast(i));
    try b.ret(try b.callIndirect(try b.externAddr(try m.internExternSym(a, "memcpy")), .u64, &args));
    return m.addFunction(a, try b.finish());
}

test "a copy to where there is room gives the bytes and zeros, and reads nothing that is not there" {
    try @import("fixture.zig").requireArmJit();
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const id = try program(a, &m);
    _ = try opt.optimizeModule(a, &m);
    try ssa.validateModule(a, &m);
    try t.expectEqual(2, std.mem.countScalar(ssa.Op, m.functions.items[id].insts.items(.op), .store128));
    var compiled = try aarch64.compileModule(a, &m, .native, .native());
    defer compiled.deinit(a);
    var arena = try jit.JitArena.load(a, &compiled);
    defer arena.deinit();
    const run = try arena.getFn(*const fn ([*]u8, [*]const u8, u64, u64) callconv(.c) u64, id);
    const from = try Island.init();
    defer from.deinit();
    const to = try Island.init();
    defer to.deinit();
    // Beside the text there is something that must not come along.
    const secret = 0x5e;
    var wide: usize = 0;
    for ([_]usize{ 0, 1, 15, 16, 31, 32, 33 }) |behind| {
        for (0..41) |n| {
            const source = from.page[from.page.len - behind - n ..][0..n];
            @memset(from.page, secret);
            for (source, 0..) |*byte, i| byte.* = @intCast(0x80 + i);
            for ([_]usize{ 31, 32, 33, 48 }) |room| {
                if (n > room) continue;
                @memset(to.page, 0xcc);
                // Nothing lies behind the room.
                const dest = to.page[to.page.len - room ..];
                errdefer std.debug.print("{d} bytes, {d} behind them, room for {d}\n", .{ n, behind, room });
                try t.expectEqual(@intFromPtr(dest.ptr), run(dest.ptr, source.ptr, n, room));
                try t.expectEqualSlices(u8, source, dest[0..n]);
                const zeros = n < @min(32, room) and dest[n] == 0;
                const written = if (zeros) 32 else n;
                for (dest[n..written]) |byte| try t.expectEqual(0, byte);
                for (dest[written..]) |byte| try t.expectEqual(0xcc, byte);
                for (to.page[0 .. to.page.len - room]) |byte| try t.expectEqual(0xcc, byte);
                // It is the fast way that is tested, and where the source or the room ends too early it is not taken.
                if (n < @min(32, room)) try t.expectEqual(room >= 32 and (n + behind >= 32 or n + behind == 0), zeros);
                wide += @intFromBool(zeros);
            }
        }
    }
    try t.expect(wide > 100);
    // With no bytes the source may be anywhere.
    for ([_]usize{ 1, @intFromPtr(from.page.ptr) + from.page.len, std.math.maxInt(u64) }) |nowhere| {
        @memset(to.page, 0xcc);
        _ = run(to.page.ptr, @ptrFromInt(nowhere), 0, 64);
        try t.expect(std.mem.allEqual(u8, to.page[32..], 0xcc));
    }
}

test "a copy from a small object of the frame brings nothing of its neighbours along" {
    try @import("fixture.zig").requireArmJit();
    const a = t.allocator;
    for ([_]u32{ 0, 1, 3 }) |skip| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "character", &.{ .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const dest = try b.param(0);
        const n = try b.param(1);
        const room = try b.param(2);
        const text = try b.param(3);
        const memcpy = try b.externAddr(try m.internExternSym(a, "memcpy"));
        const other = try b.stackAlloc(32, 8);
        const four = try b.stackAlloc(4, 1);
        const last = try b.stackAlloc(32, 8);
        const secret = try b.constU64(0x5e5e_5e5e_5e5e_5e5e);
        for ([_]ssa.ValueId{ other, last }) |object| for (0..4) |k| try b.store64(object, secret, @intCast(8 * k));
        try b.store32(four, text, 0);
        const from = if (skip == 0) four else try b.gep(four, try b.constU64(skip), 1);
        _ = try b.callIndirect(memcpy, .void, &.{ dest, from, n, room });
        // Both neighbours are still what they were.
        try b.ret(try b.bitXor(try b.load64(other, 24), try b.load64(last, 0)));
        const id = try m.addFunction(a, try b.finish());
        _ = try opt.optimizeModule(a, &m);
        try ssa.validateModule(a, &m);
        var compiled = try aarch64.compileModule(a, &m, .native, .native());
        defer compiled.deinit(a);
        var arena = try jit.JitArena.load(a, &compiled);
        defer arena.deinit();
        const run = try arena.getFn(*const fn ([*]u8, u64, u64, u32) callconv(.c) u64, id);
        for (0..5 - skip) |bytes| {
            for ([_]u64{ 8, 40 }) |space| {
                var to: [40]u8 = @splat(0xcc);
                try t.expectEqual(0, run(&to, bytes, space, 0x4433_2211));
                for (to[0..bytes], 1 + skip..) |byte, k| try t.expectEqual(@as(u8, @intCast(0x11 * k)), byte);
                for (to[bytes..]) |byte| try t.expect(byte == 0 or byte == 0xcc);
            }
        }
    }
}
