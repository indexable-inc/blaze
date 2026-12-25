//! Thread-locals of every kind in one module, for each way that code gets to run.
const std = @import("std");
const testing = std.testing;
const ssa = @import("../../ir/ssa/mod.zig");
const jit = @import("../jit.zig");
const fixture = @import("fixture.zig");
const Module = ssa.Module;

/// What a thread's first call returns, and one after calls with 3.
fn expected(calls: u64) u64 {
    return (7 + 3 * calls) + (calls << 8) + ('L' << 16) + (5 << 24);
}

pub fn add(mod: *Module, alignment: u32) !ssa.FnId {
    const a = testing.allocator;
    const large = try a.alloc(u8, 65536);
    defer a.free(large);
    @memset(large, 0);
    const text = try mod.addRodata(a, "L");
    const seven: u64 = 7;
    try mod.placeThreads(a, &.{
        .{ .bytes = std.mem.asBytes(&seven), .alignment = 8 },
        .{ .bytes = large, .alignment = alignment },
        .{ .bytes = &@as([8]u8, @splat(0)), .alignment = 8, .linked = true },
        .{ .bytes = &.{5}, .alignment = 1 },
    });
    try mod.addDataPointer(a, .{ .at = mod.threads.at + mod.threads.offsets[2], .target = .{ .rodata = text } });
    var b = try fixture.builder("probe", &.{.u64});
    defer b.deinit();
    const n = try b.param(0);
    const first = try b.threadAddr(0);
    const second = try b.threadAddr(1);
    const last = try b.add(second, try b.constU64(large.len - 8));
    const value = try b.load64(first, 0);
    const count = try b.load64(last, 0);
    const letter = try b.load8(try b.load64(try b.threadAddr(2), 0), 0);
    const five = try b.load8(try b.threadAddr(3), 0);
    // Misplaced memory shows above everything else.
    var word = try b.mul(try b.bitAnd(second, try b.constU64(alignment - 1)), try b.constU64(1 << 32));
    for ([_]ssa.ValueId{ value, count, letter, five }, 0..) |part, k|
        word = try b.add(word, try b.mul(part, try b.constU64(@as(u64, 1) << @intCast(8 * k))));
    try b.store64(first, try b.add(value, n), 0);
    try b.store64(last, try b.add(count, try b.constU64(1)), 0);
    try b.ret(word);
    return mod.addFunction(a, try b.finish());
}

pub fn expectThreads(arena: *const jit.JitArena, id: ssa.FnId) !void {
    const run = try arena.getFn(*const fn (u64) callconv(.c) u64, id);
    try testing.expectEqual(expected(0), run(3));
    var others: [2][2]u64 = undefined;
    for (&others) |*out| (try std.Thread.spawn(.{}, worker, .{ run, out })).join();
    for (others) |out| try testing.expectEqual([2]u64{ expected(0), expected(1) }, out);
    try testing.expectEqual(expected(1), run(3));
}

fn worker(run: *const fn (u64) callconv(.c) u64, out: *[2]u64) void {
    for (out) |*x| x.* = run(3);
}

/// A C `main` that returns 42 when every call of `probe` in its thread, and in `other` one, reads what it must,
/// and otherwise the number of the wrong call.
pub fn addMain(mod: *Module, alignment: u32, other: bool) !ssa.FnId {
    const a = testing.allocator;
    const thread = try mod.addGlobal(a, &@as([16]u8, @splat(0)), 8);
    const probe = try add(mod, alignment);
    var b = try fixture.builder("main", &.{});
    defer b.deinit();
    const three = try b.constU64(3);
    var code = try b.constU64(42);
    for ([_]u64{ 0, 1, 0 }, 1..) |calls, wrong| {
        const got = if (calls != 0 or wrong == 1) try b.call(probe, .u64, &.{three}) else blk: {
            if (!other) break;
            const zero = try b.constU64(0);
            const handle = try b.globalAddr(thread);
            const create = try b.externAddr(try mod.internExternSym(a, "pthread_create"));
            _ = try b.callIndirect(create, .u32, &.{ handle, zero, try b.fnPtr(probe), three });
            const join = try b.externAddr(try mod.internExternSym(a, "pthread_join"));
            _ = try b.callIndirect(join, .u32, &.{ try b.load64(handle, 0), try b.globalAddr(thread + 8) });
            break :blk try b.load64(try b.globalAddr(thread + 8), 0);
        };
        code = try b.select(
            .u64,
            try b.cmp(.cmp_eq, got, try b.constU64(expected(calls))),
            code,
            try b.constU64(wrong),
        );
    }
    try b.ret(code);
    return mod.addFunction(a, try b.finish());
}
