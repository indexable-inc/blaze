//! What `splits.zig` takes for a function with many loops. `webs.zig` uses the function too.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa/mod.zig");
const Function = ssa.Function;
const arm = @import("aarch64/regalloc.zig");
const regalloc = @import("regalloc.zig");
const splits = @import("splits.zig");
const heap = std.heap;

/// Loops one after the other. Each reads and writes one of `variables`, which live through all of them, and is passed
/// over if that is 0.
pub fn rounds(a: Allocator, size: struct { count: usize, variables: u31, stores: usize }) !Function {
    var b = try ssa.SsaBuilder.init(a, "rounds", &.{.ptr}, .u64);
    var last = try b.createBlock();
    b.switchToBlock(last);
    try b.sealBlock(last);
    const p = try b.param(0);
    for (0..size.variables) |v| {
        try b.declareVar(@intCast(v), .u64);
        try b.writeVar(@intCast(v), last, try b.load64(p, @intCast(8 * v)));
    }
    for (0..size.count) |i| {
        const v: u32 = @intCast(i % size.variables);
        const loop = try b.createBlock();
        const exit = try b.createBlock();
        try b.branch(try b.readVar(v, last), loop, exit);
        b.switchToBlock(loop);
        const next = try b.sub(try b.readVar(v, loop), try b.load64(p, 8 * size.variables));
        for (0..size.stores) |_| try b.store64(p, next, 8 * size.variables + 8);
        try b.writeVar(v, loop, next);
        try b.branch(next, loop, exit);
        try b.sealBlock(loop);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        last = exit;
    }
    var sum = try b.readVar(0, last);
    for (1..size.variables) |v| sum = try b.bitXor(sum, try b.readVar(@intCast(v), last));
    try b.ret(sum);
    return b.finish();
}

test "splitting webs of many values needs little memory" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    // 200 values for five registers. What is tried for one of them and not taken has to make room for the next.
    const f = try rounds(arena.allocator(), .{ .count = 1000, .variables = 200, .stores = 0 });
    defer regalloc.withheld = 0;
    regalloc.withheld = ~@as(u32, 0b11111 << 9);
    splits.always_in_test = true;
    defer splits.always_in_test = false;
    const room = try t.allocator.alloc(u8, 64 << 20);
    defer t.allocator.free(room);
    var small = heap.FixedBufferAllocator.init(room);
    const x = try arm.Splits.run(small.allocator(), &f, .native, null);
    // As each loop has a way around it, a cut makes new names where the ways meet. Splitting inside of a block, which
    // comes after it, only makes copies.
    const phis = std.mem.countScalar(ssa.Op, f.insts.items(.op), .phi);
    try t.expect(std.mem.countScalar(ssa.Op, x.plan.func.insts.items(.op), .phi) > phis);
}
