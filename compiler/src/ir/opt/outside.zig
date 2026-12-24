//! An access outside of its local never runs, but a program may hold one. A channel that gives an `Instant` has the code
//! that would take it for any `T`, behind a test that only `Instant` passes, and `transmute_copy` reads as many bytes as
//! `T` has. Once that is inlined, the read is larger than the local.
//!
//! What such a read gives does not matter, so it takes bytes that the local has, and such a write goes away. The local
//! can then be values like any other, and the proof of the machine code finds each access in its object.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");

pub fn run(f: *ssa.Function) bool {
    const ops = f.insts.items(.op);
    if (std.mem.findScalar(ssa.Op, ops, .stack_alloc) == null) return false;
    const lhs = f.insts.items(.lhs);
    var any = false;
    for (ops, 0..) |op, i| {
        const width = op.accessWidth();
        if (width == 0 or lhs[i] >= ops.len or ops[lhs[i]] != .stack_alloc) continue;
        const size = lhs[lhs[i]];
        const at = if (op.isStore()) f.insts.items(.aux)[i] else f.insts.items(.rhs)[i];
        if (@as(u64, at) + width <= size) continue;
        if (op.isStore()) {
            f.insts.set(i, .{ .op = .nop, .ty = .void });
        } else if (width <= size) {
            f.insts.items(.rhs)[i] = 0;
        } else continue;
        any = true;
    }
    return any;
}

test "an access outside of its local moves inside or goes away" {
    const t = std.testing;
    var b = try ssa.SsaBuilder.init(t.allocator, "f", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const slot = try b.stackAlloc(16, 8);
    try b.store64(slot, try b.param(0), 0);
    try b.store64(slot, try b.param(0), 8);
    try b.store64(slot, try b.param(0), 16);
    // The last half of this one is outside.
    const over = try b.load64(slot, 12);
    try b.ret(try b.add(try b.load64(slot, 8), try b.add(over, try b.load64(slot, 48))));
    var f = try b.finish();
    defer f.deinit(t.allocator);
    try t.expect(run(&f));
    try ssa.validateFunc(t.allocator, &f, null);
    var stores: usize = 0;
    var ats: [3]u32 = undefined;
    var n: usize = 0;
    for (0..f.insts.len) |i| {
        const x = f.insts.get(i);
        if (x.op == .store64) stores += 1;
        if (x.op == .load64) {
            ats[n] = x.rhs;
            n += 1;
        }
    }
    try t.expectEqual(2, stores);
    std.mem.sort(u32, &ats, {}, std.sort.asc(u32));
    try t.expectEqualSlices(u32, &.{ 0, 0, 8 }, &ats);
    try t.expect(!run(&f));
}
