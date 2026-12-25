//! The frame is aligned to 16 bytes. A slot that asks for more, such as a vector of 32 or 64 bytes, is an
//! address rounded up inside a longer slot: `(slot + 63) & ~63`. No pass follows an address through that, so
//! none of its fields becomes a value.
//!
//! When the rounded address is only the base of loads and stores, nobody sees where the bytes are. Then the
//! start of the longer slot does as well: it comes no later than the rounded address, so an access that was
//! inside stays inside, and no operation needs more than the frame's 16 bytes. The rounding goes away.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bits = @import("../../fast/bitset.zig").Bitset;
const EscapeScan = @import("store_forward.zig").EscapeScan;
const Id = ssa.ValueId;
const Function = ssa.Function;

/// The slot and the sum that `id` rounds, when it is such an address.
fn rounding(f: *const Function, id: Id) ?struct { slot: Id, sum: Id } {
    const ops = f.insts.items(.op);
    const mask = f.insts.get(id);
    if (mask.op != .bit_and or mask.lhs >= ops.len or mask.rhs >= ops.len) return null;
    const sum = f.insts.get(mask.lhs);
    if (sum.op != .add or sum.lhs >= ops.len or sum.rhs >= ops.len) return null;
    const slot = f.insts.get(sum.lhs);
    if (slot.op != .stack_alloc or ops[mask.rhs] != .const_u64 or ops[sum.rhs] != .const_u64) return null;
    const spare = f.constValueAt(sum.rhs);
    if (spare < 31 or spare > std.math.maxInt(u24) or !std.math.isPowerOfTwo(spare + 1)) return null;
    if (f.constValueAt(mask.rhs) != ~spare) return null;
    // Both addresses have at least 16 bytes of alignment, and the slot reaches past the rounding.
    if (slot.rhs < 16 or slot.lhs <= spare - 15) return null;
    return .{ .slot = sum.lhs, .sum = mask.lhs };
}

pub fn run(f: *Function, scratch: std.mem.Allocator) !bool {
    const ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    for (ops, 0..) |op, i| {
        if (op == .bit_and and rounding(f, @intCast(i)) != null) break;
    } else return false;
    const uses = try scratch.alloc(u32, ops.len);
    defer scratch.free(uses);
    @memset(uses, 0);
    for (0..ops.len) |i| {
        var inputs = f.operands(i);
        while (inputs.next()) |use| {
            if (use.value < uses.len) {
                uses[use.value] +|= 1;
            }
        }
    }
    var unseen = try Bits.init(scratch, ops.len);
    defer unseen.deinit(scratch);
    for (ops, 0..) |op, i| {
        if (op != .bit_and) continue;
        const r = rounding(f, @intCast(i)) orelse continue;
        // Another use of the slot or of the sum could compare the two addresses.
        if (uses[r.slot] == 1 and uses[r.sum] == 1) unseen.set(i);
    }
    EscapeScan.among(f, unseen);
    var changed = false;
    // Accesses go to the slot where it was made: the address may be computed again on each trip of a loop,
    // and the bytes stay from one trip to the next. The slot dominates the address and so each access.
    for (ops, lhs) |op, *base| {
        if (op.accessWidth() == 0 and op != .gep) continue;
        if (!unseen.get(base.*)) continue;
        base.* = rounding(f, base.*).?.slot;
        changed = true;
    }
    for (0..ops.len) |i| {
        if (!unseen.get(i)) continue;
        const r = rounding(f, @intCast(i)).?;
        f.insts.set(i, .{ .op = .nop, .ty = .void });
        f.insts.set(r.sum, .{ .op = .nop, .ty = .void });
        changed = true;
    }
    return changed;
}

const Fate = enum { local, called, compared, stored };

fn sample(a: std.mem.Allocator, fate: Fate) !Function {
    var b = try ssa.SsaBuilder.init(a, "aligned", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const p = try b.param(0);
    const n = try b.param(1);
    const slot = try b.stackAlloc(64 + 48, 16);
    try b.declareVar(0, .u64);
    try b.writeVar(0, entry, n);
    try b.jump(loop);
    b.switchToBlock(loop);
    // Computed on each trip, which reads what the trip before it stored.
    const wide = try b.bitAnd(try b.add(slot, try b.constU64(63)), try b.constU64(~@as(u64, 63)));
    const left = try b.readVar(0, loop);
    const first = try b.createBlock();
    const next = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, left, n), first, next);
    try b.sealBlock(first);
    b.switchToBlock(first);
    for (0..4) |k| try b.store128(wide, try b.load128(.u8x16, p, @intCast(16 * k)), @intCast(16 * k));
    try b.jump(next);
    try b.sealBlock(next);
    b.switchToBlock(next);
    const v = try b.load128(.u8x16, wide, 48);
    try b.store128(wide, try b.v128(.vadd_u8x16, v, v), 48);
    switch (fate) {
        .local => {},
        .called => _ = try b.call(0, .void, &.{wide}),
        .compared => try b.store64(p, try b.cmp(.cmp_eq, wide, n), 64),
        .stored => try b.store64(p, wide, 64),
    }
    const less = try b.sub(left, try b.constU64(1));
    try b.writeVar(0, next, less);
    try b.branch(less, loop, exit);
    try b.sealBlock(loop);
    try b.sealBlock(exit);
    b.switchToBlock(exit);
    try b.ret(try b.load64(wide, 56));
    return b.finish();
}

test "a rounded slot is the slot itself when nobody sees the address, also around a loop" {
    const t = std.testing;
    for ([_]Fate{ .local, .called, .compared, .stored }) |fate| {
        var f = try sample(t.allocator, fate);
        defer f.deinit(t.allocator);
        try t.expectEqual(fate == .local, try run(&f, t.allocator));
        try t.expect(!try run(&f, t.allocator));
        try ssa.validateFunc(t.allocator, &f, null);
        const ops = f.insts.items(.op);
        try t.expectEqual(fate != .local, std.mem.findScalar(ssa.Op, ops, .bit_and) != null);
        if (fate != .local) continue;
        const slot = std.mem.findScalar(ssa.Op, ops, .stack_alloc).?;
        for (ops, f.insts.items(.lhs)) |op, base| {
            if (op.accessWidth() != 0) try t.expect(base == slot or ops[base] == .param);
        }
    }
}
