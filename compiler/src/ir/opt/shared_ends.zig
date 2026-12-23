//! One place for the ends that a run cannot come back from. Every check of an index, a sum or a length has a block of
//! its own that calls the function with the message, and in most of them only the numbers differ. Here the blocks that
//! call the same function hand their numbers to one block, and what is the same for all is made there once.
//!
//! This keeps the meaning: such a block calls and then stops, so nothing after the call can tell from where it came.
//! The call gets the values that it got before. What stands in front of the call stays where it was.
//! The return address in a trace is another one, but it names the same function.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cfg = @import("cfg.zig");
const A = std.mem.Allocator;
const Function = ssa.Function;
const NONE = ssa.NONE;

/// What two blocks must have in common. A trap that the front end proved away is no check, and stays apart.
const Key = struct { callee: u32, count: u32, mark: u32, ty: ssa.IrType };
const Group = struct { first: u32, blocks: std.ArrayList(u32) = .empty };

/// The predecessors are right after this. True: something changed, and constants may have lost their readers.
pub fn run(a: A, f: *Function, scratch: A) !bool {
    if (f.blocks.items.len < 3) return false;
    var groups: std.AutoArrayHashMapUnmanaged(Key, Group) = .empty;
    defer {
        for (groups.values()) |*g| g.blocks.deinit(scratch);
        groups.deinit(scratch);
    }
    for (f.blocks.items, 0..) |b, i| {
        const id: u32 = @intCast(i);
        if (id == 0) continue;
        const key = end(f, b) orelse continue;
        const slot = try groups.getOrPut(scratch, key);
        if (!slot.found_existing) slot.value_ptr.* = .{ .first = id };
        if (!fits(f, slot.value_ptr.first, id)) continue;
        try slot.value_ptr.blocks.append(scratch, id);
    }
    var changed = false;
    for (groups.keys(), groups.values()) |key, g| {
        if (g.blocks.items.len < 2) continue;
        try join(a, f, key, g.blocks.items);
        changed = true;
    }
    if (changed) try cfg.rebuildPreds(a, f);
    return changed;
}

/// Null: the block goes on, or its end cannot move.
fn end(f: *const Function, b: anytype) ?Key {
    const ops = f.insts.items(.op);
    const last = b.inst_end - 1;
    if (ops[last] != .trap) return null;
    const mark = f.insts.items(.aux)[last];
    // Only the trap: the block becomes a jump, which `cfg.simplify` takes out.
    if (last == b.inst_start + 1) return .{ .callee = NONE, .count = 0, .mark = mark, .ty = .void };
    if (ops[last - 1] != .call) return null;
    const call = f.insts.get(last - 1);
    // The room for such a result is an argument that has to be made in the same block.
    if (call.ty.isPair() or call.ty.isVector()) return null;
    for (f.callArgsOf(last - 1)) |v| if (!plain(f.insts.items(.ty)[v])) return null;
    return .{ .callee = call.aux, .count = call.rhs, .mark = mark, .ty = call.ty };
}

fn plain(ty: ssa.IrType) bool {
    return ty != .void and !ty.isPair() and !ty.isVector();
}

fn callOf(f: *const Function, block: u32) usize {
    return f.blocks.items[block].inst_end - 2;
}

/// Whether one phi can stand for both arguments, for each of them.
fn fits(f: *const Function, first: u32, other: u32) bool {
    if (first == other or f.insts.items(.op)[callOf(f, first)] != .call) return true;
    const tys = f.insts.items(.ty);
    for (f.callArgsOf(callOf(f, first)), f.callArgsOf(callOf(f, other))) |x, y| if (tys[x] != tys[y]) return false;
    return true;
}

fn join(a: A, f: *Function, key: Key, blocks: []const u32) !void {
    const id: u32 = @intCast(f.blocks.items.len);
    const start: u32 = @intCast(f.insts.len);
    try f.insts.append(a, .{ .op = .block, .ty = .void, .aux = id });
    if (key.callee != NONE) {
        const args: u32 = @intCast(f.call_args.items.len);
        // Phis come first, then the constants.
        for ([_]bool{ true, false }) |phis| for (0..key.count) |k| {
            if (phis) try f.call_args.append(a, NONE);
            const v = try argument(a, f, id, blocks, k, phis) orelse continue;
            f.call_args.items[args + k] = v;
        };
        try f.insts.append(a, .{ .op = .call, .ty = key.ty, .lhs = args, .rhs = key.count, .aux = key.callee });
    }
    try f.insts.append(a, .{ .op = .trap, .ty = .void, .aux = key.mark });
    for (blocks) |b| {
        const last = f.blocks.items[b].inst_end - 1;
        if (key.callee != NONE) f.insts.set(last - 1, .{ .op = .nop, .ty = .void });
        f.insts.set(last, .{ .op = .jump, .ty = .void, .aux = id });
    }
    try f.blocks.append(a, .{ .inst_start = start, .inst_end = @intCast(f.insts.len) });
}

/// The value of argument `k` in the new block. Null: the other round makes it.
fn argument(a: A, f: *Function, id: u32, blocks: []const u32, k: usize, phis: bool) !?u32 {
    const first = f.callArgsOf(callOf(f, blocks[0]))[k];
    const x = f.insts.get(first);
    var one = true;
    var equal = switch (x.op) {
        .const_u64, .str_ptr, .global_addr, .fn_ptr => true,
        else => false,
    };
    for (blocks[1..]) |b| {
        const v = f.callArgsOf(callOf(f, b))[k];
        one = one and v == first;
        equal = equal and std.meta.eql(f.insts.get(v), x);
    }
    const value: u32 = @intCast(f.insts.len);
    if (equal) {
        if (phis) return null;
        try f.insts.append(a, x);
        return value;
    }
    if (!phis) return null;
    // It is there in each of the blocks, so also where all ways to them have come together.
    if (one) return first;
    const inputs: u32 = @intCast(f.phi_incomings.items.len);
    for (blocks) |b| try f.phi_incomings.append(a, .{ .block = b, .value = f.callArgsOf(callOf(f, b))[k] });
    try f.insts.append(a, .{ .op = .phi, .ty = x.ty, .lhs = inputs, .rhs = @intCast(blocks.len), .aux = id });
    return value;
}

const testing = std.testing;

/// Three checks. The second one names another length and the third another function if `other` says so.
fn checks(a: A, other: bool) !ssa.Module {
    var m: ssa.Module = .{};
    for (0..3) |i| {
        var b = try ssa.SsaBuilder.init(a, "node", &.{ .u64, .u64, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        if (i != 0) {
            try b.trap();
            _ = try m.addFunction(a, try b.finish());
            continue;
        }
        for (0..3) |k| {
            const inside = try b.createBlock();
            const outside = try b.createBlock();
            const x = try b.param(@intCast(k));
            const length = try b.constU64(if (k == 1) 20 else 10);
            try b.branch(try b.cmp(.cmp_ult, x, length), inside, outside);
            b.switchToBlock(outside);
            _ = try b.call(if (other and k == 2) 2 else 1, .u64, &.{ try b.add(x, try b.constU64(k)), length, try b.constU64(77) });
            try b.trap();
            b.switchToBlock(inside);
        }
        try b.ret(try b.add(try b.param(0), try b.param(2)));
        _ = try m.addFunction(a, try b.finish());
    }
    return m;
}

test "checks that end with the same call share it, with the numbers of each" {
    for ([_]bool{ false, true }) |other| {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m = try checks(a, other);
        const f = &m.functions.items[0];
        try testing.expect(try run(a, f, a));
        try ssa.validateModule(a, &m);
        try testing.expect(!try run(a, f, a));
        const ops = f.insts.items(.op);
        try testing.expectEqual(@as(usize, if (other) 2 else 1), std.mem.countScalar(ssa.Op, ops, .call));
        try testing.expectEqual(@as(usize, if (other) 2 else 1), std.mem.countScalar(ssa.Op, ops, .trap));
        // The index and the length differ, and the last number does not.
        try testing.expectEqual(2, std.mem.countScalar(ssa.Op, ops, .phi));
        const call = std.mem.findScalarLast(ssa.Op, ops, .call).?;
        const args = f.callArgsOf(call);
        try testing.expectEqual(ssa.Op.phi, ops[args[0]]);
        const lengths: []const u64 = if (other) &.{ 10, 20 } else &.{ 10, 20, 10 };
        for (f.phiArgsOf(args[1]), lengths) |x, length| try testing.expectEqual(length, f.insts.get(x.value).constVal());
        try testing.expectEqual(77, f.insts.get(args[2]).constVal());
        var i = ssa.Interp.init(a, &m, .{ .fuel = 100 });
        const good = try i.call(0, &.{ .{ .word = 3 }, .{ .word = 19 }, .{ .word = 4 } });
        try testing.expectEqual(7, try good.bits());
        for (0..3) |k| {
            var values: [3]ssa.Interp.Value = @splat(.{ .word = 1 });
            values[k] = .{ .word = 30 };
            var bad = ssa.Interp.init(a, &m, .{ .fuel = 100 });
            try testing.expectError(error.Trap, bad.call(0, &values));
        }
    }
}

test "a trap that was proved away does not become the end of a check" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "traps", &.{.u64}, .u64);
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    for (0..4) |k| {
        const inside = try b.createBlock();
        const outside = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ult, x, try b.constU64(k + 10)), inside, outside);
        b.switchToBlock(outside);
        if (k % 2 == 0) try b.trap() else try b.never();
        b.switchToBlock(inside);
    }
    try b.ret(x);
    var f = try b.finish();
    try testing.expect(try run(a, &f, a));
    _ = try cfg.simplify(a, &f, a, null);
    try ssa.validateFunc(a, &f, null);
    var marks: [2]usize = @splat(0);
    for (f.insts.items(.op), f.insts.items(.aux)) |op, mark| if (op == .trap) {
        marks[@intFromBool(mark == ssa.proved_away)] += 1;
    };
    try testing.expectEqualSlices(usize, &.{ 1, 1 }, &marks);
    try testing.expectEqual(4, std.mem.countScalar(ssa.Op, f.insts.items(.op), .branch));
}
