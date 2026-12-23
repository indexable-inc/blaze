//! Value renumbering for SSA rewrites. Block IDs and side-table offsets are
//! deliberately separate namespaces, even when they occupy operand fields.
pub const ssa = @import("../ssa/mod.zig");

inline fn value(map: []const ssa.ValueId, id: ssa.ValueId) ssa.ValueId {
    return if (id == ssa.NONE) ssa.NONE else map[id];
}

/// Call arguments and phi inputs live in separate tables.
pub inline fn inputs(inst: *ssa.Inst) [3]?*ssa.ValueId {
    return switch (inst.op.operands()) {
        .none, .arguments => .{ null, null, null },
        .indirect => .{ null, null, &inst.aux },
        .pair => .{ &inst.lhs, &inst.rhs, null },
        .triple => .{ &inst.lhs, &inst.rhs, &inst.aux },
        .lhs => .{ &inst.lhs, null, null },
    };
}

pub fn operands(inst: *ssa.Inst, map: []const ssa.ValueId) void {
    var uses = inst.directOperands();
    while (uses.next()) |use| use.setDirect(inst, value(map, use.value));
}

pub fn values(func: *ssa.Function, map: []const ssa.ValueId) void {
    for (0..func.insts.len) |i| {
        var inst = func.insts.get(i);
        operands(&inst, map);
        func.insts.set(i, inst);
    }
    for (func.call_args.items) |*arg| arg.* = value(map, arg.*);
    for (func.phi_incomings.items) |*inc| inc.value = value(map, inc.value);
}

/// Scan sparse function edges a vector at a time, preserving instruction order.
pub const Edges = struct {
    ops: []const ssa.Op,
    cursor: usize = 0,

    pub inline fn next(self: *Edges, comptime pointers: bool) ?usize {
        const V = @Vector(16, u8);
        while (self.cursor + 16 <= self.ops.len) {
            const v: V = @bitCast(self.ops[self.cursor..][0..16].*);
            const calls = v == @as(V, @splat(@backingInt(ssa.Op.call)));
            const hit = if (pointers) calls | (v == @as(V, @splat(@backingInt(ssa.Op.fn_ptr)))) else calls;
            if (@reduce(.Or, hit)) break;
            self.cursor += 16;
        }
        while (self.cursor < self.ops.len) {
            const i = self.cursor;
            self.cursor += 1;
            if (self.ops[i] == .call or (pointers and self.ops[i] == .fn_ptr)) return i;
        }
        return null;
    }
};

test "SSA remap separates value IDs from overlapping offsets and targets" {
    const Case = struct { op: ssa.Op, result: [3]u32 };
    for ([_]Case{
        .{ .op = .phi, .result = .{ 0, 1, 2 } },
        .{ .op = .call, .result = .{ 0, 1, 2 } },
        .{ .op = .call_indirect, .result = .{ 0, 1, 5 } },
        .{ .op = .branch, .result = .{ 3, 1, 2 } },
        .{ .op = .store64, .result = .{ 3, 4, 2 } },
        .{ .op = .select, .result = .{ 3, 4, 5 } },
    }) |case| {
        var inst: ssa.Inst = .{ .op = case.op, .ty = .u64, .lhs = 0, .rhs = 1, .aux = 2 };
        operands(&inst, &.{ 3, 4, 5 });
        try @import("std").testing.expectEqual(case.result, [3]u32{ inst.lhs, inst.rhs, inst.aux });
    }
}

test "SSA operands rewrite callee, arguments and phi edges without touching metadata" {
    const t = @import("std").testing;
    const a = t.allocator;
    var f: ssa.Function = .{ .name = "operands" };
    defer f.deinit(a);
    try f.call_args.appendSlice(a, &.{ 9, 4, 5 });
    try f.phi_incomings.append(a, .{ .block = 2, .value = 7 });
    try f.insts.append(a, .{ .op = .call_indirect, .ty = .u64, .lhs = 1, .rhs = 2, .aux = 3 });
    try f.insts.append(a, .{ .op = .phi, .ty = .u64, .lhs = 0, .rhs = 1, .aux = 8 });
    try f.insts.append(a, .{ .op = .ret, .ty = .void });
    var call = f.operands(0);
    for ([_]u32{ 3, 4, 5 }) |v| {
        const input = call.next().?;
        try t.expect(input.value == v and input.block == null);
        input.set(&f, 0, v + 10);
    }
    try t.expect(call.next() == null);
    try t.expectEqual(13, f.insts.get(0).aux);
    try t.expectEqualSlices(u32, &.{ 9, 14, 15 }, f.call_args.items);
    var phi = f.operands(1);
    const edge = phi.next().?;
    try t.expect(edge.block == 2 and edge.value == 7 and phi.next() == null);
    edge.set(&f, 1, 17);
    try t.expectEqual(ssa.PhiIncoming{ .block = 2, .value = 17 }, f.phiArgsOf(1)[0]);
    var ret = f.operands(2);
    try t.expect(ret.next() == null);
}
