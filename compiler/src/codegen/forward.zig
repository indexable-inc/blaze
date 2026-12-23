//! A copy carries facts about a borrow for the optimizer, and a pointer and its address as a number are the same
//! word. Neither is an operation of a machine. Before code is made, every use names the value itself. Otherwise each
//! one costs a move, and an address that is a sum hides from the load that could do the addition.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const A = std.mem.Allocator;
const passes = @import("../ir/opt.zig").passes;

/// Functions may share their columns with the caller's module, so one that changes gets columns of its own in `a`.
pub fn run(a: A, m: *ssa.Module) !void {
    if (!passes.runs(.renames)) return;
    for (m.functions.items) |*f| {
        for (0..f.insts.len) |i| {
            if (renames(f, @intCast(i))) break;
        } else continue;
        f.* = try f.clone(a);
        const map = try a.alloc(ssa.ValueId, f.insts.len);
        for (map, 0..) |*to, i| to.* = origin(f, @intCast(i));
        ssa.remap.values(f, map);
        for (map, 0..) |to, i| if (to != i) f.insts.set(i, .{ .op = .nop, .ty = .void });
    }
}

fn origin(f: *const ssa.Function, value: ssa.ValueId) ssa.ValueId {
    var v = value;
    while (renames(f, v)) v = f.insts.items(.lhs)[v];
    return v;
}

fn renames(f: *const ssa.Function, v: ssa.ValueId) bool {
    const op = f.insts.items(.op)[v];
    if (op != .copy and op != .reinterpret) return false;
    const from = f.insts.items(.lhs)[v];
    if (from >= f.insts.len) return false;
    const tys = f.insts.items(.ty);
    return tys[from] == tys[v] or (word(tys[from]) and word(tys[v]));
}

fn word(ty: ssa.IrType) bool {
    return ty == .u64 or ty == .ptr;
}

test "codegen forward leaves neither copies nor casts between pointers and numbers" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "f", &.{ .ptr, .f64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const address = try b.reinterpret(try b.param(0), .u64);
    const bits = try b.reinterpret(try b.param(1), .u64);
    try b.ret(try b.add(try b.reinterpret(address, .ptr), bits));
    var m: ssa.Module = .{};
    _ = try m.addFunction(a, try b.finish());
    // Finishing a function numbers its values again, so the builder's numbers name nothing here.
    const before = m.functions.items[0];
    const sum = std.mem.findScalar(ssa.Op, before.insts.items(.op), .add).?;
    const pointer = before.insts.items(.lhs)[sum];
    const number = before.insts.items(.lhs)[pointer];
    try run(a, &m);
    const f = &m.functions.items[0];
    try ssa.validateModule(a, &m);
    const ops = f.insts.items(.op);
    try t.expectEqual(ssa.Op.param, ops[f.insts.items(.lhs)[sum]]);
    // The bits of a float live in another register.
    try t.expectEqual(ssa.Op.reinterpret, ops[f.insts.items(.rhs)[sum]]);
    for ([_]ssa.ValueId{ pointer, number }) |v| {
        try t.expectEqual(ssa.Op.nop, ops[v]);
        try t.expectEqual(ssa.Op.reinterpret, before.insts.items(.op)[v]);
    }
}
