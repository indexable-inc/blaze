//! Stage virtual values against original IDs, then fix operands and side tables once.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const order = @import("../ssa/order.zig");
const Plan = @This();
const Id = ssa.ValueId;
const A = std.mem.Allocator;

a: A,
base: usize,
code: std.ArrayList(ssa.Inst) = .empty,
edits: std.ArrayList(order.Splice) = .empty,
move: ?order.Redirect = null,
map: []Id = &.{},
len: usize = 0,

pub fn deinit(p: *Plan) void {
    p.a.free(p.map);
    p.code.deinit(p.a);
    p.edits.deinit(p.a);
}

pub fn emit(p: *Plan, inst: ssa.Inst) !Id {
    const id = p.base + p.code.items.len;
    if (id >= ssa.NONE) return error.OutOfMemory;
    try p.code.append(p.a, inst);
    return @intCast(id);
}

pub fn binary(p: *Plan, op: ssa.Op, lhs: Id, rhs: Id) !Id {
    return p.emit(.{ .op = op, .ty = .u64, .lhs = lhs, .rhs = rhs });
}

pub fn immediate(p: *Plan, op: ssa.Op, lhs: Id, value: u64) !Id {
    return p.binary(op, lhs, try p.emit(ssa.Inst.makeConst(.u64, value)));
}

pub fn stage(p: *Plan, at: Id, action: enum { insert, replace }) !void {
    const first = if (p.edits.items.len != 0) p.edits.getLast().end else 0;
    std.debug.assert(first < p.code.items.len);
    try p.edits.append(p.a, .{ .at = at, .first = first, .end = @intCast(p.code.items.len), .replace = action == .replace });
}

fn earlier(_: void, a: order.Splice, b: order.Splice) bool {
    return a.at < b.at;
}

/// After this succeeds, callers can publish phi inputs or retire dead stores.
pub fn prepare(p: *Plan, a: A, f: *ssa.Function) !void {
    std.debug.assert(p.base == f.insts.len);
    var removed: usize = @intFromBool(p.move != null);
    var sorted = true;
    for (p.edits.items, 0..) |e, i| {
        removed += @intFromBool(e.replace);
        if (i != 0 and e.at < p.edits.items[i - 1].at) sorted = false;
    }
    if (!sorted) std.mem.sortUnstable(order.Splice, p.edits.items, {}, earlier);
    if (p.move == null and removed == p.code.items.len) return;
    p.len = p.base + p.code.items.len - removed;
    p.map = try p.a.alloc(Id, p.base + p.code.items.len);
    try f.insts.ensureTotalCapacity(a, p.len);
}

pub fn apply(p: *const Plan, f: *ssa.Function) void {
    order.splice(f, p.code.items, p.edits.items, p.move, p.map, p.len);
    if (p.map.len != 0) @import("remap.zig").values(f, p.map);
}

test "SSA rewrite remaps moved values, calls and phi inputs in non-topological edit order" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "splice", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const old = try b.constU64(7);
    try b.branch(x, left, right);
    b.switchToBlock(left);
    try b.writeVar(0, left, old);
    try b.jump(exit);
    b.switchToBlock(right);
    try b.writeVar(0, right, x);
    try b.jump(exit);
    b.switchToBlock(exit);
    const joined = try b.readVar(0, exit);
    try b.ret(try b.call(0, .u64, &.{ joined, old }));
    var f = try b.finish();
    defer f.deinit(a);
    var plan = Plan{ .a = a, .base = f.insts.len };
    defer plan.deinit();
    _ = try plan.emit(ssa.Inst.makeConst(.u64, 19));
    try plan.stage(f.blocks.items[right].inst_end - 1, .insert);
    const moved = try plan.emit(ssa.Inst.makeConst(.u64, 7));
    try plan.stage(f.blocks.items[entry].inst_end - 1, .insert);
    plan.move = .{ .old = f.call_args.items[1], .to = moved };
    try plan.prepare(a, &f);
    plan.apply(&f);
    try @import("validate.zig").validateFunc(a, &f, null);
    const args = f.callArgsOf(f.insts.get(f.insts.len - 1).lhs);
    try t.expectEqual(7, f.constValueAt(args[1]));
    try t.expectEqual(ssa.Op.phi, f.insts.get(args[0]).op);
    for (f.phiArgsOf(args[0])) |inc| try t.expectEqual(if (inc.block == left) args[1] else f.terminator(entry).lhs, inc.value);
}
