//! Fuse two checked, in-place byte maps after bounds and overflow checks
//! have been proved redundant. Match the whole CFG before emitting anything.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const scev = @import("scev.zig");
const F = ssa.Function;

const Map = struct {
    base: u32,
    bound: u32,
    op: ssa.Op,
    operand: u32,
    body: u32,
    exit: u32,
};

fn map(f: *const F, pre: u32, header: u32) ?Map {
    const blocks = f.blocks.items;
    const s = &f.insts;
    const loop = scev.analyze(f, header) orelse return null;
    const h = blocks[header];
    if (loop.pre != pre or loop.body != loop.latch or loop.stride != 1 or loop.predicate != .cmp_ult or
        h.inst_end - h.inst_start != 4 or loop.iv != h.inst_start + 1 or s.get(h.inst_end - 1).lhs != h.inst_start + 2) return null;
    const init = s.get(loop.init);
    if (init.op != .const_u64 or init.constVal() != 0) return null;

    const body = blocks[loop.body];
    if (body.inst_end - body.inst_start != 7) return null;
    const addr = body.inst_start + 1;
    const ptr = s.get(addr);
    if (ptr.op != .add or ptr.ty != .u64) return null;
    const base = if (ptr.lhs == loop.iv) ptr.rhs else if (ptr.rhs == loop.iv) ptr.lhs else return null;
    if (s.get(base).op != .param) return null;
    const load = s.get(addr + 1);
    const op = s.get(addr + 2);
    const store = s.get(addr + 3);
    if (load.op != .load8 or load.lhs != addr or load.rhs != 0 or load.ty != .u64 or
        store.op != .store8 or store.lhs != addr or store.rhs != addr + 2 or store.aux != 0 or loop.next != addr + 4) return null;
    // These commute with truncation, so the intermediate store/load pair can go.
    switch (op.op) {
        .bit_xor, .bit_and, .bit_or, .add => {},
        else => return null,
    }
    const operand = if (op.lhs == addr + 1) op.rhs else if (op.rhs == addr + 1) op.lhs else return null;
    if (op.ty != .u64 or s.get(operand).ty != .u64) return null;
    return .{ .base = base, .bound = loop.bound, .op = op.op, .operand = operand, .body = loop.body, .exit = loop.exit };
}

pub fn run(a: std.mem.Allocator, f: *F) !bool {
    const blocks = f.blocks.items;
    if (blocks.len != 7 or f.insts.len > 96 or f.ret_type != .void) return false;
    const first = f.insts.get(blocks[0].inst_end - 1);
    if (first.op != .jump) return false;
    const x = map(f, 0, first.aux) orelse return false;
    const bridge = blocks[x.exit];
    const second = f.insts.get(bridge.inst_end - 1);
    if (second.op != .jump) return false;
    const y = map(f, x.exit, second.aux) orelse return false;
    if (x.base != y.base or x.bound != y.bound) return false;
    const exit = blocks[y.exit];
    if (exit.inst_end - exit.inst_start != 2 or f.insts.get(exit.inst_end - 1).op != .ret) return false;
    var seen: u7 = 0;
    for ([_]u32{ 0, first.aux, x.body, x.exit, second.aux, y.body, y.exit }) |id| seen |= @as(u7, 1) << @intCast(id);
    if (seen != 127) return false;

    var ids: [96]u32 = @splat(ssa.NONE);
    var b = try ssa.SsaBuilder.define(a, f.name, f.signature());
    defer b.deinit();
    b.attrs = f.attrs;
    const pre = try b.createBlock();
    b.switchToBlock(pre);
    try b.sealBlock(pre);
    // Only hoist invariant literals and masks. Reject even dead calls or loads
    // between the maps, and any dependence on the first loop's final index.
    for ([_]ssa.BlockInfo{ blocks[0], bridge }) |block| {
        for (block.inst_start + 1..block.inst_end - 1) |i| {
            const v = f.insts.get(i);
            ids[i] = switch (v.op) {
                .param => try b.param(@intCast(v.aux)),
                .const_u64 => try b.constTyped(v.ty, v.constVal()),
                .bit_and => if (ids[v.lhs] != ssa.NONE and ids[v.rhs] != ssa.NONE)
                    try b.binop(.bit_and, v.ty, ids[v.lhs], ids[v.rhs])
                else
                    return false,
                else => return false,
            };
        }
    }
    if (ids[x.base] == ssa.NONE or ids[x.bound] == ssa.NONE or ids[x.operand] == ssa.NONE or ids[y.operand] == ssa.NONE) return false;
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    const one = try b.constU64(1);
    try b.writeVar(0, pre, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    try b.branch(try b.cmp(.cmp_ult, i, ids[x.bound]), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const addr = try b.gep(ids[x.base], i, 1);
    var value = try b.load8(addr, 0);
    for ([_]Map{ x, y }) |m| value = try b.binop(m.op, .u64, value, ids[m.operand]);
    try b.store8(addr, value, 0);
    try b.writeVar(0, body, try b.add(i, one));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
    try b.ret(null);
    const mask = f.param_noalias_mask;
    f.* = try b.finish();
    f.param_noalias_mask = mask;
    return true;
}
