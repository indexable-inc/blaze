//! Fuse adjacent checked, in-place byte maps after bounds and overflow checks
//! have been proved redundant. Match the whole CFG before emitting anything.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const byte_map = @import("../ssa/byte_map.zig");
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
    // A preheader, header and body cost at least 2+4+7 instructions.
    const max_values = 96;
    const max_maps = max_values / 13;
    if (blocks.len < 7 or blocks.len % 3 != 1 or blocks.len / 3 > max_maps or
        f.insts.len > max_values or f.ret_type != .void) return false;
    var seen: [3 * max_maps + 1]bool = @splat(false);
    var maps: [max_maps]Map = undefined;
    const chain = maps[0 .. blocks.len / 3];
    var pre: u32 = 0;
    seen[pre] = true;
    for (chain, 0..) |*m, i| {
        const jump = f.terminator(pre);
        if (jump.op != .jump) return false;
        m.* = map(f, pre, jump.aux) orelse return false;
        if (i != 0 and (m.base != chain[0].base or m.bound != chain[0].bound)) return false;
        for ([_]u32{ jump.aux, m.body, m.exit }) |id| {
            if (seen[id]) return false;
            seen[id] = true;
        }
        pre = m.exit;
    }
    const exit = blocks[pre];
    if (exit.inst_end - exit.inst_start != 2 or f.terminator(pre).op != .ret) return false;

    var ids: [max_values]u32 = @splat(ssa.NONE);
    var steps: [max_maps]byte_map.Step = undefined;
    var b = try byte_map.start(a, f);
    defer b.deinit();
    // Only hoist invariant literals and masks. Reject even dead calls or loads
    // between maps, and dependence on any previous loop's final index.
    pre = 0;
    for (chain, 0..) |m, j| {
        const block = blocks[pre];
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
        if (ids[m.base] == ssa.NONE or ids[m.bound] == ssa.NONE or ids[m.operand] == ssa.NONE) return false;
        steps[j] = .{ .op = m.op, .operand = ids[m.operand] };
        pre = m.exit;
    }
    f.* = try byte_map.finish(&b, f, ids[chain[0].base], ids[chain[0].bound], steps[0..chain.len]);
    return true;
}
