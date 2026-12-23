//! Shared facts and SSA emission for replacing single-body loops.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const dom = @import("dom.zig");
const Id = ssa.ValueId;
const none = ssa.NONE;
const Allocator = std.mem.Allocator;

pub fn fillDefBlock(f: *const ssa.Function, def_block: []u32) void {
    @memset(def_block, none);
    for (f.blocks.items, 0..) |blk, b_idx| {
        @memset(def_block[blk.inst_start..blk.inst_end], @intCast(b_idx));
    }
}

pub fn isInvariant(f: *const ssa.Function, id: Id, header: u32, body: u32, pre: u32, d: *const dom.DomInfo, def_block: []const u32) bool {
    if (id >= f.insts.len) return false;
    const blk = def_block[id];
    return blk != none and blk != header and blk != body and d.dominates(blk, pre);
}

fn isBadExternal(v: Id, header: u32, body: u32, index: Id, acc: Id, def_block: []const u32) bool {
    if (v == none or v == acc or v == index) return false;
    const blk = def_block[v];
    return blk == header or blk == body;
}

pub fn hasBadExternalUse(f: *const ssa.Function, header: u32, body: u32, index: Id, acc: Id, def_block: []const u32) bool {
    for (f.blocks.items, 0..) |blk, b_idx| {
        if (b_idx == header or b_idx == body) continue;
        for (blk.inst_start + 1..blk.inst_end) |id| {
            const inst = f.insts.get(id);
            if (inst.op == .phi) {
                for (f.phiArgsOf(id)) |inc| {
                    if (isBadExternal(inc.value, header, body, index, acc, def_block)) return true;
                }
                continue;
            }
            switch (inst.op.operands()) {
                .none => {},
                .lhs => if (isBadExternal(inst.lhs, header, body, index, acc, def_block)) return true,
                .pair => if (isBadExternal(inst.lhs, header, body, index, acc, def_block) or
                    isBadExternal(inst.rhs, header, body, index, acc, def_block)) return true,
                .triple => if (isBadExternal(inst.lhs, header, body, index, acc, def_block) or
                    isBadExternal(inst.rhs, header, body, index, acc, def_block) or
                    isBadExternal(inst.aux, header, body, index, acc, def_block)) return true,
                .arguments => for (f.callArgsOf(id)) |arg| {
                    if (isBadExternal(arg, header, body, index, acc, def_block)) return true;
                },
                .indirect => {
                    if (isBadExternal(inst.aux, header, body, index, acc, def_block)) return true;
                    for (f.callArgsOf(id)) |arg| {
                        if (isBadExternal(arg, header, body, index, acc, def_block)) return true;
                    }
                },
            }
        }
    }
    return false;
}

pub const Emitter = struct {
    a: Allocator,
    f: *ssa.Function,

    pub fn append(e: *Emitter, inst: ssa.Inst) Allocator.Error!Id {
        const id: Id = @intCast(e.f.insts.len);
        try e.f.insts.append(e.a, inst);
        return id;
    }

    pub fn beginBlock(e: *Emitter, block_id: u32) Allocator.Error!u32 {
        const start: u32 = @intCast(e.f.insts.len);
        _ = try e.append(.{ .op = .block, .ty = .void, .aux = block_id });
        return start;
    }

    pub fn finishBlock(e: *Emitter, start: u32) Allocator.Error!void {
        try e.f.blocks.append(e.a, .{ .inst_start = start, .inst_end = @intCast(e.f.insts.len) });
    }

    pub fn constU64(e: *Emitter, v: u64) Allocator.Error!Id {
        return e.append(ssa.Inst.makeConst(.u64, v));
    }

    pub fn stackAlloc(e: *Emitter, size: u32, alignment: u32) Allocator.Error!Id {
        return e.append(.{ .op = .stack_alloc, .ty = .ptr, .lhs = size, .rhs = alignment });
    }

    pub fn binop(e: *Emitter, op: ssa.Op, ty: ssa.IrType, lhs: Id, rhs: Id) Allocator.Error!Id {
        return e.append(.{ .op = op, .ty = ty, .lhs = lhs, .rhs = rhs });
    }

    pub fn gep(e: *Emitter, base: Id, index: Id, scale: u32) Allocator.Error!Id {
        return e.append(.{ .op = .gep, .ty = .ptr, .lhs = base, .rhs = index, .aux = scale });
    }

    pub fn load(e: *Emitter, op: ssa.Op, ptr: Id) Allocator.Error!Id {
        return e.append(.{ .op = op, .ty = .u64, .lhs = ptr, .rhs = 0 });
    }

    pub fn select(e: *Emitter, cond: Id, t_val: Id, f_val: Id) Allocator.Error!Id {
        return e.append(.{ .op = .select, .ty = .u64, .lhs = cond, .rhs = t_val, .aux = f_val });
    }

    pub fn vector(e: *Emitter, op: ssa.VectorOp, a_val: Id, b_val: Id, dest: Id) Allocator.Error!Id {
        std.debug.assert(a_val != none);
        std.debug.assert((b_val != none) == (op.binary() or op == .shrn));
        std.debug.assert((dest != none) == op.vectorResult());
        var args = [3]Id{ a_val, b_val, dest };
        if (b_val == none) args[1] = dest;
        const count = op.arity();
        const start: u32 = @intCast(e.f.call_args.items.len);
        try e.f.call_args.appendSlice(e.a, args[0..count]);
        const result = try e.append(.{ .op = .vector, .ty = op.resultType(), .lhs = start, .rhs = count, .aux = op.encode() });
        return if (dest == none) result else dest;
    }

    pub fn neon(e: *Emitter, op: ssa.Neon, a_val: Id, b_val: Id, dest: Id) Allocator.Error!Id {
        return e.vector(op.vectorOp(), a_val, b_val, dest);
    }

    pub fn phi2(e: *Emitter, block_id: u32, ty: ssa.IrType, p0: u32, v0: Id) Allocator.Error!struct { id: Id, back_slot: u32 } {
        const start: u32 = @intCast(e.f.phi_incomings.items.len);
        try e.f.phi_incomings.append(e.a, .{ .block = p0, .value = v0 });
        try e.f.phi_incomings.append(e.a, .{ .block = none, .value = none });
        const id = try e.append(.{ .op = .phi, .ty = ty, .lhs = start, .rhs = 2, .aux = block_id });
        return .{ .id = id, .back_slot = start + 1 };
    }
};

fn remapId(v: *Id, old_acc: Id, new_acc: Id, old_idx: Id, new_idx: Id) void {
    if (v.* == old_acc) {
        v.* = new_acc;
    } else if (v.* == old_idx) {
        v.* = new_idx;
    }
}

pub const Outputs = struct {
    pre: u32,
    header: u32,
    body: u32,
    exit: u32,
    acc: Id,
    index: Id,
};

pub fn redirect(out: *ssa.Function, k: Outputs, setup: u32, cur_block: u32, acc: Id, index: Id) void {
    // Redirect preheader edge from old header to setup.
    const pre_term_id = out.blocks.items[k.pre].inst_end - 1;
    var pre_term = out.insts.get(pre_term_id);
    for (pre_term.targets()) |target| if (target) |dst| {
        if (dst.* == k.header) dst.* = setup;
    };
    out.insts.set(pre_term_id, pre_term);

    // Remap uses of old acc/index outside the replaced loop and fix exit phis.
    for (out.blocks.items[0..setup], 0..) |blk, b_idx| {
        if (b_idx == k.header or b_idx == k.body) continue;
        for (blk.inst_start + 1..blk.inst_end) |id| {
            var inst = out.insts.get(id);
            if (inst.op == .phi) {
                for (out.phi_incomings.items[inst.lhs..][0..inst.rhs]) |*inc| {
                    if (b_idx == k.exit and inc.block == k.header) inc.block = cur_block;
                    remapId(&inc.value, k.acc, acc, k.index, index);
                }
                continue;
            }
            switch (inst.op.operands()) {
                .none => {},
                .lhs => remapId(&inst.lhs, k.acc, acc, k.index, index),
                .pair => {
                    remapId(&inst.lhs, k.acc, acc, k.index, index);
                    remapId(&inst.rhs, k.acc, acc, k.index, index);
                },
                .triple => {
                    remapId(&inst.lhs, k.acc, acc, k.index, index);
                    remapId(&inst.rhs, k.acc, acc, k.index, index);
                    remapId(&inst.aux, k.acc, acc, k.index, index);
                },
                .arguments => for (out.call_args.items[inst.lhs..][0..inst.rhs]) |*arg| {
                    remapId(arg, k.acc, acc, k.index, index);
                },
                .indirect => {
                    remapId(&inst.aux, k.acc, acc, k.index, index);
                    for (out.call_args.items[inst.lhs..][0..inst.rhs]) |*arg| {
                        remapId(arg, k.acc, acc, k.index, index);
                    }
                },
            }
            out.insts.set(id, inst);
        }
    }
}
