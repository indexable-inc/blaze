//! Isolated kernels can have one contiguous fill store or read-only reductions.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Allocator = std.mem.Allocator;
const Id = ssa.ValueId;
const none = ssa.NONE;

fn term(f: *const ssa.Function, block: u32) ssa.Inst {
    return f.insts.get(f.blocks.items[block].inst_end - 1);
}

fn constant(f: *const ssa.Function, id: Id, value: u64) bool {
    return id < f.insts.len and f.insts.items(.op)[id] == .const_u64 and f.constValueAt(id) == value;
}

fn update(f: *const ssa.Function, id: Id, header: u32, body: u32) ?Id {
    if (id >= f.insts.len) return null;
    const phi = f.insts.get(id);
    if (phi.op != .phi or phi.aux != header or phi.rhs != 2 or phi.ty != .u64) return null;
    const args = f.phiArgsOf(id);
    const initial: usize = @intFromBool(args[0].block != 0);
    if (args[initial].block != 0 or !constant(f, args[initial].value, 0) or args[1 - initial].block != body) return null;
    const next = f.insts.get(args[1 - initial].value);
    if (next.op != .add or next.ty != .u64) return null;
    if (next.lhs == id) return next.rhs;
    if (next.rhs == id) return next.lhs;
    return null;
}
const Kernel = struct { base: Id, len: Id, needle: Id, scale: u32, second: Id = none, fill: bool = false, population: bool = false };

fn byteBase(f: *const ssa.Function, addr: Id, index: Id) ?Id {
    const ptr = f.insts.get(addr);
    if (ptr.op != .gep or ptr.aux != 1 or ptr.rhs != index or f.insts.items(.op)[ptr.lhs] != .param) return null;
    return ptr.lhs;
}

fn match(f: *const ssa.Function) ?Kernel {
    if (f.blocks.items.len != 4 or f.insts.len > 48) return null;
    const start = term(f, 0);
    if (start.op != .jump or start.aux == 0) return null;
    const header = start.aux;
    const branch = term(f, header);
    if (branch.op != .branch or branch.rhs == 0 or branch.aux == 0) return null;
    const body = branch.rhs;
    const back = term(f, body);
    const exit = term(f, branch.aux);
    if (back.op != .jump or back.aux != header or exit.op != .ret) return null;
    const cond = f.insts.get(branch.lhs);
    const ops = f.insts.items(.op);
    if (cond.op != .cmp_ult or ops[cond.rhs] != .param) return null;
    const index = cond.lhs;
    if (!constant(f, update(f, index, header, body) orelse return null, 1)) return null;
    const bounds = f.blocks.items[body];
    var store: Id = none;
    for (ops, 0..) |op, i| switch (op) {
        .block, .param, .const_u64, .phi, .cmp_ult, .cmp_eq, .gep, .jump, .branch, .ret, .load8, .load32, .load64 => {},
        .lsr, .bit_and, .mul, .sub, .shl, .add => if (f.insts.items(.ty)[i] != .u64) return null,
        .store8 => {
            if (store != none or i < bounds.inst_start or i >= bounds.inst_end) return null;
            store = @intCast(i);
        },
        else => return null,
    };
    if (store != none) {
        for (ops) |op| if (op.accessWidth() != 0 and !op.isStore()) return null;
        if (!((f.ret_type == .void and exit.lhs == none) or (f.ret_type == .u64 and (exit.lhs == index or exit.lhs == cond.rhs)))) return null;
        const write = f.insts.get(store);
        if (write.aux != 0 or (ops[write.rhs] != .param and ops[write.rhs] != .const_u64)) return null;
        return .{ .fill = true, .base = byteBase(f, write.lhs, index) orelse return null, .len = cond.rhs, .needle = write.rhs, .scale = 1 };
    }
    if (f.ret_type != .u64) return null;
    var second: Id = none;
    var other: Id = none;
    var item = update(f, exit.lhs, header, body) orelse return null;
    var needle: Id = none;
    if (ops[item] == .cmp_eq) {
        const eq = f.insts.get(item);
        needle = if (ops[eq.lhs] == .load8) eq.rhs else eq.lhs;

        item = if (needle == eq.rhs) eq.lhs else eq.rhs;
        if (ops[needle] == .load8) {
            const peer = f.insts.get(needle);
            if (peer.rhs != 0 or peer.ty != .u64 or needle < bounds.inst_start or needle >= bounds.inst_end) return null;
            second = byteBase(f, peer.lhs, index) orelse return null;
            other = needle;
            needle = none;
        } else if (ops[needle] != .param and ops[needle] != .const_u64) return null;
    }
    const population = ops[item] == .lsr or ops[item] == .bit_and;
    if (population) {
        if (needle != none or second != none) return null;
        const pattern = @import("bit_count.zig").init(f);
        // Rust returns a u32. A count of at most 64 survives either mask.
        const result = pattern.with(item, .bit_and, 0xffff_ffff) orelse pattern.with(item, .bit_and, 255) orelse item;
        item = pattern.source(result, u64) orelse return null;
        if (ops[item] != .load64) return null;
    }
    const load = f.insts.get(item);
    const scale: u32 = if (population) 8 else if (load.op == .load8) 1 else if (load.op == .load32 and needle == none and second == none) 4 else return null;
    if (load.rhs != 0 or load.ty != .u64) return null;
    const ptr = f.insts.get(load.lhs);
    var base = ptr.lhs;
    if (ptr.op == .add) {
        base = if (ops[ptr.lhs] == .param) ptr.lhs else ptr.rhs;
        const offset = if (base == ptr.lhs) ptr.rhs else ptr.lhs;
        if (!@import("autovec.zig").scaledIndex(f, offset, index, load.op.accessWidth())) return null;
    } else if (ptr.op != .gep or ptr.aux != scale or ptr.rhs != index) return null;
    if (ops[base] != .param) return null;
    if (item < bounds.inst_start or item >= bounds.inst_end) return null;
    for (ops, 0..) |op, i| if (op.accessWidth() != 0 and i != item and i != other) return null;
    return .{ .second = second, .base = base, .len = cond.rhs, .needle = needle, .scale = scale, .population = population };
}

fn reduction(population: bool, scale: u32) ssa.VectorOp {
    if (population) return .vpopcnt128;
    std.debug.assert(scale == 1 or scale == 4);
    return if (scale == 1) .vsum_u8x16 else .vsum_u32x4;
}

const dom = @import("dom.zig");
const cfg = @import("cfg.zig");

const EmbeddedKernel = struct {
    pre: u32,
    header: u32,
    body: u32,
    exit: u32,
    index: Id,
    acc: Id,
    init_acc: Id,
    base: Id,
    len: Id,
    len_const: ?u64 = null,
    needle: Id = none,
    needle_const: ?u64 = null,
    second: Id = none,
    scale: u32,
    population: bool = false,
};

fn isInvariant(f: *const ssa.Function, id: Id, header: u32, body: u32, pre: u32, d: *const dom.DomInfo, def_block: []const u32) bool {
    if (id >= f.insts.len) return false;
    const blk = def_block[id];
    return blk != none and blk != header and blk != body and d.dominates(blk, pre);
}

fn indexedBase(
    f: *const ssa.Function,
    addr: Id,
    index: Id,
    scale: u32,
    header: u32,
    body: u32,
    pre: u32,
    d: *const dom.DomInfo,
    def_block: []const u32,
) ?Id {
    if (addr >= f.insts.len) return null;
    const ptr = f.insts.get(addr);
    const autovec = @import("autovec.zig");
    if (ptr.op == .gep) {
        if (ptr.aux == scale and ptr.rhs == index and isInvariant(f, ptr.lhs, header, body, pre, d, def_block)) return ptr.lhs;
        if (ptr.aux == 1 and isInvariant(f, ptr.lhs, header, body, pre, d, def_block) and autovec.scaledIndex(f, ptr.rhs, index, @intCast(scale))) return ptr.lhs;
        return null;
    }
    if (ptr.op == .add and (ptr.ty == .u64 or ptr.ty == .ptr)) {
        if (isInvariant(f, ptr.lhs, header, body, pre, d, def_block) and autovec.scaledIndex(f, ptr.rhs, index, @intCast(scale))) return ptr.lhs;
        if (isInvariant(f, ptr.rhs, header, body, pre, d, def_block) and autovec.scaledIndex(f, ptr.lhs, index, @intCast(scale))) return ptr.rhs;
    }
    return null;
}

fn addStep(f: *const ssa.Function, phi_id: Id, pre: u32, body: u32, require_zero_init: bool) ?struct { init: Id, item: Id } {
    if (phi_id >= f.insts.len) return null;
    const phi = f.insts.get(phi_id);
    if (phi.op != .phi or phi.rhs != 2 or phi.ty != .u64) return null;
    const args = f.phiArgsOf(phi_id);
    const init_idx: usize = @intFromBool(args[0].block != pre);
    if (args[init_idx].block != pre or args[1 - init_idx].block != body) return null;
    const init_val = args[init_idx].value;
    if (require_zero_init and !constant(f, init_val, 0)) return null;
    const next_id = args[1 - init_idx].value;
    const bounds = f.blocks.items[body];
    if (next_id <= bounds.inst_start or next_id >= bounds.inst_end - 1) return null;
    const next = f.insts.get(next_id);
    if (next.op != .add or next.ty != .u64) return null;
    if (next.lhs == phi_id and next.rhs != phi_id) return .{ .init = init_val, .item = next.rhs };
    if (next.rhs == phi_id and next.lhs != phi_id) return .{ .init = init_val, .item = next.lhs };
    return null;
}

fn isBadExternal(v: Id, header: u32, body: u32, index: Id, acc: Id, def_block: []const u32) bool {
    if (v == none or v == acc or v == index) return false;
    const blk = def_block[v];
    return blk == header or blk == body;
}

fn hasBadExternalUse(f: *const ssa.Function, header: u32, body: u32, index: Id, acc: Id, def_block: []const u32) bool {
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

fn matchEmbeddedAt(f: *const ssa.Function, header: u32, d: *const dom.DomInfo, def_block: []const u32) ?EmbeddedKernel {
    if (header == 0 or header >= f.blocks.items.len or d.rpo_num[header] == none) return null;
    const h_blk = f.blocks.items[header];
    if (h_blk.preds_len != 2) return null;
    const branch = term(f, header);
    if (branch.op != .branch or branch.rhs == 0 or branch.aux == 0 or branch.rhs == branch.aux) return null;

    const cond = f.insts.get(branch.lhs);
    const ops = f.insts.items(.op);
    var body = branch.rhs;
    var exit = branch.aux;
    var index: Id = none;
    var len: Id = none;
    switch (cond.op) {
        .cmp_ult => {
            index = cond.lhs;
            len = cond.rhs;
        },
        .cmp_ne => {
            if (cond.lhs < ops.len and ops[cond.lhs] == .phi and def_block[cond.lhs] == header) {
                index = cond.lhs;
                len = cond.rhs;
            } else {
                index = cond.rhs;
                len = cond.lhs;
            }
        },
        .cmp_ule => {
            // !(len <= index) is equivalent to index < len.
            body = branch.aux;
            exit = branch.rhs;
            index = cond.rhs;
            len = cond.lhs;
        },
        else => return null,
    }
    if (body == header or exit == header or exit == body) return null;
    const b_blk = f.blocks.items[body];
    if (b_blk.preds_len != 1 or f.predsOf(body)[0] != header) return null;
    const back = term(f, body);
    if (back.op != .jump or back.aux != header) return null;

    const preds = f.predsOf(header);
    const pre = if (preds[0] == body) preds[1] else if (preds[1] == body) preds[0] else return null;
    if (pre == header or pre == body or d.rpo_num[pre] == none or !d.dominates(pre, header)) return null;
    const pre_term = term(f, pre);
    if (pre_term.op == .jump) {
        if (pre_term.aux != header) return null;
    } else if (pre_term.op == .branch) {
        if ((pre_term.rhs == header) == (pre_term.aux == header)) return null;
    } else return null;

    if (len >= ops.len or f.insts.items(.ty)[len] != .u64) return null;
    const len_const: ?u64 = if (ops[len] == .const_u64) f.constValueAt(len) else null;
    if (len_const == null and !isInvariant(f, len, header, body, pre, d, def_block)) return null;

    // Header may contain only index phi, one accumulator phi, the guard, and literals.
    var acc: Id = none;
    var found_index = false;
    for (h_blk.inst_start + 1..h_blk.inst_end - 1) |id| {
        if (id == index) {
            found_index = true;
        } else if (ops[id] == .phi) {
            if (acc != none) return null;
            acc = @intCast(id);
        } else if (id != branch.lhs and ops[id] != .const_u64) {
            return null;
        }
    }
    if (!found_index or acc == none) return null;

    const idx_step = addStep(f, index, pre, body, true) orelse return null;
    if (!constant(f, idx_step.item, 1)) return null;
    const acc_step = addStep(f, acc, pre, body, false) orelse return null;
    if (!isInvariant(f, acc_step.init, header, body, pre, d, def_block)) return null;

    var item = acc_step.item;
    if (item <= b_blk.inst_start or item >= b_blk.inst_end - 1) return null;
    var needle: Id = none;
    var needle_const: ?u64 = null;
    var second: Id = none;
    var other_load: Id = none;

    if (ops[item] == .cmp_eq) {
        const eq = f.insts.get(item);
        const lhs_load = eq.lhs > b_blk.inst_start and eq.lhs < b_blk.inst_end - 1 and ops[eq.lhs] == .load8;
        const rhs_load = eq.rhs > b_blk.inst_start and eq.rhs < b_blk.inst_end - 1 and ops[eq.rhs] == .load8;
        if (!lhs_load and !rhs_load) return null;
        item = if (lhs_load) eq.lhs else eq.rhs;
        const peer_id = if (lhs_load) eq.rhs else eq.lhs;
        if (peer_id > b_blk.inst_start and peer_id < b_blk.inst_end - 1 and ops[peer_id] == .load8) {
            const peer = f.insts.get(peer_id);
            if (peer.rhs != 0 or !peer.ty.isInt()) return null;
            second = indexedBase(f, peer.lhs, index, 1, header, body, pre, d, def_block) orelse return null;
            other_load = peer_id;
        } else if (peer_id < ops.len and ops[peer_id] == .const_u64) {
            needle = peer_id;
            needle_const = f.constValueAt(peer_id);
        } else if (isInvariant(f, peer_id, header, body, pre, d, def_block) and f.insts.items(.ty)[peer_id].isInt()) {
            needle = peer_id;
        } else return null;
    }

    const population = ops[item] == .lsr or ops[item] == .bit_and;
    if (population) {
        if (needle != none or second != none) return null;
        const pattern = @import("bit_count.zig").init(f);
        var result = item;
        for (0..2) |_| {
            result = pattern.with(result, .bit_and, 0xffff_ffff) orelse pattern.with(result, .bit_and, 255) orelse break;
        }
        item = pattern.source(result, u64) orelse return null;
        if (item <= b_blk.inst_start or item >= b_blk.inst_end - 1 or ops[item] != .load64) return null;
    }

    const load = f.insts.get(item);
    const scale: u32 = if (population) 8 else if (load.op == .load8) 1 else if (load.op == .load32 and needle == none and second == none) 4 else return null;
    if (load.rhs != 0 or !load.ty.isInt()) return null;
    const base = indexedBase(f, load.lhs, index, scale, header, body, pre, d, def_block) orelse return null;

    // Body must contain no side effects and no memory accesses beyond the matched load(s).
    const tys = f.insts.items(.ty);
    for (b_blk.inst_start + 1..b_blk.inst_end - 1) |i| {
        if (i == item or i == other_load) continue;
        switch (ops[i]) {
            .const_u64, .gep, .cmp_ult, .cmp_eq => {},
            .lsr, .bit_and, .mul, .sub, .shl, .add => if (!tys[i].isIntOrPtr()) return null,
            else => return null,
        }
    }

    if (hasBadExternalUse(f, header, body, index, acc, def_block)) return null;

    return .{
        .pre = pre,
        .header = header,
        .body = body,
        .exit = exit,
        .index = index,
        .acc = acc,
        .init_acc = acc_step.init,
        .base = base,
        .len = len,
        .len_const = len_const,
        .needle = needle,
        .needle_const = needle_const,
        .second = second,
        .scale = scale,
        .population = population,
    };
}

fn fillDefBlock(f: *const ssa.Function, def_block: []u32) void {
    @memset(def_block, none);
    for (f.blocks.items, 0..) |blk, b_idx| {
        @memset(def_block[blk.inst_start..blk.inst_end], @intCast(b_idx));
    }
}

fn hasCandidateLoop(f: *const ssa.Function) bool {
    if (f.blocks.items.len < 4 or f.phi_incomings.items.len < 4) return false;
    for (1..f.blocks.items.len) |h| {
        if (f.blocks.items[h].preds_len != 2) continue;
        const br = term(f, @intCast(h));
        if (br.op != .branch or br.rhs == 0 or br.aux == 0 or br.rhs == br.aux) continue;
        const cond_op = f.insts.items(.op)[br.lhs];
        if (cond_op != .cmp_ult and cond_op != .cmp_ne and cond_op != .cmp_ule) continue;
        const body = if (cond_op == .cmp_ule) br.aux else br.rhs;
        if (body == h or f.blocks.items[body].preds_len != 1) continue;
        const back = term(f, body);
        if (back.op == .jump and back.aux == h) return true;
    }
    return false;
}

/// Read-only predicate for `autovec.zig` to defer loops that native AArch64 lowers to NEON.
pub fn matchesEmbeddedLoop(f: *const ssa.Function, header: u32, d: *const dom.DomInfo, def_block: []const u32) bool {
    return matchEmbeddedAt(f, header, d, def_block) != null;
}

pub fn matches(scratch: Allocator, f: *const ssa.Function) Allocator.Error!bool {
    if (match(f) != null) return true;
    if (!hasCandidateLoop(f)) return false;
    return try findEmbedded(scratch, f) != null;
}

const Emitter = struct {
    a: Allocator,
    f: *ssa.Function,

    fn append(e: *Emitter, inst: ssa.Inst) Allocator.Error!Id {
        const id: Id = @intCast(e.f.insts.len);
        try e.f.insts.append(e.a, inst);
        return id;
    }

    fn beginBlock(e: *Emitter, block_id: u32) Allocator.Error!u32 {
        const start: u32 = @intCast(e.f.insts.len);
        _ = try e.append(.{ .op = .block, .ty = .void, .aux = block_id });
        return start;
    }

    fn finishBlock(e: *Emitter, start: u32) Allocator.Error!void {
        try e.f.blocks.append(e.a, .{ .inst_start = start, .inst_end = @intCast(e.f.insts.len) });
    }

    fn constU64(e: *Emitter, v: u64) Allocator.Error!Id {
        return e.append(ssa.Inst.makeConst(.u64, v));
    }

    fn stackAlloc(e: *Emitter, size: u32, alignment: u32) Allocator.Error!Id {
        return e.append(.{ .op = .stack_alloc, .ty = .ptr, .lhs = size, .rhs = alignment });
    }

    fn binop(e: *Emitter, op: ssa.Op, ty: ssa.IrType, lhs: Id, rhs: Id) Allocator.Error!Id {
        return e.append(.{ .op = op, .ty = ty, .lhs = lhs, .rhs = rhs });
    }

    fn gep(e: *Emitter, base: Id, index: Id, scale: u32) Allocator.Error!Id {
        return e.append(.{ .op = .gep, .ty = .ptr, .lhs = base, .rhs = index, .aux = scale });
    }

    fn load(e: *Emitter, op: ssa.Op, ptr: Id) Allocator.Error!Id {
        return e.append(.{ .op = op, .ty = .u64, .lhs = ptr, .rhs = 0 });
    }

    fn select(e: *Emitter, cond: Id, t_val: Id, f_val: Id) Allocator.Error!Id {
        return e.append(.{ .op = .select, .ty = .u64, .lhs = cond, .rhs = t_val, .aux = f_val });
    }

    fn vector(e: *Emitter, op: ssa.VectorOp, a_val: Id, b_val: Id, dest: Id) Allocator.Error!Id {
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

    fn neon(e: *Emitter, op: ssa.Neon, a_val: Id, b_val: Id, dest: Id) Allocator.Error!Id {
        return e.vector(op.vectorOp(), a_val, b_val, dest);
    }

    fn phi2(e: *Emitter, block_id: u32, p0: u32, v0: Id) Allocator.Error!struct { id: Id, back_slot: u32 } {
        const start: u32 = @intCast(e.f.phi_incomings.items.len);
        try e.f.phi_incomings.append(e.a, .{ .block = p0, .value = v0 });
        try e.f.phi_incomings.append(e.a, .{ .block = none, .value = none });
        const id = try e.append(.{ .op = .phi, .ty = .u64, .lhs = start, .rhs = 2, .aux = block_id });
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

fn spliceEmbedded(a: Allocator, out: *ssa.Function, k: EmbeddedKernel) Allocator.Error!void {
    const orig_blocks: u32 = @intCast(out.blocks.items.len);
    const setup: u32 = orig_blocks;
    var e: Emitter = .{ .a = a, .f = out };

    const setup_start = try e.beginBlock(setup);
    const len_val = if (k.len_const) |c| try e.constU64(c) else k.len;
    const zero = try e.constU64(0);
    const one = try e.constU64(1);
    const tail = if (k.population) try e.stackAlloc(16, 16) else none;
    const lanes: u64 = 16 / k.scale;
    const pair = k.second != none;
    const count = k.needle != none or pair;
    const needle_val = if (k.needle == none) none else if (k.needle_const) |c| try e.constU64(c) else k.needle;
    const mask = if (count) try e.constU64(255) else none;
    const splat = if (count and !pair) try e.neon(.splat, needle_val, none, try e.stackAlloc(16, 16)) else none;
    var matches_slots: [4]Id = undefined;
    if (count) for (&matches_slots) |*slot| {
        slot.* = try e.stackAlloc(16, 16);
    };

    var cur_block = setup;
    var cur_start = setup_start;
    var index = zero;
    var acc = k.init_acc;

    for ([_]usize{ 4, 1, 0 }) |width| {
        const wide = width != 0;
        const step = if (wide) try e.constU64(lanes * width) else one;
        const limit = if (wide) try e.binop(.bit_and, .u64, len_val, try e.constU64(~(lanes * width - 1))) else len_val;

        const head: u32 = @intCast(out.blocks.items.len + 1);
        const body_blk = head + 1;
        const done = head + 2;

        _ = try e.append(.{ .op = .jump, .ty = .void, .aux = head });
        try e.finishBlock(cur_start);

        const head_start = try e.beginBlock(head);
        const idx_phi = try e.phi2(head, cur_block, index);
        const accumulators: usize = if (count) 1 else @max(width, 1);
        var sums: [4]Id = undefined;
        var sum_slots: [4]u32 = undefined;
        for (0..accumulators) |j| {
            const p = try e.phi2(head, cur_block, if (j == 0) acc else zero);
            sums[j] = p.id;
            sum_slots[j] = p.back_slot;
        }
        const cond = try e.binop(.cmp_ult, .i1, idx_phi.id, limit);
        _ = try e.append(.{ .op = .branch, .ty = .void, .lhs = cond, .rhs = body_blk, .aux = done });
        try e.finishBlock(head_start);

        const body_start = try e.beginBlock(body_blk);
        const ptr = try e.gep(k.base, idx_phi.id, k.scale);
        const peer = if (pair) try e.gep(k.second, idx_phi.id, 1) else none;
        for (0..accumulators) |j| {
            var item: Id = undefined;
            if (!wide and k.population) {
                const both = try e.vector(.vsplat64, try e.load(.load64, ptr), none, tail);
                item = try e.binop(.lsr, .u64, try e.vector(.vpopcnt128, both, none, none), one);
            } else if (!wide) {
                item = try e.load(if (k.scale == 1) .load8 else .load32, ptr);
                if (count) item = try e.binop(.cmp_eq, .i1, item, if (pair) try e.load(.load8, peer) else needle_val);
            } else if (count) {
                for (matches_slots[0..width], 0..) |slot, i| {
                    const offset = try e.constU64(16 * i);
                    const lhs = if (i == 0) ptr else try e.gep(ptr, offset, 1);
                    const rhs = if (!pair) splat else if (i == 0) peer else try e.gep(peer, offset, 1);
                    _ = try e.neon(.eq, lhs, rhs, slot);
                }
                if (width == 4) {
                    const lo = try e.vector(.vadd_u8x16, matches_slots[0], matches_slots[1], matches_slots[0]);
                    const hi = try e.vector(.vadd_u8x16, matches_slots[2], matches_slots[3], matches_slots[2]);
                    _ = try e.vector(.vadd_u8x16, lo, hi, lo);
                }
                const neg = try e.neon(.sum, matches_slots[0], none, none);
                item = try e.binop(.bit_and, .u64, try e.binop(.sub, .u64, zero, neg), mask);
            } else {
                const src = if (j == 0) ptr else try e.gep(ptr, try e.constU64(16 * j), 1);
                item = try e.vector(reduction(k.population, k.scale), src, none, none);
            }
            const next_sum = try e.binop(.add, .u64, sums[j], item);
            out.phi_incomings.items[sum_slots[j]] = .{ .block = body_blk, .value = next_sum };
        }
        const next_idx = try e.binop(.add, .u64, idx_phi.id, step);
        out.phi_incomings.items[idx_phi.back_slot] = .{ .block = body_blk, .value = next_idx };
        _ = try e.append(.{ .op = .jump, .ty = .void, .aux = head });
        try e.finishBlock(body_start);

        cur_block = done;
        cur_start = try e.beginBlock(done);
        index = idx_phi.id;
        acc = if (accumulators == 4)
            try e.binop(.add, .u64, try e.binop(.add, .u64, sums[0], sums[1]), try e.binop(.add, .u64, sums[2], sums[3]))
        else
            sums[0];
    }

    if (count and !pair) {
        acc = try e.select(try e.binop(.cmp_ule, .i1, needle_val, mask), acc, k.init_acc);
    }
    _ = try e.append(.{ .op = .jump, .ty = .void, .aux = k.exit });
    try e.finishBlock(cur_start);

    // Redirect preheader edge from old header to setup.
    const pre_term_id = out.blocks.items[k.pre].inst_end - 1;
    var pre_term = out.insts.get(pre_term_id);
    for (pre_term.targets()) |target| if (target) |dst| {
        if (dst.* == k.header) dst.* = setup;
    };
    out.insts.set(pre_term_id, pre_term);

    // Remap uses of old acc/index outside the replaced loop and fix exit phis.
    for (out.blocks.items[0..orig_blocks], 0..) |blk, b_idx| {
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

    const removed = try cfg.simplifyCfg(a, out);
    std.debug.assert(removed);
}

fn findEmbedded(a: Allocator, f: *const ssa.Function) Allocator.Error!?EmbeddedKernel {
    const def_block = try a.alloc(u32, f.insts.len);
    defer a.free(def_block);
    fillDefBlock(f, def_block);
    var d = try dom.computeDominators(a, f);
    defer d.deinit(a);
    for (d.rpo_order) |h| {
        const k = matchEmbeddedAt(f, h, &d, def_block) orelse continue;
        return k;
    }
    return null;
}

fn lowerEmbedded(a: Allocator, f: *const ssa.Function) Allocator.Error!?ssa.Function {
    if (!hasCandidateLoop(f)) return null;
    const first = (try findEmbedded(a, f)) orelse return null;
    var out = try @import("../verify_packet.zig").cloneFunction(a, f);
    errdefer out.deinit(a);
    try spliceEmbedded(a, &out, first);
    for (0..3) |_| {
        const next = (try findEmbedded(a, &out)) orelse break;
        try spliceEmbedded(a, &out, next);
    }
    return out;
}

pub fn lower(a: Allocator, f: *const ssa.Function) Allocator.Error!?ssa.Function {
    if (match(f)) |k| {
        return build(a, f, k) catch |err| switch (err) {
            error.InvalidNeonOperands, error.VariableChangesType => unreachable, // operand counts are fixed below, and variables are words
            error.OutOfMemory => return error.OutOfMemory,
        };
    }
    return lowerEmbedded(a, f);
}

fn build(a: Allocator, f: *const ssa.Function, k: Kernel) !ssa.Function {
    var b = try ssa.SsaBuilder.define(a, f.name, f.signature());
    b.attrs = f.attrs;
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    var params: [ssa.MAX_PARAMS]Id = undefined;
    for (params[0..f.param_count], 0..) |*v, i| v.* = try b.param(@intCast(i));
    const base = params[f.insts.items(.aux)[k.base]];
    const len = params[f.insts.items(.aux)[k.len]];
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const tail = if (k.population) try b.stackAlloc(16, 16) else none;
    const lanes: u64 = 16 / k.scale;
    const pair = k.second != none;
    const count = !k.fill and (k.needle != none or pair);
    const needle = if (k.needle == none) none else if (f.insts.items(.op)[k.needle] == .param) params[f.insts.items(.aux)[k.needle]] else try b.constU64(f.constValueAt(k.needle));
    const mask = if (count) try b.constU64(255) else none;
    const splat = if (count and !pair) try b.neon(.splat, needle, none, try b.stackAlloc(16, 16)) else none;
    var match_slots: [4]Id = undefined;
    if (count) for (&match_slots) |*slot| {
        slot.* = try b.stackAlloc(16, 16);
    };
    var prev = entry;
    var index = zero;
    var acc = zero;
    // Four vectors, one vector, then scalar cleanup. Round down before
    // stepping so even maxInt(u64) cannot wrap past the last full batch.
    for ([_]usize{ 4, 1, 0 }) |width| {
        if (width == 4 and k.fill) continue;
        const wide = width != 0;
        const step = if (wide) try b.constU64(lanes * width) else one;
        const limit = if (wide) try b.bitAnd(len, try b.constU64(~(lanes * width - 1))) else len;
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        var sums: [4]Id = undefined;
        const accumulators: usize = if (k.fill) 0 else if (count) 1 else @max(width, 1);
        const active = sums[0..accumulators];
        try b.writeVar(0, prev, index);
        for (0..accumulators) |j| try b.writeVar(@intCast(j + 1), prev, if (j == 0) acc else zero);
        try b.jump(head);
        b.switchToBlock(head);
        index = try b.readVar(0, head);
        for (active, 0..) |*v, j| v.* = try b.readVar(@intCast(j + 1), head);
        try b.branch(try b.cmp(.cmp_ult, index, limit), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        const ptr = try b.gep(base, index, k.scale);
        const peer = if (pair) try b.gep(params[f.insts.items(.aux)[k.second]], index, 1) else none;
        if (k.fill) {
            if (wide) {
                _ = try b.neon(.splat, needle, none, ptr);
            } else try b.store8(ptr, needle, 0);
        }
        for (active, 0..) |v, j| {
            var item: Id = undefined;
            if (!wide and k.population) {
                // Duplicate only the last word, never load past the slice.
                const both = try b.vector(.vsplat64, try b.load64(ptr, 0), none, tail);
                item = try b.lsr(try b.vector(.vpopcnt128, both, none, none), one);
            } else if (!wide) {
                item = if (k.scale == 1) try b.load8(ptr, 0) else try b.load32(ptr, 0);
                if (count) item = try b.cmp(.cmp_eq, item, if (pair) try b.load8(peer, 0) else needle);
            } else if (count) {
                for (match_slots[0..width], 0..) |slot, i| {
                    const offset = try b.constU64(16 * i);
                    const lhs = if (i == 0) ptr else try b.gep(ptr, offset, 1);
                    const rhs = if (!pair) splat else if (i == 0) peer else try b.gep(peer, offset, 1);
                    _ = try b.neon(.eq, lhs, rhs, slot);
                }
                // Each match contributes -1 modulo 256. At most 64 matches
                // fit in one batch, so one horizontal sum recovers all of them.
                if (width == 4) {
                    const lo = try b.vector(.vadd_u8x16, match_slots[0], match_slots[1], match_slots[0]);
                    const hi = try b.vector(.vadd_u8x16, match_slots[2], match_slots[3], match_slots[2]);
                    _ = try b.vector(.vadd_u8x16, lo, hi, lo);
                }
                const neg = try b.neon(.sum, match_slots[0], none, none);
                item = try b.bitAnd(try b.sub(zero, neg), mask);
            } else {
                // UADDLV widens exactly. Only wrapping u64 adds change order.
                const src = if (j == 0) ptr else try b.gep(ptr, try b.constU64(16 * j), 1);
                item = try b.vector(reduction(k.population, k.scale), src, none, none);
            }
            try b.writeVar(@intCast(j + 1), body, try b.add(v, item));
        }
        try b.writeVar(0, body, try b.add(index, step));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(done);
        try b.sealBlock(done);
        if (!k.fill) acc = if (active.len == 4) try b.add(try b.add(sums[0], sums[1]), try b.add(sums[2], sums[3])) else sums[0];
        prev = done;
    }
    // Splat truncates a dynamic integer. A non-byte cannot match any byte.
    if (count and !pair) acc = try b.select(.u64, try b.cmp(.cmp_ule, needle, mask), acc, zero);
    try b.ret(if (!k.fill) acc else if (f.ret_type == .void) null else len);
    var out = try b.finish();
    out.profile_count = f.profile_count;
    out.param_noalias_mask = f.param_noalias_mask;
    return out;
}

fn emitPopcount64(b: *ssa.SsaBuilder, x: Id) !Id {
    const m1 = try b.constU64(0x5555555555555555);
    const m2 = try b.constU64(0x3333333333333333);
    const m4 = try b.constU64(0x0f0f0f0f0f0f0f0f);
    const h01 = try b.constU64(0x0101010101010101);
    const v1 = try b.sub(x, try b.bitAnd(try b.lsr(x, try b.constU64(1)), m1));
    const v2 = try b.add(try b.bitAnd(v1, m2), try b.bitAnd(try b.lsr(v1, try b.constU64(2)), m2));
    const v3 = try b.bitAnd(try b.add(v2, try b.lsr(v2, try b.constU64(4))), m4);
    const v4 = try b.lsr(try b.mul(v3, h01), try b.constU64(56));
    return b.bitAnd(v4, try b.constU64(0xffff_ffff));
}

fn evalReduction(f: *const ssa.Function, args: [3]u64, mem: []const u8, callee: *const fn (u64) u64) !u64 {
    var vals: [512]u64 = @splat(0);
    var slots: [512][16]u8 = @splat(@splat(0));
    const slot_base: u64 = 1 << 60;
    var block: u32 = 0;
    var pred: u32 = none;
    for (0..4096) |_| {
        const info = f.blocks.items[block];
        const old = block;
        for (info.inst_start + 1..info.inst_end) |id| {
            const x = f.insts.get(id);
            vals[id] = switch (x.op) {
                .param => args[x.aux],
                .const_u64 => x.constVal(),
                .stack_alloc => slot_base + id,
                .phi => blk: {
                    for (f.phiArgsOf(id)) |arg| if (arg.block == pred) break :blk vals[arg.value];
                    return error.BadPred;
                },
                .copy => vals[x.lhs],
                .add => vals[x.lhs] +% vals[x.rhs],
                .sub => vals[x.lhs] -% vals[x.rhs],
                .mul => vals[x.lhs] *% vals[x.rhs],
                .bit_and => vals[x.lhs] & vals[x.rhs],
                .bit_or => vals[x.lhs] | vals[x.rhs],
                .bit_xor => vals[x.lhs] ^ vals[x.rhs],
                .shl => vals[x.lhs] << @as(u6, @truncate(vals[x.rhs])),
                .lsr => vals[x.lhs] >> @as(u6, @truncate(vals[x.rhs])),
                .cmp_ult => @intFromBool(vals[x.lhs] < vals[x.rhs]),
                .cmp_ule => @intFromBool(vals[x.lhs] <= vals[x.rhs]),
                .cmp_eq => @intFromBool(vals[x.lhs] == vals[x.rhs]),
                .cmp_ne => @intFromBool(vals[x.lhs] != vals[x.rhs]),
                .select => if (vals[x.lhs] != 0) vals[x.rhs] else vals[x.aux],
                .gep => vals[x.lhs] +% vals[x.rhs] *% x.aux,
                .load8 => mem[vals[x.lhs] + x.rhs],
                .load32 => std.mem.readInt(u32, mem[vals[x.lhs] + x.rhs ..][0..4], .little),
                .load64 => std.mem.readInt(u64, mem[vals[x.lhs] + x.rhs ..][0..8], .little),
                .call => callee(vals[f.callArgsOf(id)[0]]),
                .vector => blk: {
                    const op = ssa.VectorOp.decode(x.aux) orelse return error.BadVectorOp;
                    const vargs = f.callArgsOf(id);
                    const read16 = struct {
                        fn load(addr: u64, data: []const u8, stack: *const [512][16]u8) [16]u8 {
                            if (addr >= (1 << 60)) return stack[@intCast(addr - (1 << 60))];
                            return data[@intCast(addr)..][0..16].*;
                        }
                    }.load;
                    switch (op) {
                        .vsplat64 => {
                            const d: usize = @intCast(vals[vargs[1]] - slot_base);
                            std.mem.writeInt(u64, slots[d][0..8], vals[vargs[0]], .little);
                            std.mem.writeInt(u64, slots[d][8..16], vals[vargs[0]], .little);
                            break :blk 0;
                        },
                        .splat => {
                            const d: usize = @intCast(vals[vargs[1]] - slot_base);
                            @memset(&slots[d], @truncate(vals[vargs[0]]));
                            break :blk 0;
                        },
                        .eq => {
                            const a_vec = read16(vals[vargs[0]], mem, &slots);
                            const b_vec = read16(vals[vargs[1]], mem, &slots);
                            const d: usize = @intCast(vals[vargs[2]] - slot_base);
                            for (0..16) |k| slots[d][k] = if (a_vec[k] == b_vec[k]) 0xff else 0;
                            break :blk 0;
                        },
                        .vadd_u8x16 => {
                            const a_vec = read16(vals[vargs[0]], mem, &slots);
                            const b_vec = read16(vals[vargs[1]], mem, &slots);
                            const d: usize = @intCast(vals[vargs[2]] - slot_base);
                            for (0..16) |k| slots[d][k] = a_vec[k] +% b_vec[k];
                            break :blk 0;
                        },
                        .sum, .vsum_u8x16, .vpopcnt128, .vsum_u32x4 => {
                            const v = read16(vals[vargs[0]], mem, &slots);
                            var total: u64 = 0;
                            if (op == .vsum_u32x4) {
                                for (0..4) |w| total += std.mem.readInt(u32, v[w * 4 ..][0..4], .little);
                            } else {
                                for (v) |byte| total += if (op == .vpopcnt128) @popCount(byte) else byte;
                            }
                            break :blk if (op == .sum) total & 255 else total;
                        },
                        else => return error.BadVectorOp,
                    }
                },
                .jump => {
                    block = x.aux;
                    break;
                },
                .branch => {
                    block = if (vals[x.lhs] != 0) x.rhs else x.aux;
                    break;
                },
                .ret => return vals[x.lhs],
                else => return error.BadOp,
            };
        }
        pred = old;
    }
    return error.LoopLimit;
}

fn testPreLoopCallee(x: u64) u64 {
    return (x *% 3) +% 7;
}

test "reductions lowers embedded popcount loop with pre-loop call and post-loop tail" {
    const a = std.testing.allocator;
    // Function 0: calls function 1 before the loop, counts set bits across n u64 words,
    // then adds a partial-word popcount and final index in the post-loop tail block.
    var b = try ssa.SsaBuilder.init(a, "popcount_with_tail", &.{ .ptr, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const base = try b.param(0);
    const n = try b.param(1);
    const tail_word = try b.param(2);
    const init_acc = try b.call(1, .u64, &.{tail_word});
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    try b.writeVar(0, entry, zero);
    try b.writeVar(1, entry, init_acc);
    try b.jump(header);

    b.switchToBlock(header);
    const idx = try b.readVar(0, header);
    const acc = try b.readVar(1, header);
    try b.branch(try b.cmp(.cmp_ult, idx, n), body, exit);

    b.switchToBlock(body);
    const word = try b.load64(try b.gep(base, idx, 8), 0);
    const bits = try emitPopcount64(&b, word);
    try b.writeVar(1, body, try b.add(acc, bits));
    try b.writeVar(0, body, try b.add(idx, one));
    try b.jump(header);

    b.switchToBlock(exit);
    const tail_bits = try emitPopcount64(&b, tail_word);
    try b.ret(try b.add(try b.add(acc, tail_bits), idx));

    var scalar = try b.finish();
    defer scalar.deinit(a);

    // Function 1: callee(x) = x * 3 + 7
    var cb = try ssa.SsaBuilder.init(a, "seed", &.{.u64}, .u64);
    defer cb.deinit();
    cb.switchToBlock(try cb.createBlock());
    const cx = try cb.param(0);
    try cb.ret(try cb.add(try cb.mul(cx, try cb.constU64(3)), try cb.constU64(7)));
    var callee_fn = try cb.finish();
    defer callee_fn.deinit(a);

    var module = ssa.Module{};
    defer module.deinit(a);
    _ = try module.addFunction(a, try @import("../verify_packet.zig").cloneFunction(a, &scalar));
    _ = try module.addFunction(a, try @import("../verify_packet.zig").cloneFunction(a, &callee_fn));
    try @import("validate.zig").validateFunc(a, &scalar, &module);

    var lowered = (try lower(a, &scalar)) orelse return error.ExpectedEmbeddedReduction;
    defer lowered.deinit(a);
    try @import("validate.zig").validateFunc(a, &lowered, &module);

    var neon_sums: usize = 0;
    for (lowered.insts.items(.op), lowered.insts.items(.aux)) |op, aux| {
        if (op == .vector and ssa.VectorOp.decode(aux) == .vpopcnt128) neon_sums += 1;
    }
    try std.testing.expectEqual(@as(usize, 6), neon_sums);

    var words: [80]u64 = undefined;
    for (&words, 0..) |*w, i| w.* = (0x9e3779b97f4a7c15 *% (i + 1)) ^ (@as(u64, i) << 33);
    const bytes = std.mem.asBytes(&words);
    for (0..81) |len| {
        const tail_w: u64 = 0xf0f0_5555_1234_0000 ^ len;
        const expected = try evalReduction(&scalar, .{ 0, len, tail_w }, bytes, testPreLoopCallee);
        const actual = try evalReduction(&lowered, .{ 0, len, tail_w }, bytes, testPreLoopCallee);
        try std.testing.expectEqual(expected, actual);
    }
}

test "reductions mix wrapping, widening bytes, widening words and bit counts in one function" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "mixed", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();
    var pre = try b.createBlock();
    b.switchToBlock(pre);
    const base = try b.param(0);
    const n = try b.param(1);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    var total = try b.neon(.sum, base, none, none);
    inline for (.{ 1, 4, 8 }) |width| {
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        try b.writeVar(0, pre, zero);
        try b.writeVar(1, pre, total);
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const ptr = try b.gep(base, i, width);
        const item = switch (width) {
            1 => try b.load8(ptr, 0),
            4 => try b.load32(ptr, 0),
            8 => try emitPopcount64(&b, try b.load64(ptr, 0)),
            else => unreachable,
        };
        try b.writeVar(0, body, try b.add(i, one));
        try b.writeVar(1, body, try b.add(acc, item));
        try b.jump(head);
        b.switchToBlock(exit);
        pre = exit;
        total = acc;
    }
    try b.ret(total);
    var f = try b.finish();
    defer f.deinit(a);
    var lowered = (try lower(a, &f)) orelse return error.ExpectedEmbeddedReduction;
    defer lowered.deinit(a);
    try @import("validate.zig").validateFunc(a, &lowered, null);
    for ([_]ssa.VectorOp{ .sum, .vsum_u8x16, .vsum_u32x4, .vpopcnt128 }) |op| {
        try std.testing.expect(std.mem.findScalar(u32, lowered.insts.items(.aux), op.encode()) != null);
    }
    var bytes: [8 * 81]u8 = undefined;
    for (&bytes, 0..) |*x, i| x.* = @truncate(i * 103 + 205);
    for ([_]usize{ 0, 1, 4, 15, 16, 63, 64, 81 }) |n_items| {
        const args = [3]u64{ 0, n_items, 0 };
        const expected = try evalReduction(&f, args, &bytes, testPreLoopCallee);
        try std.testing.expectEqual(expected, try evalReduction(&lowered, args, &bytes, testPreLoopCallee));
    }
}

test "reductions lowers embedded byte-sum, u32-sum, and byte-count with branch preheader and exit phi" {
    const a = std.testing.allocator;
    const Kind = enum { bytes, words, count_hit, count_high };
    var storage: [80]u32 = undefined;
    for (&storage, 0..) |*w, i| w.* = @truncate((0x1357_2468 *% (i + 1)) ^ (i * 0x0101_0101));
    const raw = std.mem.asBytes(&storage);

    for (std.enums.values(Kind)) |kind| {
        var b = try ssa.SsaBuilder.init(a, "embedded_red", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const base = try b.param(0);
        const n = try b.param(1);
        const needle = try b.param(2);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const init_acc = try b.constU64(19);
        try b.writeVar(0, entry, zero);
        try b.writeVar(1, entry, init_acc);
        // Branch preheader: fast-path exit when n == 0, with exit phi merging entry and header.
        try b.branch(try b.cmp(.cmp_eq, n, zero), exit, header);

        b.switchToBlock(header);
        const idx = try b.readVar(0, header);
        const acc = try b.readVar(1, header);
        try b.branch(try b.cmp(.cmp_ult, idx, n), body, exit);

        b.switchToBlock(body);
        const item = switch (kind) {
            .bytes => try b.load8(try b.gep(base, idx, 1), 0),
            .words => try b.load32(try b.gep(base, idx, 4), 0),
            .count_hit, .count_high => try b.cmp(.cmp_eq, try b.load8(try b.gep(base, idx, 1), 0), needle),
        };
        try b.writeVar(1, body, try b.add(acc, item));
        try b.writeVar(0, body, try b.add(idx, one));
        try b.jump(header);

        b.switchToBlock(exit);
        const final_acc = try b.readVar(1, exit);
        try b.ret(try b.add(final_acc, one));

        var scalar = try b.finish();
        defer scalar.deinit(a);
        try @import("validate.zig").validateFunc(a, &scalar, null);

        var lowered = (try lower(a, &scalar)) orelse return error.ExpectedEmbeddedReduction;
        defer lowered.deinit(a);
        const want: ssa.VectorOp = switch (kind) {
            .bytes => .vsum_u8x16,
            .words => .vsum_u32x4,
            .count_hit, .count_high => .sum,
        };
        try std.testing.expect(std.mem.findScalar(u32, lowered.insts.items(.aux), want.encode()) != null);
        try @import("validate.zig").validateFunc(a, &lowered, null);

        const needle_val: u64 = if (kind == .count_high) @as(u64, 0x100) + raw[3] else raw[3];
        for (0..81) |len| {
            const expected = try evalReduction(&scalar, .{ 0, len, needle_val }, raw, testPreLoopCallee);
            const actual = try evalReduction(&lowered, .{ 0, len, needle_val }, raw, testPreLoopCallee);
            try std.testing.expectEqual(expected, actual);
        }
    }
}
