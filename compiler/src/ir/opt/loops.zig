//! Shared facts and SSA emission for replacing single-body loops.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const dom = @import("dom.zig");
const Id = ssa.ValueId;
const none = ssa.NONE;
const Allocator = std.mem.Allocator;

pub const Facts = struct {
    defs: []u32,
    doms: dom.DomInfo,

    pub fn init(a: Allocator, f: *const ssa.Function) !Facts {
        const defs = try a.alloc(u32, f.insts.len);
        errdefer a.free(defs);
        @memset(defs, none);
        for (f.blocks.items, 0..) |blk, b| @memset(defs[blk.inst_start..blk.inst_end], @intCast(b));
        return .{ .defs = defs, .doms = try dom.computeDominators(a, f) };
    }

    pub fn deinit(self: *Facts, a: Allocator) void {
        self.doms.deinit(a);
        a.free(self.defs);
    }
};

pub const Counted = struct {
    pre: u32,
    header: u32,
    body: u32,
    exit: u32,
    iv: Id,
    bound: Id,
    bound_const: ?u64,
    acc: Id,
    init_acc: Id,
    update: Id,
    acc_ty: ssa.IrType,
    doms: *const dom.DomInfo,
    defs: []const Id,

    pub fn invariant(self: Counted, id: Id) bool {
        if (id >= self.defs.len) return false;
        const blk = self.defs[id];
        return blk != none and blk != self.header and blk != self.body and self.doms.dominates(blk, self.pre);
    }

    pub fn hasExternalUse(self: Counted, f: *const ssa.Function) bool {
        for (f.blocks.items, 0..) |blk, b| {
            if (b == self.header or b == self.body) continue;
            for (blk.inst_start + 1..blk.inst_end) |id| {
                var inputs = f.operands(id);
                while (inputs.next()) |use| {
                    if (use.value == self.acc or use.value == self.iv or use.value == none) continue;
                    const def = self.defs[use.value];
                    if (def == self.header or def == self.body) return true;
                }
            }
        }
        return false;
    }
};

const Range = struct { body: u32, exit: u32, iv: Id, bound: Id };

fn range(f: *const ssa.Function, header: u32, def_block: []const u32) ?Range {
    const branch = f.terminator(header);
    if (branch.op != .branch or branch.rhs == 0 or branch.aux == 0 or branch.rhs == branch.aux) return null;
    const cond = f.insts.get(branch.lhs);
    if (cond.op != .cmp_ult and cond.op != .cmp_ne and cond.op != .cmp_ule) return null;
    // !(bound <= index) and index != bound both count up from zero by one.
    const reverse = cond.op == .cmp_ule;
    const swapped = reverse or (cond.op == .cmp_ne and (f.insts.items(.op)[cond.lhs] != .phi or def_block[cond.lhs] != header));
    return .{ .body = if (reverse) branch.aux else branch.rhs, .exit = if (reverse) branch.rhs else branch.aux, .iv = if (swapped) cond.rhs else cond.lhs, .bound = if (swapped) cond.lhs else cond.rhs };
}

/// Two header phis, a unique entry and backedge, one exit and an invariant bound.
pub fn counted(f: *const ssa.Function, header: u32, d: *const dom.DomInfo, def_block: []const Id) ?Counted {
    if (header == 0 or header >= f.blocks.items.len or d.rpo_num[header] == none) return null;
    const h_blk = f.blocks.items[header];
    if (h_blk.preds_len != 2) return null;
    const branch = f.terminator(header);
    const ops = f.insts.items(.op);
    const span = range(f, header, def_block) orelse return null;
    const body = span.body;
    const exit = span.exit;
    const index = span.iv;
    const len = span.bound;
    if (body == header or exit == header or exit == body) return null;
    const b_blk = f.blocks.items[body];
    if (b_blk.preds_len != 1 or f.predsOf(body)[0] != header) return null;
    const back = f.terminator(body);
    if (back.op != .jump or back.aux != header) return null;

    const preds = f.predsOf(header);
    const pre = if (preds[0] == body) preds[1] else if (preds[1] == body) preds[0] else return null;
    if (pre == header or pre == body or d.rpo_num[pre] == none or !d.dominates(pre, header)) return null;
    const pre_term = f.terminator(pre);
    if (pre_term.op == .jump) {
        if (pre_term.aux != header) return null;
    } else if (pre_term.op == .branch) {
        if ((pre_term.rhs == header) == (pre_term.aux == header)) return null;
    } else return null;

    if (len >= ops.len or f.insts.items(.ty)[len] != .u64) return null;
    const len_const: ?u64 = if (ops[len] == .const_u64) f.constValueAt(len) else null;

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

    const iv = @import("scev.zig").recurrence(f, index, header, body) orelse return null;
    if (iv.stride != 1 or iv.pre != pre or ops[iv.init] != .const_u64 or f.constValueAt(iv.init) != 0 or def_block[iv.next] != body) return null;
    const p = f.insts.get(acc);
    if (p.rhs != 2 or (p.ty != .u64 and p.ty != .f64)) return null;
    const args = f.phiArgsOf(acc);
    const initial: usize = @intFromBool(args[0].block != pre);
    const update = args[1 - initial];
    if (args[initial].block != pre or update.block != body or update.value <= b_blk.inst_start or update.value >= b_blk.inst_end - 1) return null;
    const loop = Counted{ .pre = pre, .header = header, .body = body, .exit = exit, .iv = index, .bound = len, .bound_const = len_const, .acc = acc, .acc_ty = p.ty, .init_acc = args[initial].value, .update = update.value, .doms = d, .defs = def_block };
    if (len_const == null and !loop.invariant(len)) return null;
    if (!loop.invariant(loop.init_acc)) return null;
    return loop;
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
            var inputs = out.operands(id);
            while (inputs.next()) |use| {
                if (b_idx == k.exit and use.block == k.header) out.phi_incomings.items[use.index].block = cur_block;
                if (use.value == k.acc) use.set(out, id, acc) else if (use.value == k.index) use.set(out, id, index);
            }
        }
    }
}

test "embedded counted loop guards values passed to calls after exit" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "count", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const n = try b.param(0);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    try b.writeVar(0, entry, zero);
    try b.writeVar(1, entry, zero);
    try b.jump(header);
    b.switchToBlock(header);
    const i = try b.readVar(0, header);
    const sum = try b.readVar(1, header);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
    b.switchToBlock(body);
    try b.writeVar(1, body, try b.add(sum, i));
    try b.writeVar(0, body, try b.add(i, one));
    try b.jump(header);
    b.switchToBlock(exit);
    try b.ret(try b.call(0, .u64, &.{ sum, i }));
    var f = try b.finish();
    defer f.deinit(a);
    var facts = try Facts.init(a, &f);
    defer facts.deinit(a);
    const loop = counted(&f, header, &facts.doms, facts.defs) orelse return error.MissingLoop;
    try std.testing.expect(!loop.hasExternalUse(&f));
    f.call_args.items[0] = f.terminator(header).lhs;
    try std.testing.expect(loop.hasExternalUse(&f));
}
