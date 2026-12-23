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

pub const Sum = enum { wrapping, bytes, words, bits };

pub fn lower(a: Allocator, f: *const ssa.Function, sum: *Sum) Allocator.Error!?ssa.Function {
    const k = match(f) orelse return null;
    sum.* = if (k.population) .bits else if (k.needle != none or k.second != none or k.fill) .wrapping else if (k.scale == 1) .bytes else .words;
    return build(a, f, k) catch |err| switch (err) {
        error.InvalidNeonOperands, error.VariableChangesType => unreachable, // operand counts are fixed below, and variables are words
        error.OutOfMemory => return error.OutOfMemory,
    };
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
    var matches: [4]Id = undefined;
    if (count) for (&matches) |*slot| {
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
                item = try b.lsr(try b.neon(.sum, both, none, none), one);
            } else if (!wide) {
                item = if (k.scale == 1) try b.load8(ptr, 0) else try b.load32(ptr, 0);
                if (count) item = try b.cmp(.cmp_eq, item, if (pair) try b.load8(peer, 0) else needle);
            } else if (count) {
                for (matches[0..width], 0..) |slot, i| {
                    const offset = try b.constU64(16 * i);
                    const lhs = if (i == 0) ptr else try b.gep(ptr, offset, 1);
                    const rhs = if (!pair) splat else if (i == 0) peer else try b.gep(peer, offset, 1);
                    _ = try b.neon(.eq, lhs, rhs, slot);
                }
                // Each match contributes -1 modulo 256. At most 64 matches
                // fit in one batch, so one horizontal sum recovers all of them.
                if (width == 4) {
                    const lo = try b.vector(.vadd_u8x16, matches[0], matches[1], matches[0]);
                    const hi = try b.vector(.vadd_u8x16, matches[2], matches[3], matches[2]);
                    _ = try b.vector(.vadd_u8x16, lo, hi, lo);
                }
                const neg = try b.neon(.sum, matches[0], none, none);
                item = try b.bitAnd(try b.sub(zero, neg), mask);
            } else {
                // UADDLV widens exactly. Only wrapping u64 adds change order.
                const src = if (j == 0) ptr else try b.gep(ptr, try b.constU64(16 * j), 1);
                item = try b.neon(.sum, src, none, none);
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
