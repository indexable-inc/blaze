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
const Kernel = struct { base: Id, len: Id, needle: Id, scale: u32, second: Id = none, fill: bool = false };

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
        .block, .param, .const_u64, .phi, .cmp_ult, .cmp_eq, .add, .gep, .jump, .branch, .ret, .load8, .load32 => {},
        .store8 => {
            if (store != none or i < bounds.inst_start or i >= bounds.inst_end) return null;
            store = @intCast(i);
        },
        else => return null,
    };
    if (store != none) {
        for (ops) |op| if (op == .load8 or op == .load32) return null;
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
    const load = f.insts.get(item);
    const scale: u32 = if (load.op == .load8) 1 else if (load.op == .load32 and needle == none and second == none) 4 else return null;
    if (load.rhs != 0 or load.ty != .u64) return null;
    const ptr = f.insts.get(load.lhs);
    if (ptr.op != .gep or ptr.aux != scale or ptr.rhs != index or ops[ptr.lhs] != .param) return null;
    if (item < bounds.inst_start or item >= bounds.inst_end) return null;
    for (ops, 0..) |op, i| if ((op == .load8 or op == .load32) and i != item and i != other) return null;
    return .{ .second = second, .base = ptr.lhs, .len = cond.rhs, .needle = needle, .scale = scale };
}

pub const Sum = enum { wrapping, bytes, words };

pub fn lower(a: Allocator, f: *const ssa.Function, sum: *Sum) Allocator.Error!?ssa.Function {
    const k = match(f) orelse return null;
    sum.* = if (k.needle != none or k.second != none or k.fill) .wrapping else if (k.scale == 1) .bytes else .words;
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
    const lanes: u64 = 16 / k.scale;
    const step = try b.constU64(lanes);
    // Round down so index + lanes cannot wrap even at maxInt(u64).
    const limit = try b.bitAnd(len, try b.constU64(~(lanes - 1)));
    const pair = k.second != none;
    const count = !k.fill and (k.needle != none or pair);
    const needle = if (k.needle == none) none else if (f.insts.items(.op)[k.needle] == .param) params[f.insts.items(.aux)[k.needle]] else try b.constU64(f.constValueAt(k.needle));
    const mask = if (count) try b.constU64(255) else none;
    const splat = if (count and !pair) try b.neon(.splat, needle, none, try b.stackAlloc(16, 16)) else none;
    const matches = if (count) try b.stackAlloc(16, 16) else none;
    var prev = entry;
    var index = zero;
    var acc = zero;
    if (!k.fill and !count) {
        // Each UADDLV widens 16 bytes exactly. Only the wrapping u64 adds
        // change order. Round down before stepping so all four loads fit.
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        var sums: [4]Id = undefined;
        const batch = lanes * sums.len;
        const end = try b.bitAnd(len, try b.constU64(~(batch - 1)));
        try b.writeVar(0, entry, zero);
        for (0..sums.len) |j| try b.writeVar(@intCast(j + 1), entry, zero);
        try b.jump(head);
        b.switchToBlock(head);
        index = try b.readVar(0, head);
        for (&sums, 0..) |*v, j| v.* = try b.readVar(@intCast(j + 1), head);
        try b.branch(try b.cmp(.cmp_ult, index, end), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        const ptr = try b.gep(base, index, k.scale);
        for (sums, 0..) |v, j| {
            const src = if (j == 0) ptr else try b.gep(ptr, try b.constU64(16 * j), 1);
            const part = try b.neon(.sum, src, none, none);
            try b.writeVar(@intCast(j + 1), body, try b.add(v, part));
        }
        try b.writeVar(0, body, try b.add(index, try b.constU64(batch)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(done);
        try b.sealBlock(done);
        acc = try b.add(try b.add(sums[0], sums[1]), try b.add(sums[2], sums[3]));
        prev = done;
    }
    for ([_]bool{ true, false }) |wide| {
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        try b.writeVar(0, prev, index);
        if (!k.fill) try b.writeVar(1, prev, acc);
        try b.jump(head);
        b.switchToBlock(head);
        index = try b.readVar(0, head);
        if (!k.fill) acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, index, if (wide) limit else len), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        const ptr = try b.gep(base, index, k.scale);
        var item: Id = undefined;
        const peer = if (pair) try b.gep(params[f.insts.items(.aux)[k.second]], index, 1) else none;
        if (k.fill) {
            if (wide) {
                _ = try b.neon(.splat, needle, none, ptr);
            } else try b.store8(ptr, needle, 0);
        } else if (wide) {
            if (count) {
                _ = try b.neon(.eq, ptr, if (pair) peer else splat, matches);
                // Each CMEQ lane contributes -1 or 0 modulo 256.
                const neg = try b.neon(.sum, matches, none, none);
                item = try b.bitAnd(try b.sub(zero, neg), mask);
            } else {
                item = try b.neon(.sum, ptr, none, none);
            }
        } else {
            item = if (k.scale == 1) try b.load8(ptr, 0) else try b.load32(ptr, 0);
            if (count) item = try b.cmp(.cmp_eq, item, if (pair) try b.load8(peer, 0) else needle);
        }
        if (!k.fill) try b.writeVar(1, body, try b.add(acc, item));
        try b.writeVar(0, body, try b.add(index, if (wide) step else one));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(done);
        try b.sealBlock(done);
        prev = done;
    }
    // Splat truncates a dynamic integer. A non-byte cannot match any byte.
    if (count and !pair) acc = try b.select(.u64, try b.cmp(.cmp_ule, needle, mask), acc, zero);
    try b.ret(if (!k.fill) acc else if (f.ret_type == .void) null else len);
    return b.finish();
}
