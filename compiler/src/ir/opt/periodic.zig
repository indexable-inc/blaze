//! Fold complete periods of a read-only, wrapping array reduction. With
//! P = mask + 1 a power of two, ((i + P) * stride) & mask == i*stride & mask
//! even across word overflow. For n = qP + r, element i occurs q + (i < r)
//! times. Visiting min(n,P) entries never introduces a speculative read.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const scev = @import("scev.zig");
const F = ssa.Function;
const A = std.mem.Allocator;
const Inst = ssa.Inst;

fn literal(f: *const F, v: u32) ?u64 {
    const x = f.insts.get(v);
    return if (x.op == .const_u64) x.constVal() else null;
}

fn arrayMask(f: *const F, iv: u32, value: u32) ?u64 {
    const load = f.insts.get(value);
    if (load.op != .load64 or load.rhs != 0) return null;
    const addr = f.insts.get(load.lhs);
    if (addr.op != .gep or addr.aux != 8) return null;
    const base = f.insts.get(addr.lhs);
    if (base.op != .stack_alloc) return null;
    const index = f.insts.get(addr.rhs);
    if (index.op != .bit_and) return null;
    const mask = literal(f, index.rhs) orelse return null;
    if (mask == 0 or mask >= base.lhs / 8 or !std.math.isPowerOfTwo(mask + 1)) return null;
    if (index.lhs != iv) {
        const scale = f.insts.get(index.lhs);
        if (scale.op != .mul or scale.lhs != iv or literal(f, scale.rhs) == null) return null;
    }
    return mask;
}

const Plan = struct { guard: u32, update: u32, term: u32, mask: u64 };

fn match(f: *const F, h: u32) ?Plan {
    const header = f.blocks.items[h];
    if (header.inst_end - header.inst_start != 5) return null;
    const l = scev.analyze(f, h) orelse return null;
    if (l.stride != 1 or l.predicate != .cmp_ult or (literal(f, l.init) orelse return null) != 0 or f.insts.items(.op)[l.bound] != .param) return null;
    const guard = header.inst_end - 2;
    if (f.insts.get(guard + 1).lhs != guard or l.iv != header.inst_start + 1) return null;
    const acc = l.iv + 1;
    const phi = f.insts.get(acc);
    const exit = f.blocks.items[l.exit];
    const ret = f.insts.get(exit.inst_end - 1);
    if (phi.op != .phi or phi.ty != .u64 or phi.rhs != 2 or exit.inst_end - exit.inst_start != 2 or ret.op != .ret or ret.lhs != acc) return null;
    const args = f.phiArgsOf(acc);
    const update = args[@intFromBool(args[0].block != l.latch)].value;
    const add = f.insts.get(update);
    if (add.op != .add or add.lhs != acc or add.ty != .u64) return null;
    const x = f.insts.get(add.rhs);
    const mask = if (x.op == .mul) blk: {
        const first = arrayMask(f, l.iv, x.lhs) orelse return null;
        if (first != (arrayMask(f, l.iv, x.rhs) orelse return null)) return null;
        break :blk first;
    } else arrayMask(f, l.iv, add.rhs) orelse return null;
    // Prove the whole body is a single, immutable path with no other exits.
    var block = l.body;
    var prev = h;
    var found = false;
    for (0..8) |_| {
        const preds = f.predsOf(block);
        if (preds.len != 1 or preds[0] != prev) return null;
        const b = f.blocks.items[block];
        for (b.inst_start + 1..b.inst_end - 1) |i| {
            if (i == update) found = true;
            switch (f.insts.items(.op)[i]) {
                .const_u64, .mul, .add, .bit_and, .gep, .load64 => {},
                else => return null,
            }
        }
        const back = f.insts.get(b.inst_end - 1);
        if (back.op != .jump) return null;
        if (block == l.latch and found and back.aux == h) return .{ .guard = guard, .update = update, .term = add.rhs, .mask = mask };
        prev = block;
        block = back.aux;
    }
    return null;
}

pub fn run(a: A, f: *F, scratch: A) !bool {
    if (f.insts.len > 512) return false;
    for (1..f.blocks.items.len) |h| {
        const p = match(f, @intCast(h)) orelse continue;
        const end: u32 = @intCast(f.insts.len);
        const guard = f.insts.get(p.guard);
        const n = guard.rhs;
        const extra = [_]Inst{
            Inst.makeConst(.u64, p.mask + 1),
            Inst.makeConst(.u64, p.mask),
            Inst.makeConst(.u64, @ctz(p.mask + 1)),
            .{ .op = .cmp_ult, .ty = .i1, .lhs = n, .rhs = end },
            .{ .op = .select, .ty = .u64, .lhs = end + 3, .rhs = n, .aux = end },
            .{ .op = .lsr, .ty = .u64, .lhs = n, .rhs = end + 2 },
            .{ .op = .bit_and, .ty = .u64, .lhs = n, .rhs = end + 1 },
            .{ .op = .cmp_ult, .ty = .i1, .lhs = guard.lhs, .rhs = end + 6 },
            .{ .op = .add, .ty = .u64, .lhs = end + 5, .rhs = end + 7 },
            .{ .op = .mul, .ty = .u64, .lhs = p.term, .rhs = end + 8 },
        };
        const map = try scratch.alloc(u32, end + extra.len);
        defer scratch.free(map);
        var out: std.MultiArrayList(Inst) = .{};
        try out.setCapacity(a, map.len);
        for (f.blocks.items) |*b| {
            const start = b.inst_start;
            b.inst_start = @intCast(out.len);
            for (start..b.inst_end) |i| {
                var x = f.insts.get(i);
                if (i == p.guard or i == p.update) {
                    const lo: usize = if (i == p.guard) 0 else 7;
                    const hi: usize = if (i == p.guard) 7 else extra.len;
                    for (lo..hi) |j| {
                        map[end + j] = @intCast(out.len);
                        out.appendAssumeCapacity(extra[j]);
                    }
                    x.rhs = if (i == p.guard) end + 4 else end + 9;
                }
                map[i] = @intCast(out.len);
                out.appendAssumeCapacity(x);
            }
            b.inst_end = @intCast(out.len);
        }
        f.insts.deinit(a);
        f.insts = out;
        @import("remap.zig").values(f, map);
        return true;
    }
    return false;
}
