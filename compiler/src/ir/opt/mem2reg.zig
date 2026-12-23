//! Pruned SSA promotion for disjoint, uniformly accessed fields.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const l1 = @import("../../l1_frontier.zig");
const dom = @import("dom.zig");
const remap = @import("remap.zig");
const Allocator = std.mem.Allocator;
const NONE = ssa.NONE;

const Field = struct { addr: u32, offset: u32 };
const Slot = struct {
    first: u32 = NONE,
    valid: bool = true,
    ty: ssa.IrType,
    width: u8,
    stores: bool = false,
};
const Access = struct { block: u32, next: u32 };
const State = struct {
    last: u32 = NONE,
    incoming: u32 = NONE,
    outgoing: u32 = NONE,
    phi: u32 = NONE,
    live: bool = false,
};
const Header = struct { inst: ssa.Inst, next: u32 };

pub fn run(allocator: Allocator, func: *ssa.Function, tracked: l1.DenseBitset, scratch: Allocator) !bool {
    const blocks = func.blocks.items;
    const n = func.insts.len;
    if (blocks.len < 2 or func.predsOf(0).len != 0) return false;
    const ops = func.insts.items(.op);
    const lhs = func.insts.items(.lhs);
    const rhs = func.insts.items(.rhs);
    const tys = func.insts.items(.ty);
    const aux = func.insts.items(.aux);

    // Index only fields actually read, even for very large sparse frames.
    var slots: std.array_hash_map.Auto(Field, Slot) = .empty;
    defer slots.deinit(scratch);
    var widths: u8 = 0;
    for (ops, 0..) |op, i| {
        const width = op.accessWidth();
        if (width == 0 or op.isStore() or rhs[i] & (width - 1) != 0 or !tracked.get(lhs[i])) continue;
        if (width < 8 and tys[i] != .u64) continue;
        widths |= width;
        const entry = try slots.getOrPut(scratch, .{ .addr = lhs[i], .offset = rhs[i] });
        if (!entry.found_existing) entry.value_ptr.* = .{ .ty = tys[i], .width = width };
        if (entry.value_ptr.ty != tys[i] or entry.value_ptr.width != width) entry.value_ptr.valid = false;
    }
    if (slots.count() == 0) return false;

    // Link accesses in program order so each field visits only its own uses.
    const accesses = try scratch.alloc(Access, n);
    defer scratch.free(accesses);
    var b = blocks.len;
    while (b != 0) {
        b -= 1;
        var i = blocks[b].inst_end;
        while (i > blocks[b].inst_start) {
            i -= 1;
            const width = ops[i].accessWidth();
            if (width == 0) continue;
            const store = ops[i].isStore();
            const addr = lhs[i];
            if (!tracked.get(addr)) continue;
            const off = if (store) aux[i] else rhs[i];
            if (store) {
                // Each read width tiles memory independently. Kill every tile
                // touched by a non-exact write, including both sides of a split.
                inline for (.{ 1, 2, 4, 8 }) |unit| {
                    if (widths & unit != 0 and (width != unit or off & (unit - 1) != 0)) {
                        var pos: u64 = off & ~@as(u32, unit - 1);
                        while (pos < @as(u64, off) + width) : (pos += unit) {
                            const hit = slots.getPtr(.{ .addr = addr, .offset = @intCast(pos) }) orelse continue;
                            if (hit.width == unit) hit.valid = false;
                        }
                    }
                }
            } else if (width < 8 and tys[i] != .u64) continue;
            const slot = slots.getPtr(.{ .addr = addr, .offset = off }) orelse continue;
            if (!slot.valid or slot.width != width) continue;
            if (store) {
                const ty = tys[rhs[i]];
                if (!slot.stores and width == 4 and ty == .f32) slot.ty = .f32;
                if (ty != slot.ty) slot.valid = false;
                slot.stores = true;
            }
            accesses[i] = .{ .block = @intCast(b), .next = slot.first };
            slot.first = i;
        }
    }

    for (slots.values()) |slot| {
        if (slot.valid and slot.stores) break;
    } else return false;

    var tree = try dom.computeDominators(scratch, func);
    defer tree.deinit(scratch);
    if (tree.rpo_order.len != blocks.len) return false;
    const state = try scratch.alloc(State, blocks.len);
    defer scratch.free(state);
    const queue = try scratch.alloc(u32, blocks.len);
    defer scratch.free(queue);
    const heads = try scratch.alloc(u32, blocks.len);
    defer scratch.free(heads);
    @memset(heads, NONE);
    var headers: std.ArrayListUnmanaged(Header) = .empty;
    defer headers.deinit(scratch);
    const old_count = func.phi_incomings.items.len;
    errdefer func.phi_incomings.shrinkRetainingCapacity(old_count);
    const replacement = try scratch.alloc(u32, n);
    defer scratch.free(replacement);
    @memset(replacement, NONE);
    var masks: [3]u32 = @splat(NONE);
    var changed = false;
    // Bound total frontier visits on large functions with many fields.
    var fuel = 32 * (n + blocks.len + func.block_preds.items.len);
    const cost = blocks.len + func.block_preds.items.len;
    candidates: for (slots.keys(), slots.values()) |field, slot| {
        if (!slot.valid or !slot.stores) continue;
        const addr = field.addr;
        if (fuel < cost) break;
        fuel -= cost;
        @memset(state, .{});
        var count: usize = 0;
        var id = slot.first;
        while (id != NONE) : (id = accesses[id].next) {
            const block = accesses[id].block;
            const s = &state[block];
            if (ops[id].isStore()) {
                s.last = rhs[id];
            } else if (s.last == NONE and !s.live) {
                s.live = true;
                queue[count] = block;
                count += 1;
            }
        }
        // A live-in at the allocation itself proves a path without a store.
        while (count != 0) {
            count -= 1;
            const block = queue[count];
            if (block == 0 or (blocks[block].inst_start <= addr and addr < blocks[block].inst_end)) continue :candidates;
            for (func.predsOf(block)) |p| {
                if (state[p].last != NONE or state[p].live) continue;
                state[p].live = true;
                queue[count] = p;
                count += 1;
            }
        }

        // Compute the iterated live dominance frontier without materializing
        // frontier sets. A join needs a phi if an edge carries a definition
        // different from that inherited along the immediate dominator tree.
        var added: u32 = 0;
        while (true) {
            if (fuel < cost) break :candidates;
            fuel -= cost;
            for (tree.rpo_order) |block| {
                const s = &state[block];
                s.incoming = if (s.phi != NONE) s.phi else if (block == 0) NONE else state[tree.idom[block]].outgoing;
                s.outgoing = if (s.last != NONE) s.last else s.incoming;
            }
            const before = added;
            for (tree.rpo_order) |block| {
                const s = &state[block];
                if (!s.live or s.phi != NONE or blocks[block].preds_len < 2) continue;
                for (func.predsOf(block)) |p| {
                    if (state[p].outgoing != s.incoming) {
                        s.phi = @intCast(n + headers.items.len + added);
                        added += 1;
                        break;
                    }
                }
            }
            if (before == added) break;
        }
        for (tree.rpo_order) |block| {
            if (state[block].phi == NONE) continue;
            const start = func.phi_incomings.items.len;
            for (func.predsOf(block)) |p| {
                try func.phi_incomings.append(allocator, .{ .block = p, .value = state[p].outgoing });
            }
            const idx = state[block].phi - n;
            if (idx >= headers.items.len) try headers.resize(scratch, idx + 1);
            headers.items[idx] = .{
                .inst = .{ .op = .phi, .ty = slot.ty, .lhs = @intCast(start), .rhs = blocks[block].preds_len, .aux = block },
                .next = heads[block],
            };
            heads[block] = @intCast(idx);
        }
        // Keep original values on incoming edges. Truncate only at each
        // promoted read, sharing one mask per width from the entry block.
        if (slot.width < 8 and slot.ty == .u64) {
            const mask = &masks[@ctz(slot.width)];
            if (mask.* == NONE) {
                const bits = (@as(u64, 1) << @intCast(slot.width * 8)) - 1;
                const idx: u32 = @intCast(headers.items.len);
                try headers.append(scratch, .{ .inst = ssa.Inst.makeConst(.u64, bits), .next = heads[0] });
                heads[0] = idx;
                mask.* = @intCast(n + idx);
            }
        }
        id = slot.first;
        while (id != NONE) : (id = accesses[id].next) {
            const s = &state[accesses[id].block];
            if (ops[id].isStore()) {
                s.incoming = rhs[id];
            } else {
                std.debug.assert(s.incoming != NONE);
                replacement[id] = s.incoming;
                changed = true;
            }
        }
    }
    if (!changed) return false;

    try commit(allocator, scratch, func, heads, headers.items, replacement, masks);
    return true;
}

fn commit(allocator: Allocator, scratch: Allocator, func: *ssa.Function, heads: []const u32, headers: []const Header, replacement: []const u32, masks: [3]u32) !void {
    const blocks = func.blocks.items;
    const n = func.insts.len;
    const map = try scratch.alloc(u32, if (headers.len == 0) 0 else n + headers.len);
    defer scratch.free(map);
    if (headers.len != 0) try func.insts.ensureTotalCapacity(allocator, map.len);
    // Preserve load IDs for cyclic loop phis and cross-field dependencies.
    const tys = func.insts.items(.ty);
    for (replacement, 0..) |value, i| {
        if (value == NONE) continue;
        const width = func.insts.items(.op)[i].accessWidth();
        const from = if (value < n) tys[value] else headers[value - n].inst.ty;
        const op: ssa.Op = if (width == 8) .copy else if (from == .f32) .reinterpret else .bit_and;
        func.insts.set(i, .{ .op = op, .ty = tys[i], .lhs = value, .rhs = if (op == .bit_and) masks[@ctz(width)] else NONE });
    }
    if (headers.len == 0) return;
    var cursor: u32 = 0;
    for (blocks, heads) |blk, head| {
        map[blk.inst_start] = cursor;
        cursor += 1;
        var idx = head;
        while (idx != NONE) : (idx = headers[idx].next) {
            map[n + idx] = cursor;
            cursor += 1;
        }
        for (map[blk.inst_start + 1 .. blk.inst_end]) |*dst| {
            dst.* = cursor;
            cursor += 1;
        }
    }
    func.insts.len = cursor;
    // Expanding backwards preserves every unread instruction.
    var i = n;
    while (i != 0) {
        i -= 1;
        var inst = func.insts.get(i);
        remap.operands(&inst, map);
        func.insts.set(map[i], inst);
    }
    for (headers, 0..) |phi, idx| func.insts.set(map[n + idx], phi.inst);
    for (blocks) |*blk| {
        blk.inst_start = map[blk.inst_start];
        blk.inst_end = map[blk.inst_end - 1] + 1;
    }
    for (func.phi_incomings.items) |*inc| {
        if (inc.value != NONE) inc.value = map[inc.value];
    }
    for (func.call_args.items) |*arg| {
        if (arg.* != NONE) arg.* = map[arg.*];
    }
}

test "mem2reg truncates narrow fields at reads and isolates straddling writes" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]bool{ false, true }) |overlap| {
        var b = try ssa.SsaBuilder.init(a, "fields", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const change = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        const p = try b.stackAlloc(8, 8);
        try b.store8(p, x, 1);
        try b.store16(p, x, 2);
        try b.store32(p, x, 4);
        try b.branch(try b.cmp(.cmp_ult, x, y), change, join);
        b.switchToBlock(change);
        try b.store8(p, y, 1);
        try b.store16(p, y, 2);
        try b.store32(p, y, 4);
        if (overlap) try b.store16(p, x, 3);
        try b.jump(join);
        b.switchToBlock(join);
        const byte = try b.load8(p, 1);
        const half = try b.load16(p, 2);
        const word = try b.load32(p, 4);
        try b.ret(try b.add(try b.add(byte, half), word));
        var f = try b.finish();
        defer f.deinit(a);
        try t.expect(try @import("sroa.zig").runSroa(a, &f));
        try @import("validate.zig").validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        try t.expectEqual(@as(usize, if (overlap) 1 else 3), std.mem.countScalar(ssa.Op, ops, .phi));
        const sum = f.insts.get(f.insts.items(.lhs)[ops.len - 1]);
        const pair = f.insts.get(sum.lhs);
        for ([_]u32{ pair.lhs, pair.rhs, sum.rhs }, [_]u64{ 0xff, 0xffff, 0xffffffff }, [_]ssa.Op{ .load8, .load16, .load32 }) |id, mask, load| {
            const read = f.insts.get(id);
            if (overlap and load != .load8) {
                try t.expectEqual(load, read.op);
                continue;
            }
            try t.expectEqual(ssa.Op.bit_and, read.op);
            try t.expectEqual(mask, f.constValueAt(read.rhs));
            try t.expectEqual(ssa.Op.phi, ops[read.lhs]);
            for (f.phiArgsOf(read.lhs)) |inc| {
                const source = f.insts.get(inc.value);
                try t.expectEqual(ssa.Op.param, source.op);
                try t.expectEqual(@as(u32, @intFromBool(inc.block == change)), source.aux);
            }
        }
    }
}

test "mem2reg preserves f32 payload bits and rejects mixed store types" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]bool{ false, true }) |mixed| {
        var b = try ssa.SsaBuilder.init(a, "single", &.{ .u64, .f32, .f32 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const change = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const cond = try b.param(0);
        const x = try b.param(1);
        const y = try b.param(2);
        const p = try b.stackAlloc(4, 4);
        try b.store32(p, x, 0);
        try b.branch(cond, change, join);
        b.switchToBlock(change);
        try b.store32(p, if (mixed) cond else y, 0);
        try b.jump(join);
        b.switchToBlock(join);
        try b.ret(try b.load32(p, 0));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("sroa.zig").runSroa(a, &f);
        try @import("validate.zig").validateFunc(a, &f, null);
        const read = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
        try t.expectEqual(if (mixed) ssa.Op.load32 else ssa.Op.reinterpret, read.op);
        if (!mixed) {
            const phi = f.insts.get(read.lhs);
            try t.expectEqual(ssa.Op.phi, phi.op);
            try t.expectEqual(ssa.IrType.f32, phi.ty);
        }
    }
}
