//! Pruned SSA promotion for private, uniformly accessed stack words.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const l1 = @import("../../l1_frontier.zig");
const dom = @import("dom.zig");
const remap = @import("remap.zig");
const Allocator = std.mem.Allocator;
const NONE = ssa.NONE;

const Slot = struct {
    first: u32 = NONE,
    valid: bool = true,
    ty: ssa.IrType = .void,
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
const Phi = struct { inst: ssa.Inst, next: u32 };

pub fn run(allocator: Allocator, func: *ssa.Function, local: l1.DenseBitset, scratch: Allocator) !bool {
    const blocks = func.blocks.items;
    const n = func.insts.len;
    if (blocks.len < 2 or func.predsOf(0).len != 0) return false;
    const ops = func.insts.items(.op);
    const lhs = func.insts.items(.lhs);
    const rhs = func.insts.items(.rhs);
    const tys = func.insts.items(.ty);
    const aux = func.insts.items(.aux);

    // Link accesses in program order so each slot visits only its own uses.
    const slots = try scratch.alloc(Slot, n);
    defer scratch.free(slots);
    const accesses = try scratch.alloc(Access, n);
    defer scratch.free(accesses);
    for (ops, 0..) |op, i| {
        if (op == .stack_alloc and local.get(i)) slots[i] = .{ .valid = lhs[i] >= 8 };
    }
    var b = blocks.len;
    while (b != 0) {
        b -= 1;
        var i = blocks[b].inst_end;
        while (i > blocks[b].inst_start) {
            i -= 1;
            switch (ops[i]) {
                .load8, .load16, .load32, .load64, .store8, .store16, .store32, .store64 => {},
                else => continue,
            }
            const addr = lhs[i];
            if (!local.get(addr) or ops[addr] != .stack_alloc) continue;
            const slot = &slots[addr];
            const off = if (ops[i] == .load64) rhs[i] else aux[i];
            if (off != 0 or (ops[i] != .load64 and ops[i] != .store64)) {
                slot.valid = false;
                continue;
            }
            if (ops[i] == .store64) {
                slot.stores = true;
            } else {
                slot.ty = tys[i];
            }
            accesses[i] = .{ .block = @intCast(b), .next = slot.first };
            slot.first = i;
        }
    }

    for (ops, 0..) |op, i| {
        if (op == .stack_alloc and local.get(i) and slots[i].valid and slots[i].stores and slots[i].ty != .void) break;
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
    var phis: std.ArrayListUnmanaged(Phi) = .empty;
    defer phis.deinit(scratch);
    const old_count = func.phi_incomings.items.len;
    errdefer func.phi_incomings.shrinkRetainingCapacity(old_count);
    const replacement = try scratch.alloc(u32, n);
    defer scratch.free(replacement);
    @memset(replacement, NONE);
    var changed = false;
    // Bound total frontier visits on large functions with many private words.
    var fuel = 32 * (n + blocks.len + func.block_preds.items.len);
    const cost = blocks.len + func.block_preds.items.len;
    candidates: for (ops, 0..) |op, addr| {
        if (op != .stack_alloc or !local.get(addr)) continue;
        const slot = slots[addr];
        if (!slot.valid or !slot.stores or slot.ty == .void) continue;
        if (fuel < cost) break;
        fuel -= cost;
        @memset(state, .{});
        var count: usize = 0;
        var id = slot.first;
        while (id != NONE) : (id = accesses[id].next) {
            const block = accesses[id].block;
            const s = &state[block];
            if (ops[id] == .store64) {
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
                        s.phi = @intCast(n + phis.items.len + added);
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
            if (idx >= phis.items.len) try phis.resize(scratch, idx + 1);
            phis.items[idx] = .{
                .inst = .{ .op = .phi, .ty = slot.ty, .lhs = @intCast(start), .rhs = blocks[block].preds_len, .aux = block },
                .next = heads[block],
            };
            heads[block] = @intCast(idx);
        }
        id = slot.first;
        while (id != NONE) : (id = accesses[id].next) {
            const s = &state[accesses[id].block];
            if (ops[id] == .store64) {
                s.incoming = rhs[id];
            } else {
                std.debug.assert(s.incoming != NONE);
                replacement[id] = s.incoming;
                changed = true;
            }
        }
    }
    if (!changed) return false;

    // Keep load IDs as copies until the next canonicalization and DCE pass.
    // This also handles cyclic loop phis and cross-slot dependencies.
    if (phis.items.len == 0) {
        for (replacement, 0..) |value, i| {
            if (value != NONE) func.insts.set(i, .{ .op = .copy, .ty = tys[i], .lhs = value });
        }
        return true;
    }
    const map = try scratch.alloc(u32, n + phis.items.len);
    defer scratch.free(map);
    try func.insts.ensureTotalCapacity(allocator, map.len);
    var cursor: u32 = 0;
    for (blocks, heads) |blk, head| {
        map[blk.inst_start] = cursor;
        cursor += 1;
        var idx = head;
        while (idx != NONE) : (idx = phis.items[idx].next) {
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
        if (replacement[i] != NONE) inst = .{ .op = .copy, .ty = inst.ty, .lhs = replacement[i] };
        remap.operands(&inst, map);
        func.insts.set(map[i], inst);
    }
    for (phis.items, 0..) |phi, idx| func.insts.set(map[n + idx], phi.inst);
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
    return true;
}
