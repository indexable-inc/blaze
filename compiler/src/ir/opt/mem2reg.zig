//! Pruned SSA promotion for disjoint, uniformly accessed words.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const l1 = @import("../../l1_frontier.zig");
const dom = @import("dom.zig");
const remap = @import("remap.zig");
const Allocator = std.mem.Allocator;
const NONE = ssa.NONE;

const Field = struct { addr: u32, word: u32 };
const Slot = struct {
    first: u32 = NONE,
    valid: bool = true,
    ty: ssa.IrType,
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

    // Index only words actually read, even for very large sparse frames.
    var slots: std.array_hash_map.Auto(Field, Slot) = .empty;
    defer slots.deinit(scratch);
    for (ops, 0..) |op, i| {
        if (op != .load64 or rhs[i] & 7 != 0 or !tracked.get(lhs[i])) continue;
        const entry = try slots.getOrPut(scratch, .{ .addr = lhs[i], .word = rhs[i] >> 3 });
        if (!entry.found_existing) entry.value_ptr.* = .{ .ty = tys[i] };
        if (entry.value_ptr.ty != tys[i]) entry.value_ptr.valid = false;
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
            const store = ops[i].isStore();
            if (!store and (ops[i] != .load64 or rhs[i] & 7 != 0)) continue;
            const addr = lhs[i];
            if (!tracked.get(addr)) continue;
            const off = if (store) aux[i] else rhs[i];
            const field: Field = .{ .addr = addr, .word = off >> 3 };
            if (store and (ops[i] != .store64 or off & 7 != 0)) {
                // A partial write can kill both neighbors. Other reads remain
                // in memory and keep the stores they observe live through DSE.
                if (slots.getPtr(field)) |s| s.valid = false;
                if ((off & 7) + ops[i].accessWidth() > 8) {
                    if (slots.getPtr(.{ .addr = addr, .word = field.word + 1 })) |s| s.valid = false;
                }
                continue;
            }
            const slot = slots.getPtr(field) orelse continue;
            if (store) {
                slot.stores = true;
                if (tys[rhs[i]] != slot.ty) slot.valid = false;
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

    try commit(allocator, scratch, func, heads, headers.items, replacement);
    return true;
}

fn commit(allocator: Allocator, scratch: Allocator, func: *ssa.Function, heads: []const u32, headers: []const Header, replacement: []const u32) !void {
    const blocks = func.blocks.items;
    const n = func.insts.len;
    const tys = func.insts.items(.ty);
    // Keep load IDs as copies until the next canonicalization and DCE pass.
    // This also handles cyclic loop phis and cross-slot dependencies.
    if (headers.len == 0) {
        for (replacement, 0..) |value, i| {
            if (value != NONE) func.insts.set(i, .{ .op = .copy, .ty = tys[i], .lhs = value });
        }
        return;
    }
    const map = try scratch.alloc(u32, n + headers.len);
    defer scratch.free(map);
    try func.insts.ensureTotalCapacity(allocator, map.len);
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
        if (replacement[i] != NONE) inst = .{ .op = .copy, .ty = inst.ty, .lhs = replacement[i] };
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
