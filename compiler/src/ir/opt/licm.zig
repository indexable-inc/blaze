//! Plan all natural-loop moves against original IDs, then permute once.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const dom = @import("dom.zig");
const l1 = @import("../../l1_frontier.zig");
const Allocator = std.mem.Allocator;
const NONE = ssa.NONE;

pub fn runLicm(allocator: Allocator, func: *ssa.Function) !bool {
    if (func.blocks.items.len < 2) return false;
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    return runLicmWithScratch(allocator, func, arena.allocator());
}

fn earlier(nums: []const u32, a: u32, b: u32) bool {
    return nums[a] < nums[b];
}

const Moves = struct { first: u32 = NONE, last: u32 = NONE };

/// Scratch is reset by the caller between passes.
pub fn runLicmWithScratch(_: Allocator, func: *ssa.Function, scratch: Allocator) !bool {
    const blocks = func.blocks.items;
    if (blocks.len < 2) return false;
    // Cold-block layout creates backward edges even in acyclic functions.
    // A movable loop also needs a jump preheader entering a join.
    var backward = false;
    var preheader = false;
    for (blocks, 0..) |blk, b| {
        for (func.predsOf(@intCast(b))) |p| {
            backward = backward or p >= b;
            if (blk.preds_len > 1 and func.insts.items(.op)[blocks[p].inst_end - 1] == .jump) preheader = true;
        }
        if (backward and preheader) break;
    } else return false;

    const tree = try dom.computeDominators(scratch, func);
    const body = try scratch.alloc(u32, blocks.len);
    const inside = try l1.DenseBitset.init(scratch, blocks.len);
    const moves = try scratch.alloc(Moves, blocks.len);
    @memset(moves, .{});
    const owner = try scratch.alloc(u32, func.insts.len);
    const next = try scratch.alloc(u32, func.insts.len);
    for (blocks, 0..) |blk, b| @memset(owner[blk.inst_start..blk.inst_end], @intCast(b));

    const ops = func.insts.items(.op);
    const aux = func.insts.items(.aux);
    var changed = false;
    // Outer loops first. Group every latch before testing memory effects.
    headers: for (tree.rpo_order[1..]) |h| {
        var pre: u32 = NONE;
        var count: usize = 1;
        var backedge = false;
        body[0] = h;
        inside.set(h);
        defer for (body[0..count]) |b| inside.clear(b);
        for (func.predsOf(h)) |p| {
            if (tree.dominates(h, p)) {
                backedge = true;
                if (!inside.testAndSet(p)) {
                    body[count] = p;
                    count += 1;
                }
            } else {
                if (pre != NONE or tree.idom[p] == NONE) continue :headers;
                pre = p;
            }
        }
        if (pre == NONE or !backedge) continue;
        const term = blocks[pre].inst_end - 1;
        if (ops[term] != .jump or aux[term] != h) continue;

        var cursor: usize = 1;
        while (cursor < count) : (cursor += 1) {
            for (func.predsOf(body[cursor])) |p| {
                if (tree.idom[p] == NONE or inside.testAndSet(p)) continue;
                body[count] = p;
                count += 1;
            }
        }
        const members = body[0..count];
        var read_only = true;
        scan: for (members) |b| {
            const blk = blocks[b];
            for (ops[blk.inst_start + 1 .. blk.inst_end - 1]) |op| {
                if (op.isSideEffecting() or op == .memchr) {
                    read_only = false;
                    break :scan;
                }
            }
        }

        // Dominators precede uses in RPO. Phis never move, so one sweep
        // computes the invariant fixed point even across block boundaries.
        std.mem.sortUnstable(u32, members, tree.rpo_num, earlier);
        // Follow the mandatory prefix of each iteration. A block reached
        // through only unconditional jumps executes even on a zero-trip exit.
        var mandatory = h;
        for (members) |b| {
            const blk = blocks[b];
            for (blk.inst_start + 1..blk.inst_end - 1) |i| {
                if (owner[i] != b) continue;
                const inst = func.insts.get(i);
                const invariant = switch (inst.op) {
                    .const_u64, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .thread_addr => true,
                    .add, .sub, .mul, .umulh, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .gep => !inside.get(owner[inst.lhs]) and !inside.get(owner[inst.rhs]),
                    .select => !inside.get(owner[inst.lhs]) and !inside.get(owner[inst.rhs]) and !inside.get(owner[inst.aux]),
                    .udiv, .sdiv, .urem => read_only and b == mandatory and !inside.get(owner[inst.lhs]) and !inside.get(owner[inst.rhs]),
                    .load8, .load16, .load32, .load64 => read_only and b == mandatory and !inside.get(owner[inst.lhs]),
                    else => false,
                };
                if (!invariant) {
                    // Preserve the first observable fault.
                    switch (inst.op) {
                        .udiv, .sdiv, .urem, .load8, .load16, .load32, .load64, .sfi_load8, .sfi_load64 => mandatory = NONE,
                        else => {},
                    }
                    continue;
                }
                const list = &moves[pre];
                const id: u32 = @intCast(i);
                if (list.last == NONE) list.first = id else next[list.last] = id;
                list.last = id;
                next[id] = NONE;
                owner[i] = pre;
                changed = true;
            }
            if (mandatory == b) {
                const end = blk.inst_end - 1;
                mandatory = if (ops[end] == .jump) aux[end] else NONE;
            }
        }
    }
    if (!changed) return false;

    // Each old ID occurs once, either in its block or on a move list.
    // Reuse each link for its destination as soon as we consume it.
    const map = next;
    var dest: u32 = 0;
    for (blocks, 0..) |*blk, b| {
        const start = blk.inst_start;
        const term = blk.inst_end - 1;
        blk.inst_start = dest;
        for (start..term) |i| {
            if (owner[i] != b) continue;
            map[i] = dest;
            dest += 1;
        }
        var id = moves[b].first;
        while (id != NONE) {
            const following = next[id];
            map[id] = dest;
            dest += 1;
            id = following;
        }
        map[term] = dest;
        dest += 1;
        blk.inst_end = dest;
    }
    std.debug.assert(dest == func.insts.len);
    @import("remap.zig").values(func, map);
    // References now name final slots. Rotate only nontrivial cycles,
    // retiring each destination mapping as its instruction moves.
    for (map, 0..) |target, i| {
        if (target == i) continue;
        var carry = func.insts.get(i);
        var src: u32 = @intCast(i);
        while (true) {
            const dst = map[src];
            map[src] = src;
            if (dst == i) break;
            const displaced = func.insts.get(dst);
            func.insts.set(dst, carry);
            carry = displaced;
            src = dst;
        }
        func.insts.set(i, carry);
    }
    return true;
}
