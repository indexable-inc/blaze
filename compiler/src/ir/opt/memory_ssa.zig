//! Sparse memory versions for disjoint bases. Each byte is an alias
//! class. A block entry is an implicit memory phi over predecessor exits.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bits = @import("../../l1_frontier.zig").DenseBitset;
const Allocator = std.mem.Allocator;
const Id = ssa.ValueId;
const NONE = ssa.NONE;
pub const UNWRITTEN: Id = NONE - 1;
const Memory = @This();

const Base = enum { slot, parameter, scoped, unknown };

pub const Access = struct {
    ptr: Id,
    offset: u32,
    width: u8,
    base: Base,

    pub fn init(f: *const ssa.Function, ptr: Id, offset: u32, width: u8) Access {
        const base: Base = switch (f.insts.items(.op)[ptr]) {
            .stack_alloc => if (@as(u64, offset) + width <= f.insts.items(.lhs)[ptr]) .slot else .unknown,
            .param => .parameter,
            .copy => if (f.borrow(ptr) != null) .scoped else .unknown,
            else => .unknown,
        };
        return .{ .ptr = ptr, .offset = offset, .width = width, .base = base };
    }

    fn end(self: Access) u64 {
        return @as(u64, self.offset) + self.width;
    }

    pub fn overlaps(a: Access, b: Access, f: *const ssa.Function) bool {
        if (a.ptr == b.ptr) return a.offset < b.end() and b.offset < a.end();
        // An incoming pointer cannot denote storage in this activation.

        if (a.base == .unknown or b.base == .unknown) return true;
        if (a.base == .slot or b.base == .slot) return a.base == .scoped or b.base == .scoped;
        return !f.separate(a.ptr, b.ptr);
    }

    pub fn covers(a: Access, b: Access) bool {
        return a.ptr == b.ptr and a.offset <= b.offset and a.end() >= b.end();
    }
};

const Key = struct { block: Id, slot: Id, word: u32 };
const Word = struct {
    exit: [8]Id = @splat(NONE),
    cursor: [8]Id = @splat(NONE),
};
const Visit = struct { block: Id, seen: u64 = 0 };

a: Allocator,
f: *ssa.Function,
tracked: Bits,
words: std.AutoHashMapUnmanaged(Key, Word) = .empty,
visits: []Visit,
live: Bits,
fuel: usize,
epoch: u64 = 0,

/// Caller proved direct, disjoint accesses and representable byte intervals.
pub fn init(a: Allocator, f: *ssa.Function, tracked: Bits) !Memory {
    const visits = try a.alloc(Visit, f.blocks.items.len);
    errdefer a.free(visits);
    @memset(visits, .{ .block = undefined });
    var m: Memory = .{
        .a = a,
        .f = f,
        .tracked = tracked,
        .visits = visits,
        .live = try Bits.init(a, f.insts.len),
        .fuel = 32 * (f.insts.len + f.block_preds.items.len),
    };
    errdefer m.live.deinit(a);
    errdefer m.words.deinit(a);
    if (f.block_preds.items.len != 0) {
        for (f.blocks.items, 0..) |blk, block| {
            for (blk.inst_start..blk.inst_end) |i| {
                if (!f.insts.items(.op)[i].isStore() or !tracked.get(f.insts.items(.lhs)[i])) continue;
                try m.record(@intCast(i), @intCast(block), true);
            }
        }
    }
    return m;
}

pub fn deinit(m: *Memory) void {
    m.words.deinit(m.a);
    m.live.deinit(m.a);
    m.a.free(m.visits);
}

pub fn record(m: *Memory, i: Id, block: Id, comptime exit: bool) !void {
    const inst = m.f.insts.get(i);
    var off = inst.aux;
    const end = off + inst.op.accessWidth();
    while (off < end) {
        const entry = try m.words.getOrPut(m.a, .{ .block = block, .slot = inst.lhs, .word = off >> 3 });
        const word = entry.value_ptr;
        if (!entry.found_existing) word.* = .{};
        const start = off & 7;
        const count = @min(8 - start, end - off);
        const versions = if (exit) &word.exit else &word.cursor;
        @memset(versions[start..][0..count], i);
        off += count;
    }
}

pub fn read(m: *Memory, inst: ssa.Inst, block: Id) [16]Id {
    var writers: [16]Id = @splat(NONE);
    const width = inst.op.accessWidth();
    var k: u32 = 0;
    while (k < width) {
        const off = inst.rhs + k;
        const lane = off & 7;
        const count = @min(width - k, 8 - lane);
        const key: Key = .{ .block = block, .slot = inst.lhs, .word = off >> 3 };
        const part = writers[k..][0..count];
        if (m.words.getPtr(key)) |w| @memcpy(part, w.cursor[lane..][0..count]);
        if (m.f.block_preds.items.len != 0) {
            for (part, lane..) |*id, byte| {
                if (id.* == NONE) id.* = m.incoming(key, byte);
            }
        } else if (m.f.insts.items(.op)[inst.lhs] == .stack_alloc) {
            for (part) |*id| {
                if (id.* == NONE) id.* = UNWRITTEN;
            }
        }
        k += count;
    }
    return writers;
}

// Follow only transparent predecessors. A common reaching definition lies
// on every path from entry to the load, so its operand dominates the use.
// A cycle contributes only definitions reached from outside or on a backedge.
fn incoming(m: *Memory, key: Key, lane: usize) Id {
    m.epoch += 1;
    m.visits[0].block = key.block;
    m.visits[key.block].seen = m.epoch;
    var count: usize = 1;
    var writer: Id = NONE;
    var saw_entry = false;
    var conflict = false;
    while (count != 0) {
        count -= 1;
        const block = m.visits[count].block;
        const preds = m.f.predsOf(block);
        if (block == 0 or preds.len == 0) saw_entry = true;
        if (m.fuel <= preds.len) {
            // An incomplete walk cannot prove a dead store anywhere.
            m.fuel = 0;
            return NONE;
        }
        m.fuel -= preds.len + 1;
        for (preds) |p| {
            if (m.words.getPtr(.{ .block = p, .slot = key.slot, .word = key.word })) |w| {
                const id = w.exit[lane];
                if (id != NONE) {
                    if (writer == NONE) writer = id;
                    if (id != writer) {
                        m.live.set(id);
                        conflict = true;
                    }
                    continue;
                }
            }
            if (m.visits[p].seen == m.epoch) continue;
            m.visits[p].seen = m.epoch;
            m.visits[count].block = p;
            count += 1;
        }
    }
    if (!conflict and !saw_entry) return writer;
    if (!conflict and writer == NONE and saw_entry and m.f.insts.items(.op)[key.slot] == .stack_alloc) return UNWRITTEN;
    if (writer != NONE) m.live.set(writer);
    return NONE;
}

pub fn retain(m: *Memory, writers: [16]Id) void {
    for (writers) |id| if (id != NONE and id != UNWRITTEN) {
        m.live.set(id);
    };
}

pub fn discard(m: *Memory) bool {
    if (m.fuel == 0) return false;
    return sweep(m.f, m.tracked, m.live);
}

pub fn sweep(f: *ssa.Function, tracked: Bits, live: ?Bits) bool {
    var changed = false;
    for (f.insts.items(.op), f.insts.items(.lhs), 0..) |op, ptr, i| {
        if (!op.isStore() or !tracked.get(ptr)) continue;
        // An exclusive argument is still visible to the caller on exit.
        if (f.insts.items(.op)[ptr] != .stack_alloc) continue;
        if (live) |bits| if (bits.get(i)) continue;
        f.insts.set(i, .{ .op = .nop, .ty = .void });
        changed = true;
    }
    return changed;
}

/// At a loop header the entry version survives only if no backedge can
/// reach it with a new definition. Union all store ranges, including
/// conditional writes. Opaque effects or a full window lose the proof.
pub const LoopWrites = struct {
    defs: [8]Access = undefined,
    len: usize = 0,

    pub fn collect(f: *const ssa.Function, members: []const u32, callees: ssa.CalleeFacts) ?LoopWrites {
        var writes = LoopWrites{};
        const ops = f.insts.items(.op);
        const auxs = f.insts.items(.aux);
        for (members) |b| {
            const blk = f.blocks.items[b];
            for (blk.inst_start + 1..blk.inst_end - 1) |i| {
                const op = ops[i];
                if (op == .memchr) continue;
                if (op == .call and ssa.Attributes.movable(callees, f, i)) continue;
                if (!op.isSideEffecting()) continue;
                if (op == .call) {
                    const target = auxs[i];
                    if (target < callees.len and (callees[target].readonly or callees[target].noreturn_)) continue;
                    return null;
                }
                if (!op.isStore()) return null;
                const store = f.insts.get(i);
                const addr = Access.init(f, store.lhs, store.aux, op.accessWidth());
                if (addr.base == .unknown) return null;
                for (writes.defs[0..writes.len]) |*old| {
                    if (old.covers(addr)) break;
                    if (addr.covers(old.*)) {
                        old.* = addr;
                        break;
                    }
                } else {
                    if (writes.len == writes.defs.len) return null;
                    writes.defs[writes.len] = addr;
                    writes.len += 1;
                }
            }
        }
        return writes;
    }

    pub fn unchanged(writes: *const LoopWrites, f: *const ssa.Function, load: ssa.Inst) bool {
        if (writes.len == 0) return true;
        const addr = Access.init(f, load.lhs, load.rhs, load.op.accessWidth());
        if (addr.base == .unknown) return false;
        for (writes.defs[0..writes.len]) |def| if (def.overlaps(addr, f)) return false;
        return true;
    }
};
