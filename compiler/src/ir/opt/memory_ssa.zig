//! Sparse memory versions for disjoint bases. Each byte is an alias
//! class. A block entry is an implicit memory phi over predecessor exits.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bits = @import("../../fast/bitset.zig").Bitset;
const Allocator = std.mem.Allocator;
const Id = ssa.ValueId;
const NONE = ssa.NONE;
pub const UNWRITTEN: Id = NONE - 1;
const Memory = @This();

/// How far an address is followed to the value it was made from.
const hops = 12;

/// An address as the value it was made from and a distance. Two of them with the same `from` and known distances
/// are compared by arithmetic alone, so nothing has to be known of the pointer itself.
pub const Place = struct {
    from: Id,
    at: u64 = 0,
    /// Null when the distance is not known.
    known: bool = true,

    /// `through` also passes the copies that mark a borrow of an inlined call. They forward the same address.
    pub fn of(f: *const ssa.Function, ptr: Id, through: bool) Place {
        var p: Place = .{ .from = ptr };
        for (0..hops) |_| {
            const x = f.insts.get(p.from);
            switch (x.op) {
                .reinterpret => p.from = x.lhs,
                .copy => {
                    if (!through and ssa.Borrow.decode(x) != null) return p;
                    p.from = x.lhs;
                },
                .add => if (constant(f, x.rhs)) |n| p.move(x.lhs, n) else if (constant(f, x.lhs)) |n| p.move(x.rhs, n) else {
                    p.from = pointer(f, x.lhs, x.rhs) orelse return p;
                    p.known = false;
                },
                .gep => if (constant(f, x.rhs)) |n| p.move(x.lhs, n *% x.aux) else {
                    p.from = x.lhs;
                    p.known = false;
                },
                else => return p,
            }
        }
        return .{ .from = ptr, .known = false };
    }

    fn move(p: *Place, from: Id, by: u64) void {
        p.from = from;
        p.at +%= by;
    }

    /// Which operand of a sum is the pointer: the other one is an index times a size, or this one is known to be one.
    /// The caller must still ask whether the value it arrives at is a pointer, since integers are added as well.
    fn pointer(f: *const ssa.Function, a: Id, b: Id) ?Id {
        const ops = f.insts.items(.op);
        const sizes = [2]bool{ ops[a] == .mul or ops[a] == .shl, ops[b] == .mul or ops[b] == .shl };
        if (sizes[0] != sizes[1]) return if (sizes[0]) b else a;
        const known = [2]bool{ ops[a] == .stack_alloc or f.borrow(a) != null, ops[b] == .stack_alloc or f.borrow(b) != null };
        if (known[0] != known[1]) return if (known[0]) a else b;
        return null;
    }

    fn constant(f: *const ssa.Function, id: Id) ?u64 {
        const x = f.insts.get(id);
        return if (x.op == .const_u64) x.constVal() else null;
    }

    /// Whether [a, a + n) and [b, b + m) share a byte, where addresses wrap around.
    fn meet(a: u64, n: u32, b: u64, m: u32) bool {
        return b -% a < n or a -% b < m;
    }
};

const Base = enum { slot, parameter, scoped, unknown };

pub const Access = struct {
    /// NONE for all that a call may write through a pointer.
    ptr: Id,
    offset: u32,
    width: u32,
    base: Base,
    /// The nearest value that says something of who else has this address: a slot, an input or a marked copy.
    root: Id,
    origin: Place,

    pub fn init(f: *const ssa.Function, ptr: Id, offset: u32, width: u32) Access {
        const near = Place.of(f, ptr, false);
        var origin = Place.of(f, near.from, true);
        origin.at +%= near.at +% offset;
        origin.known = origin.known and near.known;
        const at = near.at +% offset;
        const base: Base = switch (f.insts.items(.op)[near.from]) {
            .stack_alloc => if (!near.known or @as(u128, at) + width <= f.insts.items(.lhs)[near.from]) .slot else .unknown,
            // At an unknown distance this may be an integer that was added to the pointer, unless its type says no.
            .param => if (near.known or isPointer(f, near.from)) .parameter else .unknown,
            .copy => if (f.borrow(near.from) != null) .scoped else .unknown,
            else => .unknown,
        };
        return .{ .ptr = ptr, .offset = offset, .width = width, .base = base, .root = near.from, .origin = origin };
    }

    /// Whether the type of an input says that it is an address, and not a number that was added to one.
    pub fn isPointer(f: *const ssa.Function, input: Id) bool {
        return f.insts.items(.ty)[input] == .ptr or f.borrow(input) != null;
    }

    /// What call `i` writes when its callee writes only through the first argument. Null: anything.
    pub fn ofCall(f: *const ssa.Function, i: usize, callees: ssa.CalleeFacts) ?Access {
        const x = f.insts.get(i);
        // What a callee wrote before it unwinds is not among its facts.
        if (x.op != .call or x.aux >= callees.len or x.ty.isPair() or x.rhs == 0 or f.unwinds(i)) return null;
        const does = callees[x.aux];
        if (!does.writes_only_arg0) return null;
        const ptr = f.callArgsOf(i)[0];
        const some = does.written_end != 0;
        var access = Access.init(f, ptr, if (some) does.written_first else 0, if (some) does.written_end - does.written_first else 0);
        if (some) return access;
        access.ptr = NONE;
        access.origin.known = false;
        return access;
    }

    fn end(self: Access) u64 {
        return @as(u64, self.offset) + self.width;
    }

    /// The writes and reads of one activation of `f`. An address made inside a loop is another one in each turn, so
    /// whoever compares over the way back of a loop must know that neither was made in it.
    pub fn overlaps(a: Access, b: Access, f: *const ssa.Function) bool {
        if (a.ptr == b.ptr and a.ptr != NONE) return a.offset < b.end() and b.offset < a.end();
        if (a.origin.from == b.origin.from and a.origin.known and b.origin.known)
            return Place.meet(a.origin.at, a.width, b.origin.at, b.width);
        if (a.base == .unknown or b.base == .unknown) return true;
        if (a.root == b.root) return true;
        // An incoming pointer cannot denote storage in this activation. The borrow of an inlined call can.
        if (a.base == .slot or b.base == .slot) return a.base == .scoped or b.base == .scoped;
        return !f.separate(a.root, b.root);
    }

    pub fn covers(a: Access, b: Access) bool {
        return a.ptr == b.ptr and a.ptr != NONE and a.offset <= b.offset and a.end() >= b.end();
    }

    /// An input `&T` without a cell inside promises that nobody writes the bytes of that T while the function runs,
    /// not even through a raw pointer. It promises nothing of what lies behind them, which an address made from it
    /// can reach, and of a slice no byte is known to be there. The borrow of an inlined call promises it for that call
    /// only, and nothing here says where it ends.
    pub fn frozen(self: Access, f: *const ssa.Function) bool {
        const from = self.origin.from;
        if (!self.origin.known or f.insts.items(.op)[from] != .param) return false;
        const proof = f.borrow(from) orelse return false;
        return proof.frozen and self.origin.at <= proof.whole() and self.width <= proof.whole() - self.origin.at;
    }
};

/// The slots and exclusive inputs whose address goes nowhere: only loads and stores of this function go there, by the
/// value itself or by one that was made from it. Then no call reaches their bytes, and no address that has another origin
/// is one of them: it was loaded, returned or lent by somebody who never had this one.
pub const Hidden = struct {
    bits: Bits,

    pub fn of(a: Allocator, f: *const ssa.Function) !Hidden {
        var h: Hidden = .{ .bits = try Bits.init(a, f.insts.len) };
        const ops = f.insts.items(.op);
        const auxs = f.insts.items(.aux);
        var any = false;
        // One input may have two instructions, and then neither is the only origin.
        var inputs_seen: [ssa.MAX_PARAMS]Id = @splat(NONE);
        for (ops, auxs, 0..) |op, aux, i| {
            if (op == .param and aux < ssa.MAX_PARAMS) {
                const old = inputs_seen[aux];
                inputs_seen[aux] = @intCast(i);
                if (old != NONE) {
                    h.bits.clear(old);
                    continue;
                }
                if (f.param_noalias_mask & (@as(u32, 1) << @intCast(aux)) == 0) continue;
            } else if (op != .stack_alloc) continue;
            h.bits.set(i);
            any = true;
        }
        if (!any) return h;
        for (0..f.insts.len) |i| {
            var inputs = f.operands(i);
            while (inputs.next()) |use| {
                if (use.value >= f.insts.len) continue;
                const from = Place.of(f, use.value, true).from;
                if (!h.bits.get(from)) continue;
                switch (ops[i]) {
                    .load8, .load16, .load32, .load64, .load128 => continue,
                    .store8, .store16, .store32, .store64, .store128 => if (use.kind == .lhs) continue,
                    // What is made from an address and still has its origin is looked at where it is used.
                    .copy, .reinterpret, .add, .gep => if (Place.of(f, @intCast(i), true).from == from) continue,
                    .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => continue,
                    else => {},
                }
                h.bits.clear(from);
            }
        }
        return h;
    }

    pub fn deinit(h: *Hidden, a: Allocator) void {
        h.bits.deinit(a);
    }

    pub fn has(h: *const Hidden, x: Access) bool {
        return h.bits.get(x.origin.from);
    }

    /// Whether two accesses of one activation can meet. See `Access.overlaps`.
    pub fn overlap(h: *const Hidden, f: *const ssa.Function, a: Access, b: Access) bool {
        if (a.origin.from != b.origin.from and (h.has(a) or h.has(b))) return false;
        return a.overlaps(b, f);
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
    /// A call may write wherever its callee can get to.
    calls: bool = false,

    pub fn none(writes: *const LoopWrites) bool {
        return writes.len == 0 and !writes.calls;
    }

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
                } else if (op == .call_indirect) {
                    writes.calls = true;
                    continue;
                } else if (!op.isStore()) return null;
                const store = f.insts.get(i);
                const addr = if (op == .call) Access.ofCall(f, i, callees) orelse {
                    writes.calls = true;
                    continue;
                } else Access.init(f, store.lhs, store.aux, op.accessWidth());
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

    pub fn unchanged(writes: *const LoopWrites, f: *const ssa.Function, hidden: *const Hidden, load: ssa.Inst) bool {
        if (writes.none()) return true;
        const addr = Access.init(f, load.lhs, load.rhs, load.op.accessWidth());
        if (writes.calls and !hidden.has(addr)) return false;
        for (writes.defs[0..writes.len]) |def| if (hidden.overlap(f, def, addr)) return false;
        return true;
    }
};
