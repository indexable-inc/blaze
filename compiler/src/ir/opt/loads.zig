//! A load is what the same address held at an earlier load or store on every way here, if nothing that may write there
//! ran in between. A load of a constant is the constant.
//!
//! Every write makes a new version of all memory. A load goes back from the version it sees to the last write that can
//! change its bytes, or to the last block where different ones of those meet. Two loads that arrive at the same one
//! read the same value, if one of them is on every way to the other: whatever was written after it was elsewhere.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bitset = @import("../../fast/bitset.zig").Bitset;
const Plan = @import("rewrite.zig");
const EscapeScan = @import("store_forward.zig").EscapeScan;
const Access = @import("memory_ssa.zig").Access;
const Place = @import("memory_ssa.zig").Place;
const runs = @import("../passes.zig").runs;
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;

/// Which memory there is: the last write, or the block where different ones meet.
const Version = u32;
/// What an input promises not to change.
const always: Version = NONE - 1;

const Memory = struct {
    f: *const F,
    callees: ssa.CalleeFacts,
    tree: *const ssa.DomInfo,
    /// The version that each write replaced, and the one that each block leaves.
    before: []Version,
    out: []Version,
    owner: []Block,
    /// Exclusive inputs whose address nobody keeps: only loads and stores of this function use it, and calls that borrow
    /// it. No other call can reach their bytes, and no access to an address that was not made from them.
    unshared: u32 = 0,
    /// The blocks that one search went through.
    seen: []u32,
    epoch: u32 = 0,
    queue: []Block,
    fuel: usize,
    /// Stack slots that only direct loads and stores reach. Nothing else sees them, so they are not part of this memory.
    own: Bitset,
    /// At the start of each block.
    in: []Version,

    /// The versions are the greatest that agree with every edge. Null when that takes too long to find.
    fn of(f: *F, tree: *const ssa.DomInfo, callees: ssa.CalleeFacts, scratch: A) !?Memory {
        const order = tree.rpo_order;
        const blocks = f.blocks.items.len;
        var m: Memory = .{
            .f = f,
            .callees = callees,
            .tree = tree,
            .own = try Bitset.init(scratch, f.insts.len),
            .in = try scratch.alloc(Version, blocks),
            .out = try scratch.alloc(Version, blocks),
            .before = try scratch.alloc(Version, f.insts.len),
            .owner = try scratch.alloc(Block, f.insts.len),
            .seen = try scratch.alloc(u32, blocks),
            .queue = try scratch.alloc(Block, blocks),
            .fuel = 64 * f.insts.len,
        };
        @memset(m.seen, 0);
        for (f.blocks.items, 0..) |info, b| @memset(m.owner[info.inst_start..info.inst_end], @intCast(b));
        EscapeScan.direct(f, m.own);
        const last_write = try scratch.alloc(Version, blocks);
        @memset(m.in, NONE);
        @memset(last_write, NONE);
        @memset(m.out, NONE);
        for (order) |b| {
            const info = f.blocks.items[b];
            for (info.inst_start + 1..info.inst_end) |i| if (m.writes(i)) {
                last_write[b] = @intCast(i);
            };
        }
        m.in[0] = m.met(0);
        // Each round either changes nothing or finds one more meeting.
        for (0..8) |_| {
            var changed = false;
            for (order[1..]) |b| {
                if (m.in[b] == m.met(b)) continue;
                var one: Version = NONE;
                for (f.predsOf(b)) |p| {
                    const out = if (last_write[p] != NONE) last_write[p] else m.in[p];
                    if (out == NONE or out == one) continue;
                    if (one != NONE) {
                        one = m.met(b);
                        break;
                    }
                    one = out;
                }
                changed = changed or m.in[b] != one;
                m.in[b] = one;
            }
            if (!changed) break;
        } else return null;
        for (order) |b| {
            var version = m.in[b];
            const info = f.blocks.items[b];
            for (info.inst_start + 1..info.inst_end) |i| if (m.writes(i)) {
                m.before[i] = version;
                version = @intCast(i);
            };
            m.out[b] = version;
        }
        m.unshared = m.unsharedInputs();
        return m;
    }

    fn unsharedInputs(m: *const Memory) u32 {
        const f = m.f;
        var exclusive = f.param_noalias_mask;
        if (exclusive == 0) return 0;
        for (0..f.insts.len) |i| {
            const x = f.insts.get(i);
            var inputs = f.operands(i);
            while (inputs.next()) |use| {
                if (use.value >= f.insts.len) continue;
                const from = f.insts.get(Place.of(f, use.value, true).from);
                if (from.op != .param or from.aux >= ssa.MAX_PARAMS) continue;
                switch (x.op) {
                    // The address of an access, and an address made from it, which has the same origin.
                    .load8, .load16, .load32, .load64, .load128 => continue,
                    .store8, .store16, .store32, .store64, .store128 => if (use.kind == .lhs) continue,
                    .copy, .reinterpret, .add, .gep => if (Place.of(f, @intCast(i), true).from == Place.of(f, use.value, true).from) continue,
                    .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => continue,
                    .call => if (m.borrows(i, use.value)) continue,
                    else => {},
                }
                exclusive &= ~(@as(u32, 1) << @intCast(from.aux));
            }
        }
        return exclusive;
    }

    /// Whether the callee of call `i` forgets the address `v` when it is done, wherever the call passes it.
    fn borrows(m: *const Memory, i: usize, v: Id) bool {
        for (m.f.callArgsOf(i), 0..) |arg, k| if (arg == v and !ssa.Attributes.takes(m.callees, .lent, m.f, i, k)) return false;
        return true;
    }

    /// Whether the callee of call `i` may write by way of an address that was made from what `load` reads.
    fn passes(m: *const Memory, i: Id, load: Access) bool {
        for (m.f.callArgsOf(i), 0..) |arg, k| {
            if (Place.of(m.f, arg, true).from == load.origin.from and !ssa.Attributes.takes(m.callees, .unwritten, m.f, i, k)) return true;
        }
        return false;
    }

    /// Whether the address is made from an input that nobody outside this function has while no call borrows it.
    fn alone(m: *const Memory, access: Access) bool {
        const from = m.f.insts.get(access.origin.from);
        return from.op == .param and from.aux < ssa.MAX_PARAMS and m.unshared & (@as(u32, 1) << @intCast(from.aux)) != 0;
    }

    /// Whether write `i` may change what `load` reads. Both belong to one activation, and the address of the load
    /// was not made again in between.
    fn touches(m: *const Memory, i: Id, load: Access) bool {
        const x = m.f.insts.get(i);
        if (x.op.isStore() and x.op.accessWidth() != 0) {
            const store = Access.init(m.f, x.lhs, x.aux, x.op.accessWidth());
            // Every address made from such an input leads back to it, so any other one is that of something else.
            if (store.origin.from != load.origin.from and (m.alone(store) or m.alone(load))) return false;
            return store.overlaps(load, m.f);
        }
        if (x.op != .call and x.op != .call_indirect) return true;
        if (m.alone(load) and (x.op != .call or !m.passes(i, load))) return false;
        const written = Access.ofCall(m.f, i, m.callees) orelse return true;
        return written.overlaps(load, m.f);
    }

    /// The last version before `start`, or itself, in which the bytes of `load` may be new.
    fn last(m: *Memory, marked: Access, start: Version) Version {
        if (!runs(.disjoint)) return start;
        if (marked.frozen(m.f)) return always;
        var load = marked;
        var made = m.owner[load.ptr];
        var version = start;
        while (m.fuel != 0) {
            m.fuel -= 1;
            if (version < m.f.insts.len) {
                if (m.touches(version, load)) return version;
                version = m.before[version];
            } else version = m.above(@intCast(version - m.f.insts.len), load, made) orelse {
                // An inlined call marks its borrow anew. Above that the bytes are the same ones, without what it promised.
                const offset = std.math.cast(u32, load.origin.at) orelse return version;
                // The address of an element is what its parts are, and they may be older than their sum.
                if (Sum.of(m.f, load.ptr)) |parts| {
                    const older = m.later(parts);
                    if (older == made) return version;
                    made = older;
                    load.base = .unknown;
                    load.root = load.origin.from;
                    continue;
                }
                if (!load.origin.known or load.origin.from == load.ptr) return version;
                load = .init(m.f, load.origin.from, offset, load.width);
                made = m.owner[load.ptr];
                continue;
            };
        }
        return version;
    }

    /// The one version that all ways into block `b` bring for these bytes. A way back to `b` that does not write
    /// them brings nothing new.
    fn above(m: *Memory, b: Block, load: Access, made: Block) ?Version {
        // Behind the place where the address is made, the same name is an address of an earlier turn.
        if (made == b or !m.tree.dominates(made, b)) return null;
        m.epoch += 1;
        m.seen[b] = m.epoch;
        m.queue[0] = b;
        var count: usize = 1;
        var one: Version = NONE;
        while (count != 0) {
            count -= 1;
            for (m.f.predsOf(m.queue[count])) |p| {
                var version = m.out[p];
                while (version != NONE) {
                    if (m.fuel == 0) return null;
                    m.fuel -= 1;
                    if (version < m.f.insts.len) {
                        if (!m.touches(version, load)) {
                            version = m.before[version];
                            continue;
                        }
                    } else {
                        const c: Block = @intCast(version - m.f.insts.len);
                        if (m.seen[c] == m.epoch) break;
                        // A block on every way to `b` is an answer. Any other one is asked for its own ways in.
                        if (!m.tree.dominates(c, b)) {
                            m.seen[c] = m.epoch;
                            m.queue[count] = c;
                            count += 1;
                            break;
                        }
                    }
                    if (one != NONE and one != version) return null;
                    one = version;
                    break;
                }
            }
        }
        return if (one == NONE) null else one;
    }

    /// The block from which on both parts are what they are. Both are on every way to their sum.
    fn later(m: *const Memory, sum: Sum) Block {
        const a = m.owner[sum.parts[0]];
        const b = m.owner[sum.parts[1]];
        return if (m.tree.dominates(a, b)) b else a;
    }

    fn met(m: *const Memory, b: Block) Version {
        return @intCast(m.f.insts.len + b);
    }

    fn writes(m: *const Memory, i: usize) bool {
        const x = m.f.insts.get(i);
        if (x.op.isStore() and x.op.accessWidth() != 0) return x.lhs >= m.f.insts.len or !m.own.get(x.lhs);
        if (x.op == .call and x.aux < m.callees.len) {
            const does = m.callees[x.aux];
            return !does.pure and !does.readonly;
        }
        // What orders memory between threads also lets the writes of others in.
        return x.op.isSideEffecting() and !x.op.isTerminator() or x.op == .atomic_load;
    }
};

/// An address at a distance that only the program knows: a value, `by` times another one, and `at`.
const Sum = struct {
    parts: [2]Id,
    by: u32,
    at: u64,

    fn of(f: *const F, ptr: Id) ?Sum {
        const base = bare(f, ptr);
        const x = f.insts.get(base.from);
        if (x.op != .add and x.op != .gep or !word(f, base.from)) return null;
        const by: u32 = if (x.op == .add) 1 else x.aux;
        const parts = [2]Place{ bare(f, x.lhs), bare(f, x.rhs) };
        var sum: Sum = .{ .parts = .{ parts[0].from, parts[1].from }, .by = by, .at = base.at +% parts[0].at +% parts[1].at *% by };
        if (by == 1 and sum.parts[1] < sum.parts[0]) std.mem.swap(Id, &sum.parts[0], &sum.parts[1]);
        return sum;
    }

    /// The value that `id` names again or is at a known distance from.
    fn bare(f: *const F, id: Id) Place {
        var p: Place = .{ .from = id };
        for (0..8) |_| {
            const x = f.insts.get(p.from);
            // Fewer bits than an address has wrap earlier.
            const next = switch (x.op) {
                .copy, .reinterpret => x.lhs,
                .gep => if (f.insts.items(.op)[x.rhs] == .const_u64) x.lhs else break,
                .add => if (f.insts.items(.op)[x.rhs] == .const_u64) x.lhs else if (f.insts.items(.op)[x.lhs] == .const_u64) x.rhs else break,
                else => break,
            };
            if (!word(f, p.from) or !word(f, next)) break;
            if (x.op == .add or x.op == .gep) p.at +%= f.insts.get(if (next == x.lhs) x.rhs else x.lhs).constVal() *% if (x.op == .gep) x.aux else 1;
            p.from = next;
        }
        return p;
    }

    fn word(f: *const F, id: Id) bool {
        const ty = f.insts.items(.ty)[id];
        return ty == .u64 or ty == .ptr;
    }
};

/// The address is the value it was made from and a distance, so two pointers to one place are the same.
const Key = struct {
    op: ssa.Op,
    ty: ssa.IrType,
    from: Id,
    at: u64,
    /// The other part of an address that is a sum, and how often it counts.
    other: Id = NONE,
    by: u32 = 0,
    version: Version,

    fn of(f: *const F, op: ssa.Op, ty: ssa.IrType, access: Access, version: Version) Key {
        if (Sum.of(f, access.ptr)) |sum|
            return .{ .op = op, .ty = ty, .from = sum.parts[0], .at = sum.at +% access.offset, .other = sum.parts[1], .by = sum.by, .version = version };
        if (access.origin.known) return .{ .op = op, .ty = ty, .from = access.origin.from, .at = access.origin.at, .version = version };
        return .{ .op = op, .ty = ty, .from = access.ptr, .at = access.offset, .version = version };
    }
};

/// Leaves a copy or a constant where the load was.
pub fn run(gpa: A, f: *F, callees: ssa.CalleeFacts, module: ?*const ssa.Module, scratch: A) !bool {
    var arena = std.heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    const a = arena.allocator();
    var loads: usize = 0;
    for (f.insts.items(.op)) |op| loads += @intFromBool(op.isLoad());
    if (loads == 0) return false;
    var changed = if (module) |all| try constants(gpa, f, all, a) else false;
    if (loads == 1) return changed;
    const tree = try ssa.computeDominators(a, f);
    var m = try Memory.of(f, &tree, callees, a) orelse return changed;
    const order = try a.alloc(Block, tree.rpo_order.len);
    for (tree.rpo_order) |b| order[tree.tin[b]] = b;
    var held: std.AutoHashMapUnmanaged(Key, struct { value: Id, block: Block }) = .empty;
    for (order) |b| {
        const info = f.blocks.items[b];
        var version = m.in[b];
        for (info.inst_start + 1..info.inst_end) |i| {
            const x = f.insts.get(i);
            if (m.writes(i)) {
                version = @intCast(i);
                if (x.op != .store64 and x.op != .store128) continue;
                const ty = f.insts.items(.ty)[x.rhs];
                const op: ssa.Op = if (x.op == .store128) .load128 else .load64;
                if (x.op == .store128 or ty == .u64 or ty == .ptr) try held.put(a, .of(f, op, ty, .init(f, x.lhs, x.aux, op.accessWidth()), version), .{ .value = x.rhs, .block = b });
                continue;
            }
            if (!x.op.isLoad()) continue;
            if (x.lhs < f.insts.len and m.own.get(x.lhs)) continue;
            const access: Access = .init(f, x.lhs, x.rhs, x.op.accessWidth());
            const slot = try held.getOrPut(a, .of(f, x.op, x.ty, access, m.last(access, version)));
            // Blocks come in the order of the tree, so whoever does not dominate this one dominates none that follows.
            if (slot.found_existing and tree.dominates(slot.value_ptr.block, b)) {
                f.insts.set(i, .{ .op = .copy, .ty = x.ty, .lhs = slot.value_ptr.value });
                changed = true;
            } else slot.value_ptr.* = .{ .value = @intCast(i), .block = b };
        }
    }
    return changed;
}

fn constants(a: A, f: *F, module: *const ssa.Module, scratch: A) !bool {
    var plan: Plan = .{ .a = scratch, .base = f.insts.len };
    defer plan.deinit();
    for (f.insts.items(.op), 0..) |op, i| {
        const width: u32 = switch (op) {
            .load8 => 1,
            .load16 => 2,
            .load32 => 4,
            .load64 => 8,
            else => continue,
        };
        const x = f.insts.get(i);
        const from: Place = .of(f, x.lhs, true);
        if (!from.known) continue;
        const data = module.constant(f.insts.get(from.from));
        const offset = from.at +% x.rhs;
        if (offset > data.bytes.len or width > data.bytes.len - offset) continue;
        const at = data.at + @as(u32, @intCast(offset));
        const address = for (data.pointers) |p| {
            if (p.at + 8 > at and p.at < at + width) break p;
        } else {
            _ = try plan.emit(ssa.Inst.makeConst(x.ty, std.mem.readVarInt(u64, data.bytes[@intCast(offset)..][0..width], .little)));
            try plan.stage(@intCast(i), .replace);
            continue;
        };
        if (address.at != at or width != 8 or x.ty != .u64 and x.ty != .ptr) continue;
        const target = try plan.emit(place(address) orelse continue);
        if (x.ty != .ptr) _ = try plan.emit(.{ .op = .reinterpret, .ty = x.ty, .lhs = target });
        try plan.stage(@intCast(i), .replace);
    }
    if (plan.edits.items.len == 0) return false;
    _ = try plan.commit(a, f);
    return true;
}

/// The code for an address that the loader puts into data. The functions of a vtable are kept by whoever names it.
fn place(p: ssa.DataPointer) ?ssa.Inst {
    if (p.tables.len != 0) return null;
    // Behind the end of its object, or nobody said. As an instruction it would name what comes next: `reach.zig` could
    // then drop the object, and `settled.zig` miss a write to it.
    switch (p.target) {
        .rodata, .global => |at| if (p.len == 0 and p.object != at) return null,
        .function, .external => {},
    }
    return switch (p.target) {
        .rodata => |at| .{ .op = .str_ptr, .ty = .ptr, .lhs = at, .rhs = p.len },
        .global => |at| .{ .op = .global_addr, .ty = .ptr, .lhs = at },
        .function => |id| .{ .op = .fn_ptr, .ty = .ptr, .aux = id },
        .external => null,
    };
}

test "a load of a constant is the constant, but not where the linker writes" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    const at = try m.addVtable(a, "headword", &.{0});
    const text = try m.addRodata(a, ":;");
    const slot = try m.addGlobal(a, &@as([24]u8, @splat(3)), 8);
    try m.fix(a, slot, 16);
    try m.addDataPointer(a, .{ .at = slot + 8, .target = .{ .rodata = text }, .len = 2 });
    var b = try ssa.SsaBuilder.init(a, "constant", &.{}, .u64);
    b.switchToBlock(try b.createBlock());
    const table = try b.strPtr(at, 12);
    var sum = try b.add(try b.load64(table, 0), try b.load32(table, 8));
    // The third byte, by its address and by its number.
    sum = try b.add(sum, try b.load8(try b.add(try b.reinterpret(table, .u64), try b.constU64(2)), 0));
    sum = try b.add(sum, try b.load8(try b.gep(table, try b.constU64(1), 2), 0));
    // A pointer to ";" in a place that is fixed, and a word beside it that is not.
    const global = try b.globalAddr(slot);
    sum = try b.add(sum, try b.load8(try b.load64(global, 8), 1));
    sum = try b.add(sum, try b.load64(global, 16));
    try b.ret(try b.add(sum, try b.load8(try b.strPtr(text, 2), 1)));
    var f = try b.finish();
    try t.expect(try run(a, &f, &.{}, &m, a));
    // The byte behind the pointer takes a second look.
    try t.expect(try run(a, &f, &.{}, &m, a));
    try ssa.validateFunc(a, &f, null);
    var seen: usize = 0;
    for (0..f.insts.len) |i| {
        const x = f.insts.get(i);
        try t.expect(x.op != .load8 and (x.op != .load64 or x.rhs == 16));
        if (x.op == .load32) seen += 1;
        if (x.op == .const_u64) switch (x.constVal()) {
            1, 2, 'a', ';', std.mem.readInt(u64, "headword", .little) => {},
            else => return error.WrongConstant,
        };
    }
    try t.expectEqual(@as(usize, 1), seen);
}

test "a load is reused below it, and not where one way in writes" {
    const t = std.testing;
    for ([_]enum { nothing, beside, there }{ .nothing, .beside, .there }) |way| {
        const written = way == .there;
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "again", &.{ .ptr, .u64 }, .u64);
        const entry = try b.createBlock();
        const one = try b.createBlock();
        const both = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const n = try b.param(1);
        const first = try b.load64(p, 8);
        try b.branch(n, one, both);
        b.switchToBlock(one);
        // The load reads the bytes from 8 to 16.
        switch (way) {
            .nothing => {},
            .beside => try b.store8(p, n, 7),
            .there => try b.store8(p, n, 15),
        }
        try b.jump(both);
        b.switchToBlock(both);
        try b.ret(try b.add(first, try b.load64(p, 8)));
        var f = try b.finish();
        try t.expectEqual(!written, try run(a, &f, &.{}, null, a));
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(@as(usize, if (written) 2 else 1), std.mem.countScalar(ssa.Op, f.insts.items(.op), .load64));
    }
}

test "a load is reused under another name of its address, and not at another address" {
    const t = std.testing;
    // `while i < v.len() { v[i] }`: each use of the vector borrows it anew, and each borrow names a field anew.
    for ([_]enum { borrowed, field, element, beside, unknown }{ .borrowed, .field, .element, .beside, .unknown }, [_]usize{ 1, 1, 1, 2, 2 }) |kind, left| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "names", &.{ .u64, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const first = try b.load64(try b.know(p, .{ .nonzero = true }), 16);
        const other = try b.know(p, .{ .nonzero = true });
        const again = switch (kind) {
            .borrowed => try b.load64(other, 16),
            .field => try b.load64(try b.reinterpret(try b.add(other, try b.constU64(16)), .ptr), 0),
            .element => try b.load64(try b.gep(try b.reinterpret(other, .ptr), try b.constU64(1), 8), 8),
            .beside => try b.load64(try b.add(other, try b.constU64(16)), 8),
            .unknown => try b.load64(try b.add(other, try b.param(1)), 16),
        };
        try b.ret(try b.sub(first, again));
        var f = try b.finish();
        try t.expectEqual(left == 1, try run(a, &f, &.{}, null, a));
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(left, std.mem.countScalar(ssa.Op, f.insts.items(.op), .load64));
    }
}

test "a load of an element is reused under another name of the slice or the index, and not at another index or after a write" {
    const t = std.testing;
    const Case = enum { same, swapped, scaled, moved, next, wider, stored };
    for (std.enums.values(Case)) |case| for ([_]bool{ false, true }) |turns| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "element", &.{ .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const top = try b.createBlock();
        const below = try b.createBlock();
        const out = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        try b.writeVar(0, entry, try b.param(1));
        try b.jump(top);
        b.switchToBlock(top);
        const i = try b.readVar(0, top);
        const one = try b.constU64(1);
        const first = try b.load64(try b.add(try b.know(p, .{ .nonzero = true }), i), 8);
        // In a loop the index is another one each turn, and so is the word.
        try b.writeVar(0, top, try b.add(i, one));
        try b.branch(first, below, out);
        b.switchToBlock(below);
        const name = try b.know(p, .{ .nonzero = true });
        const again = switch (case) {
            .same => try b.load64(try b.know(try b.add(name, i), .{ .nonzero = true }), 8),
            .swapped => try b.load64(try b.add(try b.add(i, one), name), 7),
            .scaled => try b.load64(try b.reinterpret(try b.gep(try b.reinterpret(name, .ptr), i, 1), .u64), 8),
            .moved => try b.load64(try b.add(try b.add(name, one), i), 7),
            .next => try b.load64(try b.add(name, try b.add(i, one)), 8),
            .wider => try b.load64(try b.gep(try b.reinterpret(name, .ptr), i, 8), 8),
            .stored => word: {
                try b.store64(try b.add(name, first), i, 0);
                break :word try b.load64(try b.add(name, i), 8);
            },
        };
        if (turns) try b.branch(again, top, out) else try b.jump(out);
        b.switchToBlock(out);
        try b.ret(first);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        const once = switch (case) {
            .same, .swapped, .scaled, .moved => true,
            .next, .wider, .stored => false,
        };
        try t.expectEqual(once, try run(a, &f, &.{}, null, a));
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(@as(usize, if (once) 1 else 2), std.mem.countScalar(ssa.Op, f.insts.items(.op), .load64));
    };
}

test "what a shared argument covers is the same after a write elsewhere" {
    const t = std.testing;
    for ([_]enum { shared, exclusive, past, slice, inlined }{ .shared, .exclusive, .past, .slice, .inlined }, [_]usize{ 1, 2, 2, 2, 2 }) |kind, left| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "shared", &.{ .u64, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const out = try b.param(1);
        const name = if (kind == .inlined) try b.know(p, .{}) else p;
        const first = try b.load64(name, 16);
        try b.store64(out, first, 0);
        try b.ret(try b.mul(first, try b.load64(name, 16)));
        var f = try b.finish();
        const at = std.mem.findScalar(ssa.Op, f.insts.items(.op), if (kind == .inlined) .copy else .param).?;
        f.insts.items(.rhs)[at] = @bitCast(ssa.Borrow{ .input = 0, .frozen = kind != .exclusive, .exclusive = kind == .exclusive, .alignment = 8, .bytes = if (kind == .past) 23 else 24, .counted = kind == .slice });
        if (kind == .inlined) f.insts.items(.aux)[at] = 1;
        try t.expectEqual(left == 1, try run(a, &f, &.{}, null, a));
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(left, std.mem.countScalar(ssa.Op, f.insts.items(.op), .load64));
    }
}

test "what orders memory ends what is known of it, and is never reused itself" {
    const t = std.testing;
    for (0..3) |kind| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "ordered", &.{ .ptr, .ptr }, .u64);
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const flag = try b.param(1);
        const first = try b.load64(p, 0);
        // The writer sets the flag after the word. Volatile accesses are ordered ones as well.
        const seen = if (kind == 0) try b.atomicLoad(.u64, flag) else first;
        if (kind == 1) try b.atomicFence();
        const again = if (kind == 2) try b.add(try b.atomicLoad(.u64, p), try b.atomicLoad(.u64, p)) else seen;
        try b.ret(try b.add(try b.add(first, again), try b.load64(p, 0)));
        var f = try b.finish();
        try t.expect(!try run(a, &f, &.{}, null, a));
        try t.expectEqual(2, std.mem.countScalar(ssa.Op, f.insts.items(.op), .load64));
        try t.expectEqual(@as(usize, switch (kind) {
            0 => 1,
            1 => 0,
            else => 2,
        }), std.mem.countScalar(ssa.Op, f.insts.items(.op), .atomic_load));
    }
}

test "a write elsewhere does not end what is known of a load, and one to the same bytes does" {
    const t = std.testing;
    const Case = enum { field, overlap, unique, shared, promised, behind, slice, call_elsewhere, call_here, call_anywhere, apart, taken, found, found_taken, lent, lent_written, marked };
    for (std.enums.values(Case)) |case| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "elsewhere", &.{ .ptr, .ptr, .u64 }, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const q = try b.param(1);
        const n = try b.param(2);
        // What is promised ends where the value ends, and of a slice it is not known where that is.
        if (case == .promised or case == .behind or case == .slice)
            b.insts.items(.rhs)[p] = @bitCast(ssa.Borrow{ .input = 0, .frozen = true, .alignment = 8, .bytes = if (case == .behind) 15 else 16, .counted = case == .slice });
        // The same place under two names.
        const field = try b.add(p, try b.constU64(8));
        const first = try b.load64(p, 8);
        if (case == .taken) _ = try b.call(1, .void, &.{ q, p });
        if (case == .found_taken) try b.store64(q, p, 0);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, done);
        b.switchToBlock(body);
        switch (case) {
            .field => try b.store64(field, i, 8),
            .overlap => try b.store32(field, i, 4),
            .unique, .shared, .promised, .behind, .slice => try b.store64(q, i, 8),
            .call_elsewhere, .call_here => _ = try b.call(0, .void, &.{ p, i }),
            .call_anywhere, .apart, .taken => _ = try b.call(1, .void, &.{ q, i }),
            // An address that was in memory is that of something else, unless this one was put there.
            .found, .found_taken, .marked => try b.store64(try b.load64(q, 0), i, 8),
            .lent, .lent_written => _ = try b.call(if (case == .lent) 2 else 3, .void, &.{ i, p }),
        }
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(done);
        // As an inlined callee has it, in the block of its body.
        const again = if (case == .marked) try b.know(field, .{}) else field;
        if (case == .marked) {
            b.insts.items(.rhs)[again] = @bitCast(ssa.Borrow{ .input = 0, .alignment = 8, .bytes = 8 });
            b.insts.items(.aux)[again] = 1;
        }
        try b.ret(try b.add(first, try b.load64(again, 0)));
        var f = try b.finish();
        switch (case) {
            .unique, .apart, .taken, .found, .found_taken, .lent, .lent_written, .marked => f.param_noalias_mask = 1,
            else => {},
        }
        const at: u8 = if (case == .call_here) 12 else 16;
        const callees = [_]ssa.Attributes{ .{ .writes_only_arg0 = true, .written_first = at, .written_end = at + 4 }, .{}, .{ .lent = 2, .unwritten = 2 }, .{ .lent = 2 } };
        const kept = switch (case) {
            .field, .unique, .promised, .call_elsewhere, .apart, .found, .lent, .marked => true,
            .overlap, .shared, .behind, .slice, .call_here, .call_anywhere, .taken, .found_taken, .lent_written => false,
        };
        errdefer std.debug.print("{s}\n", .{@tagName(case)});
        try t.expectEqual(kept, try run(a, &f, &callees, null, a));
        try ssa.validateFunc(a, &f, null);
        const pointers: usize = @intFromBool(case == .found or case == .found_taken or case == .marked);
        try t.expectEqual(pointers + @as(usize, if (kept) 1 else 2), std.mem.countScalar(ssa.Op, f.insts.items(.op), .load64));
    }
}

test "an address made in a loop is another one in each turn" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // for i in 0..n { sum += p[i]; p[i + 1] = sum; } The store is beside the load of its turn, and is the next one's.
    var b = try ssa.SsaBuilder.init(a, "running", &.{ .ptr, .u64 }, .u64);
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    b.switchToBlock(entry);
    const p = try b.param(0);
    const n = try b.param(1);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const at = try b.gep(p, i, 8);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, done);
    b.switchToBlock(body);
    const seen = try b.load64(at, 0);
    try b.store64(at, try b.add(seen, seen), 8);
    try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    b.switchToBlock(done);
    try b.ret(try b.load64(at, 0));
    var f = try b.finish();
    try t.expect(!try run(a, &f, &.{}, null, a));
}
