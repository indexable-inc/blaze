//! A load is what the same address held at an earlier load or store on every way here, if nothing wrote in between.
//! A load of a constant is the constant.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bitset = @import("../../fast/bitset.zig").Bitset;
const Plan = @import("rewrite.zig");
const EscapeScan = @import("store_forward.zig").EscapeScan;
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;

/// Which memory there is: the last write, or the block where different ones meet.
const Version = u32;

const Memory = struct {
    f: *const F,
    callees: ssa.CalleeFacts,
    /// Stack slots that only direct loads and stores reach. Nothing else sees them, so they are not part of this memory.
    own: Bitset,
    /// At the start of each block.
    in: []Version,

    /// The versions are the greatest that agree with every edge. Null when that takes too long to find.
    fn of(f: *F, order: []const Block, callees: ssa.CalleeFacts, scratch: A) !?Memory {
        var m: Memory = .{ .f = f, .callees = callees, .own = try Bitset.init(scratch, f.insts.len), .in = try scratch.alloc(Version, f.blocks.items.len) };
        EscapeScan.direct(f, m.own);
        const last = try scratch.alloc(Version, f.blocks.items.len);
        @memset(m.in, NONE);
        @memset(last, NONE);
        for (order) |b| {
            const info = f.blocks.items[b];
            for (info.inst_start + 1..info.inst_end) |i| if (m.writes(i)) {
                last[b] = @intCast(i);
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
                    const out = if (last[p] != NONE) last[p] else m.in[p];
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
            if (!changed) return m;
        }
        return null;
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

/// What a load finds is the same for the same key.
const Key = struct {
    op: ssa.Op,
    ty: ssa.IrType,
    word: Id,
    offset: u64,
    /// NONE for what stays as it is.
    version: Version,
};

/// A word and the bytes after it. One address has many names: each borrow of a field gives it another.
const Address = struct {
    word: Id,
    offset: u64,
    /// All bytes are in what an argument borrows as shared. Nobody writes to them before the function returns. The
    /// borrow of a call that was inlined ends where that call did, which nothing here says.
    frozen: bool = false,

    fn of(f: *const F, ptr: Id, displacement: u32, width: u8) Address {
        var at: Address = .{ .word = ptr, .offset = displacement };
        // Longer chains only keep their names.
        for (0..32) |_| {
            if (at.word >= f.insts.len) break;
            const x = f.insts.get(at.word);
            if (x.ty != .u64 and x.ty != .ptr) break;
            if (x.op == .param) {
                const proof = f.borrow(at.word) orelse break;
                at.frozen = proof.frozen and at.offset <= proof.bytes and at.offset + width <= proof.bytes;
                break;
            }
            const from = x.lhs;
            switch (x.op) {
                .copy, .reinterpret => if (!isWord(f, from)) break,
                .add, .gep => {
                    if (!isWord(f, from) or x.rhs >= f.insts.len or f.insts.items(.op)[x.rhs] != .const_u64) break;
                    at.offset +%= f.constValueAt(x.rhs) *% if (x.op == .gep) x.aux else 1;
                },
                else => break,
            }
            at.word = from;
        }
        return at;
    }

    fn isWord(f: *const F, id: Id) bool {
        return id < f.insts.len and (f.insts.items(.ty)[id] == .u64 or f.insts.items(.ty)[id] == .ptr);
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
    const m = try Memory.of(f, tree.rpo_order, callees, a) orelse return changed;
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
                if (x.op != .store128 and ty != .u64 and ty != .ptr) continue;
                const at: Address = .of(f, x.lhs, x.aux, x.op.accessWidth());
                try held.put(a, .{ .op = if (x.op == .store128) .load128 else .load64, .ty = ty, .word = at.word, .offset = at.offset, .version = version }, .{ .value = x.rhs, .block = b });
                continue;
            }
            if (!x.op.isLoad()) continue;
            if (x.lhs < f.insts.len and m.own.get(x.lhs)) continue;
            const at: Address = .of(f, x.lhs, x.rhs, x.op.accessWidth());
            const slot = try held.getOrPut(a, .{ .op = x.op, .ty = x.ty, .word = at.word, .offset = at.offset, .version = if (at.frozen) NONE else version });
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
        const from: Address = .of(f, x.lhs, x.rhs, @intCast(width));
        if (from.word >= f.insts.len) continue;
        const data = module.constant(f.insts.get(from.word));
        if (from.offset > data.bytes.len or width > data.bytes.len - from.offset) continue;
        const at = data.at + @as(u32, @intCast(from.offset));
        const address = for (data.pointers) |p| {
            if (p.at + 8 > at and p.at < at + width) break p;
        } else {
            _ = try plan.emit(ssa.Inst.makeConst(x.ty, std.mem.readVarInt(u64, data.bytes[@intCast(from.offset)..][0..width], .little)));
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
    for ([_]bool{ false, true }) |written| {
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
        if (written) try b.store8(p, n, 0);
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

test "what a shared argument covers is the same after a write elsewhere" {
    const t = std.testing;
    for ([_]enum { shared, exclusive, past, inlined }{ .shared, .exclusive, .past, .inlined }, [_]usize{ 1, 2, 2, 2 }) |kind, left| {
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
        f.insts.items(.rhs)[at] = @bitCast(ssa.Borrow{ .input = 0, .frozen = kind != .exclusive, .exclusive = kind == .exclusive, .alignment = 8, .bytes = if (kind == .past) 23 else 24 });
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
