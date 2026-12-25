//! Pruned SSA promotion for disjoint fields that every access takes whole. The type of a field plays no
//! part: a word, a float, a pointer and a vector of 16 bytes are one value each.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bitset = @import("../../fast/bitset.zig").Bitset;
const remap = ssa.remap;
const Allocator = std.mem.Allocator;
const NONE = ssa.NONE;
const mem = std.mem;

const Field = struct { addr: u32, offset: u32 };
const Slot = struct {
    first: u32 = NONE,
    valid: bool = true,
    ty: ssa.IrType,
    width: u8,
    stores: bool = false,
};
const Access = struct { block: u32, next: u32 };

/// Vectors of 16 bytes are one type here, and a comparison fills a word.
fn kind(ty: ssa.IrType) ssa.IrType {
    return if (ty.isVector()) .u8x16 else if (ty == .i1) .u64 else ty;
}

const State = struct {
    last: u32 = NONE,
    incoming: u32 = NONE,
    outgoing: u32 = NONE,
    phi: u32 = NONE,
    live: bool = false,
};
const Header = struct { inst: ssa.Inst, next: u32 };
const Escape = @import("terminal_slot.zig");
const Write = struct { before: u32, addr: u32, value: u32, width: u8 };

pub fn run(allocator: Allocator, func: *ssa.Function, tracked: Bitset, scratch: Allocator) !bool {
    const blocks = func.blocks.items;
    const n = func.insts.len;
    if (blocks.len < 2 or func.predsOf(0).len != 0) return false;
    const ops = func.insts.items(.op);
    const lhs = func.insts.items(.lhs);
    const rhs = func.insts.items(.rhs);
    const tys = func.insts.items(.ty);
    const aux = func.insts.items(.aux);
    var escapes_buf: [Escape.max_escapes]Escape = undefined;
    const escape_count = try Escape.findAll(func, tracked, scratch, &escapes_buf);
    const escapes = escapes_buf[0..escape_count];
    // Memory SSA must still treat escaped slots as escaped after promotion.
    for (escapes) |e| tracked.set(e.addr);
    defer for (escapes) |e| tracked.clear(e.addr);
    if (tracked.popCount() == 0) return false;
    var writes_buf: [Escape.max_escapes]Write = undefined;
    var write_count: usize = 0;

    // Index only fields actually read, even for very large sparse frames.
    var slots: std.array_hash_map.Auto(Field, Slot) = .empty;
    defer slots.deinit(scratch);
    var widths: u8 = 0;
    // Aligned words tile the slot. Other fields are found by where they start.
    var tiled = true;
    for (ops, 0..) |op, i| {
        const width = op.accessWidth();
        if (width == 0 or op.isStore() or !tracked.get(lhs[i])) continue;
        if (width < 8 and tys[i] != .u64) continue;
        widths |= width;
        tiled = tiled and width <= 8 and rhs[i] & (width - 1) == 0;
        const entry = try slots.getOrPut(scratch, .{ .addr = lhs[i], .offset = rhs[i] });
        if (!entry.found_existing) entry.value_ptr.* = .{ .ty = kind(tys[i]), .width = width };
        if (entry.value_ptr.width != width) entry.value_ptr.valid = false;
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
            if (store and !tiled) {
                var pos: u64 = off -| 15;
                while (pos < @min(@as(u64, off) + width, 1 << 32)) : (pos += 1) {
                    const hit = slots.getPtr(.{ .addr = addr, .offset = @intCast(pos) }) orelse continue;
                    if (pos + hit.width > off and (pos != off or hit.width != width)) hit.valid = false;
                }
            } else if (store) {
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
                // The field has the type that its writes agree on. A read converts.
                const ty = kind(tys[rhs[i]]);
                if (!slot.stores) slot.ty = ty;
                if (!slot.ty.sameRegister(ty) or (ty.isInt() and ty.byteWidth() != 8)) slot.valid = false;
                if (slot.ty != ty) slot.ty = .u64;
                slot.stores = true;
            }
            accesses[i] = .{ .block = @intCast(b), .next = slot.first };
            slot.first = i;
        }
    }

    for (slots.values()) |slot| {
        if (slot.valid and slot.stores) break;
    } else return false;

    var tree = try ssa.computeDominators(scratch, func);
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
    var nothing: Nothing = .{};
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
        const late_escape: ?Escape = blk: {
            for (escapes) |e| if (e.addr == addr) break :blk e;
            break :blk null;
        };
        const late = late_escape != null;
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
        if (late_escape) |e| {
            // The escaping block reads the value reaching e.before.
            if (state[e.block].last == NONE and !state[e.block].live) {
                state[e.block].live = true;
                queue[count] = e.block;
                count += 1;
            }
        }
        // A path from the allocation without a store reads nothing in particular, as the empty side of a
        // sum type does, so it may as well read zero. What an argument points at is not ours to name.
        const start = if (ops[addr] == .stack_alloc) owner(blocks, addr) else 0;
        var empty: u32 = NONE;
        while (count != 0) {
            count -= 1;
            const block = queue[count];
            if (block == start) {
                if (ops[addr] != .stack_alloc) continue :candidates;
                empty = try nothing.value(slot.ty, scratch, &headers, heads, @intCast(n));
                state[block].live = false;
                continue;
            }
            if (block == 0) continue :candidates;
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
                s.incoming = if (s.phi != NONE)
                    s.phi
                else if (block == start)
                    empty
                else if (block == 0)
                    NONE
                else
                    state[tree.idom[block]].outgoing;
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
        if (late_escape) |e| {
            const val = if (state[e.block].last != NONE) state[e.block].last else state[e.block].incoming;
            std.debug.assert(val != NONE);
            writes_buf[write_count] = .{ .before = e.before, .addr = addr, .value = val, .width = e.width };
            write_count += 1;
        }
        for (tree.rpo_order) |block| {
            if (state[block].phi == NONE) continue;
            const inputs = func.phi_incomings.items.len;
            for (func.predsOf(block)) |p| {
                try func.phi_incomings.append(allocator, .{ .block = p, .value = state[p].outgoing });
            }
            const idx = state[block].phi - n;
            if (idx >= headers.items.len) try headers.resize(scratch, idx + 1);
            headers.items[idx] = .{
                .inst = .{
                    .op = .phi,
                    .ty = slot.ty,
                    .lhs = @intCast(inputs),
                    .rhs = blocks[block].preds_len,
                    .aux = block,
                },
                .next = heads[block],
            };
            heads[block] = @intCast(idx);
        }
        // Keep original values on incoming edges. Truncate only at each
        // promoted read, sharing one mask per width from the entry block.
        if (slot.width < 8 and !slot.ty.isFloat()) {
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
                if (late) replacement[id] = rhs[id];
            } else {
                std.debug.assert(s.incoming != NONE);
                replacement[id] = s.incoming;
                changed = true;
            }
        }
    }
    if (!changed) return false;

    try commit(allocator, scratch, func, heads, headers.items, replacement, masks, writes_buf[0..write_count]);
    return true;
}

fn owner(blocks: []const ssa.BlockInfo, id: u32) u32 {
    var low: usize = 0;
    var high = blocks.len;
    while (low + 1 < high) {
        const middle = low + (high - low) / 2;
        if (blocks[middle].inst_start <= id) low = middle else high = middle;
    }
    return @intCast(low);
}

/// Zero of each kind of register, made once at the top of the function.
const Nothing = struct {
    ids: [4]u32 = @splat(NONE),

    fn value(
        x: *Nothing,
        ty: ssa.IrType,
        scratch: Allocator,
        headers: *std.ArrayListUnmanaged(Header),
        heads: []u32,
        n: u32,
    ) !u32 {
        const at: usize = switch (ty) {
            .f32 => 1,
            .f64 => 2,
            .u8x16 => 3,
            else => 0,
        };
        if (x.ids[at] != NONE) return x.ids[at];
        if (at == 0) return x.put(at, ssa.Inst.makeConst(.u64, 0), scratch, headers, heads, n);
        const word: u32 = n + @as(u32, @intCast(headers.items.len)) + 1;
        const made: ssa.Inst = if (at == 3)
            .{
                .op = .v128,
                .ty = ssa.VectorOp.vsplat64.valueType(),
                .lhs = word,
                .rhs = word,
                .aux = ssa.VectorOp.vsplat64.encode(),
            }
        else
            .{ .op = .reinterpret, .ty = ty, .lhs = word };
        const id = try x.put(at, made, scratch, headers, heads, n);
        // It goes before its user, so it comes second.
        _ = try x.put(0, ssa.Inst.makeConst(.u64, 0), scratch, headers, heads, n);
        return id;
    }

    fn put(
        x: *Nothing,
        at: usize,
        inst: ssa.Inst,
        scratch: Allocator,
        headers: *std.ArrayListUnmanaged(Header),
        heads: []u32,
        n: u32,
    ) !u32 {
        try headers.append(scratch, .{ .inst = inst, .next = heads[0] });
        heads[0] = @intCast(headers.items.len - 1);
        x.ids[at] = n + heads[0];
        return x.ids[at];
    }
};

pub fn loadOp(width: u8) ssa.Op {
    return switch (width) {
        1 => .load8,
        2 => .load16,
        4 => .load32,
        8 => .load64,
        16 => .load128,
        else => unreachable,
    };
}

pub fn storeOp(width: u8) ssa.Op {
    return switch (width) {
        1 => .store8,
        2 => .store16,
        4 => .store32,
        8 => .store64,
        16 => .store128,
        else => unreachable,
    };
}

fn commit(
    allocator: Allocator,
    scratch: Allocator,
    func: *ssa.Function,
    heads: []const u32,
    headers: []const Header,
    replacement: []const u32,
    masks: [3]u32,
    writes: []const Write,
) !void {
    const blocks = func.blocks.items;
    const n = func.insts.len;
    const extra = headers.len + writes.len;
    const map = try scratch.alloc(u32, if (extra == 0) 0 else n + extra);
    defer scratch.free(map);
    if (extra != 0) try func.insts.ensureTotalCapacity(allocator, map.len);
    // Preserve load IDs for cyclic loop phis and cross-field dependencies.
    const tys = func.insts.items(.ty);
    for (replacement, 0..) |value, i| {
        if (value == NONE) continue;
        if (func.insts.items(.op)[i].isStore()) {
            func.insts.set(i, .{ .op = .nop, .ty = .void });
            continue;
        }
        const width = func.insts.items(.op)[i].accessWidth();
        const from = if (value < n) tys[value] else headers[value - n].inst.ty;
        const op: ssa.Op = if (width == 16 or (width == 8 and from == tys[i]))
            .copy
        else if (width == 8 or from == .f32)
            .reinterpret
        else
            .bit_and;
        func.insts.set(i, .{
            .op = op,
            .ty = tys[i],
            .lhs = value,
            .rhs = if (op == .bit_and) masks[@ctz(width)] else NONE,
        });
    }
    if (extra == 0) return;
    var cursor: u32 = 0;
    for (blocks, heads) |blk, head| {
        map[blk.inst_start] = cursor;
        cursor += 1;
        var idx = head;
        while (idx != NONE) : (idx = headers[idx].next) {
            map[n + idx] = cursor;
            cursor += 1;
        }
        for (map[blk.inst_start + 1 .. blk.inst_end], blk.inst_start + 1..) |*dst, at| {
            for (writes) |w| {
                if (w.before == at) {
                    cursor += 1;
                }
            }
            dst.* = cursor;
            cursor += 1;
        }
    }
    func.insts.len = cursor;
    // Expanding backwards preserves every unread instruction.
    var i = n;
    while (i != 0) {
        i -= 1;
        func.insts.set(map[i], func.insts.get(i));
    }
    for (headers, 0..) |phi, idx| func.insts.set(map[n + idx], phi.inst);
    for (writes, 0..) |w, wi| {
        var offset: u32 = 1;
        for (writes[wi + 1 ..]) |later| {
            if (later.before == w.before) {
                offset += 1;
            }
        }
        func.insts.set(map[w.before] - offset, .{
            .op = storeOp(w.width),
            .ty = .void,
            .lhs = w.addr,
            .rhs = w.value,
            .aux = 0,
        });
    }
    for (blocks) |*blk| {
        blk.inst_start = map[blk.inst_start];
        blk.inst_end = map[blk.inst_end - 1] + 1;
    }
    remap.values(func, map);
}

/// The pass without the ones that take what it leaves.
pub fn alone(a: Allocator, f: *ssa.Function) !bool {
    var tracked = try Bitset.init(a, f.insts.len);
    defer tracked.deinit(a);
    @import("store_forward.zig").EscapeScan.direct(f, tracked);
    return run(a, f, tracked, a);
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
        try t.expect(try alone(a, &f));
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        try t.expectEqual(@as(usize, if (overlap) 1 else 3), mem.countScalar(ssa.Op, ops, .phi));
        const sum = f.insts.get(f.insts.items(.lhs)[ops.len - 1]);
        const pair = f.insts.get(sum.lhs);
        for ([_]u32{
            pair.lhs,
            pair.rhs,
            sum.rhs,
        }, [_]u64{ 0xff, 0xffff, 0xffffffff }, [_]ssa.Op{ .load8, .load16, .load32 }) |id, mask, load| {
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
        try ssa.validateFunc(a, &f, null);
        const read = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
        try t.expectEqual(if (mixed) ssa.Op.load32 else ssa.Op.reinterpret, read.op);
        if (!mixed) {
            const phi = f.insts.get(read.lhs);
            try t.expectEqual(ssa.Op.phi, phi.op);
            try t.expectEqual(ssa.IrType.f32, phi.ty);
        }
    }
}

test "mem2reg materializes a loop word only at a proven terminal escape" {
    const t = std.testing;
    const a = t.allocator;
    const Case = enum { publish, direct, cast, alias, partial, missing, reenter, read_after, derived };
    for (std.enums.values(Case)) |case| {
        errdefer std.debug.print("case {t}\n", .{case});
        var b = try ssa.SsaBuilder.init(a, "accumulate", &.{ .u64, .ptr }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        const tail = try b.createBlock();
        b.switchToBlock(entry);
        const limit = try b.param(0);
        const dest = try b.param(1);
        const word = try b.stackAlloc(8, 8);
        const seed = try b.constU64(7);
        if (case != .missing) try b.store64(word, seed, 0);
        if (case == .alias) try b.store64(dest, word, 0);
        if (case == .derived) try b.store64(dest, try b.gep(word, limit, 1), 0);
        try b.jump(head);
        b.switchToBlock(head);
        const current = try b.load64(word, 0);
        try b.branch(try b.cmp(.cmp_ult, current, limit), body, exit);
        b.switchToBlock(body);
        if (case == .partial) try b.store8(word, seed, 1);
        try b.store64(word, try b.add(current, seed), 0);
        try b.jump(head);
        b.switchToBlock(exit);
        if (case == .publish) {
            try b.store64(dest, word, 0);
        } else {
            const arg = if (case == .cast or case == .reenter or case == .read_after)
                try b.reinterpret(word, .u64)
            else
                word;
            _ = try b.call(0, .void, &.{arg});
        }
        try b.jump(tail);
        b.switchToBlock(tail);
        if (case == .reenter) {
            try b.jump(head);
        } else {
            try b.ret(if (case == .read_after) try b.load64(word, 0) else limit);
        }
        var f = try b.finish();
        defer f.deinit(a);
        try ssa.validateFunc(a, &f, null);
        _ = try @import("sroa.zig").runSroa(a, &f);
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        // What was never written may be anything, so `missing` starts from a zero.
        if (case != .publish and case != .direct and case != .cast and case != .missing) {
            try t.expect(mem.findScalar(ssa.Op, ops, .load64) != null);
            continue;
        }
        try t.expect(mem.findScalar(ssa.Op, ops, .load64) == null);
        const at = f.blocks.items[exit].inst_start + 1;
        const write = f.insts.get(at);
        try t.expectEqual(ssa.Op.store64, write.op);
        try t.expectEqual(ssa.Op.stack_alloc, ops[write.lhs]);
        try t.expectEqual(ssa.Op.phi, ops[write.rhs]);
        if (case == .cast) {
            try t.expectEqual(ssa.Op.reinterpret, ops[at + 1]);
            try t.expectEqual(write.lhs, f.insts.items(.lhs)[at + 1]);
            try t.expectEqual(at + 1, f.callArgsOf(at + 2)[0]);
        } else {
            try t.expectEqual(
                write.lhs,
                if (case == .publish) f.insts.items(.rhs)[at + 1] else f.callArgsOf(at + 1)[0],
            );
        }
        try t.expect(mem.findScalar(ssa.Op, ops[0..at], .store64) == null);
        for (f.phiArgsOf(write.rhs)) |inc| {
            if (inc.block == entry) {
                try t.expectEqual(@as(u64, if (case == .missing) 0 else 7), f.constValueAt(inc.value));
            } else {
                try t.expectEqual(body, inc.block);
                try t.expectEqual(ssa.Op.add, ops[inc.value]);
            }
        }
    }
}

test "mem2reg promotes multiple loop accumulators escaping before unwinding calls" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "multi_escape", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    const normal = try b.createBlock();
    const pad = try b.createBlock();
    b.switchToBlock(entry);
    const limit = try b.param(0);
    const s1 = try b.stackAlloc(8, 8);
    const s2 = try b.stackAlloc(8, 8);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const two = try b.constU64(2);
    try b.store64(s1, zero, 0);
    try b.store64(s2, zero, 0);
    try b.jump(head);
    b.switchToBlock(head);
    const v1 = try b.load64(s1, 0);
    try b.branch(try b.cmp(.cmp_ult, v1, limit), body, exit);
    b.switchToBlock(body);
    try b.store64(s1, try b.add(v1, one), 0);
    try b.store64(s2, try b.add(try b.load64(s2, 0), two), 0);
    try b.jump(head);
    b.switchToBlock(exit);
    _ = try b.call(0, .void, &.{ s1, s2 });
    try b.unwind(normal, pad);
    b.switchToBlock(normal);
    try b.ret(limit);
    b.switchToBlock(pad);
    _ = try b.caught(.cleanup);
    try b.trap();
    var f = try b.finish();
    defer f.deinit(a);
    try ssa.validateFunc(a, &f, null);
    try t.expect(try @import("sroa.zig").runSroa(a, &f));
    try ssa.validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    try t.expect(mem.findScalar(ssa.Op, ops, .load64) == null);
    try t.expectEqual(@as(usize, 2), mem.countScalar(ssa.Op, ops, .phi));
    const exit_blk = f.blocks.items[exit];
    try t.expectEqual(ssa.Op.store64, ops[exit_blk.inst_start + 1]);
    try t.expectEqual(ssa.Op.store64, ops[exit_blk.inst_start + 2]);
    try t.expectEqual(ssa.Op.call, ops[exit_blk.inst_start + 3]);
}
