//! A vector and its two words. Copies move sixteen bytes as two words, and vector operations take them
//! whole. `widen` makes every access of a field that a vector operation touches take the whole field, so
//! that the field can be a value. `join` makes one access of the two words that go to or from memory.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bits = @import("../../fast/bitset.zig").Bitset;
const Plan = @import("rewrite.zig");
const Allocator = std.mem.Allocator;
const Function = ssa.Function;
const Id = ssa.ValueId;
const NONE = ssa.NONE;
const mem = std.mem;
const heap = std.heap;

const Field = struct { slot: Id, offset: u32 };
const Fields = std.array_hash_map.Auto(Field, bool);

fn offsetOf(f: *const Function, i: usize) u32 {
    return if (f.insts.items(.op)[i].isStore()) f.insts.items(.aux)[i] else f.insts.items(.rhs)[i];
}

fn around(fields: *const Fields, slot: Id, offset: u32) ?usize {
    // Fields do not overlap, so there is at most one.
    for ([_]u32{ 0, 8 }) |half| {
        if (offset < half) continue;
        const at = fields.getIndex(.{ .slot = slot, .offset = offset - half }) orelse continue;
        if (fields.values()[at]) return at;
    }
    return null;
}

/// `tracked` holds the slots whose address goes nowhere but to loads and stores.
pub fn widen(a: Allocator, f: *Function, tracked: Bits, scratch: Allocator) !bool {
    const ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const tys = f.insts.items(.ty);
    for (ops) |op| {
        if (op.accessWidth() == 16) break;
    } else return false;
    var fields: Fields = .empty;
    defer fields.deinit(scratch);
    for (ops, 0..) |op, i| {
        if (op.accessWidth() != 16 or !tracked.get(lhs[i]) or ops[lhs[i]] != .stack_alloc) continue;
        try fields.put(scratch, .{ .slot = lhs[i], .offset = offsetOf(f, i) }, true);
    }
    // A slot that both words of such a field are copied to or from holds a vector too.
    var rounds: usize = 0;
    var grew = fields.count() != 0;
    while (grew and rounds < 16) : (rounds += 1) {
        const before = fields.count();
        for (ops, 0..) |op, i| {
            if (op != .store64) continue;
            const load = rhs[i];
            const slot = lhs[i];
            if (ops[load] != .load64) {
                // A half of a vector value.
                if (ops[load] != .v128 or !tracked.get(slot) or ops[slot] != .stack_alloc) continue;
                const half: u32 = switch (ssa.VectorOp.decode(f.insts.items(.aux)[load]).?) {
                    .vword0 => 0,
                    .vword1 => 8,
                    else => continue,
                };
                const at = offsetOf(f, i);
                if (at >= half) try add(&fields, scratch, f, .{ .slot = slot, .offset = at - half });
                continue;
            }
            const from = lhs[load];
            if (!tracked.get(slot) or !tracked.get(from) or ops[slot] != .stack_alloc or ops[from] != .stack_alloc) {
                continue;
            }
            const to_offset = offsetOf(f, i);
            const from_offset = offsetOf(f, load);
            for ([_]Field{
                .{ .slot = from, .offset = from_offset },
                .{ .slot = slot, .offset = to_offset },
            }, [_]Field{
                .{ .slot = slot, .offset = to_offset },
                .{ .slot = from, .offset = from_offset },
            }) |known, other| {
                const at = around(&fields, known.slot, known.offset) orelse continue;
                const half = known.offset - fields.keys()[at].offset;
                if (other.offset >= half) {
                    try add(&fields, scratch, f, .{ .slot = other.slot, .offset = other.offset - half });
                }
            }
        }
        grew = fields.count() != before;
    }
    if (fields.count() == 0) return false;
    // Two fields that overlap, or an access that is neither a field, nor a half, nor inside a half when it
    // only reads: that is memory.
    for (ops, 0..) |op, i| {
        const width = op.accessWidth();
        if (width == 0 or !tracked.get(lhs[i])) continue;
        const offset = offsetOf(f, i);
        var at: u64 = offset -| 15;
        // A field has room for its 16 bytes, so none starts at the end of the range.
        while (at < @min(@as(u64, offset) + width, 1 << 32)) : (at += 1) {
            const known = fields.getPtr(.{ .slot = lhs[i], .offset = @intCast(at) }) orelse continue;
            if (at + 16 <= offset) continue;
            const inside = offset >= at and offset + width <= at + 16;
            const half = inside and (offset - at) / 8 == (offset - at + width - 1) / 8;
            const whole = width == 16 and offset == at;
            const word = width == 8 and half;
            if (!whole and !word and !(half and !op.isStore() and tys[i] == .u64)) known.* = false;
        }
    }
    // A field that only words touch may lie over one that a vector does.
    for (fields.keys(), 0..) |key, k| {
        var at = key.offset -| 15;
        while (at < key.offset) : (at += 1) {
            if (fields.getIndex(.{ .slot = key.slot, .offset = at })) |other| {
                fields.values()[k] = false;
                fields.values()[other] = false;
            }
        }
    }
    var plan: Plan = .{ .a = scratch, .base = ops.len };
    defer plan.deinit();
    for (ops, 0..) |op, at| {
        const i: Id = @intCast(at);
        const width = op.accessWidth();
        if (width == 0 or width == 16 or !tracked.get(lhs[i])) continue;
        const offset = offsetOf(f, i);
        const field = for (0..@as(usize, @min(offset, 15)) + 1) |back| {
            const start = offset - @as(u32, @intCast(back));
            if (fields.get(.{ .slot = lhs[i], .offset = start }) orelse false) break start;
        } else continue;
        const high = offset - field >= 8;
        const old = try plan.emit(.{ .op = .load128, .ty = .u8x16, .lhs = lhs[i], .rhs = field });
        if (op.isStore()) {
            var word = rhs[i];
            if (tys[word] != .u64) word = try plan.emit(.{ .op = .reinterpret, .ty = .u64, .lhs = word });
            const other = try unary(&plan, if (high) .vword0 else .vword1, old);
            const new = try binary(&plan, .vwords, if (high) other else word, if (high) word else other);
            _ = try plan.emit(.{ .op = .store128, .ty = .void, .lhs = lhs[i], .rhs = new, .aux = field });
        } else {
            var word = try unary(&plan, if (high) .vword1 else .vword0, old);
            const shift = ((offset - field) & 7) * 8;
            if (shift != 0) word = try plan.immediate(.lsr, word, shift);
            if (width < 8) {
                _ = try plan.immediate(.bit_and, word, (@as(u64, 1) << @intCast(8 * width)) - 1);
            } else if (tys[i] != .u64) {
                _ = try plan.emit(.{ .op = .reinterpret, .ty = tys[i], .lhs = word });
            }
        }
        try plan.stage(i, .replace);
    }
    if (plan.edits.items.len == 0) return false;
    _ = try plan.commit(a, f);
    return true;
}

fn add(fields: *Fields, scratch: Allocator, f: *const Function, field: Field) !void {
    if (@as(u64, field.offset) + 16 > f.insts.items(.lhs)[field.slot]) return;
    const entry = try fields.getOrPut(scratch, field);
    if (!entry.found_existing) entry.value_ptr.* = true;
}

pub fn unary(plan: *Plan, op: ssa.VectorOp, value: Id) !Id {
    return binary(plan, op, value, value);
}

pub fn binary(plan: *Plan, op: ssa.VectorOp, lhs: Id, rhs: Id) !Id {
    return plan.emit(.{ .op = .v128, .ty = op.valueType(), .lhs = lhs, .rhs = rhs, .aux = op.encode() });
}

fn halfOf(f: *const Function, id: Id, op: ssa.VectorOp) ?Id {
    const x = f.insts.get(id);
    return if (x.op == .v128 and x.aux == op.encode()) x.lhs else null;
}

/// Keep the two words together across a load, store or ordered sum.
pub fn join(a: Allocator, f: *Function, scratch: Allocator) !bool {
    const ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const aux = f.insts.items(.aux);
    if (mem.findScalar(ssa.Op, ops, .v128) == null) return false;
    var plan: Plan = .{ .a = scratch, .base = ops.len };
    defer plan.deinit();
    var joined: Id = NONE;
    for (f.blocks.items) |block| {
        for (block.inst_start + 1..block.inst_end) |at| {
            const i: Id = @intCast(at);
            if (ops[i] == .fadd and f.insts.items(.ty)[i] == .f64) {
                const x = lhs[i];
                const y = rhs[i];
                if (ops[x] != .reinterpret or ops[y] != .reinterpret) continue;
                const pair = halfOf(f, lhs[x], .vword0) orelse continue;
                if (halfOf(f, lhs[y], .vword1) != pair) continue;
                _ = try unary(&plan, .vsum_f64x2, pair);
                try plan.stage(i, .replace);
            } else if (ops[i] == .v128 and aux[i] == ssa.VectorOp.vwords.encode()) {
                const low = lhs[i];
                const high = rhs[i];
                if (ops[low] != .load64 or ops[high] != .load64 or lhs[low] != lhs[high]) continue;
                if (@as(u64, rhs[low]) + 8 != rhs[high] or
                    f.insts.items(.ty)[low] != .u64 or
                    f.insts.items(.ty)[high] != .u64)
                {
                    continue;
                }
                // The later of the two has the pointer and sees the same memory as the other.
                const last = @max(low, high);
                if (!quiet(ops[@min(low, high) + 1 .. last])) continue;
                const whole = try plan.emit(.{ .op = .load128, .ty = .u8x16, .lhs = lhs[low], .rhs = rhs[low] });
                try plan.stage(last, .insert);
                try plan.replace(i, whole);
            } else if (ops[i] == .store64) {
                // Look back for the other half.
                var j = i;
                var fuel: usize = 16;
                while (fuel != 0 and j > block.inst_start + 1) : (fuel -= 1) {
                    j -= 1;
                    if (ops[j] == .store64) break;
                    if (!quiet(ops[j .. j + 1]) or ops[j].readsMemory() or ops[j].accessWidth() != 0) {
                        fuel = 0;
                        break;
                    }
                } else fuel = 0;
                if (fuel == 0 or j == joined or lhs[i] != lhs[j]) continue;
                const low = if (aux[i] > aux[j]) j else i;
                const high = i + j - low;
                if (@as(u64, aux[low]) + 8 != aux[high]) continue;
                const v = whole: {
                    if (halfOf(f, rhs[low], .vword0)) |v| if (v == halfOf(f, rhs[high], .vword1)) break :whole v;
                    // Words that go from place to place. As a vector they are the one that another read of the place
                    // gives.
                    const from = [2]Id{ rhs[low], rhs[high] };
                    if (ops[from[0]] != .load64 or ops[from[1]] != .load64 or lhs[from[0]] != lhs[from[1]]) continue;
                    if (@as(u64, rhs[from[0]]) + 8 != rhs[from[1]] or !readWhole(f, lhs[from[0]], rhs[from[0]])) {
                        continue;
                    }
                    const last = @max(from[0], from[1]);
                    const first = @min(from[0], from[1]);
                    if (first <= block.inst_start or !quiet(ops[first + 1 .. last])) continue;
                    const v = try plan.emit(.{
                        .op = .load128,
                        .ty = .u8x16,
                        .lhs = lhs[from[0]],
                        .rhs = rhs[from[0]],
                    });
                    try plan.stage(last, .insert);
                    break :whole v;
                };
                _ = try plan.emit(.{ .op = .store128, .ty = .void, .lhs = lhs[i], .rhs = v, .aux = aux[low] });
                try plan.stage(i, .replace);
                _ = try plan.emit(.{ .op = .nop, .ty = .void });
                try plan.stage(j, .replace);
                joined = i;
            }
        }
    }
    if (plan.edits.items.len == 0) return false;
    _ = try plan.commit(a, f);
    return true;
}

fn readWhole(f: *const Function, base: Id, offset: u32) bool {
    for (f.insts.items(.op), f.insts.items(.lhs), f.insts.items(.rhs)) |op, l, r| {
        if (op == .load128 and l == base and r == offset) return true;
    }
    return false;
}

/// Nothing here writes memory or ends the program, so a load may move over all of it.
fn quiet(ops: []const ssa.Op) bool {
    for (ops) |op| if (op.isSideEffecting() and op != .nop) return false;
    return true;
}

test "a field that is a vector on one path and two words on another is a value, unwritten or not" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "option", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const some = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const p = try b.param(0);
    const flag = try b.param(1);
    const option = try b.stackAlloc(32, 16);
    const moved = try b.stackAlloc(32, 16);
    try b.store8(option, try b.constU64(0), 0);
    try b.branch(flag, some, exit);
    b.switchToBlock(some);
    try b.store8(option, try b.constU64(1), 0);
    try b.store128(option, try b.load128(.u8x16, p, 0), 16);
    try b.jump(exit);
    b.switchToBlock(exit);
    for ([_]u32{ 16, 24 }) |at| try b.store64(moved, try b.load64(option, at), at);
    const v = try b.load128(.u8x16, moved, 16);
    try b.store128(p, try b.v128(.vxor128, v, v), 16);
    try b.ret(try b.add(try b.load8(option, 0), try b.load64(moved, 24)));
    var f = try b.finish();
    defer f.deinit(a);
    try t.expect(try @import("sroa.zig").runSroa(a, &f));
    try ssa.validateFunc(a, &f, null);
    var loads: usize = 0;
    var phis: usize = 0;
    for (f.insts.items(.op), f.insts.items(.lhs), f.insts.items(.ty)) |op, base, ty| {
        if (op.accessWidth() != 0) try t.expect(f.insts.items(.op)[base] == .param);
        loads += @intFromBool(op == .load128);
        phis += @intFromBool(op == .phi and ty.isVector());
    }
    try t.expectEqual(1, loads);
    try t.expectEqual(1, phis);
}

test "two words from memory are one vector load, except across a store" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]bool{ false, true }) |between| {
        var b = try ssa.SsaBuilder.init(a, "words", &.{ .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const q = try b.param(1);
        const low = try b.load64(p, 8);
        if (between) try b.store64(q, low, 0);
        const v = try b.v128(.vwords, low, try b.load64(p, 16));
        const twice = try b.v128(.vadd_u8x16, v, v);
        try b.store64(q, try b.v128(.vword1, twice, NONE), 40);
        try b.store64(q, try b.v128(.vword0, twice, NONE), 32);
        try b.ret(NONE);
        var f = try b.finish();
        defer f.deinit(a);
        var arena: heap.ArenaAllocator = .init(a);
        defer arena.deinit();
        try t.expect(try join(a, &f, arena.allocator()));
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        try t.expectEqual(@intFromBool(!between), mem.countScalar(ssa.Op, ops, .load128));
        const store = mem.findScalar(ssa.Op, ops, .store128).?;
        try t.expectEqual(32, f.insts.items(.aux)[store]);
        try t.expectEqual(ssa.VectorOp.vadd_u8x16.encode(), f.insts.items(.aux)[f.insts.items(.rhs)[store]]);
    }
}

test "add the two double lanes in their original order" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]bool{ false, true }) |reverse| {
        var b = try ssa.SsaBuilder.init(a, "sum", &.{.ptr}, .f64);
        b.switchToBlock(try b.createBlock());
        const v = try b.load128(.f64x2, try b.param(0), 0);
        const low = try b.reinterpret(try b.v128(.vword0, v, NONE), .f64);
        const high = try b.reinterpret(try b.v128(.vword1, v, NONE), .f64);
        try b.ret(if (reverse) try b.fadd(high, low) else try b.fadd(low, high));
        var f = try b.finish();
        try t.expectEqual(!reverse, try join(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(@intFromBool(reverse), mem.countScalar(ssa.Op, f.insts.items(.op), .fadd));
    }
}

test "words that are copied go as the vector that is read from the same place" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]bool{ true, false }) |read| {
        for ([_]bool{ false, true }) |between| {
            var b = try ssa.SsaBuilder.init(a, "copied", &.{ .ptr, .ptr }, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const p = try b.param(0);
            const q = try b.param(1);
            const low = try b.load64(p, 8);
            if (between) try b.store64(p, low, 16);
            const high = try b.load64(p, 16);
            try b.store64(q, low, 0);
            try b.store64(q, high, 8);
            const v = try b.load128(.u8x16, if (read) p else q, 8);
            try b.ret(try b.v128(.sum, v, NONE));
            var f = try b.finish();
            defer f.deinit(a);
            var arena: heap.ArenaAllocator = .init(a);
            defer arena.deinit();
            try t.expectEqual(read and !between, try join(a, &f, arena.allocator()));
            try ssa.validateFunc(a, &f, null);
            try t.expectEqual(@intFromBool(read and !between), mem.countScalar(ssa.Op, f.insts.items(.op), .store128));
        }
    }
}

test "wide pipeline joins vwords of adjacent 64-bit loads into load128 after sroa and scalar" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "loadu_256", &.{ .ptr, .ptr }, .void);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const src = try b.param(0);
    const dst = try b.param(1);
    const tmp = try b.stackAlloc(32, 32);
    for ([_]u32{ 0, 8, 16, 24 }) |off| {
        try b.store64(tmp, try b.load64(src, off), off);
    }
    const lo = try b.load128(.f32x4, tmp, 0);
    const hi = try b.load128(.f32x4, tmp, 16);
    try b.store128(dst, try b.v128(.vadd_f32x4, lo, lo), 0);
    try b.store128(dst, try b.v128(.vadd_f32x4, hi, hi), 16);
    try b.ret(NONE);

    var f = try b.finish();
    defer f.deinit(a);
    _ = try @import("../opt.zig").optimizeFunc(a, &f);
    const ops = f.insts.items(.op);
    try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, ops, .stack_alloc));
    try t.expectEqual(@as(usize, 2), mem.countScalar(ssa.Op, ops, .load128));
}

test "halves.join does not sink store64 across memchr" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "store_memchr", &.{ .ptr, .ptr, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const src = try b.param(0);
    const dst = try b.param(1);
    const needle = try b.param(2);
    const v = try b.load128(.u8x16, src, 0);
    try b.store64(dst, try b.v128(.vword0, v, NONE), 0);
    const found = try b.memchr(dst, needle, try b.constU64(8));
    try b.store64(dst, try b.v128(.vword1, v, NONE), 8);
    try b.ret(found);
    var f = try b.finish();
    defer f.deinit(a);
    var arena: heap.ArenaAllocator = .init(a);
    defer arena.deinit();
    try t.expect(!try join(a, &f, arena.allocator()));
    try ssa.validateFunc(a, &f, null);
    try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, f.insts.items(.op), .store128));
}
