//! A word that is only read up to some bit is, for all its readers, the word without what stands above that bit.
//!
//! In `h = h * p; out = h & 0xffffffff` with `h` going round in 32 bits, the optimizer keeps two values: the product, since
//! no reader needs a mask, and the masked one. A target computes the low half of a sum or a product and clears the rest in
//! one instruction, and takes a field out of a word in one. So here the masked value takes the place of the other one,
//! directly where that is made, and there is one instruction and one register instead of two.
//!
//! The optimizer wants the opposite, a value without its mask, because then more expressions are equal. So this is done to
//! a function that is about to get its registers.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const opt = @import("../ir/opt.zig");
const F = ssa.Function;
const Id = ssa.ValueId;

/// `lowered` is a copy of `original` that may change. It is made here when there was none.
pub fn lower(scratch: std.mem.Allocator, original: *const F, lowered: *?F) !void {
    if (!opt.passes.runs(.low_parts)) return;
    const seen: *const F = if (lowered.*) |*f| f else original;
    for (0..seen.insts.len) |i| {
        if (match(seen, @intCast(i)) != null) break;
    } else return;
    const uses = try scratch.alloc(u32, seen.insts.len);
    defer scratch.free(uses);
    @memset(uses, 0);
    for (0..uses.len) |i| {
        var inputs = seen.operands(i);
        while (inputs.next()) |input| uses[input.value] += 1;
    }
    var tree = try ssa.computeDominators(scratch, seen);
    defer tree.deinit(scratch);
    const wanted = try opt.wanted.Wanted.of(seen, tree.rpo_order, scratch);
    defer scratch.free(wanted.bits);

    // The mask that each word gets. One word can have several of the same mask.
    var masks: std.AutoArrayHashMapUnmanaged(Id, u64) = .empty;
    defer masks.deinit(scratch);
    for (0..uses.len) |i| {
        const found = match(seen, @intCast(i)) orelse continue;
        // With one reader the two stand for one instruction as they are.
        if (uses[found.word] > 1 and wanted.bits[found.word] & ~found.mask == 0) try masks.put(scratch, found.word, found.mask);
    }
    if (masks.count() == 0) return;
    if (lowered.* == null) lowered.* = try original.clone(scratch);
    const f = &lowered.*.?;
    var plan: opt.Rewrite = .{ .a = scratch, .base = f.insts.len };
    defer plan.deinit();
    for (masks.keys(), masks.values()) |word, mask| {
        // The number comes first, so that the two that become one are neighbours.
        const number = try plan.emit(ssa.Inst.makeConst(.u64, mask));
        const whole = try plan.emit(f.insts.get(word));
        _ = try plan.binary(.bit_and, whole, number);
        try plan.stage(word, .replace);
    }
    for (0..uses.len) |i| {
        const found = match(f, @intCast(i)) orelse continue;
        if (masks.get(found.word) == found.mask) try plan.replace(@intCast(i), found.word);
    }
    _ = plan.commit(scratch, f) catch |e| switch (e) {
        error.OutOfMemory => |full| return full,
        // A word is made by something else than a mask, so no replacement leads to another.
        error.InvalidRewrite => unreachable,
    };
}

const Part = struct { word: Id, mask: u64 };

/// The low bits of a word that is made by an instruction which can leave them alone.
fn match(f: *const F, i: Id) ?Part {
    const x = f.insts.get(i);
    if (x.op != .bit_and or x.ty != .u64) return null;
    const ops = f.insts.items(.op);
    if (ops[x.rhs] != .const_u64 or f.insts.items(.ty)[x.lhs] != .u64) return null;
    const mask = f.constValueAt(x.rhs);
    const fits = switch (ops[x.lhs]) {
        .add, .sub, .mul => mask == std.math.maxInt(u32),
        .lsr => ops[f.insts.items(.rhs)[x.lhs]] == .const_u64 and mask != 0 and mask & (mask +% 1) == 0,
        else => false,
    };
    return if (fits) .{ .word = x.lhs, .mask = mask } else null;
}

test "a word whose readers all want its low half is made once, without the rest" {
    const t = std.testing;
    const a = t.allocator;
    const Case = struct { op: ssa.Op = .mul, mask: u64 = std.math.maxInt(u32), reader: enum { low, whole, none } = .low, twice: bool = false, done: bool = true };
    for ([_]Case{
        .{},
        .{ .op = .add },
        .{ .op = .sub, .twice = true },
        .{ .op = .lsr, .mask = 0xff },
        .{ .op = .mul, .mask = 0xff, .done = false },
        .{ .op = .bit_xor, .done = false },
        .{ .reader = .whole, .done = false },
        .{ .reader = .none, .done = false },
    }) |case| {
        var b = try ssa.SsaBuilder.init(a, "f", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const rest = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const mask = try b.constU64(case.mask);
        const word = try b.binop(case.op, .u64, x, if (case.op == .lsr) try b.constU64(9) else try b.param(1));
        // The reader stands before the mask, and the second mask in another block.
        const other = switch (case.reader) {
            .low => try b.bitAnd(try b.mul(word, x), mask),
            .whole => try b.lsr(word, try b.constU64(3)),
            .none => x,
        };
        const low = try b.bitAnd(word, mask);
        try b.jump(rest);
        b.switchToBlock(rest);
        const again = if (case.twice) try b.bitAnd(word, mask) else other;
        try b.ret(try b.bitXor(try b.bitXor(try b.add(low, try b.constU64(1)), other), again));
        var before = try b.finish();
        defer before.deinit(a);
        var changed: ?F = null;
        defer if (changed) |*f| f.deinit(a);
        try lower(a, &before, &changed);
        try t.expectEqual(case.done, changed != null);
        const f = if (changed) |*f| f else continue;
        try ssa.validateFunc(a, f, null);
        for (f.insts.items(.op), 0..) |op, i| if (op == case.op) {
            try t.expectEqual(ssa.Op.bit_and, f.insts.items(.op)[i + 1]);
            try t.expectEqual(i, f.insts.items(.lhs)[i + 1]);
            break;
        };
        const m: ssa.Module = .{};
        for ([_]u64{ 0, 1, 1 << 32, 0x8000_0000_8000_0001, 0xfeed_face_8123_4567, std.math.maxInt(u64) }) |v| for ([_]u64{ 3, 0x1_0000_0001 }) |w| {
            var got: [2]u64 = undefined;
            for (&got, [_]*const F{ &before, f }) |*g, func| {
                var arena = std.heap.ArenaAllocator.init(a);
                defer arena.deinit();
                var i = ssa.Interp.init(arena.allocator(), &m, .{});
                g.* = try (try i.run(func, &.{ .{ .word = v }, .{ .word = w } })).bits();
            }
            try t.expectEqual(got[0], got[1]);
        };
    }
}
