//! A word that is only read up to some bit is, for all its readers, the word without what stands above that bit.
//!
//! In `h = h * p; out = h & 0xffffffff` with `h` going round in 32 bits, the optimizer keeps two values: the product,
//! since no reader needs a mask, and the masked one. A target computes the low half of a sum or a product and clears
//! the rest in one instruction, and takes a field out of a word in one. So here the masked value takes the place of the
//! other one, directly where that is made, and there is one instruction and one register instead of two.
//!
//! The optimizer wants the opposite, a value without its mask, because then more expressions are equal. So this is done
//! to a function that is about to get its registers.
//!
//! The `n` lowest bits of a word are `x & (1 << n) - 1`, or `x & ~(-1 << n)`. A target that takes the inverse of an
//! operand as it is has nothing left of the subtraction then.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const opt = @import("../ir/opt.zig");
const F = ssa.Function;
const Id = ssa.ValueId;
const math = std.math;
const Allocator = std.mem.Allocator;

/// `lowered` is a copy of `original` that may change. It is made here when there was none.
pub fn lower(scratch: Allocator, original: *const F, lowered: *?F) !void {
    if (!opt.passes.runs(.low_parts)) return;
    try words(scratch, original, lowered);
    try lowConsts(scratch, original, lowered);
    try counted(scratch, original, lowered);
}

/// Sign-extends 32-bit constants with bit 31 set (`0x8000_0000..0xffff_ffff`) on low-32-only ALU ops.
/// This makes `x ^ 0xffff_ffff` match bitwise NOT (`~x` / BMI1 `andn` / ARM `bic`) and lets high-bit
/// 32-bit immediates fit signed `i32` encodings (`add`/`sub`/`lea`/`xor`/`or`/`imul`).
fn lowConsts(scratch: Allocator, original: *const F, lowered: *?F) !void {
    const seen: *const F = if (lowered.*) |*f| f else original;
    var has_candidate = false;
    for (0..seen.insts.len) |i| {
        if (lowConstSide(seen, @intCast(i)) != null) {
            has_candidate = true;
            break;
        }
    }
    if (!has_candidate) return;
    var tree = try ssa.computeDominators(scratch, seen);
    defer tree.deinit(scratch);
    const wanted = try opt.wanted.Wanted.of(seen, tree.rpo_order, scratch);
    defer scratch.free(wanted.bits);
    const low_half: u64 = math.maxInt(u32);
    var plan: opt.Rewrite = .{ .a = scratch, .base = seen.insts.len };
    defer plan.deinit();
    for (0..seen.insts.len) |i| {
        const id: Id = @intCast(i);
        if (wanted.bits[i] == 0 or (wanted.bits[i] & ~low_half) != 0) continue;
        const side = lowConstSide(seen, id) orelse continue;
        var x = seen.insts.get(i);
        const orig_c = if (side == .lhs) x.lhs else x.rhs;
        const k = seen.constValueAt(orig_c);
        const sext: u64 = k | (~low_half);
        const c = try plan.emit(ssa.Inst.makeConst(.u64, sext));
        if (side == .lhs) x.lhs = c else x.rhs = c;
        _ = try plan.emit(x);
        try plan.stage(id, .replace);
    }
    if (plan.edits.items.len == 0) return;
    if (lowered.* == null) lowered.* = try original.clone(scratch);
    _ = plan.commit(scratch, &lowered.*.?) catch |e| switch (e) {
        error.OutOfMemory => |full| return full,
        error.InvalidRewrite => unreachable,
    };
}

const Side = enum { lhs, rhs };

fn isHighU32Const(f: *const F, id: Id) bool {
    if (f.insts.items(.op)[id] != .const_u64) return false;
    const k = f.constValueAt(id);
    return k >= 0x8000_0000 and k <= math.maxInt(u32);
}

fn lowConstSide(f: *const F, i: Id) ?Side {
    const x = f.insts.get(i);
    if (x.ty != .u64) return null;
    switch (x.op) {
        .add, .sub, .mul, .bit_xor, .bit_or => {},
        else => return null,
    }
    if (isHighU32Const(f, x.rhs)) return .rhs;
    if (isHighU32Const(f, x.lhs)) return .lhs;
    return null;
}

/// `(1 << n) - 1` as `~(-1 << n)`, where a mask is all that reads it.
fn counted(scratch: Allocator, original: *const F, lowered: *?F) !void {
    const seen: *const F = if (lowered.*) |*f| f else original;
    var plan: opt.Rewrite = .{ .a = scratch, .base = seen.insts.len };
    defer plan.deinit();
    for (0..seen.insts.len) |i| {
        const by = ones(seen, @intCast(i)) orelse continue;
        const power = seen.insts.items(.lhs)[i];
        if (!only(seen, power, @intCast(i))) continue;
        for (i + 1..seen.insts.len) |u| {
            if (seen.insts.items(.op)[u] == .bit_and and only(seen, @intCast(i), @intCast(u))) break;
        } else continue;
        const all = try plan.emit(ssa.Inst.makeConst(.u64, math.maxInt(u64)));
        _ = try plan.binary(.shl, all, by);
        try plan.stage(power, .replace);
        _ = try plan.binary(.bit_xor, power, all);
        try plan.stage(@intCast(i), .replace);
    }
    if (plan.edits.items.len == 0) return;
    if (lowered.* == null) lowered.* = try original.clone(scratch);
    _ = plan.commit(scratch, &lowered.*.?) catch |e| switch (e) {
        error.OutOfMemory => |full| return full,
        // Each stands for itself.
        error.InvalidRewrite => unreachable,
    };
}

/// Whether `u` reads `v` once, and nothing else does.
fn only(f: *const F, v: Id, u: Id) bool {
    var n: usize = 0;
    for (0..f.insts.len) |i| {
        var inputs = f.operands(i);
        while (inputs.next()) |input| {
            if (input.value == v) {
                if (i != u) return false;
                n += 1;
            }
        }
    }
    return n == 1;
}

/// By how much the 1 is moved up, if `i` is one less than that.
fn ones(f: *const F, i: Id) ?Id {
    const x = f.insts.get(i);
    if (x.ty != .u64 or (x.op != .sub and x.op != .add)) return null;
    const one: u64 = if (x.op == .sub) 1 else math.maxInt(u64);
    const ops = f.insts.items(.op);
    if (ops[x.rhs] != .const_u64 or f.constValueAt(x.rhs) != one or ops[x.lhs] != .shl) return null;
    const s = f.insts.get(x.lhs);
    if (s.ty != .u64 or ops[s.lhs] != .const_u64 or f.constValueAt(s.lhs) != 1 or ops[s.rhs] == .const_u64) return null;
    return s.rhs;
}

fn words(scratch: Allocator, original: *const F, lowered: *?F) !void {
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
        if (uses[found.word] > 1 and wanted.bits[found.word] & ~found.mask == 0) {
            try masks.put(scratch, found.word, found.mask);
        }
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
        .add, .sub, .mul => mask == math.maxInt(u32),
        .lsr => ops[f.insts.items(.rhs)[x.lhs]] == .const_u64 and mask != 0 and mask & (mask +% 1) == 0,
        else => false,
    };
    return if (fits) .{ .word = x.lhs, .mask = mask } else null;
}

test "a word whose readers all want its low half is made once, without the rest" {
    const t = std.testing;
    const a = t.allocator;
    const Case = struct {
        op: ssa.Op = .mul,
        mask: u64 = math.maxInt(u32),
        reader: enum { low, whole, none } = .low,
        twice: bool = false,
        done: bool = true,
    };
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
        for (f.insts.items(.op), 0..) |op, i| {
            if (op == case.op) {
                try t.expectEqual(ssa.Op.bit_and, f.insts.items(.op)[i + 1]);
                try t.expectEqual(i, f.insts.items(.lhs)[i + 1]);
                break;
            }
        }
        const m: ssa.Module = .{};
        for ([_]u64{ 0, 1, 1 << 32, 0x8000_0000_8000_0001, 0xfeed_face_8123_4567, math.maxInt(u64) }) |v| {
            for ([_]u64{ 3, 0x1_0000_0001 }) |w| {
                var got: [2]u64 = undefined;
                for (&got, [_]*const F{ &before, f }) |*g, func| {
                    var arena = std.heap.ArenaAllocator.init(a);
                    defer arena.deinit();
                    var i = ssa.Interp.init(arena.allocator(), &m, .{});
                    g.* = try (try i.run(func, &.{ .{ .word = v }, .{ .word = w } })).bits();
                }
                try t.expectEqual(got[0], got[1]);
            }
        }
    }
}

test "the mask of the n lowest bits becomes the inverse of those above them" {
    const t = std.testing;
    const a = t.allocator;
    const Case = struct {
        add: bool = false,
        first: bool = false,
        reader: ssa.Op = .bit_and,
        again: bool = false,
        done: bool = true,
    };
    for ([_]Case{
        .{},                                   .{ .add = true, .first = true },
        .{ .reader = .bit_or, .done = false }, .{ .again = true, .done = false },
    }) |case| {
        var b = try ssa.SsaBuilder.init(a, "low", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const power = try b.shl(try b.constU64(1), try b.param(1));
        const mask = if (case.add)
            try b.add(power, try b.constU64(math.maxInt(u64)))
        else
            try b.sub(power, try b.constU64(1));
        const low = if (case.first)
            try b.binop(case.reader, .u64, mask, x)
        else
            try b.binop(case.reader, .u64, x, mask);
        try b.ret(if (case.again) try b.mul(low, mask) else low);
        var before = try b.finish();
        defer before.deinit(a);
        var changed: ?F = null;
        defer if (changed) |*f| f.deinit(a);
        try lower(a, &before, &changed);
        try t.expectEqual(case.done, changed != null);
        const f = if (changed) |*f| f else continue;
        try ssa.validateFunc(a, f, null);
        try t.expectEqual(null, std.mem.findScalar(ssa.Op, f.insts.items(.op), .sub));
        const m: ssa.Module = .{};
        for ([_]u64{ 0, 1, 0x0123_4567_89ab_cdef, math.maxInt(u64) }) |v| {
            for ([_]u64{ 0, 1, 7, 31, 32, 63 }) |n| {
                var got: [2]u64 = undefined;
                for (&got, [_]*const F{ &before, f }) |*g, func| {
                    var arena = std.heap.ArenaAllocator.init(a);
                    defer arena.deinit();
                    var i = ssa.Interp.init(arena.allocator(), &m, .{});
                    g.* = try (try i.run(func, &.{ .{ .word = v }, .{ .word = n } })).bits();
                }
                try t.expectEqual(got[0], got[1]);
            }
        }
    }
}

test "low-32 demanded high-bit constants are sign-extended while 64-bit demanded constants stay intact" {
    const t = std.testing;
    const a = t.allocator;
    const m: ssa.Module = .{};
    for ([_]bool{ true, false }) |only_low32| {
        var b = try ssa.SsaBuilder.init(a, "low_consts", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const inv = try b.bitXor(x, try b.constU64(0xffff_ffff));
        const ch = try b.bitAnd(inv, y);
        const sum = try b.add(ch, try b.constU64(0x983e_5152));
        const out = if (only_low32) try b.bitAnd(sum, try b.constU64(0xffff_ffff)) else sum;
        try b.ret(out);
        var before = try b.finish();
        defer before.deinit(a);
        var changed: ?F = null;
        defer if (changed) |*f| f.deinit(a);
        try lower(a, &before, &changed);
        try t.expectEqual(only_low32, changed != null);
        const f = if (changed) |*f| f else continue;
        try ssa.validateFunc(a, f, null);
        var saw_all_ones = false;
        var saw_sext_k = false;
        for (f.insts.items(.op), 0..) |op, idx| {
            if (op != .const_u64) continue;
            const v = f.constValueAt(@intCast(idx));
            if (v == math.maxInt(u64)) saw_all_ones = true;
            if (v == 0xffff_ffff_983e_5152) saw_sext_k = true;
        }
        try t.expect(saw_all_ones and saw_sext_k);
        for ([_]u64{ 0, 1, 0x8000_0000, 0xdead_beef_1234_5678, math.maxInt(u64) }) |v| {
            for ([_]u64{ 0, 0x5555_aaaa, 0xfedc_ba98_7654_3210, math.maxInt(u64) }) |w| {
                var got: [2]u64 = undefined;
                for (&got, [_]*const F{ &before, f }) |*g, func| {
                    var arena = std.heap.ArenaAllocator.init(a);
                    defer arena.deinit();
                    var interp = ssa.Interp.init(arena.allocator(), &m, .{});
                    g.* = try (try interp.run(func, &.{ .{ .word = v }, .{ .word = w } })).bits();
                }
                try t.expectEqual(got[0], got[1]);
            }
        }
    }
}
