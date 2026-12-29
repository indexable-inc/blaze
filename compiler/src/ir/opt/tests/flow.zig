//! What the walk with facts decides, and what it must leave.
const std = @import("std");
const ssa = @import("../../ssa/mod.zig");
const flow = @import("../flow.zig");
const pass = @import("../pass.zig");
const Random = std.Random;
const heap = std.heap;
const math = std.math;
const mem = std.mem;
const testing = std.testing;
const enums = std.enums;

test "flow branches on the comparison before widening its truth value" {
    const a = testing.allocator;
    for ([_]ssa.IrType{ .u32, .u64 }) |ty| {
        var b = try ssa.SsaBuilder.init(a, "truth", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const yes = try b.createBlock();
        const no = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        const cond = try b.cmp(.cmp_ult, x, y);
        try b.branch(try b.reinterpret(cond, ty), yes, no);
        b.switchToBlock(yes);
        try b.ret(x);
        b.switchToBlock(no);
        try b.ret(y);
        var f = try b.finish();
        defer f.deinit(a);
        _ = try flow.run(a, &f, a, false);
        try ssa.validateFunc(a, &f, null);
        const branch = f.terminator(entry);
        try testing.expectEqual(ssa.Op.cmp_ult, f.insts.items(.op)[branch.lhs]);
        try testing.expectEqual(yes, branch.rhs);
        try testing.expectEqual(no, branch.aux);
    }
}

test "flow rules out the gap between negative and positive residues of a difference" {
    const a = testing.allocator;
    for ([_]struct { u64, u64, u64, bool }{
        // Truncated to a byte, the interval from -127 to 127 misses only 128.
        .{ 127, 255, 128, true },
        .{ 127, 255, 129, false },
        .{ 127, 255, 127, false },
        .{ 255, 255, 128, false },
        .{ 255, 65535, 32768, true },
        // A single high bit can be set even in -1.
        .{ 1, 8, 8, false },
    }) |case| {
        const limit, const mask, const target, const excluded = case;
        var b = try ssa.SsaBuilder.init(a, "residue", &.{ .u64, .u64 }, .i1);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const max = try b.constU64(limit);
        const distance = try b.sub(try b.bitAnd(x, max), try b.bitAnd(y, max));
        const low = try b.bitAnd(distance, try b.constU64(mask));
        try b.ret(try b.cmp(.cmp_eq, low, try b.constU64(target)));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try flow.run(a, &f, a, false);
        try ssa.validateFunc(a, &f, null);
        const value = f.terminator(0).lhs;
        try testing.expectEqual(excluded, f.insts.items(.op)[value] == .const_u64);
        if (excluded) try testing.expectEqual(0, f.constValueAt(value));
    }
}

test "only a full word overflow comparison can use hardware flags" {
    const a = testing.allocator;
    for ([_]u6{ 7, 15, 31, 63 }) |bit| {
        var b = try ssa.SsaBuilder.init(a, "flags", &.{ .u64, .u64 }, .i1);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const sign = try b.constU64(@as(u64, 1) << bit);
        const sum = try b.add(x, y);
        const both = try b.bitAnd(try b.bitXor(x, sum), try b.bitXor(y, sum));
        const test_ = try b.cmp(.cmp_ule, sign, both);
        try b.ret(test_);
        var f = try b.finish();
        defer f.deinit(a);
        try ssa.validateFunc(a, &f, null);
        const first = f.terminator(0).lhs - 4;
        try testing.expectEqual(@as(?bool, if (bit == 63) true else null), ssa.overflow.group(&f, first, first + 4));
    }
}

test "flow proves signed overflow tests after narrowing a difference" {
    const a = testing.allocator;
    for ([_]u6{ 3, 7, 15, 23, 31, 62 }) |bit| {
        const sign = @as(u64, 1) << bit;
        for ([_]bool{ false, true }) |add| {
            for ([_]enum { fits, overflow, high_bits }{ .fits, .overflow, .high_bits }) |case| {
                // On subtraction an unmasked negative input sets bits above the sign in both XORs.
                if (case == .high_bits and add) continue;
                var b = try ssa.SsaBuilder.init(a, "distance", &.{ .u64, .u64 }, .i1);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const first = try b.param(0);
                const second = try b.param(1);
                const limit = try b.constU64(if (case == .overflow) sign - 1 else sign / 2 - 1);
                const left = try b.bitAnd(first, limit);
                const right = try b.bitAnd(second, limit);
                const distance = try b.sub(left, right);
                const mask = try b.constU64(2 * sign - 1);
                const x = if (case == .high_bits) distance else try b.bitAnd(distance, mask);
                const y = if (add) left else right;
                const result = if (add) try b.add(distance, y) else try b.sub(distance, y);
                const narrowed = try b.bitAnd(result, mask);
                const both = try b.bitAnd(try b.bitXor(x, narrowed), try b.bitXor(y, if (add) narrowed else x));
                try b.ret(try b.cmp(.cmp_ule, try b.constU64(sign), both));
                var f = try b.finish();
                defer f.deinit(a);
                _ = try flow.run(a, &f, a, false);
                try ssa.validateFunc(a, &f, null);
                const value = f.terminator(0).lhs;
                try testing.expectEqual(case == .fits, f.insts.items(.op)[value] == .const_u64);
                if (case == .fits) try testing.expectEqual(0, f.constValueAt(value));
            }
        }
    }
}

test "flow needs the guarded edge to reach a masked induction increment" {
    const a = testing.allocator;
    for ([_]bool{ true, false }) |guarded| {
        var b = try ssa.SsaBuilder.init(a, "masked", &.{}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        try b.writeVar(0, entry, try b.constU64(7));
        try b.jump(head);
        b.switchToBlock(head);
        const raw = try b.readVar(0, head);
        const i = try b.bitAnd(raw, try b.constU64(255));
        // With the false edge back to the loop the mask makes 256 wrap to zero.
        const limit = try b.constU64(if (guarded) 8 else 7);
        try b.branch(try b.cmp(.cmp_ult, i, limit), if (guarded) body else exit, if (guarded) exit else body);
        b.switchToBlock(body);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(i);
        var f = try b.finish();
        defer f.deinit(a);
        _ = try flow.run(a, &f, a, false);
        try ssa.validateFunc(a, &f, null);
        try testing.expectEqual(guarded, mem.findScalar(ssa.Op, f.insts.items(.op), .bit_and) == null);
    }
}

test "flow bounds a sum whose bounds do not fit in any integer" {
    // As many turns as a word can count, and each adds two words: the product is at the end of its type before the
    // start of the sum is added.
    const a = testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "sum", &.{ .u64, .u64, .ptr }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const n = try b.param(0);
    const start = try b.param(1);
    const p = try b.param(2);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, start);
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const sum = try b.readVar(1, head);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
    b.switchToBlock(body);
    try b.writeVar(1, body, try b.add(try b.add(sum, try b.load64(p, 0)), try b.load64(p, 8)));
    try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    b.switchToBlock(exit);
    try b.ret(sum);
    var f = try b.finish();
    defer f.deinit(a);
    _ = try flow.run(a, &f, a, false);
    try ssa.validateFunc(a, &f, null);
    // Nothing is known of the sum, so both additions stay, and the one of the counter.
    try testing.expectEqual(3, mem.countScalar(ssa.Op, f.insts.items(.op), .add));
}

test "flow canonicalizes Range::next loop and proves bounded accumulator overflow dead" {
    const t = testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "range_loop", &.{}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const panic = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const zero = try b.constU64(0);
    const limit = try b.constU64(67108864);
    try b.writeVar(0, entry, zero);
    try b.writeVar(1, entry, zero);
    try b.jump(head);

    b.switchToBlock(head);
    const i_raw = try b.readVar(0, head);
    const sum = try b.readVar(1, head);
    const i = try b.bitAnd(i_raw, try b.constU64(0xffffffff));
    const cond = try b.cmp(.cmp_ult, i, limit);
    const payload = try b.select(.u64, cond, i, zero);
    const next_i = try b.add(i, cond);
    try b.branch(cond, body, exit);

    b.switchToBlock(body);
    const term = try b.bitAnd(payload, try b.constU64(0xffff));
    const next_sum = try b.add(sum, term);
    const ovf = try b.cmp(.cmp_ult, next_sum, sum);
    try b.writeVar(0, body, next_i);
    try b.writeVar(1, body, next_sum);
    try b.branch(ovf, panic, head);

    b.switchToBlock(panic);
    try b.trap();

    b.switchToBlock(exit);
    try b.ret(sum);

    var f = try b.finish();
    defer f.deinit(a);
    try ssa.validateFunc(a, &f, null);
    // Run full optimizeFunc (which runs range + CFG + DCE).
    _ = try @import("../pipeline.zig").optimizeFunc(a, &f);
    try ssa.validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    try t.expect(mem.findScalar(ssa.Op, ops, .select) == null);
    try t.expect(mem.findScalar(ssa.Op, ops, .trap) == null);
}

fn guard(m: *const ssa.Module, args: [5]u64) !u64 {
    var i = ssa.Interp.init(testing.allocator, m, .{});
    const lengths = try i.allocate(16, 8);
    try i.store(.{ .slot = lengths }, 0, 8, .{ .word = args[1] });
    try i.store(.{ .slot = lengths }, 8, 8, .{ .word = 0 });
    var values: [5]ssa.Interp.Value = undefined;
    for (values[0..3], args[0..3]) |*v, word| v.* = .{ .word = word };
    for (values[3..], args[3..]) |*v, at| {
        v.* = .{ .slot = lengths };
        v.slot.off += at * 8;
    }
    return (try i.call(0, &values)).bits();
}

test "random slot programs keep their answers, and most lose the last check" {
    const a = testing.allocator;
    var seed: u64 = 0xb17d_2027;
    var decided: usize = 0;
    for (0..64) |_| {
        seed = seed *% 6364136223846793005 +% 1;
        var b = try ssa.SsaBuilder.init(a, "guards", &.{ .u64, .u64, .u64, .ptr, .ptr }, .i1);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const change = try b.createBlock();
        const read = try b.createBlock();
        const miss = try b.createBlock();
        const i = try b.param(0);
        const place = try b.param(3);
        const alias = try b.param(4);
        const replace = seed & 16 != 0;
        const old = if (replace) try b.load64(place, 0) else try b.param(1);
        const new = try b.param(2);
        const modulo = seed & 1 != 0;
        const condition = if (modulo) try b.cmp(.cmp_ne, old, try b.constU64(0)) else try b.cmp(.cmp_ult, i, old);
        try b.branch(condition, change, miss);
        b.switchToBlock(change);
        const grow = seed & 2 != 0;
        const relation: ssa.Op = if (seed & 4 != 0) .cmp_eq else .cmp_ule;
        try b.branch(try b.cmp(relation, if (grow) old else new, if (grow) new else old), read, miss);
        b.switchToBlock(read);
        if (replace) try b.store64(alias, new, 0);
        const current = if (replace) try b.load64(place, 0) else if (seed & 8 != 0) new else old;
        const slot = if (modulo) try b.urem(i, old) else i;
        try b.ret(try b.cmp(.cmp_ult, slot, current));
        b.switchToBlock(miss);
        try b.ret(try b.constTyped(.i1, 0));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        try m.functions.append(a, try b.finish());
        const f = &m.functions.items[0];
        const inputs = [_]u64{ 0, 1, 2, 3, seed, math.maxInt(u64) };
        var cases: [432]struct { args: [5]u64, result: u64 } = undefined;
        var n: usize = 0;
        for (inputs) |x| {
            for (inputs) |y| {
                for (inputs) |z| {
                    for (0..2) |target| {
                        const args = [5]u64{ x, y, z, 0, target };
                        cases[n] = .{ .args = args, .result = try guard(&m, args) };
                        n += 1;
                    }
                }
            }
        }
        var arena = heap.ArenaAllocator.init(a);
        defer arena.deinit();
        // Two reads of a length are one value first.
        _ = try pass.optimizePass(.release, a, f, arena.allocator(), &.{}, false, null);
        _ = try flow.run(a, f, arena.allocator(), false);
        try ssa.validateFunc(a, f, null);
        for (0..f.blocks.items.len) |at| {
            const end = f.terminator(@intCast(at));
            if (end.op != .ret or f.insts.items(.op)[end.lhs] != .const_u64) continue;
            decided += @intCast(f.constValueAt(end.lhs));
        }
        for (cases) |case| try testing.expectEqual(case.result, try guard(&m, case.args));
    }
    try testing.expect(decided > 8);
}

test "flow lowers a division that rounds down, cancels it against a product, and reads an arm where its condition holds" {
    const t = testing;
    const a = t.allocator;
    // 1. Bounded signed Euclidean division + exact mul/div cancellation.
    {
        var b = try ssa.SsaBuilder.init(a, "euclid", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const raw = try b.param(0);
        // x in [0, 1000] -> y = x * 120 - 6000 in [-6000, 114000]
        const x = try b.bitAnd(raw, try b.constU64(1023));
        const y = try b.sub(try b.mul(x, try b.constU64(120)), try b.constU64(6000));
        const d = try b.constU64(60);
        const q = try b.sdiv(y, d);
        const rem = try b.sub(y, try b.mul(q, d));
        const neg = try b.cmp(.cmp_lt, rem, try b.constU64(0));
        const q_euc = try b.select(.u64, neg, try b.sub(q, try b.constU64(1)), q);
        try b.ret(q_euc);
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("../pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        // Both sdiv and select must be eliminated (y + 6000 = x * 120, / 60 = x * 2, - 100).
        try t.expect(mem.findScalar(ssa.Op, ops, .sdiv) == null);
        try t.expect(mem.findScalar(ssa.Op, ops, .udiv) == null);
        try t.expect(mem.findScalar(ssa.Op, ops, .select) == null);
    }
    // 2. Range-conditioned select arm refinement eliminates redundant low-byte mask.
    {
        var b = try ssa.SsaBuilder.init(a, "sel_bound", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const mp = try b.bitAnd(try b.param(0), try b.constU64(15));
        const lt = try b.cmp(.cmp_ult, mp, try b.constU64(10));
        const month = try b.select(.u64, lt, try b.add(mp, try b.constU64(3)), try b.sub(mp, try b.constU64(9)));
        try b.ret(try b.bitAnd(month, try b.constU64(255)));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try flow.run(a, &f, a, false);
        try ssa.validateFunc(a, &f, null);
        // Only the input mask `& 15` should remain; `& 255` is proven redundant.
        try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, f.insts.items(.op), .bit_and));
    }
}

test "a tag made from a tested pointer asks the test once" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // `match s.get(at) { Some(_) => 1, None => 0 }`: the tag is 0 for a null pointer and 1 for another.
    var b = try ssa.SsaBuilder.init(a, "tag", &.{ .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const some = try b.createBlock();
    const none = try b.createBlock();
    b.switchToBlock(entry);
    const base = try b.know(try b.param(0), .{ .nonzero = true });
    const zero = try b.constU64(0);
    const inside = try b.cmp(.cmp_ult, try b.param(1), try b.param(2));
    const pointer = try b.select(.u64, inside, base, zero);
    const tag = try b.select(.u64, try b.cmp(.cmp_eq, pointer, zero), pointer, try b.constU64(1));
    try b.branch(tag, some, none);
    b.switchToBlock(some);
    try b.ret(pointer);
    b.switchToBlock(none);
    try b.ret(zero);
    var f = try b.finish();
    _ = try @import("../pipeline.zig").optimizeFunc(a, &f);
    try ssa.validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, ops, .cmp_ult) + mem.countScalar(ssa.Op, ops, .cmp_ule));
    try t.expectEqual(null, mem.findScalar(ssa.Op, ops, .cmp_eq));
    try t.expect(mem.countScalar(ssa.Op, ops, .select) + mem.countScalar(ssa.Op, ops, .branch) <= 1);
}

test "`?` after a tested index asks the test once" {
    const t = testing;
    // `Some(self.keys.get(at)?)`: an option of a reference, then a result of it, then whether to go on. Without the
    // word of the front end the pointer may be null, and then there are two questions.
    for ([_]bool{ true, false }) |reference| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "try", &.{ .u64, .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const back = try b.createBlock();
        const on = try b.createBlock();
        b.switchToBlock(entry);
        const at = try b.param(1);
        const len = try b.param(2);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const address = try b.add(try b.param(0), try b.shl(at, try b.constU64(3)));
        const place = if (reference) try b.know(address, .{ .nonzero = true }) else address;
        const got = try b.select(.u64, try b.cmp(.cmp_ult, at, len), place, zero);
        const some = try b.select(.u64, try b.cmp(.cmp_ule, len, at), got, one);
        const kept = try b.select(.u64, some, got, zero);
        const leaves = try b.select(.u64, try b.cmp(.cmp_eq, kept, zero), try b.add(kept, one), zero);
        try b.branch(leaves, back, on);
        b.switchToBlock(back);
        try b.ret(zero);
        b.switchToBlock(on);
        try b.ret(try b.add(kept, one));
        var f = try b.finish();
        _ = try @import("../pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        var tests: usize = 0;
        var choices: usize = 0;
        for (f.insts.items(.op)) |op| {
            tests += @intFromBool(op.isCompare());
            choices += @intFromBool(op == .select or op == .branch);
        }
        if (reference) try t.expectEqual(1, tests);
        try t.expectEqual(@as(usize, if (reference) 1 else 2), choices);
    }
}

test "the address of an element that is there is not tested, and of one past the end it is" {
    const t = testing;
    // `while at <= last { let x = xs.get(at)?; .. }`, where the word of the front end was lost on the way.
    for ([_]enum { slice, pointer, past, size }{ .slice, .pointer, .past, .size }) |case| {
        for ([_]u32{ 1, 8 }) |size| {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var b = try ssa.SsaBuilder.init(a, "next", &.{ .ptr, .u64, .u64 }, .u64);
            const entry = try b.createBlock();
            const inside = try b.createBlock();
            const there = try b.createBlock();
            const none = try b.createBlock();
            b.switchToBlock(entry);
            const xs = try b.param(0);
            if (case != .pointer) {
                b.insts.items(.rhs)[xs] = @bitCast(ssa.Borrow{
                    .input = 0,
                    .alignment = 1,
                    .bytes = if (case == .size) 4 else @intCast(size),
                    .counted = true,
                });
            }
            const len = try b.param(1);
            const at = try b.param(2);
            try b.branch(try b.cmp(if (case == .past) .cmp_ule else .cmp_ult, at, len), inside, none);
            b.switchToBlock(inside);
            const place = try b.gep(xs, at, size);
            try b.branch(try b.cmp(.cmp_ne, place, try b.constU64(0)), there, none);
            b.switchToBlock(there);
            try b.ret(try b.load8(place, 0));
            b.switchToBlock(none);
            try b.ret(try b.constU64(300));
            var f = try b.finish();
            _ = try @import("../pipeline.zig").optimizeFunc(a, &f);
            try ssa.validateFunc(a, &f, null);
            try t.expectEqual(
                @as(usize, if (case == .slice) 1 else 2),
                mem.countScalar(ssa.Op, f.insts.items(.op), .branch),
            );
        }
    }
}

test "a place in a slice and a byte's worth more is a sum that fits" {
    const t = testing;
    // `at.checked_add(n)?`. A pointer and a number that belong to no slice say nothing of the number.
    for ([_]bool{ true, false }) |slice| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "sum", &.{ .ptr, .u64, .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const inside = try b.createBlock();
        const fits = try b.createBlock();
        const none = try b.createBlock();
        b.switchToBlock(entry);
        const xs = try b.param(0);
        if (slice) {
            b.insts.items(.rhs)[xs] = @bitCast(ssa.Borrow{ .input = 0, .alignment = 1, .bytes = 1, .counted = true });
        }
        const len = try b.param(1);
        const at = try b.param(2);
        const more = try b.bitAnd(try b.param(3), try b.constU64(0xff));
        try b.branch(try b.cmp(.cmp_ult, at, len), inside, none);
        b.switchToBlock(inside);
        const end = try b.add(at, more);
        try b.branch(try b.cmp(.cmp_ult, end, at), none, fits);
        b.switchToBlock(fits);
        try b.ret(try b.add(end, try b.load8(xs, 0)));
        b.switchToBlock(none);
        try b.ret(try b.constU64(300));
        var f = try b.finish();
        _ = try @import("../pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(@as(usize, if (slice) 1 else 2), mem.countScalar(ssa.Op, f.insts.items(.op), .branch));
    }
}

test "a tested index compared with a constant option asks for the index and the byte" {
    const t = testing;
    // `bytes.get(at) == Some(&b'-')`: both sides are references or null, and the right one lies in a constant.
    // Where nobody says that the word stays as it is, it has to be read.
    for ([_]bool{ true, false }) |fixed| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: ssa.Module = .{};
        const byte = try m.addRodata(a, "-");
        const slot = try m.addGlobal(a, &@as([8]u8, @splat(0)), 8);
        if (fixed) try m.fix(a, slot, 8);
        try m.addDataPointer(a, .{ .at = slot, .target = .{ .rodata = byte }, .len = 1, .object = byte });
        var b = try ssa.SsaBuilder.init(a, "minus", &.{ .ptr, .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const both = try b.createBlock();
        const same = try b.createBlock();
        const other = try b.createBlock();
        b.switchToBlock(entry);
        const at = try b.param(1);
        const zero = try b.constU64(0);
        const place = try b.know(try b.reinterpret(try b.gep(try b.param(0), at, 1), .u64), .{ .nonzero = true });
        const got = try b.select(.u64, try b.cmp(.cmp_ult, at, try b.param(2)), place, zero);
        const wanted = try b.load64(try b.globalAddr(slot), 0);
        try b.branch(try b.cmp(.cmp_ne, got, zero), left, right);
        b.switchToBlock(left);
        try b.branch(try b.cmp(.cmp_ne, wanted, zero), both, other);
        b.switchToBlock(right);
        try b.branch(try b.cmp(.cmp_ne, wanted, zero), other, same);
        b.switchToBlock(both);
        try b.ret(try b.reinterpret(try b.cmp(.cmp_eq, try b.load8(got, 0), try b.load8(wanted, 0)), .u64));
        b.switchToBlock(same);
        try b.ret(try b.constU64(1));
        b.switchToBlock(other);
        try b.ret(zero);
        _ = try m.addFunction(a, try b.finish());
        _ = try @import("../../opt.zig").optimizeModule(a, &m);
        try ssa.validateModule(a, &m);
        const ops = m.functions.items[0].insts.items(.op);
        try t.expectEqual(@as(usize, if (fixed) 0 else 1), mem.countScalar(ssa.Op, ops, .load64));
        if (!fixed) continue;
        try t.expectEqual(1, mem.countScalar(ssa.Op, ops, .load8));
        var tests: usize = 0;
        for (ops) |op| tests += @intFromBool(op.isCompare());
        try t.expectEqual(2, tests);
        try t.expect(mem.countScalar(ssa.Op, ops, .branch) <= 1);
    }
}

test "the question which of two constants was chosen is the condition, whatever word that is" {
    const t = testing;
    for ([_]ssa.Op{ .cmp_eq, .cmp_ne }) |op| {
        for ([_]u64{ 3, 7 }) |asked| {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var b = try ssa.SsaBuilder.init(a, "which", &.{.u64}, .u64);
            b.switchToBlock(try b.createBlock());
            const one = try b.select(.u64, try b.param(0), try b.constU64(3), try b.constU64(7));
            try b.ret(try b.cmp(op, one, try b.constU64(asked)));
            var f = try b.finish();
            _ = try flow.run(a, &f, a, false);
            try ssa.validateFunc(a, &f, null);
            var asks = false;
            for (0..f.insts.len) |i| {
                const x = f.insts.get(i);
                asks = asks or x.op.isCompare() and f.insts.items(.op)[x.lhs] == .select;
            }
            try t.expect(!asks);
            var m: ssa.Module = .{};
            _ = try m.addFunction(a, f);
            for ([_]u64{ 0, 1, 2, 1 << 63 }) |word| {
                var i = ssa.Interp.init(a, &m, .{});
                const same = (word != 0) == (asked == 3);
                try t.expectEqual(@intFromBool(same == (op == .cmp_eq)), (try i.call(0, &.{.{ .word = word }})).bits());
            }
        }
    }
}

test "a pointer that is its own answer is not selected again, and one of two that may differ is" {
    const t = testing;
    // `NonNull::new(p).ok_or(..)?`: `p != 0 ? p : 0`, whichever way it is asked.
    for (0..4) |form| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "again", &.{ .ptr, .u64 }, .ptr);
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const zero = try b.constU64(0);
        const none = try b.reinterpret(zero, .ptr);
        const word = try b.reinterpret(p, .u64);
        const c = switch (form) {
            0 => try b.cmp(.cmp_ne, word, zero),
            1 => try b.cmp(.cmp_eq, try b.cmp(.cmp_eq, word, zero), zero),
            2 => try b.cmp(.cmp_eq, word, zero),
            // Null here does not follow from the condition.
            else => try b.cmp(.cmp_ne, word, try b.param(1)),
        };
        try b.ret(if (form == 2) try b.select(.ptr, c, none, p) else try b.select(.ptr, c, p, none));
        var f = try b.finish();
        _ = try @import("../pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(@as(usize, @intFromBool(form == 3)), mem.countScalar(ssa.Op, f.insts.items(.op), .select));
    }
}

test "a sum of tested bytes cannot overflow in a loop that ends when its counter is the length" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // `s.iter().filter(..).count()`. A step of two may overflow, and so may a loop that nobody entered with a length.
    for ([_]struct { step: u64, guarded: bool, ahead: bool }{
        .{ .step = 1, .guarded = true, .ahead = true },
        .{ .step = 1, .guarded = true, .ahead = false },
        .{ .step = 2, .guarded = true, .ahead = true },
        .{ .step = 1, .guarded = false, .ahead = true },
    }) |case| {
        var b = try ssa.SsaBuilder.init(a, "count", &.{ .ptr, .u64 }, .u64);
        const entry = try b.createBlock();
        const start = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const more = try b.createBlock();
        const fault = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const base = try b.param(0);
        const len = try b.param(1);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        try b.writeVar(0, entry, zero);
        try b.writeVar(1, entry, zero);
        if (case.guarded) {
            try b.branch(try b.cmp(.cmp_eq, try b.gep(base, len, 1), base), exit, start);
        } else {
            try b.jump(start);
        }
        b.switchToBlock(start);
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const n = try b.readVar(1, head);
        if (case.ahead) try b.jump(body) else try b.branch(try b.cmp(.cmp_eq, i, len), exit, body);
        b.switchToBlock(body);
        const hit = try b.cmp(.cmp_eq, try b.load8(try b.gep(base, i, 1), 0), try b.constU64(10));
        const sum = try b.add(n, if (case.step == 1) hit else try b.shl(hit, one));
        const up = try b.add(i, one);
        try b.writeVar(0, body, up);
        try b.writeVar(1, body, sum);
        try b.branch(try b.cmp(.cmp_ult, sum, n), fault, more);
        b.switchToBlock(more);
        if (case.ahead) try b.branch(try b.cmp(.cmp_eq, up, len), exit, head) else try b.jump(head);
        b.switchToBlock(fault);
        try b.trap();
        b.switchToBlock(exit);
        try b.ret(try b.readVar(1, exit));
        var f = try b.finish();
        _ = try flow.run(a, &f, a, false);
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(case.step == 2 or !case.guarded, mem.findScalar(ssa.Op, f.insts.items(.op), .trap) != null);
    }
}

test "the arms of a match test the length once and load the element once" {
    const t = testing;
    // `match s { [b'"', ..] => 0, [b'\\\\', ..] => 1, [b':', ..] => 2, _ => 3 }`, one arm after the other. In the
    // others the second arm asks for two elements, or a call between the arms may write the bytes.
    for ([_]enum { same, longer, written }{
        .same,
        .longer,
        .written,
    }, [_]usize{ 1, 2, 3 }, [_]usize{ 1, 1, 3 }) |kind, lengths, loads| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "arms", &.{ .ptr, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        const bytes = try b.param(0);
        const len = try b.param(1);
        for ("\"\\:", 0..) |c, arm| {
            const element = try b.createBlock();
            const taken = try b.createBlock();
            const next = try b.createBlock();
            const least = try b.constU64(if (kind == .longer and arm == 1) 2 else 1);
            try b.branch(try b.cmp(.cmp_ule, least, len), element, next);
            b.switchToBlock(element);
            try b.branch(try b.cmp(.cmp_eq, try b.load8(bytes, 0), try b.constU64(c)), taken, next);
            b.switchToBlock(taken);
            try b.ret(try b.constU64(arm));
            b.switchToBlock(next);
            if (kind == .written) _ = try b.call(0, .u64, &.{bytes});
        }
        try b.ret(try b.constU64(3));
        var f = try b.finish();
        _ = try @import("../pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        // The branches that ask how long it is. Its number is another one than while building.
        const length = for (0..f.insts.len) |i| {
            if (f.insts.items(.op)[i] == .param and f.insts.items(.aux)[i] == 1) break i;
        } else return error.TestUnexpectedResult;
        var tests: usize = 0;
        for (0..f.insts.len) |i| {
            if (f.insts.items(.op)[i] != .branch) continue;
            const asked = f.insts.items(.lhs)[i];
            const x = f.insts.get(asked);
            if (asked == length or x.op.isCompare() and (x.lhs == length or x.rhs == length)) tests += 1;
        }
        try t.expectEqual(loads, mem.countScalar(ssa.Op, f.insts.items(.op), .load8));
        // A call is not copied, so whoever comes past it asks again.
        try t.expectEqual(lengths, tests);
    }
}

test "a place in what is left of a slice lies in the slice, and nothing asks" {
    const t = testing;
    for ([_]u64{ 15, 16, 17 }) |most| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "position", &.{ .ptr, .u64 }, .u64);
        var blocks: [9]ssa.BlockId = undefined;
        for (&blocks) |*x| x.* = try b.createBlock();
        const entry, const top, const body, const found, const next, const sum, const place, const none, const wrong = blocks;
        b.switchToBlock(entry);
        const p = try b.param(0);
        // No slice is longer than half of memory.
        const len = try b.lsr(try b.param(1), try b.constU64(1));
        const step = try b.constU64(16);
        try b.writeVar(0, entry, len);
        try b.jump(top);
        // while 16 <= rest { if let Some(lane) = find(..) { return Some(len - rest + lane) } rest -= 16 }
        b.switchToBlock(top);
        const rest = try b.readVar(0, top);
        try b.branch(try b.cmp(.cmp_ule, step, rest), body, none);
        b.switchToBlock(body);
        const byte = try b.load8(p, 0);
        try b.branch(byte, found, next);
        b.switchToBlock(next);
        try b.writeVar(0, next, try b.sub(rest, step));
        try b.jump(top);
        b.switchToBlock(found);
        const lane = try b.urem(byte, try b.constU64(most + 1));
        const before = try b.sub(len, rest);
        try b.branch(try b.cmp(.cmp_ult, len, rest), wrong, sum);
        b.switchToBlock(sum);
        const at = try b.add(before, lane);
        try b.branch(try b.cmp(.cmp_ult, at, lane), wrong, place);
        b.switchToBlock(place);
        const fine = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ule, at, len), fine, wrong);
        b.switchToBlock(fine);
        try b.ret(at);
        b.switchToBlock(none);
        try b.ret(try b.constU64(7));
        b.switchToBlock(wrong);
        try b.ret(try b.constU64(9));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        _ = try @import("../pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        // The end of the loop and whether the byte is there. One place more is behind the end.
        try t.expectEqual(@as(usize, if (most <= 16) 2 else 3), mem.countScalar(ssa.Op, f.insts.items(.op), .branch));
    }
}

/// A saturating operation, and now and then one that takes the wrong arm.
fn arms(b: *ssa.SsaBuilder, r: Random, wraps: ssa.ValueId, end: u64, inside: ssa.ValueId) !ssa.ValueId {
    const stop = try b.constU64(end);
    return if (r.uintLessThan(u8, 4) == 0) b.select(.u64, wraps, inside, stop) else b.select(.u64, wraps, stop, inside);
}

/// A chain of checks as those of a buffer: what is left of one length without another, sums of lengths, and both as
/// saturating operations give them. Each check that fails returns its own number.
fn checks(a: mem.Allocator, r: Random) !ssa.Module {
    var b = try ssa.SsaBuilder.init(a, "checks", &.{ .u64, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    var words: [32]ssa.ValueId = undefined;
    var len: usize = 0;
    for (0..4) |i| {
        // The last two are small, so that a sum of them has two ends that differ.
        words[len] = try b.param(@intCast(i));
        if (i > 1) words[len] = try b.add(try b.bitAnd(words[len], try b.constU64(7)), try b.constU64(3));
        len += 1;
    }
    var tests: u64 = 0;
    for (0..18) |_| {
        const x = words[r.uintLessThan(usize, len)];
        const y = if (r.uintLessThan(u8, 4) == 0)
            try b.constU64(r.uintAtMost(u64, 17))
        else
            words[r.uintLessThan(usize, len)];
        words[len] = switch (r.uintLessThan(u8, 8)) {
            0 => try b.sub(x, y),
            1 => try b.add(x, y),
            2 => blk: {
                const sum = try b.add(x, y);
                break :blk try arms(&b, r, try b.cmp(.cmp_ult, sum, x), math.maxInt(u64), sum);
            },
            3 => blk: {
                const left = try b.sub(x, y);
                break :blk try arms(&b, r, try b.cmp(.cmp_ult, x, y), 0, left);
            },
            else => {
                const on = try b.createBlock();
                const out = try b.createBlock();
                const c = try b.cmp(if (r.boolean()) .cmp_ult else .cmp_ule, x, y);
                if (r.boolean()) try b.branch(c, on, out) else try b.branch(c, out, on);
                b.switchToBlock(out);
                tests += 1;
                try b.ret(try b.constU64(tests));
                b.switchToBlock(on);
                continue;
            },
        };
        len += 1;
    }
    try b.ret(words[len - 1]);
    var m: ssa.Module = .{};
    _ = try m.addFunction(a, try b.finish());
    return m;
}

test "checks of lengths that earlier ones decide are gone, and the others give what they gave" {
    const a = testing.allocator;
    var random = Random.DefaultPrng.init(0x1e57);
    const r = random.random();
    const near = [_]u64{
        0,                    1,                2,       15,
        16,                   17,               18,      40,
        1 << 62,              math.maxInt(i64), 1 << 63, math.maxInt(u64) - 16,
        math.maxInt(u64) - 1, math.maxInt(u64),
    };
    var arena = heap.ArenaAllocator.init(heap.smp_allocator);
    defer arena.deinit();
    var gone: usize = 0;
    for (0..2500) |_| {
        const seed = r.int(u64);
        var both: [2]ssa.Module = undefined;
        for (&both) |*m| {
            var same = Random.DefaultPrng.init(seed);
            m.* = try checks(a, same.random());
        }
        defer for (&both) |*m| m.deinit(a);
        const f = &both[1].functions.items[0];
        const before = mem.countScalar(ssa.Op, f.insts.items(.op), .branch);
        for (0..4) |_| if (!try flow.run(a, f, a, true)) break;
        try ssa.validateFunc(a, f, null);
        gone += before - mem.countScalar(ssa.Op, f.insts.items(.op), .branch);
        for (0..40) |_| {
            var args: [4]u64 = undefined;
            for (&args) |*x| x.* = near[r.uintLessThan(usize, near.len)] +% r.uintAtMost(u64, 3);
            var got: [2]u64 = undefined;
            for (&got, &both) |*g, *m| {
                defer _ = arena.reset(.retain_capacity);
                var i = ssa.Interp.init(arena.allocator(), m, .{});
                var values: [4]ssa.Interp.Value = undefined;
                for (&values, args) |*v, x| v.* = .{ .word = x };
                g.* = try (try i.call(0, &values)).bits();
            }
            try testing.expectEqual(got[0], got[1]);
        }
    }
    try testing.expect(gone > 1000);
}

test "what is left of a buffer decides the checks of a copy into it" {
    const a = testing.allocator;
    // The second asks for one more than the first has shown.
    for ([_]u64{ 0, 1 }) |more| {
        var b = try ssa.SsaBuilder.init(a, "room", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const capacity = try b.param(0);
        const len = try b.param(1);
        const n = try b.param(2);
        const no = try b.createBlock();
        const sum = try b.add(n, try b.constU64(16));
        const wanted = try b.select(.u64, try b.cmp(.cmp_ult, sum, n), try b.constU64(math.maxInt(u64)), sum);
        const left = try b.sub(capacity, len);
        for ([_]ssa.ValueId{ try b.cmp(.cmp_ult, capacity, len), try b.cmp(.cmp_ult, left, wanted) }) |bad| {
            const on = try b.createBlock();
            try b.branch(bad, no, on);
            b.switchToBlock(on);
        }
        // Neither the sum nor what it is compared with was asked before.
        const last = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ult, capacity, try b.add(len, n)), no, last);
        b.switchToBlock(last);
        const end = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ult, left, try b.add(n, try b.constU64(17 * more))), no, end);
        b.switchToBlock(end);
        try b.ret(try b.add(len, n));
        b.switchToBlock(no);
        try b.ret(try b.constU64(0));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        for (0..4) |_| if (!try flow.run(a, &f, a, false)) break;
        try ssa.validateFunc(a, &f, null);
        try testing.expectEqual(2 + more, mem.countScalar(ssa.Op, f.insts.items(.op), .branch));
    }
}

test "a loop that takes chunks while there are any knows how many bytes it has taken" {
    const a = testing.allocator;
    // A chunk of 17 may be more than is left, and lane 31 may lie past the chunk.
    for ([_][2]u64{ .{ 16, 15 }, .{ 17, 15 }, .{ 16, 31 } }) |case| {
        const step, const most = case;
        var b = try ssa.SsaBuilder.init(a, "chunks", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const next = try b.createBlock();
        const found = try b.createBlock();
        const inside = try b.createBlock();
        const good = try b.createBlock();
        const none = try b.createBlock();
        const bad = try b.createBlock();
        b.switchToBlock(entry);
        const len = try b.param(0);
        const word = try b.param(1);
        const sixteen = try b.constU64(16);
        try b.declareVar(0, .u64);
        // The guard asks another copy than the one that the loop takes.
        try b.writeVar(0, entry, try b.know(len, .{}));
        try b.branch(try b.cmp(.cmp_ule, sixteen, try b.know(len, .{})), head, none);
        b.switchToBlock(head);
        const rest = try b.readVar(0, head);
        const lane = try b.bitAnd(
            try b.lsr(word, try b.binop(.bit_and, .u64, rest, try b.constU64(48))),
            try b.constU64(most),
        );
        try b.branch(
            try b.cmp(.cmp_ult, try b.lsr(word, try b.constU64(8)), try b.binop(.shl, .u64, rest, try b.constU64(2))),
            found,
            next,
        );
        b.switchToBlock(next);
        const fewer = try b.sub(rest, try b.constU64(step));
        try b.writeVar(0, next, try b.know(fewer, .{}));
        try b.branch(try b.cmp(.cmp_ule, sixteen, try b.know(fewer, .{})), head, none);
        b.switchToBlock(found);
        try b.branch(try b.cmp(.cmp_ult, len, rest), bad, inside);
        b.switchToBlock(inside);
        const at = try b.add(lane, try b.sub(len, rest));
        try b.branch(try b.cmp(.cmp_ule, at, len), good, bad);
        b.switchToBlock(good);
        try b.ret(at);
        b.switchToBlock(none);
        try b.ret(len);
        b.switchToBlock(bad);
        try b.ret(try b.constU64(math.maxInt(u64)));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        _ = try m.addFunction(a, try b.finish());
        const f = &m.functions.items[0];
        var arena = heap.ArenaAllocator.init(a);
        defer arena.deinit();
        var answers: [2][400]u64 = undefined;
        for (&answers, 0..) |*got, round| {
            if (round == 1) {
                for (0..4) |_| if (!try flow.run(a, f, a, false)) break;
                try ssa.validateFunc(a, f, null);
            }
            for (got, 0..) |*g, i| {
                defer _ = arena.reset(.retain_capacity);
                var run = ssa.Interp.init(arena.allocator(), &m, .{});
                g.* = try (try run.call(0, &.{ .{ .word = i / 5 }, .{ .word = i * 37 } })).bits();
            }
        }
        try testing.expectEqualSlices(u64, &answers[0], &answers[1]);
        errdefer std.debug.print("step {d}, lanes to {d}\n", .{ step, most });
        const gone: usize = if (step == 17 or most == 31) 1 else 2;
        try testing.expectEqual(5 - gone, mem.countScalar(ssa.Op, f.insts.items(.op), .branch));
    }
}

test "a tag that was compared with a word is not compared with it again where two ways meet" {
    const a = testing.allocator;
    // The third asks for a word that only one of the ways has ruled out.
    for ([_]u64{ 2, 2, 3 }, 0..) |last, form| {
        var b = try ssa.SsaBuilder.init(a, "tags", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const first = try b.createBlock();
        const second = try b.createBlock();
        const join = try b.createBlock();
        const yes = try b.createBlock();
        const no = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        const two = try b.constU64(2);
        try b.declareVar(0, .u64);
        try b.branch(try b.param(2), first, second);
        b.switchToBlock(first);
        try b.writeVar(0, first, try b.know(x, .{}));
        try b.branch(try b.cmp(.cmp_eq, x, two), done, join);
        b.switchToBlock(second);
        try b.writeVar(0, second, y);
        // The way of a comparison that is false, and of its opposite that is true.
        if (form == 0) {
            try b.branch(try b.cmp(.cmp_eq, y, two), done, join);
        } else {
            try b.branch(try b.cmp(.cmp_ne, y, two), join, done);
        }
        b.switchToBlock(join);
        const tag = try b.readVar(0, join);
        try b.branch(try b.cmp(.cmp_eq, tag, try b.constU64(last)), yes, no);
        b.switchToBlock(yes);
        try b.ret(try b.constU64(100));
        b.switchToBlock(no);
        try b.ret(try b.add(tag, tag));
        b.switchToBlock(done);
        try b.ret(try b.constU64(200));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        _ = try m.addFunction(a, try b.finish());
        const f = &m.functions.items[0];
        for (0..4) |_| if (!try flow.run(a, f, a, false)) break;
        try ssa.validateFunc(a, f, null);
        const branches = mem.countScalar(ssa.Op, f.insts.items(.op), .branch);
        if (last == 2) try testing.expectEqual(3, branches) else try testing.expect(branches > 3);
        var arena = heap.ArenaAllocator.init(a);
        defer arena.deinit();
        for (0..50) |i| {
            const args = [_]u64{ i % 5, i / 5 % 5, i / 25 };
            const word = if (args[2] != 0) args[0] else args[1];
            var run = ssa.Interp.init(arena.allocator(), &m, .{});
            const got = try (try run.call(
                0,
                &.{ .{ .word = args[0] }, .{ .word = args[1] }, .{ .word = args[2] } },
            )).bits();
            try testing.expectEqual(if (word == 2) 200 else if (word == last) 100 else word * 2, got);
        }
    }
}

test "the distance from a word says between which ends the word is" {
    const t = testing;
    // `x - from <= most`, or `x + -from`, then `x < limit`. Around the end of the words nothing follows.
    const Case = struct { from: u64, most: u64, limit: u64, decided: bool };
    for ([_]Case{
        .{ .from = 48, .most = 9, .limit = 58, .decided = true },
        .{ .from = 48, .most = 9, .limit = 57, .decided = false },
        .{ .from = math.maxInt(u64) - 3, .most = 9, .limit = 58, .decided = false },
    }) |c| {
        for ([_]bool{ false, true }) |sum| {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var b = try ssa.SsaBuilder.init(a, "near", &.{.u64}, .u64);
            b.switchToBlock(try b.createBlock());
            const x = try b.param(0);
            const near = try b.createBlock();
            const small = try b.createBlock();
            const other = try b.createBlock();
            const distance = if (sum)
                try b.add(x, try b.constU64(0 -% c.from))
            else
                try b.sub(x, try b.constU64(c.from));
            try b.branch(try b.cmp(.cmp_ule, distance, try b.constU64(c.most)), near, other);
            b.switchToBlock(near);
            try b.branch(try b.cmp(.cmp_ult, x, try b.constU64(c.limit)), small, other);
            b.switchToBlock(small);
            try b.ret(try b.constU64(1));
            b.switchToBlock(other);
            try b.ret(try b.constU64(0));
            var f = try b.finish();
            _ = try flow.run(a, &f, a, false);
            try ssa.validateFunc(a, &f, null);
            try t.expectEqual(
                @as(usize, if (c.decided) 1 else 2),
                mem.countScalar(ssa.Op, f.insts.items(.op), .branch),
            );
        }
    }
}

test "the largest of 16 bytes is a byte, and nothing clears what stands above it" {
    const t = testing;
    for ([_]ssa.VectorOp{ .max, .min, .vmask_u8x16, .vpopcnt128 }, [_]u64{ 0xff, 0xff, 0xffff, 0xff }) |op, least| {
        for ([_]u64{ least, least >> 1 }) |mask| {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var b = try ssa.SsaBuilder.init(a, "largest", &.{.ptr}, .u64);
            b.switchToBlock(try b.createBlock());
            const v = try b.load128(.u8x16, try b.param(0), 0);
            try b.ret(try b.bitAnd(try b.v128(op, v, ssa.NONE), try b.constU64(mask)));
            var f = try b.finish();
            _ = try flow.run(a, &f, a, false);
            try ssa.validateFunc(a, &f, null);
            try t.expectEqual(
                @as(usize, if (mask == least) 0 else 1),
                mem.countScalar(ssa.Op, f.insts.items(.op), .bit_and),
            );
        }
    }
}

test "a sum that is not one of its two values says that the other one is not zero" {
    const t = testing;
    const a = t.allocator;
    // Which of the two the sum is compared with, and which one is then compared with zero.
    for (0..2) |compared| {
        for (0..2) |asked| {
            var b = try ssa.SsaBuilder.init(a, "other", &.{ .u64, .u64 }, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const differs = try b.createBlock();
            const same = try b.createBlock();
            const parts = [2]ssa.ValueId{ try b.param(0), try b.param(1) };
            const sum = try b.add(parts[0], parts[1]);
            try b.branch(try b.cmp(.cmp_ne, sum, parts[compared]), differs, same);
            b.switchToBlock(differs);
            try b.ret(try b.cmp(.cmp_ne, parts[asked], try b.constU64(0)));
            b.switchToBlock(same);
            try b.ret(try b.constU64(2));
            var f = try b.finish();
            defer f.deinit(a);
            _ = try flow.run(a, &f, a, false);
            try ssa.validateFunc(a, &f, null);
            var compares: usize = 0;
            for (f.insts.items(.op)) |op| compares += @intFromBool(op.isCompare());
            try t.expectEqual(@as(usize, if (asked == compared) 2 else 1), compares);
        }
    }
}

test "checked add and min bounds eliminate slice checks while wrapping add keeps them" {
    const t = testing;
    for ([_]enum { checked_const, checked_var, unchecked_wrap }{
        .checked_const,
        .checked_var,
        .unchecked_wrap,
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "checked_slice", &.{ .u64, .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const no_wrap = try b.createBlock();
        const in_len = try b.createBlock();
        const has_k = try b.createBlock();
        const ok1 = try b.createBlock();
        const ok2 = try b.createBlock();
        const trap_blk = try b.createBlock();
        const miss = try b.createBlock();
        b.switchToBlock(entry);
        const pos = try b.param(0);
        // Slice length is at most `maxInt(i64)`.
        const len = try b.lsr(try b.param(1), try b.constU64(1));
        const k = if (case == .checked_var) try b.param(2) else try b.constU64(4);
        const end = try b.add(pos, k);
        if (case == .unchecked_wrap) {
            try b.jump(no_wrap);
        } else {
            try b.branch(try b.cmp(.cmp_ult, end, pos), miss, no_wrap);
        }
        b.switchToBlock(no_wrap);
        try b.branch(try b.cmp(.cmp_ule, end, len), in_len, miss);
        b.switchToBlock(in_len);
        if (case == .checked_var) {
            try b.branch(try b.cmp(.cmp_ult, k, try b.constU64(2)), miss, has_k);
        } else {
            try b.jump(has_k);
        }
        b.switchToBlock(has_k);
        try b.branch(try b.cmp(.cmp_ult, pos, len), ok1, trap_blk);
        b.switchToBlock(ok1);
        const pos1 = try b.add(pos, try b.constU64(1));
        try b.branch(try b.cmp(.cmp_ult, pos1, len), ok2, trap_blk);
        b.switchToBlock(ok2);
        try b.ret(pos1);
        b.switchToBlock(trap_blk);
        try b.trap();
        b.switchToBlock(miss);
        try b.ret(try b.constU64(0));
        var f = try b.finish();
        _ = try @import("../pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const has_trap = mem.findScalar(ssa.Op, f.insts.items(.op), .trap) != null;
        try t.expectEqual(case == .unchecked_wrap, has_trap);
    }
}

test "strided offset-guarded loop through min eliminates overflow and bounds checks only when bounded" {
    const t = testing;
    // `slice_bound`: `limit = min(n, len)` with `len <= maxInt(i64)` proves `i + 4` cannot wrap and `i + 3 < len`.
    // `full_bound`: `limit` may be `u64::MAX`, so `i + 4` CAN wrap and its overflow trap must remain.
    for ([_]bool{ true, false }) |slice_bound| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "strided", &.{ .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const check_len = try b.createBlock();
        const body = try b.createBlock();
        const ok1 = try b.createBlock();
        const ok2 = try b.createBlock();
        const panic_blk = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const raw_len = try b.param(0);
        const len = if (slice_bound) try b.lsr(raw_len, try b.constU64(1)) else raw_len;
        const n = try b.param(1);
        const limit = try b.select(.u64, try b.cmp(.cmp_ult, n, len), n, len);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        const next = try b.add(i, try b.constU64(4));
        try b.branch(try b.cmp(.cmp_ult, next, i), panic_blk, check_len);
        b.switchToBlock(check_len);
        try b.branch(try b.cmp(.cmp_ule, next, limit), body, exit);
        b.switchToBlock(body);
        try b.branch(try b.cmp(.cmp_ult, i, len), ok1, panic_blk);
        b.switchToBlock(ok1);
        const idx3 = try b.add(i, try b.constU64(3));
        try b.branch(try b.cmp(.cmp_ult, idx3, len), ok2, panic_blk);
        b.switchToBlock(ok2);
        try b.writeVar(0, ok2, next);
        try b.writeVar(1, ok2, try b.add(acc, idx3));
        try b.jump(head);
        b.switchToBlock(panic_blk);
        try b.trap();
        b.switchToBlock(exit);
        try b.ret(acc);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        for (0..4) |_| if (!try flow.run(a, &f, a, false)) break;
        try ssa.validateFunc(a, &f, null);
        const has_trap = mem.findScalar(ssa.Op, f.insts.items(.op), .trap) != null;
        try t.expectEqual(!slice_bound, has_trap);
    }
}

test "remaining-space guarded refill loop proves pos <= len unless base or step is invalid" {
    const t = testing;
    const Case = enum { valid, bad_base, bad_step };
    for (enums.values(Case)) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "refill", &.{ .u64, .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const try_refill = try b.createBlock();
        const check_rem = try b.createBlock();
        const refill = try b.createBlock();
        const join = try b.createBlock();
        const panic_blk = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const len = try b.lsr(try b.param(0), try b.constU64(1));
        const flag = try b.param(1);
        const start = if (case == .bad_base) try b.param(2) else try b.constU64(0);
        try b.writeVar(0, entry, start);
        try b.writeVar(1, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const pos = try b.readVar(0, head);
        const n = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, n, flag), try_refill, join);
        b.switchToBlock(try_refill);
        const rem = try b.sub(len, pos);
        try b.branch(try b.cmp(.cmp_ult, len, pos), panic_blk, check_rem);
        b.switchToBlock(check_rem);
        try b.branch(try b.cmp(.cmp_ult, rem, try b.constU64(4)), exit, refill);
        b.switchToBlock(refill);
        const step: u64 = if (case == .bad_step) 5 else 4;
        try b.writeVar(0, refill, try b.add(pos, try b.constU64(step)));
        try b.jump(join);
        b.switchToBlock(join);
        const next_pos = try b.readVar(0, join);
        try b.writeVar(0, join, next_pos);
        try b.writeVar(1, join, try b.add(n, try b.constU64(1)));
        try b.branch(try b.cmp(.cmp_ult, n, try b.constU64(10)), head, exit);
        b.switchToBlock(panic_blk);
        try b.trap();
        b.switchToBlock(exit);
        try b.ret(pos);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        for (0..4) |_| if (!try flow.run(a, &f, a, false)) break;
        try ssa.validateFunc(a, &f, null);
        const has_trap = mem.findScalar(ssa.Op, f.insts.items(.op), .trap) != null;
        try t.expectEqual(case != .valid, has_trap);
    }
}

test "downward strided loop proves rem <= len and index bounds unless step exceeds guard" {
    const t = testing;
    for ([_]u64{ 4, 5 }) |step| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "countdown", &.{.u64}, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const ok1 = try b.createBlock();
        const ok2 = try b.createBlock();
        const panic_blk = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const len = try b.lsr(try b.param(0), try b.constU64(1));
        try b.writeVar(0, entry, len);
        try b.writeVar(1, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const rem = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, rem, try b.constU64(4)), exit, body);
        b.switchToBlock(body);
        const i = try b.sub(len, rem);
        try b.branch(try b.cmp(.cmp_ult, len, rem), panic_blk, ok1);
        b.switchToBlock(ok1);
        const idx3 = try b.add(i, try b.constU64(3));
        try b.branch(try b.cmp(.cmp_ult, idx3, len), ok2, panic_blk);
        b.switchToBlock(ok2);
        try b.writeVar(0, ok2, try b.sub(rem, try b.constU64(step)));
        try b.writeVar(1, ok2, try b.add(acc, idx3));
        try b.jump(head);
        b.switchToBlock(panic_blk);
        try b.trap();
        b.switchToBlock(exit);
        try b.ret(acc);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        for (0..4) |_| if (!try flow.run(a, &f, a, false)) break;
        try ssa.validateFunc(a, &f, null);
        const has_trap = mem.findScalar(ssa.Op, f.insts.items(.op), .trap) != null;
        try t.expectEqual(step == 5, has_trap);
    }
}

test "adds_c, subs_b, transitive signed orders, and lsr equality narrow ranges soundly" {
    const t = testing;
    // 1. `subs_b` false edge proves `b <= a`; `lsr(x, 5) == 0` proves `x < 32`.
    {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "subs_lsr", &.{ .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const ok_sub = try b.createBlock();
        const ok_shift = try b.createBlock();
        const out = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        try b.branch(try b.subsB(x, y), out, ok_sub);
        b.switchToBlock(ok_sub);
        const sh = try b.lsr(y, try b.constU64(5));
        try b.branch(try b.cmp(.cmp_eq, sh, try b.constU64(0)), ok_shift, out);
        b.switchToBlock(ok_shift);
        const c1 = try b.cmp(.cmp_ule, y, x);
        const c2 = try b.cmp(.cmp_ult, y, try b.constU64(32));
        try b.ret(try b.bitAnd(try b.reinterpret(c1, .u64), try b.reinterpret(c2, .u64)));
        b.switchToBlock(out);
        try b.ret(try b.constU64(0));
        var f = try b.finish();
        for (0..3) |_| if (!try flow.run(a, &f, a, false)) break;
        try ssa.validateFunc(a, &f, null);
        const ret_val = f.terminator(ok_shift).lhs;
        try t.expectEqual(ssa.Op.const_u64, f.insts.items(.op)[ret_val]);
        try t.expectEqual(@as(u64, 1), f.constValueAt(ret_val));
    }
    // 1b. `x >> 1 == 0` leaves bit 0 unconstrained: `x < 2` folds to 1, while `x == 1` MUST stay undecided.
    {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "lsr_lowbit", &.{.u64}, .i1);
        const entry = try b.createBlock();
        const ok = try b.createBlock();
        const out = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.branch(try b.cmp(.cmp_eq, try b.lsr(x, try b.constU64(1)), try b.constU64(0)), ok, out);
        b.switchToBlock(ok);
        try b.ret(try b.cmp(.cmp_eq, x, try b.constU64(1)));
        b.switchToBlock(out);
        try b.ret(try b.constTyped(.i1, 0));
        var f = try b.finish();
        _ = try flow.run(a, &f, a, false);
        try ssa.validateFunc(a, &f, null);
        const ret_val = f.terminator(ok).lhs;
        try t.expect(f.insts.items(.op)[ret_val] != .const_u64);
    }
    // 1c. `(x +% 3) < x` proves `x >= maxInt(u64) - 2`, while `x < (x +% 3)` MUST keep `x == 5` reachable.
    for ([_]bool{ true, false }) |wrapped| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "wrap_dir", &.{.u64}, .i1);
        const entry = try b.createBlock();
        const taken = try b.createBlock();
        const out = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const sum = try b.add(x, try b.constU64(3));
        const cmp = if (wrapped) try b.cmp(.cmp_ult, sum, x) else try b.cmp(.cmp_ult, x, sum);
        try b.branch(cmp, taken, out);
        b.switchToBlock(taken);
        try b.ret(try b.cmp(.cmp_eq, x, try b.constU64(5)));
        b.switchToBlock(out);
        try b.ret(try b.constTyped(.i1, 0));
        var f = try b.finish();
        _ = try flow.run(a, &f, a, false);
        try ssa.validateFunc(a, &f, null);
        const ret_val = f.terminator(taken).lhs;
        try t.expectEqual(wrapped, f.insts.items(.op)[ret_val] == .const_u64);
        if (wrapped) try t.expectEqual(@as(u64, 0), f.constValueAt(ret_val));
    }
    // 2. Transitive signed order `a < b && b <= c => a < c`, while reversed `c < a` is false and `a <= b` with `b <= c`
    // does NOT imply `a < c`.
    for ([_]bool{ true, false }) |strict_first| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "signed_trans", &.{ .u64, .u64, .u64 }, .i1);
        const entry = try b.createBlock();
        const mid = try b.createBlock();
        const both = try b.createBlock();
        const out = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        const z = try b.param(2);
        try b.branch(try b.cmp(if (strict_first) .cmp_lt else .cmp_le, x, y), mid, out);
        b.switchToBlock(mid);
        try b.branch(try b.cmp(.cmp_le, y, z), both, out);
        b.switchToBlock(both);
        try b.ret(try b.cmp(.cmp_lt, x, z));
        b.switchToBlock(out);
        try b.ret(try b.constTyped(.i1, 0));
        var f = try b.finish();
        _ = try flow.run(a, &f, a, false);
        try ssa.validateFunc(a, &f, null);
        const ret_val = f.terminator(both).lhs;
        try t.expectEqual(strict_first, f.insts.items(.op)[ret_val] == .const_u64);
        if (strict_first) try t.expectEqual(@as(u64, 1), f.constValueAt(ret_val));
    }
}

test "jump threading resolves a join branch whose comparison was computed in a dominating block" {
    const t = testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "dom_thread", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const small = try b.createBlock();
    const other = try b.createBlock();
    const join = try b.createBlock();
    const yes = try b.createBlock();
    const no = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const y = try b.param(1);
    // Computed in `entry`, BEFORE the join block `join` branches on it.
    const wide_check = try b.cmp(.cmp_ult, x, try b.constU64(256));
    try b.branch(try b.cmp(.cmp_ult, x, try b.constU64(128)), small, other);
    b.switchToBlock(small);
    try b.writeVar(0, small, try b.add(x, y));
    try b.jump(join);
    b.switchToBlock(other);
    try b.writeVar(0, other, try b.sub(x, y));
    try b.jump(join);
    b.switchToBlock(join);
    const v = try b.readVar(0, join);
    try b.branch(wide_check, yes, no);
    b.switchToBlock(yes);
    try b.ret(try b.add(v, try b.constU64(1)));
    b.switchToBlock(no);
    try b.ret(try b.add(v, try b.constU64(2)));
    for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
    var f = try b.finish();
    defer f.deinit(a);
    try t.expect(try flow.run(a, &f, a, false));
    try ssa.validateFunc(a, &f, null);
    // `small` threads directly to `yes`, leaving `join` with only `other` as predecessor.
    var saw_phi = false;
    for (f.insts.items(.op)) |op| {
        if (op == .phi) {
            saw_phi = true;
        }
    }
    // `yes` gets a phi from `small` and `join`, while `small -> join` is gone so only 2 branches remain.
    try t.expect(saw_phi);
    try t.expectEqual(@as(usize, 2), mem.countScalar(ssa.Op, f.insts.items(.op), .branch));
}

test "flow proves narrow signed add/sub overflow dead after sign-extended bound and keeps unsafe cases" {
    const t = testing;
    const a = t.allocator;
    for ([_]struct { is_sub: bool, bit_mask: bool, safe: bool }{
        .{ .is_sub = false, .bit_mask = false, .safe = true },
        .{ .is_sub = false, .bit_mask = true, .safe = true },
        .{ .is_sub = true, .bit_mask = false, .safe = true },
        .{ .is_sub = false, .bit_mask = false, .safe = false },
        .{ .is_sub = true, .bit_mask = false, .safe = false },
    }) |case| {
        var b = try ssa.SsaBuilder.init(a, "narrow_ovf", &.{.u64}, .i1);
        defer b.deinit();
        const entry = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.bitAnd(try b.param(0), try b.constU64(0xffff_ffff));
        const sext = try b.asr(try b.shl(x, try b.constU64(32)), try b.constU64(32));
        // Safe add: `sext < 6` (`[-2^31, 5]`, +1 fits). Unsafe add: `sext >= 0` (`[0, 2^31-1]`, +1 can wrap).
        // Safe sub: `-6 < sext` (`[-5, 2^31-1]`, -1 fits). Unsafe sub: `sext < 6` (`i32::MIN - 1` wraps).
        const cond = if (!case.is_sub and case.safe)
            try b.cmp(.cmp_le, try b.constU64(6), sext)
        else if (case.is_sub and case.safe)
            try b.cmp(.cmp_le, sext, try b.constU64(@bitCast(@as(i64, -6))))
        else if (!case.is_sub)
            try b.cmp(.cmp_lt, sext, try b.constU64(0))
        else
            try b.cmp(.cmp_le, try b.constU64(6), sext);
        try b.branch(cond, exit, body);
        b.switchToBlock(body);
        const one = try b.constU64(1);
        const raw = if (case.is_sub) try b.sub(x, one) else try b.add(x, one);
        const v = try b.bitAnd(raw, try b.constU64(0xffff_ffff));
        const both = try b.bitAnd(try b.bitXor(x, v), try b.bitXor(one, if (case.is_sub) x else v));
        const ovf = if (case.bit_mask)
            try b.cmp(.cmp_ne, try b.bitAnd(both, try b.constU64(0x8000_0000)), try b.constU64(0))
        else
            try b.cmp(.cmp_ule, try b.constU64(0x8000_0000), both);
        try b.ret(ovf);
        b.switchToBlock(exit);
        try b.ret(try b.constTyped(.i1, 0));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try flow.run(a, &f, a, false);
        try ssa.validateFunc(a, &f, null);
        const ret_val = f.terminator(body).lhs;
        try t.expectEqual(case.safe, f.insts.items(.op)[ret_val] == .const_u64);
        if (case.safe) try t.expectEqual(@as(u64, 0), f.constValueAt(ret_val));
    }
}

test "flow proves umulh zero from transitive order upper bounds" {
    const t = testing;
    const a = t.allocator;
    for ([_]bool{ true, false }) |safe| {
        var b = try ssa.SsaBuilder.init(a, "mul_bound", &.{ .u64, .u64, .u64 }, .i1);
        defer b.deinit();
        const entry = try b.createBlock();
        const check_n = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const idx = try b.param(0);
        const n = try b.param(1);
        const stride = try b.param(2);
        const cap = try b.constU64(if (safe) 1_000_000 else (@as(u64, 1) << 40));
        try b.branch(try b.cmp(.cmp_ule, n, cap), check_n, exit);
        b.switchToBlock(check_n);
        try b.branch(try b.cmp(.cmp_ult, idx, n), body, exit);
        b.switchToBlock(body);
        const s = try b.bitAnd(stride, try b.constU64(if (safe) 0xffff else 0xffff_ffff));
        const hi = try b.umulh(idx, s);
        const ovf = try b.cmp(.cmp_ne, hi, try b.constU64(0));
        try b.ret(ovf);
        b.switchToBlock(exit);
        try b.ret(try b.constTyped(.i1, 0));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try flow.run(a, &f, a, false);
        try ssa.validateFunc(a, &f, null);
        const ret_val = f.terminator(body).lhs;
        try t.expectEqual(safe, f.insts.items(.op)[ret_val] == .const_u64);
        if (safe) try t.expectEqual(@as(u64, 0), f.constValueAt(ret_val));
    }
}

test "flow eliminates lockstep loop phis at constant wrapping offset and keeps diverging phis" {
    const t = testing;
    const a = t.allocator;
    const Mode = enum { direct_lag, parallel_stride, mismatched_backedge };
    for (enums.values(Mode)) |mode| {
        var b = try ssa.SsaBuilder.init(a, "lockstep", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();

        b.switchToBlock(entry);
        const start = try b.param(0);
        const n = try b.param(1);
        const init_p = switch (mode) {
            .direct_lag, .mismatched_backedge => try b.sub(start, try b.constU64(8)),
            .parallel_stride => try b.add(start, try b.constU64(16)),
        };
        try b.writeVar(0, entry, start);
        try b.writeVar(1, entry, init_p);
        try b.writeVar(2, entry, try b.constU64(0));
        try b.writeVar(3, entry, n);
        try b.jump(head);

        b.switchToBlock(head);
        const q = try b.readVar(0, head);
        const p = try b.readVar(1, head);
        const acc = try b.readVar(2, head);
        const rem = try b.readVar(3, head);
        try b.branch(try b.cmp(.cmp_ne, rem, try b.constU64(0)), body, exit);

        b.switchToBlock(body);
        const next_q = try b.add(q, try b.constU64(8));
        const next_p = switch (mode) {
            .direct_lag => q,
            .parallel_stride => try b.add(p, try b.constU64(8)),
            .mismatched_backedge => try b.add(p, try b.constU64(16)),
        };
        try b.writeVar(0, body, next_q);
        try b.writeVar(1, body, next_p);
        try b.writeVar(2, body, try b.add(acc, try b.add(p, q)));
        try b.writeVar(3, body, try b.sub(rem, try b.constU64(1)));
        try b.jump(head);

        b.switchToBlock(exit);
        try b.ret(acc);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));

        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        var scratch = heap.ArenaAllocator.init(a);
        defer scratch.deinit();
        const phis_before = mem.countScalar(ssa.Op, f.insts.items(.op), .phi);
        _ = try flow.run(a, f, scratch.allocator(), true);
        try ssa.validateFunc(a, f, null);
        _ = try pass.optimizePass(.dev, a, f, scratch.allocator(), &.{}, false, null);
        try ssa.validateFunc(a, f, null);
        const phis_after = mem.countScalar(ssa.Op, f.insts.items(.op), .phi);
        try t.expectEqual(
            if (mode == .mismatched_backedge) phis_before else phis_before - 1,
            phis_after,
        );

        for ([_][2]u64{ .{ 0, 0 }, .{ 100, 5 }, .{ math.maxInt(u64) - 4, 4 } }) |args| {
            var vm = ssa.Interp.init(a, &m, .{});
            const want = try (try vm.call(orig_id, &.{ .{ .word = args[0] }, .{ .word = args[1] } })).bits();
            const got = try (try vm.call(opt_id, &.{ .{ .word = args[0] }, .{ .word = args[1] } })).bits();
            try t.expectEqual(want, got);
        }
    }

    // Negative control: a narrowed `.u16` reinterpret on the initial value must NOT be treated as transparent.
    {
        var b = try ssa.SsaBuilder.init(a, "lockstep_u16_narrow", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const start = try b.param(0);
        const n = try b.param(1);
        const narrow = try b.reinterpret(start, .u16);
        try b.writeVar(0, entry, start);
        try b.writeVar(1, entry, try b.add(narrow, try b.constU64(1)));
        try b.writeVar(2, entry, try b.constU64(0));
        try b.writeVar(3, entry, n);
        try b.jump(head);
        b.switchToBlock(head);
        const q = try b.readVar(0, head);
        const p = try b.readVar(1, head);
        const acc = try b.readVar(2, head);
        const rem = try b.readVar(3, head);
        try b.branch(try b.cmp(.cmp_ne, rem, try b.constU64(0)), body, exit);
        b.switchToBlock(body);
        try b.writeVar(0, body, try b.add(q, try b.constU64(8)));
        try b.writeVar(1, body, try b.add(p, try b.constU64(8)));
        try b.writeVar(2, body, try b.add(acc, try b.add(p, q)));
        try b.writeVar(3, body, try b.sub(rem, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(acc);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        var scratch = heap.ArenaAllocator.init(a);
        defer scratch.deinit();
        const phis_before = mem.countScalar(ssa.Op, f.insts.items(.op), .phi);
        _ = try flow.run(a, &f, scratch.allocator(), true);
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(phis_before, mem.countScalar(ssa.Op, f.insts.items(.op), .phi));
    }
}

test "affine offset bounds eliminate slice checks when non-wrapping and preserve wrap-around" {
    const t = testing;
    const a = t.allocator;
    const Mode = enum {
        bounded_p,
        adds_c_guard,
        sub_rem_guard,
        reassoc_offset_guarded,
        hoisted_sub_bound,
        sat_sub_strict,
        unconstrained_wrap,
        reassoc_wrap_p,
        sat_sub_non_strict,
    };
    for (enums.values(Mode)) |mode| {
        var b = try ssa.SsaBuilder.init(a, "affine_bounds", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const guard2 = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();

        b.switchToBlock(entry);
        const p = try b.param(0);
        const len = try b.param(1);
        const c1 = try b.constU64(1);
        const c2 = try b.constU64(2);
        const c3 = try b.constU64(3);
        const c4 = try b.constU64(4);
        const zero = try b.constU64(0);
        // Hoist `len - 3` in entry before any `len >= 3` guard to test hoisted subtraction / saturating_sub.
        const len_m3 = try b.sub(len, c3);
        const sat_m3 = try b.select(.u64, try b.cmp(.cmp_ule, c3, len), len_m3, zero);
        const p1_e = try b.add(p, c1);
        const p3_e = try b.add(c3, p); // commutative constant on lhs
        const p4_e = try b.add(p, c4);

        switch (mode) {
            .bounded_p => {
                // `p <= maxInt(i64)` proves `p + 3` cannot wrap.
                try b.branch(try b.cmp(.cmp_ule, p, try b.constU64(math.maxInt(i64))), guard2, exit);
                b.switchToBlock(guard2);
                try b.branch(try b.cmp(.cmp_ule, p3_e, len), body, exit);
            },
            .adds_c_guard => {
                // Unconstrained `p` and `len`, guarded by `adds_c(p, 3) == 0`.
                try b.branch(try b.addsC(p, c3), exit, guard2);
                b.switchToBlock(guard2);
                try b.branch(try b.cmp(.cmp_ule, p3_e, len), body, exit);
            },
            .sub_rem_guard => {
                try b.branch(try b.cmp(.cmp_ule, p, len), guard2, exit);
                b.switchToBlock(guard2);
                const rem = try b.sub(len, p);
                try b.branch(try b.cmp(.cmp_ule, c3, rem), body, exit);
            },
            .reassoc_offset_guarded => {
                // `p < len` proves `p <= full - 1` (`p + 1` cannot wrap); `p + 1 <= p + 4` then proves `p <= full - 4`.
                try b.branch(try b.cmp(.cmp_ult, p, len), guard2, exit);
                b.switchToBlock(guard2);
                const ok_ovf = try b.cmp(.cmp_ule, p1_e, p4_e);
                const ok_len = try b.cmp(.cmp_ule, p4_e, len);
                try b.branch(try b.bitAnd(ok_ovf, ok_len), body, exit);
            },
            .hoisted_sub_bound => {
                try b.branch(try b.cmp(.cmp_ule, c3, len), guard2, exit);
                b.switchToBlock(guard2);
                try b.branch(try b.cmp(.cmp_ule, p, len_m3), body, exit);
            },
            .sat_sub_strict => {
                try b.branch(try b.cmp(.cmp_ult, p, sat_m3), body, exit);
                b.switchToBlock(guard2);
                try b.ret(zero);
            },
            .unconstrained_wrap => {
                // Unconstrained `p` with wrapping `p +% 3 <= len`: MUST NOT fold `p < len` or `p + 1 < len`.
                try b.branch(try b.cmp(.cmp_ule, p3_e, len), body, exit);
                b.switchToBlock(guard2);
                try b.ret(zero);
            },
            .reassoc_wrap_p => {
                // `p +% 1 <= p +% 4 <= len` WITHOUT `p + 1` non-wrapping: when `p == full`, `0 <= 3 <= 10`, `p >= 10`.
                const ok_ovf = try b.cmp(.cmp_ule, p1_e, p4_e);
                const ok_len = try b.cmp(.cmp_ule, p4_e, len);
                try b.branch(try b.bitAnd(ok_ovf, ok_len), body, exit);
                b.switchToBlock(guard2);
                try b.ret(zero);
            },
            .sat_sub_non_strict => {
                // `p <= len.saturating_sub(3)`: when `p == 0, len == 0`, `0 <= 0` holds yet `p < len` is false!
                try b.branch(try b.cmp(.cmp_ule, p, sat_m3), body, exit);
                b.switchToBlock(guard2);
                try b.ret(zero);
            },
        }

        b.switchToBlock(body);
        const chk0 = try b.cmp(.cmp_ult, p, len);
        const chk1 = try b.cmp(.cmp_ult, try b.add(p, c1), len);
        const chk2 = try b.cmp(.cmp_ult, try b.add(p, c2), len);
        const sum = try b.add(try b.add(chk0, chk1), chk2);
        try b.ret(sum);
        b.switchToBlock(exit);
        try b.ret(zero);

        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        for (0..2) |_| _ = try flow.run(a, f, a, false);
        try ssa.validateFunc(a, f, null);

        const body_ret = f.terminator(body).lhs;
        const folded_to_3 = f.insts.items(.op)[body_ret] == .const_u64 and f.constValueAt(body_ret) == 3;
        const should_fold = switch (mode) {
            .bounded_p,
            .adds_c_guard,
            .sub_rem_guard,
            .reassoc_offset_guarded,
            .hoisted_sub_bound,
            .sat_sub_strict,
            => true,
            .unconstrained_wrap, .reassoc_wrap_p, .sat_sub_non_strict => false,
        };
        try t.expectEqual(should_fold, folded_to_3);

        // Verify semantic equivalence across boundary and wrap-around inputs.
        var vm = ssa.Interp.init(a, &m, .{});
        for ([_][2]u64{
            .{ 0, 0 },
            .{ 0, 2 },
            .{ 0, 3 },
            .{ 0, 4 },
            .{ 5, 10 },
            .{ math.maxInt(u64) - 3, 10 },
            .{ math.maxInt(u64) - 2, 10 },
            .{ math.maxInt(u64) - 1, 10 },
            .{ math.maxInt(u64), 10 },
            .{ math.maxInt(u64) - 4, math.maxInt(u64) },
        }) |args| {
            const want = (try vm.call(orig_id, &.{ .{ .word = args[0] }, .{ .word = args[1] } })).bits();
            const got = (try vm.call(opt_id, &.{ .{ .word = args[0] }, .{ .word = args[1] } })).bits();
            try t.expectEqual(want, got);
        }
    }
}

test "affine variable offset bounds cancel common addend and strict room only when non-wrapping" {
    const t = testing;
    const a = t.allocator;
    const Mode = enum { add_cancel_safe, add_cancel_wrap, sub_room_strict };
    for (enums.values(Mode)) |mode| {
        var b = try ssa.SsaBuilder.init(a, "var_offset", &.{ .u64, .u64, .u64, .u64 }, .i1);
        defer b.deinit();
        const entry = try b.createBlock();
        const g1 = try b.createBlock();
        const g2 = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();

        b.switchToBlock(entry);
        const p = try b.param(0);
        const n = try b.param(1);
        const k = try b.param(2);
        const len = try b.param(3);

        switch (mode) {
            .add_cancel_safe => {
                // `adds_c(p, n) == 0`, `p + n <= len`, `k < n` => `p + k < len`.
                const end = try b.add(p, n);
                try b.branch(try b.addsC(p, n), exit, g1);
                b.switchToBlock(g1);
                try b.branch(try b.cmp(.cmp_ule, end, len), g2, exit);
                b.switchToBlock(g2);
                try b.branch(try b.cmp(.cmp_ult, k, n), body, exit);
            },
            .add_cancel_wrap => {
                // Wrapping `p +% n <= len` and `k < n` WITHOUT no-wrap proof: MUST NOT fold `p + k < len`.
                const end = try b.add(p, n);
                try b.branch(try b.cmp(.cmp_ule, end, len), g1, exit);
                b.switchToBlock(g1);
                try b.branch(try b.cmp(.cmp_ult, k, n), body, exit);
                b.switchToBlock(g2);
                try b.ret(try b.constTyped(.i1, 0));
            },
            .sub_room_strict => {
                // `p <= len`, `n <= len - p`, `k < n` => `p + k < len`.
                try b.branch(try b.cmp(.cmp_ule, p, len), g1, exit);
                b.switchToBlock(g1);
                const rem = try b.sub(len, p);
                try b.branch(try b.cmp(.cmp_ule, n, rem), g2, exit);
                b.switchToBlock(g2);
                try b.branch(try b.cmp(.cmp_ult, k, n), body, exit);
            },
        }

        b.switchToBlock(body);
        try b.ret(try b.cmp(.cmp_ult, try b.add(p, k), len));
        b.switchToBlock(exit);
        try b.ret(try b.constTyped(.i1, 0));

        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try flow.run(a, f, a, false);
        try ssa.validateFunc(a, f, null);

        const body_ret = f.terminator(body).lhs;
        const folded_true = f.insts.items(.op)[body_ret] == .const_u64 and f.constValueAt(body_ret) == 1;
        try t.expectEqual(mode != .add_cancel_wrap, folded_true);

        var vm = ssa.Interp.init(a, &m, .{});
        for ([_][4]u64{
            .{ 0, 4, 2, 10 },
            .{ 5, 5, 4, 10 },
            .{ math.maxInt(u64) - 1, 3, 1, 10 },
            .{ math.maxInt(u64) - 2, 4, 2, 10 },
        }) |args| {
            const want = (try vm.call(
                orig_id,
                &.{ .{ .word = args[0] }, .{ .word = args[1] }, .{ .word = args[2] }, .{ .word = args[3] } },
            )).bits();
            const got = (try vm.call(
                opt_id,
                &.{ .{ .word = args[0] }, .{ .word = args[1] }, .{ .word = args[2] }, .{ .word = args[3] } },
            )).bits();
            try t.expectEqual(want, got);
        }
    }
}

test "facts keeps slice element upper bound when constants precede params in entry block" {
    const t = testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "hoisted_const_param", &.{ .ptr, .u64, .u64 }, .i1);
    defer b.deinit();
    const entry = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    // Emit a constant before `.param` in block 0, matching post-hoist SSA layout.
    const c3 = try b.constU64(3);
    _ = try b.param(0);
    const len = try b.param(1);
    const p = try b.param(2);
    try b.branch(try b.cmp(.cmp_ult, p, len), body, exit);
    b.switchToBlock(body);
    try b.ret(try b.addsC(p, c3));
    b.switchToBlock(exit);
    try b.ret(try b.constTyped(.i1, 0));

    var f = try b.finish();
    defer f.deinit(a);
    try t.expectEqual(ssa.Op.const_u64, f.insts.items(.op)[f.blocks.items[0].inst_start + 1]);
    // Mark `param 0` as a counted 1-byte slice borrow so `len` (`param 1`) is bounded by `maxInt(i64)`.
    var marked = false;
    for (0..f.insts.len) |i| {
        if (f.insts.items(.op)[i] == .param and f.insts.items(.aux)[i] == 0) {
            f.insts.items(.rhs)[i] = @bitCast(ssa.Borrow{ .input = 0, .bytes = 1, .counted = true, .alignment = 1 });
            marked = true;
            break;
        }
    }
    try t.expect(marked);
    _ = try flow.run(a, &f, a, false);
    try ssa.validateFunc(a, &f, null);
    const body_ret = f.terminator(body).lhs;
    try t.expectEqual(ssa.Op.const_u64, f.insts.items(.op)[body_ret]);
    try t.expectEqual(@as(u64, 0), f.constValueAt(body_ret));
}

fn buildSwarPopcnt32(b: *ssa.SsaBuilder, x: ssa.ValueId) !ssa.ValueId {
    const sub = try b.sub(x, try b.bitAnd(try b.lsr(x, try b.constU64(1)), try b.constU64(0x5555_5555)));
    const pairs = try b.add(
        try b.bitAnd(sub, try b.constU64(0x3333_3333)),
        try b.bitAnd(try b.lsr(sub, try b.constU64(2)), try b.constU64(0x3333_3333)),
    );
    const sum = try b.bitAnd(
        try b.add(pairs, try b.lsr(pairs, try b.constU64(4))),
        try b.constU64(0x0f0f_0f0f),
    );
    const prod = try b.bitAnd(try b.mul(sum, try b.constU64(0x0101_0101)), try b.constU64(0xffff_ffff));
    return b.lsr(prod, try b.constU64(24));
}

test "vmask_u8x16 shrinking loop preserves 16-bit range and elides u16 mask and ctz sentinel" {
    const t = testing;
    const a = t.allocator;
    const Mode = enum { blsr, shr1, widening_or };
    for ([_]Mode{ .blsr, .shr1, .widening_or }) |mode| {
        var b = try ssa.SsaBuilder.init(a, "mask_iter", &.{.ptr}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const v = try b.load128(.u8x16, try b.param(0), 0);
        const m0 = try b.v128(.vmask_u8x16, v, ssa.NONE);
        try b.writeVar(0, entry, m0);
        try b.writeVar(1, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const mask = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        const low16 = try b.bitAnd(mask, try b.constU64(0xffff));
        try b.branch(try b.cmp(.cmp_ne, low16, try b.constU64(0)), body, exit);
        b.switchToBlock(body);
        const stopped = try b.bitOr(low16, try b.constU64(0x10000));
        const low_ones = try b.bitAnd(
            try b.bitXor(stopped, try b.constU64(math.maxInt(u64))),
            try b.sub(stopped, try b.constU64(1)),
        );
        const tz = try buildSwarPopcnt32(&b, low_ones);
        const step_acc = if (mode == .widening_or)
            try b.add(try b.add(tz, try b.constU64(1)), try b.lsr(mask, try b.constU64(16)))
        else
            try b.add(tz, try b.constU64(1));
        try b.writeVar(1, body, try b.add(acc, step_acc));
        const next_mask = switch (mode) {
            .blsr => try b.bitAnd(mask, try b.sub(mask, try b.constU64(1))),
            .shr1 => try b.lsr(mask, try b.constU64(1)),
            .widening_or => try b.bitOr(
                try b.bitAnd(low16, try b.sub(low16, try b.constU64(1))),
                try b.constU64(0x10000),
            ),
        };
        try b.writeVar(0, body, next_mask);
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(acc);

        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try @import("../pipeline.zig").optimizeFunc(a, f);
        try ssa.validateFunc(a, f, null);

        var has_mask16 = false;
        var has_or_10000 = false;
        for (f.insts.items(.op), 0..) |op, i| {
            if (op == .bit_and) {
                for ([_]ssa.ValueId{ f.insts.items(.lhs)[i], f.insts.items(.rhs)[i] }) |side| {
                    if (f.insts.items(.op)[side] == .const_u64 and f.constValueAt(side) == 0xffff) has_mask16 = true;
                }
            } else if (op == .bit_or) {
                for ([_]ssa.ValueId{ f.insts.items(.lhs)[i], f.insts.items(.rhs)[i] }) |side| {
                    if (f.insts.items(.op)[side] == .const_u64 and f.constValueAt(side) == 0x10000) has_or_10000 = true;
                }
            }
        }
        if (mode == .widening_or) {
            // Backedge sets bit 16 and the body observes `mask >> 16`: header `& 0xffff` MUST stay.
            try t.expect(has_mask16);
        } else {
            try t.expect(!has_mask16);
            try t.expect(!has_or_10000);
        }

        // Differential check against the interpreter across edge-case byte patterns.
        const patterns = [_][16]u8{
            .{ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 },
            .{ 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 },
            .{ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff },
            .{ 0x80, 0, 0x80, 0, 0, 0x80, 0, 0, 0, 0, 0, 0, 0x80, 0, 0, 0x80 },
            .{ 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff },
        };
        for (patterns) |bytes| {
            var vm0 = ssa.Interp.init(a, &m, .{});
            var vm1 = ssa.Interp.init(a, &m, .{});
            const s0 = try vm0.allocate(16, 16);
            const s1 = try vm1.allocate(16, 16);
            for (bytes, 0..) |byte, k| {
                try vm0.store(.{ .slot = s0 }, @intCast(k), 1, .{ .word = byte });
                try vm1.store(.{ .slot = s1 }, @intCast(k), 1, .{ .word = byte });
            }
            const want = try (try vm0.call(orig_id, &.{.{ .slot = s0 }})).bits();
            const got = try (try vm1.call(opt_id, &.{.{ .slot = s1 }})).bits();
            try t.expectEqual(want, got);
        }
    }
}

test "trailing_zeros sentinel elides when nonzero and below sentinel, and stays on zero or high-bit controls" {
    const t = testing;
    const a = t.allocator;
    const Case = struct {
        mask: u64,
        sentinel: u64,
        guard_nonzero: bool,
        form: enum { u64_swar, u32_swar, u32_xor_raw },
        expect_elided: bool,
    };
    const cases = [_]Case{
        // Positive: u8 and u16 nonzero guarded, both 64-bit and 32-bit `~s & (s - 1)` forms.
        .{ .mask = 0xff, .sentinel = 0x100, .guard_nonzero = true, .form = .u64_swar, .expect_elided = true },
        .{ .mask = 0xffff, .sentinel = 0x10000, .guard_nonzero = true, .form = .u64_swar, .expect_elided = true },
        .{ .mask = 0xffff, .sentinel = 0x10000, .guard_nonzero = true, .form = .u32_swar, .expect_elided = true },
        // Negative control 1: input can be 0 (`umin == 0`) -> sentinel MUST stay so ctz(0) == 16, not 32/64.
        .{ .mask = 0xffff, .sentinel = 0x10000, .guard_nonzero = false, .form = .u64_swar, .expect_elided = false },
        // Negative control 2: input can have bit 17 set (`0x20000 >= 0x10000`) -> sentinel MUST stay so ctz == 16, not 17.
        .{ .mask = 0x3ffff, .sentinel = 0x10000, .guard_nonzero = true, .form = .u64_swar, .expect_elided = false },
        // Negative control 3: 32-bit xor mask with sentinel above u32 and full-word result -> bit 32 differs, MUST
        // stay.
        .{ .mask = 0xffff, .sentinel = 1 << 32, .guard_nonzero = true, .form = .u32_xor_raw, .expect_elided = false },
    };
    for (cases) |c| {
        var b = try ssa.SsaBuilder.init(a, "ctz_sentinel", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const body = try b.createBlock();
        const zero_blk = try b.createBlock();
        b.switchToBlock(entry);
        const v = try b.bitAnd(try b.param(0), try b.constU64(c.mask));
        if (c.guard_nonzero) {
            try b.branch(try b.cmp(.cmp_ne, v, try b.constU64(0)), body, zero_blk);
        } else {
            try b.jump(body);
        }
        b.switchToBlock(body);
        const stopped = try b.bitOr(v, try b.constU64(c.sentinel));
        switch (c.form) {
            .u64_swar => {
                const low_ones = try b.bitAnd(
                    try b.bitXor(stopped, try b.constU64(math.maxInt(u64))),
                    try b.sub(stopped, try b.constU64(1)),
                );
                try b.ret(try buildSwarPopcnt32(&b, low_ones));
            },
            .u32_swar => {
                const inv = try b.bitXor(stopped, try b.constU64(math.maxInt(u32)));
                const dec = try b.bitAnd(
                    try b.add(stopped, try b.constU64(math.maxInt(u32))),
                    try b.constU64(math.maxInt(u32)),
                );
                try b.ret(try buildSwarPopcnt32(&b, try b.bitAnd(inv, dec)));
            },
            .u32_xor_raw => {
                const inv = try b.bitXor(stopped, try b.constU64(math.maxInt(u32)));
                try b.ret(try b.bitAnd(inv, try b.sub(stopped, try b.constU64(1))));
            },
        }
        b.switchToBlock(zero_blk);
        try b.ret(try b.constU64(99));

        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try @import("../pipeline.zig").optimizeFunc(a, f);
        try ssa.validateFunc(a, f, null);

        const has_or = mem.countScalar(ssa.Op, f.insts.items(.op), .bit_or) != 0;
        try t.expectEqual(!c.expect_elided, has_or);

        var vm = ssa.Interp.init(a, &m, .{});
        for ([_]u64{ 0, 1, 2, 0x80, 0x100, 0x8000, 0x10000, 0x20000, 0x20001, 0x3ffff }) |x| {
            const want = try (try vm.call(orig_id, &.{.{ .word = x }})).bits();
            const got = try (try vm.call(opt_id, &.{.{ .word = x }})).bits();
            try t.expectEqual(want, got);
        }
    }
}

test "coupled IV monotonicity kills underflow check only when non-wrapping is proved" {
    const t = testing;
    const a = t.allocator;
    const Mode = enum { symbolic_cap, range_half, unchecked_wrap, wrapping_sub };
    for ([_]Mode{ .symbolic_cap, .range_half, .unchecked_wrap, .wrapping_sub }) |mode| {
        var b = try ssa.SsaBuilder.init(a, "coupled_mono", &.{ .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const pre = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const ok_blk = try b.createBlock();
        const panic = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const cap0 = try b.param(0);
        const raw_len0 = try b.param(1);
        const raw_n = try b.param(2);
        const off = try b.param(3);
        const half_max = try b.constU64(math.maxInt(i64));
        const len0 = if (mode == .range_half) try b.bitAnd(raw_len0, half_max) else raw_len0;
        const n = if (mode == .range_half) try b.bitAnd(raw_n, half_max) else raw_n;
        const off_ok = try b.cmp(.cmp_ule, off, len0);
        const guard_cond = switch (mode) {
            .symbolic_cap => blk: {
                const rem = try b.sub(cap0, len0);
                const no_uf = try b.cmp(.cmp_ule, len0, cap0);
                const room = try b.cmp(.cmp_ule, n, rem);
                break :blk try b.bitAnd(off_ok, try b.bitAnd(no_uf, room));
            },
            .wrapping_sub => blk: {
                const rem = try b.sub(cap0, len0);
                break :blk try b.bitAnd(off_ok, try b.cmp(.cmp_ule, n, rem));
            },
            .range_half, .unchecked_wrap => off_ok,
        };
        try b.branch(guard_cond, pre, exit);
        b.switchToBlock(pre);
        try b.writeVar(0, pre, try b.constU64(0));
        try b.writeVar(1, pre, len0);
        try b.writeVar(2, pre, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const len = try b.readVar(1, head);
        const acc = try b.readVar(2, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const underflow = try b.cmp(.cmp_ult, len, off);
        try b.branch(underflow, panic, ok_blk);
        b.switchToBlock(ok_blk);
        const idx = try b.sub(len, off);
        try b.writeVar(2, ok_blk, try b.add(acc, idx));
        try b.writeVar(1, ok_blk, try b.add(len, try b.constU64(1)));
        try b.writeVar(0, ok_blk, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(panic);
        try b.ret(try b.constU64(0xbad));
        b.switchToBlock(exit);
        try b.ret(try b.constU64(1));

        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try flow.run(a, f, a, false);
        try ssa.validateFunc(a, f, null);

        var has_bad = false;
        for (f.insts.items(.op), 0..) |op, idx_i| {
            if (op == .const_u64 and f.constValueAt(idx_i) == 0xbad) has_bad = true;
        }
        const expect_eliminated = mode == .symbolic_cap or mode == .range_half;
        try t.expectEqual(!expect_eliminated, has_bad);

        var vm = ssa.Interp.init(a, &m, .{});
        const vectors = [_][4]u64{
            .{ 16, 4, 0, 4 },
            .{ 16, 4, 12, 4 },
            .{ math.maxInt(u64), math.maxInt(u64) - 4, 4, 3 },
            .{ math.maxInt(u64), math.maxInt(u64) - 1, 3, 2 },
            .{ 2, math.maxInt(u64) - 1, 3, 2 },
            .{ 5, 10, 4, 4 },
        };
        for (vectors) |v| {
            const want = try (try vm.call(
                orig_id,
                &.{ .{ .word = v[0] }, .{ .word = v[1] }, .{ .word = v[2] }, .{ .word = v[3] } },
            )).bits();
            const got = try (try vm.call(
                opt_id,
                &.{ .{ .word = v[0] }, .{ .word = v[1] }, .{ .word = v[2] }, .{ .word = v[3] } },
            )).bits();
            try t.expectEqual(want, got);
        }
    }
}

test "conditional-invariant phi induction eliminates guarded cold path and rejects unsound variants" {
    const t = testing;
    const a = t.allocator;
    const Case = enum {
        sub_room,
        checked_add_room,
        zero_entry_room,
        cold_mutates_len,
        filtered_step,
        neg_off_by_one,
        neg_len_gt_cap,
        neg_step_two,
        neg_inc_before_guard,
        neg_second_unguarded_mut,
    };
    const all_cases = [_]Case{
        .sub_room,
        .checked_add_room,
        .zero_entry_room,
        .cold_mutates_len,
        .filtered_step,
        .neg_off_by_one,
        .neg_len_gt_cap,
        .neg_step_two,
        .neg_inc_before_guard,
        .neg_second_unguarded_mut,
    };
    for (all_cases) |case| {
        var b = try ssa.SsaBuilder.init(a, "cond_invar", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const pre = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const push_blk = try b.createBlock();
        const cold = try b.createBlock();
        const after_grow = try b.createBlock();
        const latch = try b.createBlock();
        const exit = try b.createBlock();
        const early_ret = try b.createBlock();

        b.switchToBlock(entry);
        const cap0 = try b.param(0);
        const raw_len0 = try b.param(1);
        const n = try b.param(2);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const len0 = if (case == .zero_entry_room) zero else raw_len0;
        const enter_cond = switch (case) {
            .checked_add_room => blk: {
                const end_len = try b.add(len0, n);
                const ovf = try b.addsC(len0, n);
                const no_ovf = try b.cmp(.cmp_eq, ovf, zero);
                const fits = try b.cmp(.cmp_ule, end_len, cap0);
                break :blk try b.bitAnd(no_ovf, fits);
            },
            .zero_entry_room => try b.cmp(.cmp_ule, n, cap0),
            .neg_off_by_one => blk: {
                const n_pos = try b.cmp(.cmp_ne, n, zero);
                const n_minus_1 = try b.sub(n, one);
                const rem = try b.sub(cap0, len0);
                const no_uf = try b.cmp(.cmp_ule, len0, cap0);
                const room = try b.cmp(.cmp_ule, n_minus_1, rem);
                break :blk try b.bitAnd(n_pos, try b.bitAnd(no_uf, room));
            },
            .neg_len_gt_cap => blk: {
                const rem = try b.sub(cap0, len0);
                break :blk try b.cmp(.cmp_ule, n, rem);
            },
            else => blk: {
                const rem = try b.sub(cap0, len0);
                const no_uf = try b.cmp(.cmp_ule, len0, cap0);
                const room = try b.cmp(.cmp_ule, n, rem);
                break :blk try b.bitAnd(no_uf, room);
            },
        };
        try b.branch(enter_cond, pre, early_ret);

        b.switchToBlock(pre);
        try b.writeVar(0, pre, zero); // i
        try b.writeVar(1, pre, len0); // len
        try b.writeVar(2, pre, cap0); // cap
        try b.writeVar(3, pre, zero); // grew_flag
        try b.jump(head);

        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const len = try b.readVar(1, head);
        const cap = try b.readVar(2, head);
        const grew = try b.readVar(3, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);

        b.switchToBlock(body);
        if (case == .filtered_step) {
            const take = try b.cmp(.cmp_ne, try b.bitAnd(i, one), zero);
            try b.writeVar(1, body, len);
            try b.writeVar(2, body, cap);
            try b.writeVar(3, body, grew);
            try b.branch(take, push_blk, latch);
        } else if (case == .neg_second_unguarded_mut) {
            const odd = try b.cmp(.cmp_ne, try b.bitAnd(i, one), zero);
            try b.writeVar(1, body, try b.add(len, one));
            try b.writeVar(2, body, try b.sub(cap, one)); // unguarded mutation of cap on skip edge
            try b.writeVar(3, body, grew);
            try b.branch(odd, push_blk, latch);
        } else {
            try b.jump(push_blk);
        }

        b.switchToBlock(push_blk);
        const checked_len = if (case == .neg_inc_before_guard) try b.add(len, one) else len;
        const need_grow = switch (case) {
            .checked_add_room => try b.cmp(.cmp_ule, cap, checked_len),
            .zero_entry_room => try b.cmp(.cmp_eq, try b.sub(cap, checked_len), zero),
            else => try b.cmp(.cmp_eq, checked_len, cap),
        };
        try b.writeVar(1, push_blk, checked_len);
        try b.writeVar(2, push_blk, cap);
        try b.writeVar(3, push_blk, grew);
        try b.branch(need_grow, cold, after_grow);

        b.switchToBlock(cold);
        try b.writeVar(2, cold, try b.add(cap, try b.constU64(8)));
        try b.writeVar(3, cold, try b.constU64(0xdead));
        if (case == .cold_mutates_len) {
            try b.writeVar(1, cold, try b.add(checked_len, try b.constU64(3)));
        } else {
            try b.writeVar(1, cold, checked_len);
        }
        try b.jump(after_grow);

        b.switchToBlock(after_grow);
        try b.sealBlock(after_grow);
        const cur_len = try b.readVar(1, after_grow);
        const cur_cap = try b.readVar(2, after_grow);
        const cur_grew = try b.readVar(3, after_grow);
        const next_len = switch (case) {
            .neg_step_two => try b.add(cur_len, try b.constU64(2)),
            .neg_inc_before_guard => cur_len,
            else => try b.add(cur_len, one),
        };
        try b.writeVar(1, after_grow, next_len);
        try b.writeVar(2, after_grow, cur_cap);
        try b.writeVar(3, after_grow, cur_grew);
        try b.jump(latch);

        b.switchToBlock(latch);
        try b.sealBlock(latch);
        const l_len = try b.readVar(1, latch);
        const l_cap = try b.readVar(2, latch);
        const l_grew = try b.readVar(3, latch);
        try b.writeVar(0, latch, try b.add(i, one));
        try b.writeVar(1, latch, l_len);
        try b.writeVar(2, latch, l_cap);
        try b.writeVar(3, latch, l_grew);
        try b.jump(head);
        try b.sealBlock(head);

        // Return `(grew_flag << 1) | (len == cap0)` to verify both dead cold-path removal and
        // sound post-loop boundary preservation (`len == cap0` must NOT fold to 0 at exit!).
        b.switchToBlock(exit);
        const at_cap = try b.cmp(.cmp_eq, len, cap0);
        try b.ret(try b.bitOr(try b.shl(grew, one), at_cap));

        b.switchToBlock(early_ret);
        try b.ret(try b.constU64(0xff));

        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try @import("../pipeline.zig").optimizeFunc(a, f);
        try ssa.validateFunc(a, f, null);

        var has_dead_marker = false;
        for (f.insts.items(.op), 0..) |op, idx_i| {
            if (op == .const_u64 and f.constValueAt(idx_i) == 0xdead) has_dead_marker = true;
        }
        const expect_eliminated = switch (case) {
            .sub_room, .checked_add_room, .zero_entry_room, .cold_mutates_len, .filtered_step => true,
            .neg_off_by_one, .neg_len_gt_cap, .neg_step_two, .neg_inc_before_guard, .neg_second_unguarded_mut => false,
        };
        try t.expectEqual(!expect_eliminated, has_dead_marker);

        var vm = ssa.Interp.init(a, &m, .{});
        const vectors = [_][3]u64{
            .{ 10, 4, 0 },
            .{ 10, 4, 6 }, // exact boundary: len0 + n == cap0
            .{ 10, 4, 5 }, // strict slack: len0 + n < cap0
            .{ 10, 4, 7 }, // off-by-1: triggers grow on last iteration
            .{ 10, 10, 0 }, // zero-trip at cap
            .{ 10, 10, 1 },
            .{ 2, 5, 4 }, // len0 > cap0 wrapping sub
            .{ math.maxInt(u64), math.maxInt(u64) - 4, 4 },
        };
        for (vectors) |v| {
            const want = try (try vm.call(
                orig_id,
                &.{ .{ .word = v[0] }, .{ .word = v[1] }, .{ .word = v[2] } },
            )).bits();
            const got = try (try vm.call(opt_id, &.{ .{ .word = v[0] }, .{ .word = v[1] }, .{ .word = v[2] } })).bits();
            try t.expectEqual(want, got);
        }
    }
}

test "latch-tested conditional-invariant phi requires nonzero trip proof" {
    const t = testing;
    const a = t.allocator;
    for ([_]bool{ false, true }) |guard_nonzero| {
        var b = try ssa.SsaBuilder.init(a, "latch_cond_invar", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const pre = try b.createBlock();
        const head = try b.createBlock();
        const cold = try b.createBlock();
        const latch = try b.createBlock();
        const exit = try b.createBlock();
        const early_ret = try b.createBlock();

        b.switchToBlock(entry);
        const cap0 = try b.param(0);
        const len0 = try b.param(1);
        const n = try b.param(2);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const rem = try b.sub(cap0, len0);
        var ok = try b.bitAnd(try b.cmp(.cmp_ule, len0, cap0), try b.cmp(.cmp_ule, n, rem));
        if (guard_nonzero) ok = try b.bitAnd(ok, try b.cmp(.cmp_ult, zero, n));
        try b.branch(ok, pre, early_ret);

        b.switchToBlock(pre);
        try b.writeVar(0, pre, zero);
        try b.writeVar(1, pre, len0);
        try b.writeVar(2, pre, cap0);
        try b.writeVar(3, pre, zero);
        try b.jump(head);

        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const len = try b.readVar(1, head);
        const cap = try b.readVar(2, head);
        const grew = try b.readVar(3, head);
        try b.writeVar(2, head, cap);
        try b.writeVar(3, head, grew);
        try b.branch(try b.cmp(.cmp_eq, len, cap), cold, latch);

        b.switchToBlock(cold);
        try b.writeVar(2, cold, try b.add(cap, try b.constU64(8)));
        try b.writeVar(3, cold, try b.constU64(0xdead));
        try b.jump(latch);

        b.switchToBlock(latch);
        try b.sealBlock(latch);
        const cur_cap = try b.readVar(2, latch);
        const cur_grew = try b.readVar(3, latch);
        const next_i = try b.add(i, one);
        const next_len = try b.add(len, one);
        try b.writeVar(0, latch, next_i);
        try b.writeVar(1, latch, next_len);
        try b.writeVar(2, latch, cur_cap);
        try b.writeVar(3, latch, cur_grew);
        try b.branch(try b.cmp(.cmp_ult, next_i, n), head, exit);
        try b.sealBlock(head);

        b.switchToBlock(exit);
        try b.ret(cur_grew);
        b.switchToBlock(early_ret);
        try b.ret(try b.constU64(0xff));

        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try @import("../pipeline.zig").optimizeFunc(a, f);
        try ssa.validateFunc(a, f, null);

        var has_dead_marker = false;
        for (f.insts.items(.op), 0..) |op, idx_i| {
            if (op == .const_u64 and f.constValueAt(idx_i) == 0xdead) has_dead_marker = true;
        }
        try t.expectEqual(!guard_nonzero, has_dead_marker);

        var vm = ssa.Interp.init(a, &m, .{});
        for ([_][3]u64{ .{ 10, 10, 0 }, .{ 10, 4, 6 }, .{ 10, 4, 1 }, .{ 10, 4, 0 } }) |v| {
            const want = try (try vm.call(
                orig_id,
                &.{ .{ .word = v[0] }, .{ .word = v[1] }, .{ .word = v[2] } },
            )).bits();
            const got = try (try vm.call(opt_id, &.{ .{ .word = v[0] }, .{ .word = v[1] }, .{ .word = v[2] } })).bits();
            try t.expectEqual(want, got);
        }
    }
}
