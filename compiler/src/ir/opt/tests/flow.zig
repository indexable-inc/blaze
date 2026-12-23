//! What the walk with facts decides, and what it must leave.
const std = @import("std");
const ssa = @import("../../ssa/mod.zig");
const flow = @import("../flow.zig");

test "flow needs the guarded edge to reach a masked induction increment" {
    const a = std.testing.allocator;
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
        _ = try flow.run(a, &f, a);
        try ssa.validateFunc(a, &f, null);
        try std.testing.expectEqual(guarded, std.mem.findScalar(ssa.Op, f.insts.items(.op), .bit_and) == null);
    }
}

test "flow canonicalizes Range::next loop and proves bounded accumulator overflow dead" {
    const t = std.testing;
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
    try t.expect(std.mem.findScalar(ssa.Op, ops, .select) == null);
    try t.expect(std.mem.findScalar(ssa.Op, ops, .trap) == null);
    // Counted loop must now be recognized by SCEV (either stride 1 or unrolled by autovec)!
    var found_loop = false;
    for (1..f.blocks.items.len) |h| {
        if (@import("../scev.zig").analyze(&f, @intCast(h))) |l| {
            if (l.stride > 0 and l.trips(&f) != null) found_loop = true;
        }
    }
    try t.expect(found_loop);
}

fn guard(m: *const ssa.Module, args: [5]u64) !u64 {
    var i = ssa.Interp.init(std.testing.allocator, m, .{});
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
    const a = std.testing.allocator;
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
        const inputs = [_]u64{ 0, 1, 2, 3, seed, std.math.maxInt(u64) };
        var cases: [432]struct { args: [5]u64, result: u64 } = undefined;
        var n: usize = 0;
        for (inputs) |x| for (inputs) |y| for (inputs) |z| for (0..2) |target| {
            const args = [5]u64{ x, y, z, 0, target };
            cases[n] = .{ .args = args, .result = try guard(&m, args) };
            n += 1;
        };
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        // Two reads of a length are one value first.
        _ = try @import("../pass.zig").optimizePass(.release, a, f, arena.allocator(), &.{}, false, null);
        _ = try flow.run(a, f, arena.allocator());
        try ssa.validateFunc(a, f, null);
        for (0..f.blocks.items.len) |at| {
            const end = f.terminator(@intCast(at));
            if (end.op != .ret or f.insts.items(.op)[end.lhs] != .const_u64) continue;
            decided += @intCast(f.constValueAt(end.lhs));
        }
        for (cases) |case| try std.testing.expectEqual(case.result, try guard(&m, case.args));
    }
    try std.testing.expect(decided > 8);
}
