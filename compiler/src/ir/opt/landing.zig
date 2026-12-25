//! A body as it stands inside a call that has a landing pad: whatever leaves it by a panic goes on in that pad.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const inliner = @import("inliner.zig");
const A = std.mem.Allocator;
const Function = ssa.Function;
const Id = ssa.ValueId;
const NONE = ssa.NONE;
const testing = std.testing;

/// Whether a panic from call `i` leaves the function.
fn escapes(f: *const Function, i: usize) bool {
    const op = f.insts.items(.op)[i];
    return (op == .call or op == .call_indirect) and !f.unwinds(i);
}

/// How many more instructions `within` needs.
pub fn growth(f: *const Function) usize {
    var n: usize = 3;
    for (0..f.insts.len) |i| n += 5 * @as(usize, @intFromBool(escapes(f, i)));
    return n;
}

/// A copy in which every call has a pad. Those that `f` left without one lead to the last block. It starts with the
/// exception, and its `trap` stands for the jump into the pad of the caller. If the panic stops at that pad, the
/// unwinder has to hear so at each call: it looks for the frame that catches before it enters any pad.
pub fn within(a: A, f: *const Function, landing: ssa.Op.Landing) !Function {
    const starts = try a.alloc(u32, f.blocks.items.len);
    const ends = try a.alloc(u32, starts.len);
    const map = try a.alloc(Id, f.insts.len);
    var at: Id = 0;
    var pieces: u32 = 0;
    var pads: u32 = 0;
    for (f.blocks.items, starts, ends) |b, *start, *end| {
        start.* = pieces;
        for (b.inst_start..b.inst_end) |i| {
            map[i] = at;
            at += 1;
            if (!escapes(f, i)) continue;
            // `unwind`, and the block for what follows.
            at += 2;
            pieces += 1;
            pads += 1;
        }
        end.* = pieces;
        pieces += 1;
    }
    const blocks: inliner.BlockMap = .{ .starts = starts, .ends = ends };
    var out = f.emptyBody();
    try out.insts.ensureTotalCapacity(a, at + 3 * pads + 3);
    var pad = pieces;
    var piece: u32 = 0;
    for (f.blocks.items) |b| {
        for (b.inst_start..b.inst_end) |i| {
            var inst = f.insts.get(i);
            try inliner.relocate(a, &out, f, i, &inst, map, blocks);
            if (inst.op == .caught) inst.aux = @max(inst.aux, @backingInt(landing));
            std.debug.assert(out.insts.len == map[i]);
            out.insts.appendAssumeCapacity(inst);
            if (!escapes(f, i)) continue;
            piece += 1;
            out.insts.appendAssumeCapacity(.{ .op = .unwind, .ty = .void, .rhs = pad, .aux = piece });
            out.insts.appendAssumeCapacity(.{ .op = .block, .ty = .void, .aux = piece });
            pad += 1;
        }
        piece += 1;
    }
    const last = pieces + pads;
    const incoming: u32 = @intCast(out.phi_incomings.items.len);
    for (pieces..last) |id| {
        out.insts.appendAssumeCapacity(.{ .op = .block, .ty = .void, .aux = @intCast(id) });
        try out.phi_incomings.append(a, .{ .block = @intCast(id), .value = @intCast(out.insts.len) });
        out.insts.appendAssumeCapacity(.{ .op = .caught, .ty = .ptr, .aux = @backingInt(landing) });
        out.insts.appendAssumeCapacity(.{ .op = .jump, .ty = .void, .aux = last });
    }
    out.insts.appendAssumeCapacity(.{ .op = .block, .ty = .void, .aux = last });
    // Where every call has a pad of its own, nothing comes here, and the caller's pad goes away with this block.
    out.insts.appendAssumeCapacity(if (pads == 0)
        .makeConst(.ptr, 0)
    else
        .{ .op = .phi, .ty = .ptr, .lhs = incoming, .rhs = pads, .aux = last });
    out.insts.appendAssumeCapacity(.{ .op = .trap, .ty = .void });
    try out.blocks.ensureTotalCapacity(a, last + 1);
    try inliner.rebuildBlocks(a, &out);
    return out;
}

test "a body inside a call with a pad sends each of its panics there" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Two calls in one block, one with a pad of its own, and one that never returns.
    var b = try ssa.SsaBuilder.init(a, "body", &.{.u64}, .u64);
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.call(1, .u64, &.{x});
    const z = try b.call(1, .u64, &.{y});
    const good = try b.createBlock();
    const bad = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, y, z), good, bad);
    b.switchToBlock(bad);
    _ = try b.call(2, .void, &.{});
    try b.trap();
    b.switchToBlock(good);
    const normal = try b.createBlock();
    const own = try b.createBlock();
    const w = try b.call(1, .u64, &.{z});
    try b.unwind(normal, own);
    b.switchToBlock(own);
    const object = try b.reinterpret(try b.caught(.cleanup), .u64);
    _ = try b.call(3, .void, &.{object});
    try b.trap();
    b.switchToBlock(normal);
    try b.ret(try b.add(w, y));
    const f = try b.finish();
    for ([_]ssa.Op.Landing{ .cleanup, .catch_all }) |landing| {
        const g = try within(a, &f, landing);
        try testing.expect(g.insts.len <= f.insts.len + growth(&f));
        try ssa.validateFunc(a, &g, null);
        var calls: usize = 0;
        for (g.insts.items(.op), g.insts.items(.aux), 0..) |op, aux, i| switch (op) {
            .call => {
                calls += 1;
                try testing.expect(g.unwinds(i));
            },
            .caught => try testing.expectEqual(@backingInt(landing), aux),
            else => {},
        };
        try testing.expectEqual(5, calls);
        const last = g.blocks.items[g.blocks.items.len - 1];
        try testing.expectEqual(.phi, g.insts.items(.op)[last.inst_start + 1]);
        try testing.expectEqual(4, g.phiArgsOf(last.inst_start + 1).len);
        try testing.expectEqual(.trap, g.insts.items(.op)[last.inst_end - 1]);
    }
}

test "a call with a pad takes in a body from which no panic comes, or one, and the pad stays only for that one" {
    const a = testing.allocator;
    for ([_]bool{ false, true }) |out| {
        errdefer std.debug.print("a panic comes out: {}\n", .{out});
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var caller = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
        defer caller.deinit();
        caller.switchToBlock(try caller.createBlock());
        const x = try caller.param(0);
        const normal = try caller.createBlock();
        const pad = try caller.createBlock();
        const got = try caller.call(1, .u64, &.{x});
        try caller.unwind(normal, pad);
        caller.switchToBlock(normal);
        try caller.ret(got);
        caller.switchToBlock(pad);
        const object = try caller.reinterpret(try caller.caught(.cleanup), .u64);
        _ = try caller.call(3, .void, &.{object});
        try caller.trap();
        _ = try m.addFunction(a, try caller.finish());
        var b = try ssa.SsaBuilder.init(a, "body", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const next = try b.createBlock();
        const y = try b.call(2, .u64, &.{p});
        if (out) try b.jump(next) else {
            const own = try b.createBlock();
            try b.unwind(next, own);
            b.switchToBlock(own);
            _ = try b.caught(.cleanup);
            try b.trap();
        }
        b.switchToBlock(next);
        try b.ret(try b.add(y, p));
        _ = try m.addFunction(a, try b.finish());
        for ([_][]const u8{ "outside", "onward" }) |name| {
            var other = try ssa.SsaBuilder.init(a, name, &.{.u64}, .u64);
            defer other.deinit();
            other.switchToBlock(try other.createBlock());
            const v = try other.param(0);
            try other.ret(try other.call(@intCast(m.functions.items.len), .u64, &.{v}));
            _ = try m.addFunction(a, try other.finish());
        }
        try testing.expect(try inliner.inlineSmallFunctions(a, &m, 64) != 0);
        try ssa.validateModule(a, &m);
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const f = &m.functions.items[0];
        _ = try @import("cfg.zig").simplify(a, f, arena.allocator(), null);
        try ssa.validateModule(a, &m);
        var onward: usize = 0;
        for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| onward += @intFromBool(op == .call and aux == 3);
        try testing.expectEqual(@intFromBool(out), onward);
        try testing.expectEqual(1, std.mem.countScalar(ssa.Op, f.insts.items(.op), .caught));
    }
}
