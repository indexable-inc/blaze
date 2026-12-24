//! `x == 1 or x == 3 or x == 5 …`, as `match` writes it: one test of the range and one of a bit in a mask. A chain of
//! comparisons costs two instructions for each member and a branch that history has to predict.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cfg = @import("cfg.zig");
const thread = @import("thread.zig");
const Plan = @import("rewrite.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;

/// Two members are two comparisons, and nothing is shorter.
const fewest = 3;

/// The question at the end of a block: whether `x` is `member`.
const Question = struct { x: Id, member: u64, hit: Block, miss: Block };

fn question(f: *const F, b: Block) ?Question {
    const end = f.terminator(b);
    if (end.op != .branch or end.rhs == end.aux or end.lhs >= f.insts.len) return null;
    const test_ = f.insts.get(end.lhs);
    if (test_.op != .cmp_eq and test_.op != .cmp_ne) return null;
    for ([_][2]Id{ .{ test_.lhs, test_.rhs }, .{ test_.rhs, test_.lhs } }) |pair| {
        if (f.insts.items(.op)[pair[1]] != .const_u64 or !f.insts.items(.ty)[pair[0]].isInt()) continue;
        const eq = test_.op == .cmp_eq;
        return .{ .x = pair[0], .member = f.constValueAt(pair[1]), .hit = if (eq) end.rhs else end.aux, .miss = if (eq) end.aux else end.rhs };
    }
    return null;
}

/// Whether the block only asks, so that it may run although an earlier member was found.
fn asks(f: *const F, b: Block) bool {
    const info = f.blocks.items[b];
    for (f.insts.items(.op)[info.inst_start + 1 .. info.inst_end - 1]) |op| switch (op) {
        .const_u64, .cmp_eq, .cmp_ne, .copy, .nop => {},
        else => return false,
    };
    return true;
}

/// Whether the phis of `to` are the same from both.
fn alike(f: *const F, to: Block, x: Block, y: Block) bool {
    var phi = f.blocks.items[to].inst_start + 1;
    while (f.insts.items(.op)[phi] == .phi) : (phi += 1) {
        var values: [2]Id = undefined;
        for (f.phiArgsOf(phi)) |arg| {
            if (arg.block == x) values[0] = arg.value;
            if (arg.block == y) values[1] = arg.value;
        }
        if (values[0] != values[1]) return false;
    }
    return true;
}

/// Whether nothing that the phis of `to` read from `from` is made in one of `blocks`.
fn outside(f: *const F, to: Block, from: Block, blocks: []const Block) bool {
    var phi = f.blocks.items[to].inst_start + 1;
    while (f.insts.items(.op)[phi] == .phi) : (phi += 1) {
        for (f.phiArgsOf(phi)) |arg| {
            if (arg.block != from) continue;
            for (blocks) |b| {
                const info = f.blocks.items[b];
                if (arg.value >= info.inst_start and arg.value < info.inst_end) return false;
            }
        }
    }
    return true;
}

pub fn candidate(f: *const F) bool {
    var found: usize = 0;
    for (0..f.blocks.items.len) |b| {
        found += @intFromBool(question(f, @intCast(b)) != null);
        if (found == fewest) return true;
    }
    return false;
}

pub fn run(a: A, f: *F, scratch: A) !bool {
    var changed = false;
    for (0..f.blocks.items.len) |first| changed = try chain(a, f, @intCast(first), scratch) or changed;
    if (!changed) return false;
    _ = try cfg.simplify(a, f, scratch, null);
    try dropComparisons(f, scratch);
    return true;
}

/// Nothing removes dead code after this, and the comparisons that a chain asked have no reader any more.
fn dropComparisons(f: *F, scratch: A) !void {
    const read = try scratch.alloc(bool, f.insts.len);
    defer scratch.free(read);
    @memset(read, false);
    for (0..f.insts.len) |i| {
        var inputs = f.operands(i);
        while (inputs.next()) |input| if (input.value < read.len) {
            read[input.value] = true;
        };
    }
    for (f.insts.items(.op), read, 0..) |op, used, i| {
        if (!used and (op == .cmp_eq or op == .cmp_ne)) f.insts.set(i, .{ .op = .nop, .ty = .void });
    }
}

fn chain(a: A, f: *F, first: Block, scratch: A) !bool {
    const start = question(f, first) orelse return false;
    if (start.hit == first or start.miss == first) return false;
    // It begins where no longer one goes through this block.
    var blocks: [64]Block = undefined;
    var n: usize = 1;
    blocks[0] = first;
    var last = start;
    var low = start.member;
    var high = start.member;
    var members: [64]u64 = undefined;
    members[0] = start.member;
    while (n < blocks.len) {
        const b = last.miss;
        if (b == last.hit or f.blocks.items[b].preds_len != 1 or !asks(f, b)) break;
        const next = question(f, b) orelse break;
        if (next.x != start.x or next.hit != start.hit or next.miss == b or next.miss == first or !alike(f, start.hit, first, b)) break;
        if (@max(high, next.member) - @min(low, next.member) > 63) break;
        low = @min(low, next.member);
        high = @max(high, next.member);
        members[n] = next.member;
        blocks[n] = b;
        n += 1;
        last = next;
    }
    if (n < fewest or start.hit == last.miss) return false;
    const chosen = blocks[0..n];
    const guard = chosen[n - 2];
    const end = chosen[n - 1];
    if (!outside(f, last.miss, end, chosen[n - 1 ..])) return false;
    // No subtraction where the values are small anyway.
    const base = if (high < 64) 0 else low;
    var mask: u64 = 0;
    for (members[0..n]) |member| mask |= @as(u64, 1) << @intCast(member - base);

    for (chosen[0 .. n - 1]) |b| thread.leave(f, start.hit, b);
    for (chosen[0 .. n - 2], chosen[1 .. n - 1]) |b, next| jump(f, b, next);
    try thread.arrive(a, f, last.miss, end, guard, &.{}, 0);

    var plan: Plan = .{ .a = scratch, .base = f.insts.len };
    defer plan.deinit();
    const at_guard = f.blocks.items[guard].inst_end - 1;
    const from = if (base == 0) start.x else try plan.immediate(.sub, start.x, base);
    const inside = try plan.emit(.{ .op = .cmp_ule, .ty = .i1, .lhs = from, .rhs = try plan.emit(ssa.Inst.makeConst(.u64, high - base)) });
    try plan.stage(at_guard, .insert);
    const at_end = f.blocks.items[end].inst_end - 1;
    const bits = try plan.binary(.lsr, try plan.emit(ssa.Inst.makeConst(.u64, mask)), from);
    const member = try plan.immediate(.bit_and, bits, 1);
    try plan.stage(at_end, .insert);
    f.insts.set(at_guard, .{ .op = .branch, .ty = .void, .lhs = inside, .rhs = end, .aux = last.miss });
    f.insts.set(at_end, .{ .op = .branch, .ty = .void, .lhs = member, .rhs = start.hit, .aux = last.miss });
    _ = try plan.commit(a, f);
    return true;
}

fn jump(f: *F, b: Block, to: Block) void {
    f.insts.set(f.blocks.items[b].inst_end - 1, .{ .op = .jump, .ty = .void, .aux = to });
}

test "membership in a set of small constants is what the comparisons said, and asks two questions" {
    const t = std.testing;
    const max = std.math.maxInt(u64);
    for ([_][]const u64{
        &.{ 1, 3, 5, 7, 8, 10, 12 },
        &.{ ' ', '\t', '\n', '\r' },
        &.{ 63, 0, 31 },
        &.{ 64, 1, 2 },
        &.{ max, max - 63, max - 7 },
        &.{ 1000, 1000, 1001, 1063 },
        // The last one is too far away and stays a comparison.
        &.{ 'a', 'b', 'c', 7 },
        // Too few.
        &.{ 4, 9 },
        &.{ 0, 64, 128 },
    }, [_]usize{ 2, 2, 2, 2, 2, 2, 3, 2, 3 }) |members, branches| for ([_]bool{ false, true }) |inverted| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "set", &.{.u64}, .u64);
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const hit = try b.createBlock();
        const join = try b.createBlock();
        try b.declareVar(0, .u64);
        var here: Block = 0;
        for (members) |member| {
            const next = try b.createBlock();
            try b.writeVar(0, here, try b.constU64(5));
            const is = try b.cmp(if (inverted) .cmp_ne else .cmp_eq, x, try b.constU64(member));
            if (inverted) try b.branch(is, next, hit) else try b.branch(is, hit, next);
            b.switchToBlock(next);
            here = next;
        }
        try b.writeVar(0, here, try b.constU64(6));
        try b.jump(join);
        b.switchToBlock(hit);
        try b.writeVar(0, hit, try b.constU64(7));
        try b.jump(join);
        b.switchToBlock(join);
        try b.ret(try b.readVar(0, join));
        var f = try b.finish();
        _ = try run(a, &f, a);
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(branches, std.mem.countScalar(ssa.Op, f.insts.items(.op), .branch));
        if (branches == 2 and members.len > 2) for (f.insts.items(.op)) |op| try t.expect(op != .cmp_eq and op != .cmp_ne);
        const m: ssa.Module = .{};
        for (members) |near| for ([_]u64{ 0, 1, 2, 63, 64, 65, max }) |off| for ([_]u64{ near +% off, near -% off, off }) |value| {
            const want: u64 = if (std.mem.findScalar(u64, members, value) != null) 7 else 6;
            var i = ssa.Interp.init(a, &m, .{});
            errdefer std.debug.print("{any}: {d}\n", .{ members, value });
            try t.expectEqual(want, try (try i.run(&f, &.{.{ .word = value }})).bits());
        };
    };
}
