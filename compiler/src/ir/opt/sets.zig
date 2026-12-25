//! `x == 1 or x == 3 or x == 5 …`, as `match` writes it: one test of the range and one of a bit in a mask. A chain of
//! comparisons costs two instructions for each member and a branch that history has to predict. And `1 <= x and x <= 5`,
//! which is one comparison of `x - 1`.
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
        return .{
            .x = pair[0],
            .member = f.constValueAt(pair[1]),
            .hit = if (eq) end.rhs else end.aux,
            .miss = if (eq) end.aux else end.rhs,
        };
    }
    return null;
}

/// Whether the block only asks, so that it may run although an earlier member was found.
fn asks(f: *const F, b: Block) bool {
    const info = f.blocks.items[b];
    for (f.insts.items(.op)[info.inst_start + 1 .. info.inst_end - 1]) |op| switch (op) {
        .const_u64, .cmp_eq, .cmp_ne, .cmp_ult, .cmp_ule, .copy, .nop => {},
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
        while (inputs.next()) |input| {
            if (input.value < read.len) {
                read[input.value] = true;
            }
        }
    }
    for (f.insts.items(.op), read, 0..) |op, used, i| {
        if (!used and (op == .cmp_eq or op == .cmp_ne or op == .cmp_ult or op == .cmp_ule)) {
            f.insts.set(i, .{ .op = .nop, .ty = .void });
        }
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
        if (next.x != start.x or
            next.hit != start.hit or
            next.miss == b or
            next.miss == first or
            !alike(f, start.hit, first, b))
        {
            break;
        }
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
    // No subtraction where the values are small anyway.
    const base = if (high < 64) 0 else low;
    var mask: u64 = 0;
    for (members[0..n]) |member| mask |= @as(u64, 1) << @intCast(member - base);

    for (chosen[0 .. n - 1]) |b| thread.leave(f, start.hit, b);
    for (chosen[0 .. n - 2], chosen[1 .. n - 1]) |b, next| jump(f, b, next);
    try thread.arrive(a, f, last.miss, end, guard, &.{}, 0);

    // Each block runs now whatever those before it found.
    for (chosen[1..]) |b| {
        for (f.blocks.items[b].inst_start + 1..f.blocks.items[b].inst_end - 1) |i| ssa.unsay(f, @intCast(i));
    }
    var plan: Plan = .{ .a = scratch, .base = f.insts.len };
    defer plan.deinit();
    const at_guard = f.blocks.items[guard].inst_end - 1;
    // There is a way around the last block now, and what it made may be read behind it.
    const info = f.blocks.items[end];
    const moved = try scratch.alloc(Id, info.inst_end - info.inst_start - 2);
    defer scratch.free(moved);
    for (moved, info.inst_start + 1..) |*to, i| to.* = try plan.emit(f.insts.get(i));
    const from = if (base == 0) start.x else try plan.immediate(.sub, start.x, base);
    const inside = try plan.emit(.{
        .op = .cmp_ule,
        .ty = .i1,
        .lhs = from,
        .rhs = try plan.emit(ssa.Inst.makeConst(.u64, high - base)),
    });
    try plan.stage(at_guard, .insert);
    for (moved, info.inst_start + 1..) |to, i| try plan.replace(@intCast(i), to);
    const at_end = f.blocks.items[end].inst_end - 1;
    const bits = try plan.binary(.lsr, try plan.emit(ssa.Inst.makeConst(.u64, mask)), from);
    const member = try plan.immediate(.bit_and, bits, 1);
    try plan.stage(at_end, .insert);
    f.insts.set(at_guard, .{ .op = .branch, .ty = .void, .lhs = inside, .rhs = end, .aux = last.miss });
    f.insts.set(at_end, .{ .op = .branch, .ty = .void, .lhs = member, .rhs = start.hit, .aux = last.miss });
    _ = try plan.commit(a, f);
    return true;
}

/// The words from `low` on, `more` besides the first. They go on at zero behind the greatest.
const Span = struct {
    low: u64,
    more: u64,

    const all = std.math.maxInt(u64);

    fn others(s: Span) ?Span {
        return if (s.more == all) null else .{ .low = s.low +% s.more +% 1, .more = all - s.more - 1 };
    }

    /// What is in both, if that is a span as well.
    fn meet(a: Span, b: Span) ?Span {
        // Counted from the first of `a`.
        const start = b.low -% a.low;
        const end, const wraps = @addWithOverflow(start, b.more);
        if (wraps == 0) return if (start > a.more) null else .{ .low = b.low, .more = @min(a.more, end) - start };
        return if (start > a.more) .{ .low = a.low, .more = @min(a.more, end) } else null;
    }
};

/// The words that `x` may be when `cond` is `truth`.
fn span(f: *const F, cond: Id, truth: bool) ?struct { x: Id, words: Span } {
    if (cond >= f.insts.len) return null;
    const test_ = f.insts.get(cond);
    if (test_.op != .cmp_eq and test_.op != .cmp_ne and test_.op != .cmp_ult and test_.op != .cmp_ule) return null;
    const right = f.insts.items(.op)[test_.rhs] == .const_u64;
    var x = if (right) test_.lhs else test_.rhs;
    const c = if (right) test_.rhs else test_.lhs;
    if (f.insts.items(.op)[c] != .const_u64 or f.insts.items(.ty)[x] != .u64) return null;
    const n = f.constValueAt(c);
    // `x < n` is what `n <= x` is not, and `n < x` what `x <= n` is not.
    const up_to: Span = .{ .low = 0, .more = n };
    const from: Span = .{ .low = n, .more = Span.all - n };
    var words: Span = switch (test_.op) {
        .cmp_eq => .{ .low = n, .more = 0 },
        .cmp_ne => (Span{ .low = n, .more = 0 }).others().?,
        .cmp_ule => if (right) up_to else from,
        else => (if (right) from else up_to).others() orelse return null,
    };
    if (!truth) words = words.others() orelse return null;
    const made = f.insts.get(x);
    if ((made.op == .sub or made.op == .add) and
        f.insts.items(.op)[made.rhs] == .const_u64 and
        f.insts.items(.ty)[made.lhs] == .u64)
    {
        const by = f.constValueAt(made.rhs);
        words.low = if (made.op == .sub) words.low +% by else words.low -% by;
        x = made.lhs;
    }
    return .{ .x = x, .words = words };
}

pub fn bounded(f: *const F) bool {
    var found: usize = 0;
    for (0..f.blocks.items.len) |b| {
        const end = f.terminator(@intCast(b));
        found += @intFromBool(end.op == .branch and span(f, end.lhs, true) != null);
        if (found == 2) return true;
    }
    return false;
}

/// Two comparisons of one word that lead to the same place when one of them fails are one.
pub fn ranges(a: A, f: *F, scratch: A) !bool {
    var changed = false;
    for (0..f.blocks.items.len) |first| changed = try range(a, f, @intCast(first), scratch) or changed;
    if (!changed) return false;
    _ = try cfg.simplify(a, f, scratch, null);
    try dropComparisons(f, scratch);
    return true;
}

fn range(a: A, f: *F, first: Block, scratch: A) !bool {
    const start = f.terminator(first);
    if (start.op != .branch or start.rhs == start.aux) return false;
    for ([_]bool{ true, false }) |truth| {
        const second = if (truth) start.rhs else start.aux;
        const out = if (truth) start.aux else start.rhs;
        if (second == first or out == first or f.blocks.items[second].preds_len != 1 or !asks(f, second)) continue;
        const end = f.terminator(second);
        if (end.op != .branch or
            end.rhs == end.aux or
            (end.rhs != out and end.aux != out) or
            !alike(f, out, first, second))
        {
            continue;
        }
        const one = span(f, start.lhs, truth) orelse continue;
        const other = span(f, end.lhs, end.aux == out) orelse continue;
        if (one.x != other.x) continue;
        const words = one.words.meet(other.words) orelse continue;
        const in = if (end.aux == out) end.rhs else end.aux;
        if (in == second) continue;
        thread.leave(f, out, first);
        jump(f, first, second);
        // The block runs whatever the first comparison said.
        const info = f.blocks.items[second];
        for (info.inst_start + 1..info.inst_end - 1) |i| ssa.unsay(f, @intCast(i));
        var plan: Plan = .{ .a = scratch, .base = f.insts.len };
        defer plan.deinit();
        const from = if (words.low == 0) one.x else try plan.immediate(.sub, one.x, words.low);
        const inside = try plan.emit(.{
            .op = .cmp_ule,
            .ty = .i1,
            .lhs = from,
            .rhs = try plan.emit(ssa.Inst.makeConst(.u64, words.more)),
        });
        const at = info.inst_end - 1;
        try plan.stage(at, .insert);
        f.insts.set(at, .{ .op = .branch, .ty = .void, .lhs = inside, .rhs = in, .aux = out });
        _ = try plan.commit(a, f);
        return true;
    }
    return false;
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
    }, [_]usize{ 2, 2, 2, 2, 2, 2, 3, 2, 3 }) |members, branches| {
        for ([_]bool{ false, true }) |inverted| {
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
            if (branches == 2 and members.len > 2) {
                for (f.insts.items(.op)) |op| try t.expect(op != .cmp_eq and op != .cmp_ne);
            }
            const m: ssa.Module = .{};
            for (members) |near| {
                for ([_]u64{ 0, 1, 2, 63, 64, 65, max }) |off| {
                    for ([_]u64{ near +% off, near -% off, off }) |value| {
                        const want: u64 = if (std.mem.findScalar(u64, members, value) != null) 7 else 6;
                        var i = ssa.Interp.init(a, &m, .{});
                        errdefer std.debug.print("{any}: {d}\n", .{ members, value });
                        try t.expectEqual(want, try (try i.run(&f, &.{.{ .word = value }})).bits());
                    }
                }
            }
        }
    }
}

test "what the last question of a chain made is still made on the way around it" {
    const t = std.testing;
    // The guard goes past the last question where the word is outside of the range.
    for ([_]enum { constant, answer, phi, behind }{ .constant, .answer, .phi, .behind }) |read| {
        errdefer std.debug.print("{t}\n", .{read});
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "set", &.{ .u64, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const hit = try b.createBlock();
        const join = try b.createBlock();
        var here: Block = 0;
        var number: Id = undefined;
        var is: Id = undefined;
        for ([_]u64{ 1, 3, 5, 9 }) |member| {
            const next = if (member == 9 and read == .phi) join else try b.createBlock();
            number = try b.constU64(member);
            is = try b.cmp(.cmp_eq, x, number);
            try b.writeVar(0, here, number);
            try b.branch(is, hit, next);
            b.switchToBlock(next);
            here = next;
        }
        if (read != .phi) {
            if (read == .behind) {
                const far = try b.createBlock();
                try b.branch(try b.cmp(.cmp_ult, try b.param(1), x), far, join);
                try b.writeVar(0, here, x);
                b.switchToBlock(far);
                here = far;
            }
            try b.writeVar(0, here, if (read == .answer) try b.reinterpret(is, .u64) else try b.add(number, x));
            try b.jump(join);
        }
        b.switchToBlock(hit);
        try b.writeVar(0, hit, try b.constU64(700));
        try b.jump(join);
        b.switchToBlock(join);
        try b.ret(try b.readVar(0, join));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        var old = try f.clone(a);
        try ssa.validateFunc(a, &f, null);
        try t.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        const m: ssa.Module = .{};
        for (0..12) |value| {
            for ([_]u64{ 0, 100 }) |other| {
                const words = [_]ssa.Interp.Value{ .{ .word = value }, .{ .word = other } };
                var before = ssa.Interp.init(a, &m, .{});
                var after = ssa.Interp.init(a, &m, .{});
                try t.expectEqual(try (try before.run(&old, &words)).bits(), try (try after.run(&f, &words)).bits());
            }
        }
    }
}

test "two bounds of a word are one comparison, and say what they said" {
    const t = std.testing;
    const max = std.math.maxInt(u64);
    const edges = [_]u64{ 0, 1, 2, 47, 48, 49, 57, 58, 126, 127, max - 1, max };
    const Bound = struct { op: ssa.Op, n: u64, left: bool, truth: bool };
    var joined: usize = 0;
    for ([_]ssa.Op{ .cmp_eq, .cmp_ne, .cmp_ult, .cmp_ule }) |op| {
        for ([_]u64{ 0, 48, max }) |low| {
            for (0..16) |form| {
                for ([_]ssa.Op{ .cmp_ne, .cmp_ult, .cmp_ule }) |op2| {
                    for ([_]u64{ 1, 57, 48 }) |high| {
                        const bounds = [2]Bound{
                            .{ .op = op, .n = low, .left = form & 1 != 0, .truth = form & 2 != 0 },
                            .{ .op = op2, .n = high, .left = form & 4 != 0, .truth = form & 8 != 0 },
                        };
                        var arena = std.heap.ArenaAllocator.init(t.allocator);
                        defer arena.deinit();
                        const a = arena.allocator();
                        var b = try ssa.SsaBuilder.init(a, "range", &.{.u64}, .u64);
                        b.switchToBlock(try b.createBlock());
                        const x = try b.param(0);
                        const out = try b.createBlock();
                        for (bounds, 0..) |bound, i| {
                            const next = try b.createBlock();
                            const n = try b.constU64(bound.n);
                            // The second one asks about the word behind it.
                            const y = if (i == 1 and form == 5) try b.sub(x, try b.constU64(3)) else x;
                            const is = if (bound.left) try b.cmp(bound.op, n, y) else try b.cmp(bound.op, y, n);
                            if (bound.truth) try b.branch(is, next, out) else try b.branch(is, out, next);
                            b.switchToBlock(next);
                        }
                        try b.ret(try b.constU64(1));
                        b.switchToBlock(out);
                        try b.ret(try b.constU64(2));
                        var f = try b.finish();
                        var old = try f.clone(a);
                        const changed = try ranges(a, &f, a);
                        joined += @intFromBool(changed);
                        try ssa.validateFunc(a, &f, null);
                        try t.expectEqual(
                            @as(usize, if (changed) 1 else 2),
                            std.mem.countScalar(ssa.Op, f.insts.items(.op), .branch),
                        );
                        const m: ssa.Module = .{};
                        for (edges) |value| {
                            errdefer std.debug.print("{any}: {d}\n", .{ bounds, value });
                            var before = ssa.Interp.init(a, &m, .{});
                            var after = ssa.Interp.init(a, &m, .{});
                            const word: ssa.Interp.Value = .{ .word = value };
                            try t.expectEqual(
                                try (try before.run(&old, &.{word})).bits(),
                                try (try after.run(&f, &.{word})).bits(),
                            );
                        }
                    }
                }
            }
        }
    }
    try t.expect(joined > 100);
}
