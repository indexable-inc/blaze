//! Several tests of what is left, one behind the other, are one test for all of it.
//!
//! Each append asks whether the vector has room and grows it if not. Three appends of 1, 8 and 1 bytes ask
//! `cap - len < 1`, `cap - (len + 1) < 8` and `cap - (len + 9) < 1`. Where nobody grew in between, all three are no
//! exactly if `cap - len` is at least 10. So that is asked first, and if it is so a copy of the way behind the tests
//! runs, without them. Otherwise everything is asked as before: growth, order and panics do not change.
//!
//! Why the copy may leave a test out: along the way on which no test said "not enough", each left side is `d - c` with
//! the first left side `d` and a constant `c`, modulo 2^64. From `d >= c + n` follows `c <= d`, so `d - c` does not
//! wrap, and is at least `n`. It does not matter what `d` is made of, or whether its own subtraction wrapped.
//!
//! The way is a chain of blocks, so the copy is one block. Appends qualify only where growth is rare.
//! In a loop, consecutive corrections below zero and above a bound can use a single unsigned test instead.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cfg = @import("cfg.zig");
const repair = @import("repair.zig");
const frequency = ssa.frequency;
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;
const math = std.math;
const mem = std.mem;

/// The most instructions that a copy may have for each test that it saves.
const most = 48;
/// Constants up to this never wrap when some are added.
const limit = 1 << 32;
/// How much more seldom the arm must be that finds too little.
const rarer = 8;

/// `plus - minus + at`, where `minus` may be nothing.
const Left = struct { plus: Id, minus: Id = NONE, at: u64 };
/// On `enough` at least `needs` is left. What is left is `whole - part`, or `whole` alone.
const Test = struct { left: Left, whole: Id, part: Id = NONE, needs: u64, enough: Block, short: Block };
/// The first test of a way that has more, and what they need together.
const Joined = struct { first: Test, needs: u64 };
/// One unsigned comparison gets to `behind` without taking any of the side paths.
const Bypass = struct { whole: Id, part: Id = NONE, bound: u64, below: bool, behind: Block };

const Way = struct {
    f: *const F,
    a: A,
    often: []const u32,
    tree: *const ssa.DomInfo,
    first: Block,
    /// A test for equality does not say which side is the end. The first one is read in one way and then in the other,
    /// and those behind it as the first.
    turned: bool = false,
    end: Id = NONE,
    blocks: std.ArrayListUnmanaged(Block) = .empty,
    /// What each phi of these blocks is on this way.
    phis: std.AutoHashMapUnmanaged(Id, Id) = .empty,

    fn sum(w: *const Way, v: Id) struct { from: Id, at: u64 } {
        const f = w.f;
        var from = v;
        var at: u64 = 0;
        while (true) {
            const x = f.insts.get(from);
            if (x.ty != .u64) return .{ .from = from, .at = at };
            switch (x.op) {
                .phi => from = w.phis.get(from) orelse return .{ .from = from, .at = at },
                .copy => from = x.lhs,
                .add, .sub => {
                    if (f.insts.items(.op)[x.rhs] != .const_u64) return .{ .from = from, .at = at };
                    const n = f.constValueAt(x.rhs);
                    at = if (x.op == .add) at +% n else at -% n;
                    from = x.lhs;
                },
                else => return .{ .from = from, .at = at },
            }
        }
    }

    fn difference(w: *const Way, l: Id, r: Id, at: u64) Left {
        const plus = w.sum(l);
        const minus = w.sum(r);
        return .{ .plus = plus.from, .minus = minus.from, .at = at +% plus.at -% minus.at };
    }

    fn left(w: *const Way, v: Id) Left {
        const s = w.sum(v);
        const x = w.f.insts.get(s.from);
        return if (x.op == .sub and x.ty == .u64) w.difference(x.lhs, x.rhs, s.at) else .{ .plus = s.from, .at = s.at };
    }

    fn testAt(w: *const Way, b: Block) ?Test {
        const f = w.f;
        const end = f.terminator(b);
        if (end.op != .branch or end.rhs == end.aux) return null;
        const x = f.insts.get(end.lhs);
        const compares = switch (x.op) {
            .cmp_ult, .cmp_ule, .cmp_eq, .cmp_ne => true,
            else => false,
        };
        if (!compares or f.insts.items(.ty)[x.lhs] != .u64 or f.insts.items(.ty)[x.rhs] != .u64) return null;
        const l = w.constant(x.lhs);
        const r = w.constant(x.rhs);
        var t: Test = .{
            .left = undefined,
            .whole = if (r != null) x.lhs else x.rhs,
            .needs = 1,
            .enough = end.aux,
            .short = end.rhs,
        };
        var short_if_true = true;
        switch (x.op) {
            .cmp_ult => if (r) |n| {
                t.needs = n;
            } else {
                short_if_true = false;
                t.needs = (l orelse return null) +% 1;
            },
            .cmp_ule => if (r) |n| {
                t.needs = n +% 1;
            } else {
                short_if_true = false;
                t.needs = l orelse return null;
            },
            .cmp_eq, .cmp_ne => {
                short_if_true = x.op == .cmp_eq;
                if (r orelse 0 != 0) return null;
                if (r == null) t.part = x.lhs;
            },
            else => unreachable,
        }
        if (t.part == NONE) t.left = w.left(t.whole) else {
            t.left = w.difference(t.whole, t.part, 0);
            if (if (w.end == NONE) w.turned else t.left.plus != w.end) {
                mem.swap(Id, &t.whole, &t.part);
                t.left = w.difference(t.whole, t.part, 0);
            }
        }
        if (!short_if_true) mem.swap(Block, &t.enough, &t.short);
        if (t.needs == 0 or t.needs >= limit) return null;
        return if (@as(u64, w.often[t.short]) * rarer <= w.often[b]) t else null;
    }

    /// From the first block to the last one that asks for more of the same.
    fn follow(w: *Way, taken: []const bool) !?Joined {
        const f = w.f;
        const first = w.testAt(w.first) orelse return null;
        w.end = first.left.plus;
        var needs = first.needs;
        // As far as the last test.
        var length: usize = 0;
        var on = first.enough;
        var from = w.first;
        var size: usize = 0;
        var room: usize = most;
        while (try w.enter(from, on, taken)) {
            const info = f.blocks.items[on];
            size += info.inst_end - info.inst_start;
            if (size > room) break;
            from = on;
            const end = f.terminator(on);
            if (end.op == .jump) {
                on = end.aux;
                continue;
            }
            const next = w.testAt(on) orelse break;
            const less = first.left.at -% next.left.at;
            if (next.left.plus != first.left.plus or next.left.minus != first.left.minus or less >= limit) break;
            needs = @max(needs, less + next.needs);
            length = w.blocks.items.len;
            room += most;
            on = next.enough;
        }
        w.blocks.shrinkRetainingCapacity(length);
        return if (length == 0) null else .{ .first = first, .needs = needs };
    }

    fn constant(w: *const Way, v: Id) ?u64 {
        return if (w.f.insts.items(.op)[v] == .const_u64) w.f.constValueAt(v) else null;
    }

    /// A nonnegative x passes either a signed or an unsigned upper test exactly when
    /// unsigned(x) < bound. Negative x cannot pass that combined test. Leave both
    /// corrections (including any overflow checks) on the original path.
    fn interval(w: *Way, taken: []const bool) !?Bypass {
        const f = w.f;
        const first = f.terminator(w.first);
        if (first.op != .branch or first.rhs == first.aux) return null;
        const sign = f.insts.get(first.lhs);
        if (sign.op != .cmp_lt or w.constant(sign.rhs) != 0 or f.insts.items(.ty)[sign.lhs] != .u64) return null;
        const next = first.aux;
        if (taken[first.rhs] or taken[next]) return null;
        const second = f.terminator(next);
        if (second.op != .branch or second.rhs == second.aux) return null;
        const upper = f.insts.get(second.lhs);
        const less = switch (upper.op) {
            .cmp_lt, .cmp_ult => true,
            .cmp_le, .cmp_ule => false,
            else => return null,
        };
        const value = if (less) upper.lhs else upper.rhs;
        const bound = w.constant(if (less) upper.rhs else upper.lhs) orelse return null;
        if (bound == 0 or bound > math.maxInt(i64)) return null;
        const info = f.blocks.items[next];
        for (info.inst_start + 1..info.inst_end - 1) |i| {
            if (i == second.lhs) continue;
            switch (f.insts.items(.op)[i]) {
                .phi, .const_u64 => {},
                else => return null,
            }
        }
        if (!try w.enter(w.first, next, taken)) return null;
        if (w.phis.get(value) != sign.lhs) return null;
        if (taken[second.rhs] or taken[second.aux]) return null;
        return .{ .whole = sign.lhs, .bound = bound, .below = true, .behind = if (less) second.rhs else second.aux };
    }

    /// Whether `b` is where a test of the way goes that finds too little.
    fn shorts(w: *const Way, b: Block) bool {
        for (w.blocks.items) |x| if (w.testAt(x)) |t| if (t.short == b) return true;
        return false;
    }

    /// Goes from `from` to `b`, if a copy of `b` may stand behind one of the blocks before.
    fn enter(w: *Way, from: Block, b: Block, taken: []const bool) !bool {
        const f = w.f;
        if (taken[b] or b == w.first or mem.findScalar(Block, w.blocks.items, b) != null) return false;
        for (f.predsOf(b)) |p| if (p >= taken.len or w.tree.dominates(b, p)) return false;
        const info = f.blocks.items[b];
        for (info.inst_start + 1..info.inst_end - 1) |i| {
            const x = f.insts.get(i);
            switch (x.op.operands()) {
                .arguments, .indirect => if (x.op != .phi) return false,
                else => {},
            }
            // A landing pad belongs to its call.
            if (x.op == .caught) return false;
        }
        for (info.inst_start + 1..info.inst_end - 1) |i| {
            if (f.insts.items(.op)[i] != .phi) break;
            for (f.phiArgsOf(i)) |inc| if (inc.block == from) try w.phis.put(w.a, @intCast(i), inc.value);
        }
        try w.blocks.append(w.a, b);
        return true;
    }
};

pub fn run(a: A, f: *F, callees: ssa.CalleeFacts, scratch: A) !bool {
    const blocks = f.blocks.items.len;
    if (f.machine != null or blocks < 4) return false;
    const profile = try frequency.profile(scratch, f, ssa.Attributes, callees, ssa.Attributes.rare);
    const often = profile.often;
    const tree = try ssa.computeDominators(scratch, f);
    const taken = try scratch.alloc(bool, blocks);
    @memset(taken, false);
    var copies: std.ArrayList(repair.Copy) = .empty;
    for (tree.rpo_order) |b| {
        if (taken[b] or tree.idom[b] == NONE) continue;
        var w: Way = undefined;
        if (profile.depth[b] != 0 and !f.isRare(b)) {
            w = .{ .f = f, .a = scratch, .often = often, .tree = &tree, .first = b };
            if (try w.interval(taken)) |range| {
                taken[b] = true;
                for (f.terminator(b).edges()) |to| taken[to] = true;
                // The block after the two tests may itself start another pair.
                try copy(a, &w, f, range, &copies);
                continue;
            }
        }
        if (often[b] * rarer < frequency.once) continue;
        const joined = for ([_]bool{ false, true }) |turned| {
            w = .{ .f = f, .a = scratch, .often = often, .tree = &tree, .first = b, .turned = turned };
            if (try w.follow(taken)) |found| break found;
        } else continue;
        const first = joined.first;
        const last = w.testAt(w.blocks.getLast()).?;
        if (taken[last.enough] or taken[last.short] or !free(&w, taken)) continue;
        for (w.blocks.items) |x| {
            for (f.terminator(x).edges()) |to| {
                taken[x] = true;
                if (to != NONE) taken[to] = true;
            }
        }
        taken[b] = true;
        taken[first.short] = true;
        try copy(
            a,
            &w,
            f,
            .{ .whole = first.whole, .part = first.part, .bound = joined.needs, .below = false, .behind = last.enough },
            &copies,
        );
    }
    if (f.blocks.items.len == blocks) return false;
    mem.sort(repair.Copy, copies.items, {}, struct {
        fn less(_: void, x: repair.Copy, y: repair.Copy) bool {
            return if (x.value != y.value) x.value < y.value else x.block < y.block;
        }
    }.less);
    try repair.run(a, f, copies.items, scratch);
    return true;
}

/// Whether the short arms are nobody's yet, and no slot that is made on the way is used behind it: there it would be
/// one of two.
fn free(w: *const Way, taken: []const bool) bool {
    const f = w.f;
    for (w.blocks.items) |b| {
        for (f.terminator(b).edges()) |to| if (to != NONE and taken[to]) return false;
        const info = f.blocks.items[b];
        for (info.inst_start + 1..info.inst_end) |slot| {
            if (f.insts.items(.op)[slot] != .stack_alloc) continue;
            for (f.blocks.items, 0..) |other, at| {
                if (mem.findScalar(Block, w.blocks.items, @intCast(at)) != null or w.shorts(@intCast(at))) continue;
                for (other.inst_start..other.inst_end) |i| {
                    var inputs = f.operands(i);
                    while (inputs.next()) |input| if (input.value == slot) return false;
                }
            }
        }
    }
    return true;
}

fn copy(a: A, w: *const Way, f: *F, check: Bypass, copies: *std.ArrayList(repair.Copy)) !void {
    const s = w.a;
    const b = w.first;
    const behind = check.behind;
    const old = f.terminator(b);
    // `b` goes to `ask`, which goes to the copy or to the old test.
    const ask: Block = @intCast(f.blocks.items.len);
    const before = ask + 1;
    const fast = ask + 2;
    try open(a, f, ask, &.{b});
    const less = if (check.bound == 1) blk: {
        if (check.part != NONE) {
            break :blk try add(a, f, .{ .op = .cmp_eq, .ty = .i1, .lhs = check.whole, .rhs = check.part });
        }
        const zero = try add(a, f, .makeConst(.u64, 0));
        break :blk try add(a, f, .{ .op = .cmp_eq, .ty = .i1, .lhs = check.whole, .rhs = zero });
    } else blk: {
        const left = if (check.part == NONE)
            check.whole
        else
            try add(a, f, .{ .op = .sub, .ty = .u64, .lhs = check.whole, .rhs = check.part });
        const need = try add(a, f, .makeConst(.u64, check.bound));
        break :blk try add(a, f, .{ .op = .cmp_ult, .ty = .i1, .lhs = left, .rhs = need });
    };
    const below = check.below;
    _ = try add(a, f, .{
        .op = .branch,
        .ty = .void,
        .lhs = less,
        .rhs = if (below) fast else before,
        .aux = if (below) before else fast,
    });
    f.blocks.items[ask].inst_end = @intCast(f.insts.len);
    f.insts.set(f.blocks.items[b].inst_end - 1, .{ .op = .jump, .ty = .void, .aux = ask });
    try open(a, f, before, &.{ask});
    // At least one test fails on this way.
    f.insts.items(.lhs)[f.blocks.items[before].inst_start] = ssa.Inst.rarely;
    _ = try add(a, f, old);
    f.blocks.items[before].inst_end = @intCast(f.insts.len);
    for (old.edges()) |to| cfg.renamePred(f, to, b, before);

    try open(a, f, fast, &.{ask});
    var map: std.AutoHashMapUnmanaged(Id, Id) = .empty;
    for (w.blocks.items) |from| {
        const info = f.blocks.items[from];
        for (info.inst_start + 1..info.inst_end - 1) |i| {
            const v: Id = @intCast(i);
            var y = f.insts.get(i);
            const now: Id = if (y.op == .phi) now: {
                const on = w.phis.get(v).?;
                break :now map.get(on) orelse on;
            } else if (y.op == .copy and y.rhs != NONE and ssa.Borrow.decode(y) != null) now: {
                // What a borrow promises is said of one place in the program.
                break :now map.get(y.lhs) orelse y.lhs;
            } else now: {
                var inputs = y.directOperands();
                while (inputs.next()) |input| if (map.get(input.value)) |to| input.setDirect(&y, to);
                break :now try add(a, f, y);
            };
            try map.put(s, v, now);
            try copies.append(s, .{ .value = v, .block = fast, .copy = now });
        }
    }
    _ = try add(a, f, .{ .op = .jump, .ty = .void, .aux = behind });
    f.blocks.items[fast].inst_end = @intCast(f.insts.len);
    try @import("thread.zig").arrive(a, f, behind, w.blocks.getLast(), fast, &.{}, 0);
    var phi = f.blocks.items[behind].inst_start + 1;
    while (f.insts.items(.op)[phi] == .phi) : (phi += 1) {
        const y = f.insts.get(phi);
        const inc = &f.phi_incomings.items[y.lhs + y.rhs - 1];
        std.debug.assert(inc.block == fast);
        inc.value = map.get(inc.value) orelse inc.value;
    }
}

fn open(a: A, f: *F, b: Block, preds: []const Block) !void {
    const start: u32 = @intCast(f.insts.len);
    const first: u32 = @intCast(f.block_preds.items.len);
    try f.block_preds.appendSlice(a, preds);
    std.debug.assert(f.blocks.items.len == b);
    try f.blocks.append(a, .{
        .inst_start = start,
        .inst_end = start,
        .preds_start = first,
        .preds_len = @intCast(preds.len),
    });
    _ = try add(a, f, .{ .op = .block, .ty = .void, .aux = b });
}

fn add(a: A, f: *F, x: ssa.Inst) !Id {
    const id: Id = @intCast(f.insts.len);
    try f.insts.append(a, x);
    return id;
}

test "one unsigned bound skips both corrections in a loop" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Case = enum { signed, unsigned, signed_less, unsigned_less, bound_one, other, negative_limit, zero_limit };
    for (std.enums.values(Case)) |case| {
        errdefer std.debug.print("case {t}\n", .{case});
        var m: ssa.Module = .{};
        var b = try ssa.SsaBuilder.init(a, "adjust", &.{.u64}, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const low = try b.createBlock();
        const upper = try b.createBlock();
        const high = try b.createBlock();
        const tail = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const bound = try b.constU64(switch (case) {
            .negative_limit => 1 << 63,
            .zero_limit => 0,
            .bound_one => 1,
            else => 17,
        });
        try b.writeVar(0, entry, try b.param(0));
        try b.writeVar(1, entry, zero);
        try b.jump(head);
        b.switchToBlock(head);
        const x = try b.readVar(0, head);
        const i = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_lt, x, zero), low, upper);
        b.switchToBlock(low);
        try b.writeVar(0, low, try b.sub(zero, x));
        try b.jump(upper);
        b.switchToBlock(upper);
        const y = try b.readVar(0, upper);
        switch (case) {
            .signed_less => try b.branch(try b.cmp(.cmp_lt, y, bound), tail, high),
            .unsigned_less => try b.branch(try b.cmp(.cmp_ult, y, bound), tail, high),
            .unsigned => try b.branch(try b.cmp(.cmp_ule, bound, y), high, tail),
            else => try b.branch(try b.cmp(.cmp_le, bound, if (case == .other) i else y), high, tail),
        }
        b.switchToBlock(high);
        try b.writeVar(0, high, try b.sub(bound, y));
        try b.jump(tail);
        b.switchToBlock(tail);
        const value = try b.readVar(0, tail);
        try b.writeVar(1, tail, try b.add(i, one));
        try b.branch(try b.cmp(.cmp_ult, i, one), head, exit);
        b.switchToBlock(exit);
        try b.ret(value);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        try m.functions.append(a, try b.finish());
        const f = &m.functions.items[0];
        const inputs = [_]u64{
            0,                     1,                16,               17,
            18,                    40,               math.maxInt(i64), 1 << 63,
            math.maxInt(u64) - 16, math.maxInt(u64),
        };
        var expected: [inputs.len]u64 = undefined;
        var interp = ssa.Interp.init(a, &m, .{});
        for (inputs, &expected) |input, *out| out.* = try (try interp.call(0, &.{.{ .word = input }})).bits();
        const joins = switch (case) {
            .signed, .unsigned, .signed_less, .unsigned_less, .bound_one => true,
            .other, .negative_limit, .zero_limit => false,
        };
        try t.expectEqual(joins, try run(a, f, &.{}, a));
        try ssa.validateFunc(a, f, null);
        if (case == .bound_one) try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, f.insts.items(.op), .cmp_eq));
        for (inputs, expected) |input, out| {
            try t.expectEqual(out, try (try interp.call(0, &.{.{ .word = input }})).bits());
        }
        try t.expect(!try run(a, f, &.{}, a));
    }
}

test "tests of what is left are one test, and whoever finds too little asks them all again" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Case = enum {
        below,
        up_to,
        turned,
        turned_up_to,
        equal,
        equal_turned,
        differ,
        other,
        called,
        likely,
        slot,
        large,
        once,
    };
    for (std.enums.values(Case)) |case| {
        errdefer std.debug.print("case {t}\n", .{case});
        var module: ssa.Module = .{};
        var grow = try ssa.SsaBuilder.init(a, "grow", &.{.u64}, .u64);
        grow.switchToBlock(try grow.createBlock());
        try grow.sealBlock(0);
        try grow.ret(try grow.add(try grow.param(0), try grow.constU64(64)));
        try module.functions.append(a, try grow.finish());

        // The result tells which tests found too little, and how much was in the vector then.
        var b = try ssa.SsaBuilder.init(a, "append", &.{ .u64, .u64, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const other = try b.param(2);
        try b.writeVar(0, 0, try b.param(0));
        try b.writeVar(1, 0, try b.param(1));
        try b.writeVar(2, 0, other);
        var slot: Id = NONE;
        const tests: usize = if (case == .once) 1 else 3;
        for ([_]u64{ 1, 8, 1 }, 0..) |some, k| {
            if (k == tests) break;
            const n = if (case == .equal or case == .equal_turned or case == .differ)
                1
            else if (case == .large and k == 1)
                1 << 33
            else
                some;
            const at = b.current_block;
            const cap = if (case == .other and k == 1) other else try b.readVar(0, at);
            const len = try b.readVar(1, at);
            const left = try b.sub(cap, len);
            const enough = try b.createBlock();
            const short = try b.createBlock();
            const need = try b.constU64(n);
            const less = try b.constU64(n - 1);
            switch (case) {
                .up_to => try b.branch(try b.cmp(.cmp_ule, left, less), short, enough),
                .turned => try b.branch(try b.cmp(.cmp_ult, less, left), enough, short),
                .turned_up_to => try b.branch(try b.cmp(.cmp_ule, need, left), enough, short),
                .equal => try b.branch(try b.cmp(.cmp_eq, len, cap), short, enough),
                .equal_turned => try b.branch(try b.cmp(.cmp_eq, cap, len), short, enough),
                .differ => try b.branch(try b.cmp(.cmp_ne, left, less), enough, short),
                else => try b.branch(try b.cmp(.cmp_ult, left, need), short, enough),
            }
            try b.sealBlock(short);
            b.switchToBlock(short);
            try b.writeVar(0, short, try b.call(0, .u64, &.{cap}));
            try b.writeVar(2, short, try b.add(try b.mul(try b.readVar(2, short), try b.constU64(31)), len));
            try b.jump(enough);
            try b.sealBlock(enough);
            b.switchToBlock(enough);
            if (case == .called) _ = try b.call(0, .u64, &.{len});
            if (case == .slot and k == 1) {
                slot = try b.stackAlloc(8, 8);
                try b.store64(slot, len, 0);
            }
            try b.writeVar(
                2,
                enough,
                try b.add(try b.mul(try b.readVar(2, enough), try b.constU64(7)), try b.readVar(0, enough)),
            );
            try b.writeVar(1, enough, try b.add(len, need));
        }
        const last = b.current_block;
        if (slot != NONE) try b.writeVar(2, last, try b.add(try b.readVar(2, last), try b.load64(slot, 0)));
        try b.ret(try b.add(try b.readVar(2, last), try b.readVar(1, last)));
        try module.functions.append(a, try b.finish());
        const f = &module.functions.items[1];

        const inputs = [_]u64{
            0,                1,       2,                    7,
            8,                9,       10,                   11,
            63,               1 << 33, math.maxInt(u64) - 9, math.maxInt(u64) - 1,
            math.maxInt(u64),
        };
        var before: [inputs.len * inputs.len]u64 = undefined;
        const Run = struct {
            fn one(of: *const ssa.Module, x: A, i: usize) !u64 {
                var m = ssa.Interp.init(x, of, .{});
                return (try m.call(
                    1,
                    &.{ .{ .word = inputs[i / inputs.len] }, .{ .word = inputs[i % inputs.len] }, .{ .word = 5 } },
                )).bits();
            }
        };
        for (&before, 0..) |*to, i| to.* = try Run.one(&module, a, i);
        const joins = switch (case) {
            .below, .up_to, .turned, .turned_up_to, .equal, .equal_turned, .differ => true,
            .other, .called, .likely, .slot, .large, .once => false,
        };
        const facts = [_]ssa.Attributes{.{ .cold = case != .likely }};
        try t.expectEqual(joins, try run(a, f, &facts, a));
        try ssa.validateFunc(a, f, null);
        for (before, 0..) |old, i| try t.expectEqual(old, try Run.one(&module, a, i));
        if (!joins) continue;
        try t.expectEqual(4, mem.countScalar(ssa.Op, f.insts.items(.op), .branch));
        try t.expect(!try run(a, f, &facts, a));
    }
}

test "combined bound-1 tests emit cmp_eq without sub or cmp_ult" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Case = enum { ptr_zero, pair_equal };
    for (std.enums.values(Case)) |case| {
        errdefer std.debug.print("case {t}\n", .{case});
        var module: ssa.Module = .{};
        var cold = try ssa.SsaBuilder.init(a, "cold", &.{.u64}, .u64);
        cold.switchToBlock(try cold.createBlock());
        try cold.sealBlock(0);
        try cold.ret(try cold.add(try cold.param(0), try cold.constU64(1)));
        try module.functions.append(a, try cold.finish());

        var b = try ssa.SsaBuilder.init(a, "check", &.{ .u64, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const flag = try b.param(0);
        const other = try b.param(1);
        const zero = try b.constU64(0);
        const slot = try b.stackAlloc(8, 8);
        try b.store64(slot, other, 0);
        const null_ptr = try b.reinterpret(zero, .ptr);
        const cond = try b.cmp(.cmp_ne, flag, zero);
        const chosen = try b.select(.ptr, cond, slot, null_ptr);
        const word = try b.reinterpret(chosen, .u64);
        try b.writeVar(0, 0, zero);
        for (0..2) |_| {
            const enough = try b.createBlock();
            const short = try b.createBlock();
            const cmp = if (case == .ptr_zero)
                try b.cmp(.cmp_ne, word, zero)
            else
                try b.cmp(.cmp_ne, flag, other);
            try b.branch(cmp, enough, short);
            try b.sealBlock(short);
            b.switchToBlock(short);
            const fallback = try b.call(0, .u64, &.{other});
            try b.writeVar(0, short, fallback);
            try b.jump(enough);
            try b.sealBlock(enough);
            b.switchToBlock(enough);
            const acc = try b.readVar(0, enough);
            try b.writeVar(0, enough, try b.add(acc, try b.constU64(7)));
        }
        try b.ret(try b.readVar(0, b.current_block));
        try module.functions.append(a, try b.finish());
        const f = &module.functions.items[1];

        const pairs = [_][2]u64{ .{ 0, 0 }, .{ 0, 5 }, .{ 1, 0 }, .{ 5, 5 }, .{ 5, 9 } };
        var before: [pairs.len]u64 = undefined;
        for (pairs, &before) |pair, *out| {
            var m = ssa.Interp.init(a, &module, .{});
            out.* = try (try m.call(1, &.{ .{ .word = pair[0] }, .{ .word = pair[1] } })).bits();
        }
        const facts = [_]ssa.Attributes{.{ .cold = true }};
        try t.expect(try run(a, f, &facts, a));
        try ssa.validateFunc(a, f, null);
        try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, f.insts.items(.op), .cmp_ult));
        try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, f.insts.items(.op), .sub));
        try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, f.insts.items(.op), .cmp_eq));
        for (pairs, before) |pair, want| {
            var m = ssa.Interp.init(a, &module, .{});
            try t.expectEqual(want, try (try m.call(1, &.{ .{ .word = pair[0] }, .{ .word = pair[1] } })).bits());
        }
        try t.expect(!try run(a, f, &facts, a));
    }
}
