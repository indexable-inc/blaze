//! Several tests of what is left, one behind the other, are one test for all of it.
//!
//! Each append asks whether the vector has room and grows it if not. Three appends of 1, 8 and 1 bytes ask
//! `cap - len < 1`, `cap - (len + 1) < 8` and `cap - (len + 9) < 1`. Where nobody grew in between, all three are no
//! exactly if `cap - len` is at least 10. So that is asked first, and if it is so a copy of the way behind the tests
//! runs, without them. Otherwise everything is asked as before: growth, order and panics do not change.
//!
//! Why the copy may leave a test out: along the way on which no test said "not enough", each left side is `d - c` with
//! the first left side `d` and a constant `c`, modulo 2^64. From `d >= c + n` follows `c <= d`, so `d - c` does not wrap,
//! and is at least `n`. It does not matter what `d` is made of, or whether its own subtraction wrapped.
//!
//! The way is a chain of blocks, so the copy is one block. Only a test whose other arm is rare is taken.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cfg = @import("cfg.zig");
const repair = @import("repair.zig");
const frequency = @import("../ssa/frequency.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;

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
        var t: Test = .{ .left = undefined, .whole = if (r != null) x.lhs else x.rhs, .needs = 1, .enough = end.aux, .short = end.rhs };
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
                std.mem.swap(Id, &t.whole, &t.part);
                t.left = w.difference(t.whole, t.part, 0);
            }
        }
        if (!short_if_true) std.mem.swap(Block, &t.enough, &t.short);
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

    /// Whether `b` is where a test of the way goes that finds too little.
    fn shorts(w: *const Way, b: Block) bool {
        for (w.blocks.items) |x| if (w.testAt(x)) |t| if (t.short == b) return true;
        return false;
    }

    /// Goes from `from` to `b`, if a copy of `b` may stand behind one of the blocks before.
    fn enter(w: *Way, from: Block, b: Block, taken: []const bool) !bool {
        const f = w.f;
        if (taken[b] or b == w.first or std.mem.findScalar(Block, w.blocks.items, b) != null) return false;
        for (f.predsOf(b)) |p| if (w.tree.dominates(b, p)) return false;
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
    const often = try frequency.run(scratch, f, ssa.Attributes, callees, ssa.Attributes.rare);
    const tree = try ssa.computeDominators(scratch, f);
    const taken = try scratch.alloc(bool, blocks);
    @memset(taken, false);
    var copies: std.ArrayList(repair.Copy) = .empty;
    for (tree.rpo_order) |b| {
        if (taken[b] or tree.idom[b] == NONE or often[b] * rarer < frequency.once) continue;
        var w: Way = undefined;
        const joined = for ([_]bool{ false, true }) |turned| {
            w = .{ .f = f, .a = scratch, .often = often, .tree = &tree, .first = b, .turned = turned };
            if (try w.follow(taken)) |found| break found;
        } else continue;
        const first = joined.first;
        const last = w.testAt(w.blocks.getLast()).?;
        if (taken[last.enough] or taken[last.short] or !free(&w, taken)) continue;
        for (w.blocks.items) |x| for (f.terminator(x).edges()) |to| {
            taken[x] = true;
            if (to != NONE) taken[to] = true;
        };
        taken[b] = true;
        taken[first.short] = true;
        try copy(a, &w, f, joined, last.enough, &copies);
    }
    if (f.blocks.items.len == blocks) return false;
    std.mem.sort(repair.Copy, copies.items, {}, struct {
        fn less(_: void, x: repair.Copy, y: repair.Copy) bool {
            return if (x.value != y.value) x.value < y.value else x.block < y.block;
        }
    }.less);
    try repair.run(a, f, copies.items, scratch);
    return true;
}

/// Whether the short arms are nobody's yet, and no slot that is made on the way is used behind it: there it would be one
/// of two.
fn free(w: *const Way, taken: []const bool) bool {
    const f = w.f;
    for (w.blocks.items) |b| {
        for (f.terminator(b).edges()) |to| if (to != NONE and taken[to]) return false;
        const info = f.blocks.items[b];
        for (info.inst_start + 1..info.inst_end) |slot| {
            if (f.insts.items(.op)[slot] != .stack_alloc) continue;
            for (f.blocks.items, 0..) |other, at| {
                if (std.mem.findScalar(Block, w.blocks.items, @intCast(at)) != null or w.shorts(@intCast(at))) continue;
                for (other.inst_start..other.inst_end) |i| {
                    var inputs = f.operands(i);
                    while (inputs.next()) |input| if (input.value == slot) return false;
                }
            }
        }
    }
    return true;
}

fn copy(a: A, w: *const Way, f: *F, joined: Joined, behind: Block, copies: *std.ArrayList(repair.Copy)) !void {
    const s = w.a;
    const b = w.first;
    const first = joined.first;
    const old = f.terminator(b);
    // `b` goes to `ask`, which goes to the copy or to the old test.
    const ask: Block = @intCast(f.blocks.items.len);
    const before = ask + 1;
    const fast = ask + 2;
    try open(a, f, ask, &.{b});
    const left = if (first.part == NONE) first.whole else try add(a, f, .{ .op = .sub, .ty = .u64, .lhs = first.whole, .rhs = first.part });
    const need = try add(a, f, .makeConst(.u64, joined.needs));
    const less = try add(a, f, .{ .op = .cmp_ult, .ty = .i1, .lhs = left, .rhs = need });
    _ = try add(a, f, .{ .op = .branch, .ty = .void, .lhs = less, .rhs = before, .aux = fast });
    f.blocks.items[ask].inst_end = @intCast(f.insts.len);
    f.insts.set(f.blocks.items[b].inst_end - 1, .{ .op = .jump, .ty = .void, .aux = ask });
    try open(a, f, before, &.{ask});
    // Some test finds too little on this way, or there would not have been too little for all.
    f.insts.items(.lhs)[f.blocks.items[before].inst_start] = ssa.Inst.rarely;
    _ = try add(a, f, old);
    f.blocks.items[before].inst_end = @intCast(f.insts.len);
    for ([_]Block{ first.enough, first.short }) |to| cfg.renamePred(f, to, b, before);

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
    try f.blocks.append(a, .{ .inst_start = start, .inst_end = start, .preds_start = first, .preds_len = @intCast(preds.len) });
    _ = try add(a, f, .{ .op = .block, .ty = .void, .aux = b });
}

fn add(a: A, f: *F, x: ssa.Inst) !Id {
    const id: Id = @intCast(f.insts.len);
    try f.insts.append(a, x);
    return id;
}

test "tests of what is left are one test, and whoever finds too little asks them all again" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Case = enum { below, up_to, turned, turned_up_to, equal, equal_turned, differ, other, called, likely, slot, large, once };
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
            const n = if (case == .equal or case == .equal_turned or case == .differ) 1 else if (case == .large and k == 1) 1 << 33 else some;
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
            try b.writeVar(2, enough, try b.add(try b.mul(try b.readVar(2, enough), try b.constU64(7)), try b.readVar(0, enough)));
            try b.writeVar(1, enough, try b.add(len, need));
        }
        const last = b.current_block;
        if (slot != NONE) try b.writeVar(2, last, try b.add(try b.readVar(2, last), try b.load64(slot, 0)));
        try b.ret(try b.add(try b.readVar(2, last), try b.readVar(1, last)));
        try module.functions.append(a, try b.finish());
        const f = &module.functions.items[1];

        const inputs = [_]u64{ 0, 1, 2, 7, 8, 9, 10, 11, 63, 1 << 33, std.math.maxInt(u64) - 9, std.math.maxInt(u64) - 1, std.math.maxInt(u64) };
        var before: [inputs.len * inputs.len]u64 = undefined;
        const Run = struct {
            fn one(of: *const ssa.Module, x: A, i: usize) !u64 {
                var m = ssa.Interp.init(x, of, .{});
                return (try m.call(1, &.{ .{ .word = inputs[i / inputs.len] }, .{ .word = inputs[i % inputs.len] }, .{ .word = 5 } })).bits();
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
        try t.expectEqual(4, std.mem.countScalar(ssa.Op, f.insts.items(.op), .branch));
        try t.expect(!try run(a, f, &facts, a));
    }
}
