//! Where each value is alive, exact to the half instruction and along the edges of the graph.
//!
//! An instruction has two moments. At the first it reads, at the second it writes. Two values can share a register if
//! they are never alive at the same moment, wherever their blocks stand. 32 instructions are the 64 bits of one word,
//! so the question is an `and`, and a value that lives long has one word for each 32 instructions.
//!
//! A phi is written before anything in its block runs, with all the others there, and reads at the very end of the
//! block before it. A parameter is written before the first instruction, with all the others.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa/mod.zig");
const Function = ssa.Function;
const NONE = ssa.NONE;
const ArrayList = std.ArrayList;
const mem = std.mem;
const assert = std.debug.assert;

pub const Span = struct {
    /// The moments `64 * chunk` to `64 * chunk + 63`.
    chunk: u32,
    bits: u64,
};

/// The moment at which instruction `i` reads.
pub fn reads(i: u32) u32 {
    return 2 * i;
}

pub fn chunksOf(f: *const Function) usize {
    return f.insts.len / 32 + 1;
}

/// Whether the result may go where an operand dies. A call has moved its arguments away before it makes its result.
/// Other instructions may be several in the machine, of which an early one writes and a late one reads.
pub fn readsFirst(op: ssa.Op, comptime two_address: bool) bool {
    return switch (op) {
        .add,
        .sub,
        .mul,
        .bit_and,
        .bit_or,
        .bit_xor,
        .shl,
        .lsr,
        .asr,
        .ror,
        .ror32,
        .copy,
        .call,
        .call_indirect,
        => true,
        .fadd, .fsub, .fmul, .fdiv => two_address,
        else => false,
    };
}

/// A value that needs a place while it is alive.
fn placed(op: ssa.Op, ty: ssa.IrType) bool {
    return op.producesValue() and ty != .void and op != .stack_alloc and op != .argument_area;
}

const Use = struct { block: u32, end: u32, next: u32 };

pub const Alive = struct {
    /// Those of `v` are `spans[first[v]..first[v + 1]]`, in the order of the chunks. A phi that nothing reads has none.
    spans: []const Span,
    first: []const u32,
    count: []u32,
    /// The last one that was found, where there is one use the only one. For a phi input that is the phi.
    user: []u32,
    /// The highest number of an instruction that reads the value, or its own.
    last: []u32,
    /// The block of each instruction.
    home: []const u32,

    pub fn of(self: Alive, v: usize) []const Span {
        return self.spans[self.first[v]..self.first[v + 1]];
    }

    pub fn init(a: Allocator, f: *const Function) !Alive {
        return initWith(a, f, false);
    }

    pub fn initTwoAddress(a: Allocator, f: *const Function) !Alive {
        return initWith(a, f, true);
    }

    fn initWith(a: Allocator, f: *const Function, comptime two_address: bool) !Alive {
        const n = f.insts.len;
        const ops = f.insts.items(.op);
        const heads = try a.alloc(u32, n);
        @memset(heads, NONE);
        const count = try a.alloc(u32, n);
        @memset(count, 0);
        const user = try a.alloc(u32, n);
        @memset(user, NONE);
        const last = try a.alloc(u32, n);
        for (last, 0..) |*x, i| x.* = @intCast(i);
        var uses: ArrayList(Use) = .empty;
        const home = try a.alloc(u32, n);
        for (f.blocks.items, 0..) |block, b| {
            for (block.inst_start..block.inst_end) |i| {
                home[i] = @intCast(b);
                var inputs = f.operands(i);
                while (inputs.next()) |x| {
                    if (x.value < n) {
                        const from: u32 = x.block orelse @intCast(b);
                        const at: u32 = if (ops[i] == .phi) f.blocks.items[from].inst_end - 1 else @intCast(i);
                        // What leaves a block reads until the edge is taken.
                        const end = 2 * at + @as(u32, if (ops[i] != .phi and readsFirst(ops[i], two_address)) 1 else 2);
                        try uses.append(a, .{ .block = from, .end = end, .next = heads[x.value] });
                        heads[x.value] = @intCast(uses.items.len - 1);
                        count[x.value] +|= 1;
                        user[x.value] = @intCast(i);
                        last[x.value] = @max(last[x.value], at);
                    }
                }
            }
        }

        const first = try a.alloc(u32, n + 1);
        var walk: Walk = .{
            .f = f,
            .until = try a.alloc(u32, f.blocks.items.len),
            .into = try a.alloc(u32, f.blocks.items.len),
            .seen = try a.alloc(u32, f.blocks.items.len),
            .touched = try a.alloc(u32, f.blocks.items.len),
            .work = try a.alloc(u32, f.blocks.items.len),
        };
        @memset(walk.into, NONE);
        @memset(walk.seen, NONE);
        var spans: ArrayList(Span) = .empty;
        const loops_to_entry = f.predsOf(0).len != 0;
        for (ops, 0..) |op, i| {
            const v: u32 = @intCast(i);
            first[i] = @intCast(spans.items.len);
            if (!placed(op, f.insts.items(.ty)[i]) or (op == .phi and count[i] == 0)) continue;
            const block = f.blocks.items[home[i]];
            const start = switch (op) {
                .phi => 2 * block.inst_start,
                .param => 2 * f.blocks.items[0].inst_start,
                else => 2 * v + 1,
            };
            // The code before the first instruction makes a parameter, wherever its instruction stands, so it goes into
            // the first block like any other.
            const made = if (op != .param) home[i] else if (loops_to_entry) NONE else 0;
            try walk.value(a, &spans, first[i], v, made, start, uses.items, heads[i]);
        }
        first[n] = @intCast(spans.items.len);
        return .{ .spans = spans.items, .first = first, .count = count, .user = user, .last = last, .home = home };
    }
};

/// Backwards from the uses of one value to where it is made.
const Walk = struct {
    f: *const Function,
    until: []u32,
    into: []u32,
    seen: []u32,
    touched: []u32,
    work: []u32,
    len: usize = 0,
    open: usize = 0,

    fn touch(w: *Walk, v: u32, b: u32, end: u32) void {
        if (w.seen[b] != v) {
            w.seen[b] = v;
            w.until[b] = end;
            w.touched[w.len] = b;
            w.len += 1;
        } else w.until[b] = @max(w.until[b], end);
    }

    fn enters(w: *Walk, v: u32, b: u32, made: u32) void {
        if (b == made or w.into[b] == v) return;
        w.into[b] = v;
        w.work[w.open] = b;
        w.open += 1;
    }

    fn value(
        w: *Walk,
        a: Allocator,
        spans: *ArrayList(Span),
        first: u32,
        v: u32,
        made: u32,
        start: u32,
        uses: []const Use,
        head: u32,
    ) !void {
        const blocks = w.f.blocks.items;
        w.len = 0;
        w.open = 0;
        var at = head;
        while (at != NONE) : (at = uses[at].next) {
            w.touch(v, uses[at].block, uses[at].end);
            w.enters(v, uses[at].block, made);
        }
        while (w.open != 0) {
            w.open -= 1;
            for (w.f.predsOf(w.work[w.open])) |p| {
                w.touch(v, p, 2 * blocks[p].inst_end);
                w.enters(v, p, made);
            }
        }
        // It is written even if nothing reads it.
        if (w.len == 0) return add(a, spans, first, start, 2 * v + 2);
        mem.sort(u32, w.touched[0..w.len], blocks, before);
        for (w.touched[0..w.len]) |b| {
            const from = if (w.into[b] == v) 2 * blocks[b].inst_start else start;
            try add(a, spans, first, from, @max(w.until[b], from + 1));
        }
    }

    fn before(blocks: []const ssa.BlockInfo, x: u32, y: u32) bool {
        return blocks[x].inst_start < blocks[y].inst_start;
    }

    fn add(a: Allocator, spans: *ArrayList(Span), first: u32, start: u32, end: u32) !void {
        assert(start < end);
        var at = start;
        while (at < end) {
            const chunk = at / 64;
            const stop = @min(end, 64 * (chunk + 1));
            const bits = (@as(u64, std.math.maxInt(u64)) >> @intCast(64 - (stop - at))) << @intCast(at % 64);
            at = stop;
            if (spans.items.len > first and spans.items[spans.items.len - 1].chunk == chunk) {
                spans.items[spans.items.len - 1].bits |= bits;
            } else try spans.append(a, .{ .chunk = chunk, .bits = bits });
        }
    }
};

/// Whether something in `x` and something in `y` are alive at once.
pub fn meet(x: []const Span, y: []const Span) bool {
    var i: usize = 0;
    var k: usize = 0;
    while (i < x.len and k < y.len) {
        if (x[i].chunk == y[k].chunk) {
            if (x[i].bits & y[k].bits != 0) return true;
            i += 1;
            k += 1;
        } else if (x[i].chunk < y[k].chunk) i += 1 else k += 1;
    }
    return false;
}

/// Moments in any order as spans in the order of the chunks, one for each.
pub fn sorted(spans: []Span) []const Span {
    mem.sort(Span, spans, {}, struct {
        fn before(_: void, x: Span, y: Span) bool {
            return x.chunk < y.chunk;
        }
    }.before);
    var n: usize = 0;
    for (spans) |s| {
        if (n != 0 and spans[n - 1].chunk == s.chunk) spans[n - 1].bits |= s.bits else {
            spans[n] = s;
            n += 1;
        }
    }
    return spans[0..n];
}

/// Adds `more` to `list`. Both are in the order of the chunks with one span for each, and so is what comes out. A web
/// takes thousands of these, so what is there stays there and makes room from the back.
pub fn join(a: Allocator, list: *ArrayList(Span), more: []const Span) !void {
    var from = list.items.len;
    var fresh: usize = 0;
    var i: usize = 0;
    for (more, 0..) |s, n| {
        assert(n == 0 or more[n - 1].chunk < s.chunk);
        while (i < from and list.items[i].chunk < s.chunk) : (i += 1) {
            assert(i == 0 or list.items[i - 1].chunk < list.items[i].chunk);
        }
        fresh += @intFromBool(i == from or list.items[i].chunk != s.chunk);
    }
    try list.ensureUnusedCapacity(a, fresh);
    list.items.len += fresh;
    const all = list.items;
    var to = all.len;
    var k = more.len;
    while (k != 0) {
        to -= 1;
        if (from != 0 and all[from - 1].chunk > more[k - 1].chunk) {
            from -= 1;
            all[to] = all[from];
            continue;
        }
        k -= 1;
        var span = more[k];
        if (from != 0 and all[from - 1].chunk == span.chunk) {
            from -= 1;
            span.bits |= all[from].bits;
        }
        all[to] = span;
    }
    assert(to == from);
}

pub fn holds(spans: []const Span, moment: u32) bool {
    const k = std.sort.lowerBound(Span, spans, moment / 64, struct {
        fn order(chunk: u32, s: Span) std.math.Order {
            return std.math.order(chunk, s.chunk);
        }
    }.order);
    return k < spans.len and spans[k].chunk == moment / 64 and spans[k].bits >> @intCast(moment % 64) & 1 != 0;
}

test "a value is alive on the way to its uses and nowhere else" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "ways", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const y = try b.param(1);
    const sum = try b.add(x, y);
    try b.branch(y, left, right);
    b.switchToBlock(left);
    const twice = try b.mul(x, x);
    try b.ret(twice);
    b.switchToBlock(right);
    try b.ret(sum);
    const f = try b.finish();
    const alive = try Alive.init(a, &f);
    const ops = f.insts.items(.op);
    const p = mem.findScalar(ssa.Op, ops, .param).?;
    const s: u32 = @intCast(mem.findScalar(ssa.Op, ops, .add).?);
    const m: u32 = @intCast(mem.findScalar(ssa.Op, ops, .mul).?);
    const lefts = f.blocks.items[left];
    const rights = f.blocks.items[right];
    // `x` is read left alone, the sum right alone.
    try t.expect(holds(alive.of(p), reads(lefts.inst_start)));
    try t.expect(!holds(alive.of(p), reads(rights.inst_start)));
    try t.expect(!holds(alive.of(s), reads(lefts.inst_start)));
    try t.expect(holds(alive.of(s), reads(rights.inst_start)));
    // A product may go where its operand dies.
    try t.expect(!meet(alive.of(p), alive.of(m)));
    try t.expect(meet(alive.of(p), alive.of(s)));
    try t.expectEqual(1, @popCount(alive.of(m)[0].bits & @as(u64, 1) << @intCast(2 * m + 1)));
}

test "a parameter is alive from the start, also where its instruction stands in a later block" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "late", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const next = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const twice = try b.mul(x, x);
    try b.jump(next);
    b.switchToBlock(next);
    try b.ret(try b.add(twice, try b.param(1)));
    const f = try b.finish();
    const alive = try Alive.init(a, &f);
    const ops = f.insts.items(.op);
    const late: u32 = @intCast(mem.findScalarLast(ssa.Op, ops, .param).?);
    const made: u32 = @intCast(mem.findScalar(ssa.Op, ops, .mul).?);
    try t.expectEqual(next, alive.home[late]);
    for (2 * f.blocks.items[entry].inst_start..reads(f.blocks.items[next].inst_start) + 1) |moment| {
        try t.expect(holds(alive.of(late), @intCast(moment)));
    }
    // Else the product could take its register.
    try t.expect(meet(alive.of(late), alive.of(made)));
}

test "joined spans are those of both, and stay where they were if there is room" {
    const t = std.testing;
    var prng = std.Random.DefaultPrng.init(1);
    const random = prng.random();
    var list: ArrayList(Span) = try .initCapacity(t.allocator, 32);
    defer list.deinit(t.allocator);
    for (0..500) |_| {
        var want: [32]u64 = @splat(0);
        list.clearRetainingCapacity();
        const at = list.items.ptr;
        for (0..4) |_| {
            var more: [40]Span = undefined;
            const n = random.uintLessThan(usize, more.len + 1);
            for (more[0..n]) |*x| {
                x.* = .{ .chunk = random.uintLessThan(u32, want.len), .bits = @as(u64, 1) << random.int(u6) };
                want[x.chunk] |= x.bits;
            }
            try join(t.allocator, &list, sorted(more[0..n]));
        }
        try t.expectEqual(at, list.items.ptr);
        var next: usize = 0;
        for (want, 0..) |bits, chunk| {
            if (bits != 0) {
                try t.expectEqual(Span{ .chunk = @intCast(chunk), .bits = bits }, list.items[next]);
                next += 1;
            }
        }
        try t.expectEqual(next, list.items.len);
    }
}
