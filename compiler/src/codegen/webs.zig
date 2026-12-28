//! Which values share one place, so that no move between them is needed: a phi and what the edges hand to it, a copy
//! and what it copies. The edges that run most often choose first. Two values can only be one web if they are never
//! alive at once, so a web is as sound as its members, and what is left is a wish for the same register.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa/mod.zig");
const Function = ssa.Function;
const alive_ = @import("alive.zig");
const Alive = alive_.Alive;
const Span = alive_.Span;
const NONE = ssa.NONE;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const heap = std.heap;

pub const Web = struct {
    spans: []const Span,
    /// What it costs per run of the function to have it in memory.
    worth: u64 = 0,
};

/// A web and its place, decided before: see `splits.zig`.
pub const Given = struct {
    web: u32,
    place: u8,

    pub const memory: u8 = 255;
};

/// A move that costs nothing if both ends are in one register. `other` is a value, or a register from `fixed` on.
pub const Wish = struct {
    value: u32,
    other: u32,
    often: u32,
    /// The blocks in which `value` and `other` are when it is done.
    at: u32,
    other_at: u32,

    pub const fixed: u32 = 1 << 31;

    fn before(_: void, x: Wish, y: Wish) bool {
        if (x.often != y.often) return x.often > y.often;
        if (x.value != y.value) return x.value < y.value;
        return x.other < y.other;
    }
};

pub const Webs = struct {
    /// The web of each value, by the value that stands for it. A value without a place is its own.
    of: []u32,
    web: []Web,

    pub fn find(self: Webs, v: u32) u32 {
        var x = v;
        while (self.of[x] != x) {
            self.of[x] = self.of[self.of[x]];
            x = self.of[x];
        }
        return x;
    }
};

/// Adds to `wishes` the moves that stay. A value that is `alone` is made anew where it is read or lost, so it joins
/// nobody. `given` is empty or says for each value which web it belongs to, and two of different ones stay apart.
pub fn build(
    a: Allocator,
    f: *const Function,
    alive: *const Alive,
    often: []const u32,
    alone: []const bool,
    given: []const Given,
    wishes: *ArrayListUnmanaged(Wish),
) !Webs {
    const ops = f.insts.items(.op);
    const webs: Webs = .{ .of = try a.alloc(u32, ops.len), .web = try a.alloc(Web, ops.len) };
    // Capacity of each web's owned span buffer, or 0 while borrowing `alive.of(i)`.
    const caps = try a.alloc(u32, ops.len);
    defer a.free(caps);
    @memset(caps, 0);
    var moves: ArrayListUnmanaged(Wish) = .empty;
    defer moves.deinit(a);
    for (ops, 0..) |op, i| {
        const v: u32 = @intCast(i);
        webs.of[i] = v;
        webs.web[i] = .{ .spans = alive.of(i) };
        if (alive.of(i).len == 0) continue;
        switch (op) {
            .phi => for (f.phiArgsOf(i)) |inc| {
                if (inc.value == v or inc.value >= ops.len or alone[inc.value] or alive.of(inc.value).len == 0) {
                    continue;
                }
                try moves.append(a, .{
                    .value = v,
                    .other = inc.value,
                    .often = often[inc.block],
                    .at = alive.home[i],
                    .other_at = inc.block,
                });
            },
            .copy => {
                const from = f.insts.items(.lhs)[i];
                if (from >= ops.len or alone[from] or alive.of(from).len == 0) continue;
                try moves.append(a, .{
                    .value = v,
                    .other = from,
                    .often = often[alive.home[i]],
                    .at = alive.home[i],
                    .other_at = alive.home[i],
                });
            },
            else => {},
        }
    }
    std.mem.sort(Wish, moves.items, {}, Wish.before);
    for (moves.items) |m| {
        const x = webs.find(m.value);
        const y = webs.find(m.other);
        if (x == y) continue;
        if (f.insts.items(.ty)[m.value].isFloat() != f.insts.items(.ty)[m.other].isFloat()) continue;
        const apart = given.len != 0 and !std.meta.eql(given[m.value], given[m.other]);
        if (apart or alive_.meet(webs.web[x].spans, webs.web[y].spans)) {
            try wishes.append(a, m);
            continue;
        }
        // The smaller number stands for both, whatever the order of the moves.
        const root = @min(x, y);
        const other = @max(x, y);
        const dst_id = if (caps[x] >= caps[y]) x else y;
        const src_id = if (dst_id == x) y else x;
        var merged: ArrayListUnmanaged(Span) = .empty;
        if (caps[dst_id] != 0) {
            merged.items = @constCast(webs.web[dst_id].spans);
            merged.capacity = caps[dst_id];
        } else {
            const initial = webs.web[dst_id].spans;
            try merged.ensureTotalCapacityPrecise(a, initial.len + webs.web[src_id].spans.len);
            merged.appendSliceAssumeCapacity(initial);
        }
        try alive_.joinInto(a, &merged, webs.web[src_id].spans);
        if (caps[src_id] != 0) a.free(@constCast(webs.web[src_id].spans.ptr)[0..caps[src_id]]);
        webs.web[root].spans = merged.items;
        caps[root] = @intCast(merged.capacity);
        caps[other] = 0;
        webs.of[other] = root;
    }
    return webs;
}

test "a loop's counter is one web with its next value, unless the old one is read later" {
    const t = std.testing;
    for ([_]bool{ false, true }) |later| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "count", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const loop = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        try b.declareVar(0, .u64);
        try b.writeVar(0, entry, n);
        try b.jump(loop);
        b.switchToBlock(loop);
        const i = try b.readVar(0, loop);
        const next = try b.sub(i, n);
        try b.writeVar(0, loop, next);
        try b.branch(if (later) try b.add(next, i) else next, loop, exit);
        try b.sealBlock(loop);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(next);
        const f = try b.finish();
        const alive = try Alive.init(a, &f);
        const alone = try a.alloc(bool, f.insts.len);
        @memset(alone, false);
        var wishes: ArrayListUnmanaged(Wish) = .empty;
        const webs = try build(
            a,
            &f,
            &alive,
            try ssa.frequency.run(a, &f, u32, &.{}, ssa.frequency.marked),
            alone,
            &.{},
            &wishes,
        );
        const ops = f.insts.items(.op);
        const phi: u32 = @intCast(std.mem.findScalar(ssa.Op, ops, .phi).?);
        const step: u32 = @intCast(std.mem.findScalar(ssa.Op, ops, .sub).?);
        try t.expectEqual(!later, webs.find(phi) == webs.find(step));
    }
}

test "joining a value across 1000 sequential loops keeps scratch memory bounded" {
    const t = std.testing;
    const Scratch = @import("../fast/chase_lev.zig").CoreScratch;
    var build_arena = heap.ArenaAllocator.init(t.allocator);
    defer build_arena.deinit();
    const ba = build_arena.allocator();

    const loop_count = 1000;
    var b = try ssa.SsaBuilder.init(ba, "many_loops", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const n = try b.param(0);
    var acc = try b.param(1);
    const one = try b.constU64(1);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    for (0..loop_count) |_| {
        const loop = try b.createBlock();
        const next = try b.createBlock();
        try b.writeVar(0, b.current_block, n);
        try b.writeVar(1, b.current_block, acc);
        try b.jump(loop);
        b.switchToBlock(loop);
        const i = try b.readVar(0, loop);
        const v = try b.readVar(1, loop);
        const v_next = try b.add(v, one);
        const i_next = try b.sub(i, one);
        try b.writeVar(0, loop, i_next);
        try b.writeVar(1, loop, v_next);
        try b.branch(i_next, loop, next);
        try b.sealBlock(loop);
        b.switchToBlock(next);
        try b.sealBlock(next);
        acc = v_next;
    }
    try b.ret(acc);
    const f = try b.finish();
    const alive = try Alive.init(ba, &f);
    const often = try ssa.frequency.run(ba, &f, u32, &.{}, ssa.frequency.marked);
    const alone = try ba.alloc(bool, f.insts.len);
    @memset(alone, false);

    var scratch: Scratch = undefined;
    scratch.init(t.allocator);
    defer scratch.deinit();
    const sa = scratch.allocator();
    var wishes: ArrayListUnmanaged(Wish) = .empty;
    const webs = try build(sa, &f, &alive, often, alone, &.{}, &wishes);

    // Every member of the main coalesced web must match the union of its members' spans,
    // and total scratch arena capacity must stay well below the old O(n^2) (~38 MB) blowup.
    const root = webs.find(acc);
    var ref_arena = heap.ArenaAllocator.init(t.allocator);
    defer ref_arena.deinit();
    var ref: []const Span = &.{};
    var members: usize = 0;
    for (0..f.insts.len) |i| {
        if (webs.find(@intCast(i)) == root and alive.of(i).len != 0) {
            ref = try alive_.join(ref_arena.allocator(), ref, alive.of(i));
            members += 1;
        }
    }
    try t.expect(members >= loop_count);
    try t.expectEqualSlices(Span, ref, webs.web[root].spans);
    const used_bytes = scratch.arena.queryCapacity() + scratch.first.fixed_buffer_allocator.end_index;
    try t.expect(used_bytes <= 8 * 1024 * 1024);
}

test "webs of two values take no room to grow" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "pairs", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const x = try b.param(0);
    var sum = x;
    for (0..1024) |_| sum = try b.know(try b.add(sum, x), .{});
    try b.ret(sum);
    const f = try b.finish();
    const alive = try Alive.init(a, &f);
    const often = try ssa.frequency.run(a, &f, u32, &.{}, ssa.frequency.marked);
    const alone = try a.alloc(bool, f.insts.len);
    @memset(alone, false);
    // This takes 121 KiB. With room to grow in each pair it would be 265 KiB.
    var small = heap.FixedBufferAllocator.init(try a.alloc(u8, 192 << 10));
    var wishes: ArrayListUnmanaged(Wish) = .empty;
    const webs = try build(small.allocator(), &f, &alive, often, alone, &.{}, &wishes);
    var pairs: usize = 0;
    for (webs.of, 0..) |root, v| pairs += @intFromBool(root != v);
    try t.expectEqual(1024, pairs);
}
