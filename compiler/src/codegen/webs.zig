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
const ArrayList = std.ArrayList;
const mem = std.mem;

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

    /// Makes one web of `x` and `y`, in the list of the one that has more room. A web of one value has no list yet, as
    /// its spans are `alive`'s and may not change.
    fn unite(self: Webs, a: Allocator, lists: []ArrayList(Span), x: u32, y: u32) !void {
        // The smaller number stands for both, whatever the order of the moves.
        const root = @min(x, y);
        const host, const guest = if (lists[x].capacity >= lists[y].capacity) .{ x, y } else .{ y, x };
        var all = lists[host];
        if (all.capacity == 0) try all.appendSlice(a, self.web[host].spans);
        try alive_.join(a, &all, self.web[guest].spans);
        lists[root] = all;
        self.web[root].spans = all.items;
        self.of[@max(x, y)] = root;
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
    wishes: *ArrayList(Wish),
) !Webs {
    const ops = f.insts.items(.op);
    const webs: Webs = .{ .of = try a.alloc(u32, ops.len), .web = try a.alloc(Web, ops.len) };
    const lists = try a.alloc(ArrayList(Span), ops.len);
    @memset(lists, .empty);
    var moves: ArrayList(Wish) = .empty;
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
    mem.sort(Wish, moves.items, {}, Wish.before);
    for (moves.items) |m| {
        const x = webs.find(m.value);
        const y = webs.find(m.other);
        if (x == y) continue;
        const apart = given.len != 0 and !std.meta.eql(given[m.value], given[m.other]);
        if (apart or alive_.meet(webs.web[x].spans, webs.web[y].spans)) {
            try wishes.append(a, m);
            continue;
        }
        try webs.unite(a, lists, x, y);
    }
    return webs;
}

test "a loop's counter is one web with its next value, unless the old one is read later" {
    const t = std.testing;
    for ([_]bool{ false, true }) |later| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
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
        var wishes: ArrayList(Wish) = .empty;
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
        const phi: u32 = @intCast(mem.findScalar(ssa.Op, ops, .phi).?);
        const step: u32 = @intCast(mem.findScalar(ssa.Op, ops, .sub).?);
        try t.expectEqual(!later, webs.find(phi) == webs.find(step));
    }
}

test "a web of a thousand values needs little memory" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // With so many stores the spans of one round are not those of another.
    const f = try @import("splits_test.zig").rounds(a, .{ .count = 1000, .variables = 1, .stores = 32 });
    const alive = try Alive.init(a, &f);
    const alone = try a.alloc(bool, f.insts.len);
    @memset(alone, false);
    const often = try a.alloc(u32, f.blocks.items.len);
    @memset(often, 1);
    const bytes = try t.allocator.alloc(u8, 4 << 20);
    defer t.allocator.free(bytes);
    var small = std.heap.FixedBufferAllocator.init(bytes);
    var wishes: ArrayList(Wish) = .empty;
    const webs = try build(small.allocator(), &f, &alive, often, alone, &.{}, &wishes);
    try t.expectEqual(0, wishes.items.len);
    const phi: u32 = @intCast(mem.findScalar(ssa.Op, f.insts.items(.op), .phi).?);
    try t.expect(webs.web[webs.find(phi)].spans.len >= 1000);
}
