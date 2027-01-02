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
};

const Move = struct {
    wish: Wish,
    priority: u64,

    fn before(_: void, x: Move, y: Move) bool {
        if (x.priority != y.priority) return x.priority > y.priority;
        if (x.wish.often != y.wish.often) return x.wish.often > y.wish.often;
        if (x.wish.value != y.wish.value) return x.wish.value < y.wish.value;
        return x.wish.other < y.wish.other;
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
    edge_often: []const [2]u32,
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
    var moves: ArrayListUnmanaged(Move) = .empty;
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
                const edge = ssa.frequency.edgeWeight(f, often, edge_often, inc.block, alive.home[i]);
                const term = f.terminator(inc.block);
                const on_branch = term.op == .branch and term.rhs != term.aux;
                try moves.append(a, .{
                    .wish = .{
                        .value = v,
                        .other = inc.value,
                        .often = edge,
                        .at = alive.home[i],
                        .other_at = inc.block,
                    },
                    // A phi move left on a conditional branch edge forces a trampoline jump in addition
                    // to the move itself, so coalescing it saves both while keeping `wish.often` exact.
                    .priority = if (on_branch) @as(u64, edge) * 2 else edge,
                });
            },
            .copy => {
                const from = f.insts.items(.lhs)[i];
                if (from >= ops.len or alone[from] or alive.of(from).len == 0) continue;
                const here = often[alive.home[i]];
                try moves.append(a, .{
                    .wish = .{
                        .value = v,
                        .other = from,
                        .often = here,
                        .at = alive.home[i],
                        .other_at = alive.home[i],
                    },
                    .priority = here,
                });
            },
            else => {},
        }
    }
    mem.sort(Move, moves.items, {}, Move.before);
    for (moves.items) |entry| {
        const m = entry.wish;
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
        const prof = try ssa.frequency.profile(a, &f, u32, &.{}, ssa.frequency.marked);
        const webs = try build(
            a,
            &f,
            &alive,
            prof.often,
            prof.edge_often,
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
    const prof = try ssa.frequency.profile(ba, &f, u32, &.{}, ssa.frequency.marked);
    const alone = try ba.alloc(bool, f.insts.len);
    @memset(alone, false);

    var scratch: Scratch = undefined;
    scratch.init(t.allocator);
    defer scratch.deinit();
    const sa = scratch.allocator();
    var wishes: ArrayListUnmanaged(Wish) = .empty;
    const webs = try build(sa, &f, &alive, prof.often, prof.edge_often, alone, &.{}, &wishes);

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

test "coalescing prefers a conditional loop back-edge phi over an in-block copy while keeping exit phis below" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var b = try ssa.SsaBuilder.init(a, "rotated_copy", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const exit = try b.createBlock();
    const ret_a = try b.createBlock();
    const ret_b = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const init_n = try b.param(0);
    const seed = try b.param(1);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.declareVar(2, .u64);
    try b.writeVar(0, entry, init_n);
    try b.writeVar(1, entry, zero);
    try b.writeVar(2, entry, seed);
    try b.branch(try b.cmp(.cmp_ne, init_n, zero), loop, exit);
    b.switchToBlock(loop);
    const n = try b.readVar(0, loop);
    const total = try b.readVar(1, loop);
    const next_n = try b.sub(n, one);
    // Negative setup: `cand` overlaps `seed` across `add(total, seed)`, then dies at `cand_copy`
    // after `seed`'s last loop read. `exit_phi = phi(entry: seed, loop: cand_copy)` can coalesce
    // with `seed`, so `cand_copy` must choose between `cand` (`often[loop]`) and `exit_phi`
    // (`2 * exit_edge < often[loop]`).
    const cand = try b.bitXor(n, one);
    const next_total = try b.add(try b.add(total, n), seed);
    // Positive: rotated latch copy `n_copy` mediates interfering `n` and `next_n`.
    const n_copy = try b.know(next_n, .{});
    const cand_copy = try b.know(cand, .{});
    try b.writeVar(0, loop, n_copy);
    try b.writeVar(1, loop, next_total);
    try b.writeVar(2, loop, cand_copy);
    try b.branch(try b.cmp(.cmp_ne, n_copy, zero), loop, exit);
    try b.sealBlock(loop);
    b.switchToBlock(exit);
    try b.sealBlock(exit);
    const res_total = try b.readVar(1, exit);
    const res_cand = try b.readVar(2, exit);
    const sum = try b.add(res_total, res_cand);
    try b.branch(res_cand, ret_a, ret_b);
    b.switchToBlock(ret_a);
    try b.sealBlock(ret_a);
    try b.ret(sum);
    b.switchToBlock(ret_b);
    try b.sealBlock(ret_b);
    try b.ret(res_total);

    const f = try b.finish();
    const alive = try Alive.init(a, &f);
    const prof = try ssa.frequency.profile(a, &f, u32, &.{}, ssa.frequency.marked);
    const alone = try a.alloc(bool, f.insts.len);
    @memset(alone, false);
    var wishes: ArrayListUnmanaged(Wish) = .empty;
    const webs = try build(a, &f, &alive, prof.often, prof.edge_often, alone, &.{}, &wishes);

    const ops = f.insts.items(.op);
    const loop_blk = f.blocks.items[loop];
    const exit_blk = f.blocks.items[exit];
    const sub_id: u32 = @intCast(mem.findScalar(ssa.Op, ops, .sub).?);
    const cand_id: u32 = @intCast(mem.findScalar(ssa.Op, ops, .bit_xor).?);
    var seed_id: u32 = NONE;
    for (f.blocks.items[entry].inst_start..f.blocks.items[entry].inst_end) |i| {
        if (ops[i] == .param and f.insts.items(.aux)[i] == 1) seed_id = @intCast(i);
    }
    var copy_n: u32 = NONE;
    var copy_cand: u32 = NONE;
    for (loop_blk.inst_start..loop_blk.inst_end) |i| {
        if (ops[i] != .copy) continue;
        const src = f.insts.items(.lhs)[i];
        if (src == sub_id) copy_n = @intCast(i);
        if (src == cand_id) copy_cand = @intCast(i);
    }
    var phi_n: u32 = NONE;
    for (loop_blk.inst_start..loop_blk.inst_end) |i| {
        if (ops[i] != .phi) continue;
        for (f.phiArgsOf(i)) |inc| {
            if (inc.block == loop and inc.value == copy_n) phi_n = @intCast(i);
        }
    }
    var exit_phi: u32 = NONE;
    for (exit_blk.inst_start..exit_blk.inst_end) |i| {
        if (ops[i] != .phi) continue;
        for (f.phiArgsOf(i)) |inc| {
            if (inc.block == loop and inc.value == copy_cand) exit_phi = @intCast(i);
        }
    }
    try t.expect(seed_id != NONE and copy_n != NONE and copy_cand != NONE);
    try t.expect(phi_n != NONE and exit_phi != NONE);

    // Back-edge phi `phi_n` coalesces with `copy_n` (avoiding a conditional-branch trampoline)
    // while `sub_id` stays separate because it overlaps `phi_n` at `add(total, n)`.
    try t.expectEqual(webs.find(phi_n), webs.find(copy_n));
    try t.expect(webs.find(sub_id) != webs.find(copy_n));
    // Non-coalesced `copy_n <- sub_id` stays in `wishes` with its exact block weight.
    var saw_copy_wish = false;
    for (wishes.items) |w| {
        if (w.value == copy_n and w.other == sub_id) {
            try t.expectEqual(prof.often[loop], w.often);
            saw_copy_wish = true;
        }
    }
    try t.expect(saw_copy_wish);

    // Negative control: `copy_cand` coalesces with `cand_id` (`often[loop]`), `exit_phi` coalesces
    // with `seed_id`, and the rejected cold exit phi wish retains its exact edge weight.
    try t.expectEqual(webs.find(cand_id), webs.find(copy_cand));
    try t.expectEqual(webs.find(seed_id), webs.find(exit_phi));
    try t.expect(webs.find(exit_phi) != webs.find(copy_cand));
    const exit_edge = ssa.frequency.edgeWeight(&f, prof.often, prof.edge_often, loop, exit);
    var saw_exit_wish = false;
    for (wishes.items) |w| {
        if (w.value == exit_phi and w.other == copy_cand) {
            try t.expectEqual(exit_edge, w.often);
            saw_exit_wish = true;
        }
    }
    try t.expect(saw_exit_wish);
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
    const prof = try ssa.frequency.profile(a, &f, u32, &.{}, ssa.frequency.marked);
    const alone = try a.alloc(bool, f.insts.len);
    @memset(alone, false);
    // Room to grow in each pair would add 144 KiB and not fit.
    var small = heap.FixedBufferAllocator.init(try a.alloc(u8, 192 << 10));
    var wishes: ArrayListUnmanaged(Wish) = .empty;
    const webs = try build(small.allocator(), &f, &alive, prof.often, prof.edge_often, alone, &.{}, &wishes);
    var pairs: usize = 0;
    for (webs.of, 0..) |root, v| pairs += @intFromBool(root != v);
    try t.expectEqual(1024, pairs);
}
