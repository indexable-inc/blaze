//! How often each block runs, guessed from the graph alone. A turn of a loop counts eight times what enters it. A side
//! that ends the program, throws, or calls what is marked as rare gets next to nothing, and the other side everything.
//! So does what a pass has marked as rare, any block only reachable through a cold seed, and any acyclic predecessor
//! whose every outgoing edge is cold. Loops with a single trap exit keep their loop amplification.
//! Otherwise the side that stays in the loop and the side without a call are the likelier ones.
//!
//! Only cost is decided from this, so a wrong guess is slow and never wrong.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("mod.zig");
const Function = ssa.Function;
const NONE = ssa.NONE;
const assert = std.debug.assert;

/// The entry. What runs less often than this many times less counts as one.
pub const once: u32 = 1 << 10;
/// Strictly positive weight for cold blocks so `Plan.cost()` never sees zero weight for reachable code.
pub const cold_weight: u32 = 1;
const turns = 8;
const most: u64 = 1 << 26;

/// Bit in a callee's mask of lost registers: a call of it is rare.
pub const rare: u32 = 1 << 31;

pub fn marked(mask: u32) bool {
    return mask & rare != 0;
}

/// `facts` belongs to the callees, by number. One that is not there is not known to be rare.
pub fn run(
    scratch: Allocator,
    f: *const Function,
    comptime Fact: type,
    facts: []const Fact,
    comptime isRare: fn (Fact) bool,
) ![]u32 {
    return (try profile(scratch, f, Fact, facts, isRare)).often;
}

pub const Profile = struct {
    often: []u32,
    /// Estimated execution weight of each outgoing CFG edge in `f.terminator(b).edges()` order.
    edge_often: []const [2]u32,
    depth: []const u32,
    loop_head: []const u32,
    loop_parent: []const u32,
    max_depth: u32,
    cold: []const bool,
};

/// Estimated execution count of CFG edge `from -> to`, bounded by `min(often[from], often[to])`.
pub fn edgeWeight(
    f: *const Function,
    often: []const u32,
    edge_often: []const [2]u32,
    from: u32,
    to: u32,
) u32 {
    assert(from < often.len);
    assert(to < often.len);
    assert(edge_often.len == often.len);
    const cap = @min(often[from], often[to]);
    const edges = f.terminator(from).edges();
    assert(edges[0] == to or edges[1] == to);
    var w: u64 = 0;
    if (edges[0] == to) w += edge_often[from][0];
    if (edges[1] == to) w += edge_often[from][1];
    if (w == 0) return cap;
    return @intCast(@min(w, cap));
}

/// A loop in a seldom chosen branch can still repeat its work on each visit, except blocks
/// semantically classified as cold (traps, unwind pads, rare callees, blocks only reachable
/// through cold seeds, and acyclic predecessors whose every outgoing edge is cold), which
/// are discounted to `cold_weight`.
pub fn profile(
    scratch: Allocator,
    f: *const Function,
    comptime Fact: type,
    facts: []const Fact,
    comptime isRare: fn (Fact) bool,
) !Profile {
    const n = f.blocks.items.len;
    const often = try scratch.alloc(u32, n);
    @memset(often, 0);
    const order = try scratch.alloc(u32, n);
    const number = try scratch.alloc(u32, n);
    const len = try ssa.computeRpo(scratch, f, order, number);
    const depth = try scratch.alloc(u32, n);
    const loop_head = try scratch.alloc(u32, n);
    const loop_parent = try scratch.alloc(u32, n);
    const max_depth = try ssa.loopForest(scratch, f, try scratch.alloc(u32, n), depth, loop_head, loop_parent);
    const cold = try scratch.alloc(bool, n);
    @memset(cold, false);
    const has_call = try scratch.alloc(bool, n);
    @memset(has_call, false);
    if (seedColdBlocks(f, Fact, facts, isRare, order[0..len], cold, has_call)) {
        const queue = try scratch.alloc(u32, n);
        try markUnreachableFromHot(scratch, f, order[0..len], cold, queue);
        propagateColdPreds(f, order[0..len], number, cold, queue);
    }

    const into = try scratch.alloc(u64, n);
    @memset(into, 0);
    const edge_often = try scratch.alloc([2]u32, n);
    @memset(edge_often, .{ 0, 0 });
    if (n != 0) into[0] = once;
    for (order[0..len]) |b| {
        const loops = for (f.predsOf(b)) |p| {
            if (number[p] != NONE and number[p] >= number[b]) break true;
        } else false;
        const raw: u64 = @max(1, @min(most, into[b] * @as(u64, if (loops) turns else 1)));
        const here: u64 = if (cold[b]) cold_weight else raw;
        assert(here >= 1);
        assert(here <= most);
        often[b] = @intCast(here);
        const to = f.terminator(b).edges();
        if (to[0] == NONE) continue;
        if (to[1] == NONE) {
            into[to[0]] += here;
            edge_often[b][0] = @intCast(here);
            continue;
        }
        const first = share(
            kindOf(cold, has_call, to[0]),
            kindOf(cold, has_call, to[1]),
            leavesLoop(depth, loop_head, loop_parent, b, to[0]),
            leavesLoop(depth, loop_head, loop_parent, b, to[1]),
        );
        const part = (here * first) >> 10;
        const other = here - part;
        into[to[0]] += part;
        into[to[1]] += other;
        edge_often[b][0] = @intCast(@max(@as(u64, cold_weight), part));
        edge_often[b][1] = @intCast(@max(@as(u64, cold_weight), other));
    }
    return .{
        .often = often,
        .edge_often = edge_often,
        .depth = depth,
        .loop_head = loop_head,
        .loop_parent = loop_parent,
        .max_depth = max_depth,
        .cold = cold,
    };
}

/// Whether CFG edge `b -> target` leaves `b`'s innermost natural loop (including exits directly
/// into a sibling or sequential loop header at the same nesting depth).
fn leavesLoop(
    depth: []const u32,
    loop_head: []const u32,
    loop_parent: []const u32,
    b: u32,
    target: u32,
) bool {
    const db = depth[b];
    if (db == 0) return false;
    if (depth[target] < db) return true;
    const hb = loop_head[b];
    assert(hb != NONE);
    var ht = loop_head[target];
    while (ht != NONE and depth[ht] > db) ht = loop_parent[ht];
    return ht != hb;
}

const Kind = enum { plain, calls, rare };

fn kindOf(cold: []const bool, has_call: []const bool, b: u32) Kind {
    if (cold[b]) return .rare;
    return if (has_call[b]) .calls else .plain;
}

/// Semantically seeds cold blocks (never by name): `.trap`, `.unwind` landing pads,
/// blocks marked `isRare`, and calls to `isRare` callees. Entry block `0` is never marked cold.
fn seedColdBlocks(
    f: *const Function,
    comptime Fact: type,
    facts: []const Fact,
    comptime isRare: fn (Fact) bool,
    rpo: []const u32,
    cold: []bool,
    has_call: []bool,
) bool {
    const n = f.blocks.items.len;
    assert(cold.len == n);
    assert(has_call.len == n);
    var seeded = false;
    for (rpo) |b| {
        const block = f.blocks.items[b];
        if (block.inst_end <= block.inst_start) continue;
        const end = f.terminator(b);
        if (end.op == .unwind and end.rhs != 0 and end.rhs < n) {
            cold[end.rhs] = true;
            seeded = true;
        }
        const ops = f.insts.items(.op)[block.inst_start..block.inst_end];
        const aux = f.insts.items(.aux)[block.inst_start..block.inst_end];
        var calls = false;
        var block_cold = f.isRare(b);
        for (ops, aux) |op, target| switch (op) {
            .call => {
                if (target < facts.len and isRare(facts[target])) block_cold = true;
                calls = true;
            },
            .call_indirect => calls = true,
            .trap => block_cold = true,
            else => {},
        };
        has_call[b] = calls;
        if (b != 0 and block_cold) {
            cold[b] = true;
            seeded = true;
        }
    }
    return seeded;
}

/// Marks blocks unreachable from entry without crossing a cold seed (for example, cleanup chains
/// reached only through an unwind landing pad or loops inside a cold error arm).
fn markUnreachableFromHot(
    scratch: Allocator,
    f: *const Function,
    rpo: []const u32,
    cold: []bool,
    queue: []u32,
) !void {
    const n = f.blocks.items.len;
    assert(queue.len == n);
    assert(n > 0);
    const visited = try scratch.alloc(bool, n);
    @memset(visited, false);
    queue[0] = 0;
    visited[0] = true;
    var q_len: usize = 1;
    var q_i: usize = 0;
    while (q_i < q_len) : (q_i += 1) {
        const b = queue[q_i];
        const block = f.blocks.items[b];
        if (block.inst_end <= block.inst_start) continue;
        for (f.terminator(b).edges()) |next| {
            if (next >= n or visited[next] or cold[next]) continue;
            assert(q_len < n);
            visited[next] = true;
            queue[q_len] = next;
            q_len += 1;
        }
    }
    for (rpo) |b| {
        if (b != 0 and !visited[b]) cold[b] = true;
    }
}

/// Pulls in acyclic predecessors whose every outgoing edge leads to a cold block.
/// Cycles with a back edge and a cold exit stay hot so active loops retain loop amplification.
fn propagateColdPreds(
    f: *const Function,
    rpo: []const u32,
    number: []const u32,
    cold: []bool,
    queue: []u32,
) void {
    const n = f.blocks.items.len;
    assert(queue.len == n);
    var q_len: usize = 0;
    for (rpo) |b| {
        if (!cold[b]) continue;
        assert(q_len < n);
        queue[q_len] = b;
        q_len += 1;
    }
    var q_i: usize = 0;
    while (q_i < q_len) : (q_i += 1) {
        for (f.predsOf(queue[q_i])) |p| {
            if (p == 0 or cold[p] or number[p] == NONE) continue;
            const edges = f.terminator(p).edges();
            if (edges[0] == NONE) continue;
            for (edges) |next| {
                if (next != NONE and (next >= n or !cold[next])) break;
            } else {
                assert(q_len < n);
                cold[p] = true;
                queue[q_len] = p;
                q_len += 1;
            }
        }
    }
}

/// How much of 1024 goes the first way.
fn share(a: Kind, b: Kind, a_leaves: bool, b_leaves: bool) u64 {
    if ((a == .rare) != (b == .rare)) return if (a == .rare) 0 else 1024;
    if (a_leaves != b_leaves) return if (a_leaves) 1024 / turns else 1024 - 1024 / turns;
    if ((a == .calls) != (b == .calls)) return if (a == .calls) 256 else 768;
    return 512;
}

test "a loop counts its turns, and the side of a trap nothing" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "loop", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const stop = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    try b.jump(head);
    b.switchToBlock(head);
    try b.branch(x, body, exit);
    b.switchToBlock(body);
    try b.branch(x, stop, head);
    b.switchToBlock(stop);
    try b.trap();
    b.switchToBlock(exit);
    try b.ret(x);
    const f = try b.finish();
    const prof = try profile(a, &f, u32, &.{}, marked);
    try t.expectEqual(once, prof.often[entry]);
    try t.expectEqual(once * turns, prof.often[head]);
    try t.expectEqual(once * (turns - 1), prof.often[body]);
    try t.expectEqual(cold_weight, prof.often[stop]);
    try t.expect(prof.cold[stop] and !prof.cold[body]);
    try t.expectEqual(once, prof.often[exit]);
}

test "nested loop traps, acyclic trap guards, and cold-callee loops stay discounted while active loops stay hot" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "nested_cold", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const outer = try b.createBlock();
    const inner = try b.createBlock();
    const guard = try b.createBlock();
    const fail_a = try b.createBlock();
    const fail_b = try b.createBlock();
    const fail_trap = try b.createBlock();
    const cold_arm = try b.createBlock();
    const cold_loop = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    const x = try b.param(0);
    try b.jump(outer);
    b.switchToBlock(outer);
    try b.branch(x, inner, cold_arm);
    b.switchToBlock(inner);
    try b.branch(x, guard, outer);
    b.switchToBlock(guard);
    try b.branch(x, fail_a, fail_b);
    b.switchToBlock(fail_a);
    try b.jump(fail_trap);
    b.switchToBlock(fail_b);
    try b.jump(fail_trap);
    b.switchToBlock(fail_trap);
    try b.trap();
    b.switchToBlock(cold_arm);
    _ = try b.call(0, .void, &.{});
    try b.jump(cold_loop);
    b.switchToBlock(cold_loop);
    try b.branch(x, cold_loop, exit);
    b.switchToBlock(exit);
    try b.ret(x);

    const f = try b.finish();
    const masks = [_]u32{rare};
    const prof = try profile(a, &f, u32, &masks, marked);
    try t.expect(!prof.cold[entry] and !prof.cold[outer] and !prof.cold[inner]);
    for ([_]u32{ guard, fail_a, fail_b, fail_trap, cold_arm, cold_loop }) |blk| {
        try t.expect(prof.cold[blk]);
        try t.expectEqual(cold_weight, prof.often[blk]);
    }

    // A loop whose sole exit is a trap retains loop amplification while the trap itself stays cold.
    var lb = try ssa.SsaBuilder.init(a, "trap_exit_loop", &.{.u64}, .u64);
    defer lb.deinit();
    const l_entry = try lb.createBlock();
    const l_loop = try lb.createBlock();
    const l_trap = try lb.createBlock();
    lb.switchToBlock(l_entry);
    const lx = try lb.param(0);
    try lb.jump(l_loop);
    lb.switchToBlock(l_loop);
    try lb.branch(lx, l_loop, l_trap);
    lb.switchToBlock(l_trap);
    try lb.trap();
    const lf = try lb.finish();
    const lprof = try profile(a, &lf, u32, &.{}, marked);
    try t.expect(!lprof.cold[l_loop]);
    try t.expectEqual(once * turns, lprof.often[l_loop]);
    try t.expect(lprof.cold[l_trap]);
    try t.expectEqual(cold_weight, lprof.often[l_trap]);
}

test "sequential loops exiting directly into the next loop header keep equal loop and exit edge weights" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "seq_loops", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop1 = try b.createBlock();
    const loop2 = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    try b.jump(loop1);
    b.switchToBlock(loop1);
    try b.branch(x, loop1, loop2);
    b.switchToBlock(loop2);
    try b.branch(x, loop2, exit);
    b.switchToBlock(exit);
    try b.ret(x);
    const f = try b.finish();
    const prof = try profile(a, &f, u32, &.{}, marked);
    try t.expectEqual(once, prof.often[entry]);
    try t.expectEqual(once * turns, prof.often[loop1]);
    try t.expectEqual(once * turns, prof.often[loop2]);
    try t.expectEqual(once, prof.often[exit]);
    try t.expectEqual(once, edgeWeight(&f, prof.often, prof.edge_often, loop1, loop2));
    try t.expectEqual(once * (turns - 1), edgeWeight(&f, prof.often, prof.edge_often, loop1, loop1));
    try t.expectEqual(once, edgeWeight(&f, prof.often, prof.edge_often, loop2, exit));
}
