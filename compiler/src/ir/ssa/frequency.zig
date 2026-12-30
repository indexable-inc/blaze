//! How often each block runs, guessed from the graph alone. A turn of a loop counts eight times what enters it, and a
//! multi-exit loop splits its `1 / turns` exit budget across its longest chain of exit branches so flow stays balanced
//! across the loop body and post-loop exit. A side that ends the program, throws, or calls what is marked as rare gets
//! next to nothing, and the other side everything. So does what a pass has marked as rare, any block only reachable
//! through a cold seed, and any acyclic predecessor whose every outgoing edge is cold. Loops with a single trap exit
//! keep their loop amplification. Otherwise the side that stays in the loop, continues past an early return, or avoids
//! a call is the likelier one.
//!
//! Only cost is decided from this, so a wrong guess is slow and never wrong.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("mod.zig");
const Function = ssa.Function;
const NONE = ssa.NONE;
const assert = std.debug.assert;
const heap = std.heap;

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
    const returns_soon = try scratch.alloc(bool, n);
    @memset(returns_soon, false);
    markEarlyReturns(f, order[0..len], number, depth, cold, returns_soon);
    const serial_exits = try computeSerialExits(scratch, f, order[0..len], number, depth, loop_head, loop_parent, cold);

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
        const k0 = kindOf(cold, has_call, to[0]);
        const k1 = kindOf(cold, has_call, to[1]);
        const l0 = leavesLoop(depth, loop_head, loop_parent, b, to[0]);
        const l1 = leavesLoop(depth, loop_head, loop_parent, b, to[1]);
        const part: u64 = if ((k0 == .rare) != (k1 == .rare))
            (if (k0 == .rare) 0 else here)
        else if (l0 != l1) blk: {
            const exits: u64 = serial_exits[loop_head[b]];
            assert(exits >= 1);
            const exit_flow = here / (@as(u64, turns) * exits);
            break :blk if (l0) exit_flow else here - exit_flow;
        } else blk: {
            const first = share(k0, k1, returns_soon[to[0]], returns_soon[to[1]]);
            break :blk (here * first) >> 10;
        };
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

/// Marks non-cold blocks outside natural loops whose sole non-cold forward path exits via
/// `.ret` without branching or entering a loop. Guards such as `if err { return Err(...); }`
/// land in these blocks, so `share()` predicts continuation over early return.
fn markEarlyReturns(
    f: *const Function,
    rpo: []const u32,
    number: []const u32,
    depth: []const u32,
    cold: []const bool,
    returns_soon: []bool,
) void {
    const n = f.blocks.items.len;
    assert(returns_soon.len == n);
    var idx = rpo.len;
    while (idx > 0) {
        idx -= 1;
        const b = rpo[idx];
        if (cold[b] or depth[b] != 0) continue;
        const block = f.blocks.items[b];
        if (block.inst_end <= block.inst_start) continue;
        const term = f.terminator(b);
        if (term.op == .ret) {
            returns_soon[b] = true;
            continue;
        }
        const to = term.edges();
        var live_next: u32 = NONE;
        var live_count: u8 = 0;
        for (to) |next| {
            if (next == NONE or next >= n or cold[next]) continue;
            live_next = next;
            live_count += 1;
        }
        if (live_count == 1 and number[live_next] != NONE and number[live_next] > number[b] and
            returns_soon[live_next])
        {
            returns_soon[b] = true;
        }
    }
}

fn directChildLoop(
    loop_head: []const u32,
    loop_parent: []const u32,
    depth: []const u32,
    p: u32,
    parent_head: u32,
    parent_depth: u32,
    bound: usize,
) ?u32 {
    var h = loop_head[p];
    var steps: usize = bound;
    while (h != NONE and depth[h] > parent_depth + 1 and steps != 0) : (steps -= 1) {
        h = loop_parent[h];
    }
    return if (h != NONE and loop_parent[h] == parent_head) h else null;
}

/// For each natural loop header `h`, computes the longest chain of non-cold single-exit
/// branches along any acyclic intra-loop path inside `h` (at least 1). Splitting each exit
/// branch by `turns * serial_exits[h]` preserves flow conservation across multi-exit loops
/// instead of draining body frequency and inflating post-loop exit blocks up to `turns`x.
fn computeSerialExits(
    scratch: Allocator,
    f: *const Function,
    rpo: []const u32,
    number: []const u32,
    depth: []const u32,
    loop_head: []const u32,
    loop_parent: []const u32,
    cold: []const bool,
) ![]u32 {
    const n = f.blocks.items.len;
    const serial = try scratch.alloc(u32, n);
    @memset(serial, 1);
    const out_exits = try scratch.alloc(u32, n);
    @memset(out_exits, 0);
    const child_carry = try scratch.alloc(u32, n);
    @memset(child_carry, 0);
    for (rpo) |b| {
        const db = depth[b];
        if (db == 0 or cold[b]) continue;
        const hb = loop_head[b];
        assert(hb < n);
        var in_max: u32 = 0;
        if (b == hb) {
            const parent = loop_parent[hb];
            if (parent != NONE) {
                var carry: u32 = 0;
                for (f.predsOf(b)) |p| {
                    if (p >= n or cold[p] or number[p] == NONE or number[p] >= number[b]) continue;
                    if (depth[p] < db - 1) continue;
                    if (loop_head[p] == parent) {
                        carry = @max(carry, out_exits[p]);
                    } else if (depth[p] >= db) {
                        if (directChildLoop(loop_head, loop_parent, depth, p, parent, db - 1, n)) |ch| {
                            carry = @max(carry, child_carry[ch]);
                        }
                    }
                }
                child_carry[hb] = carry;
            }
        } else {
            for (f.predsOf(b)) |p| {
                if (p >= n or cold[p] or number[p] == NONE or number[p] >= number[b]) continue;
                if (loop_head[p] == hb) {
                    in_max = @max(in_max, out_exits[p]);
                } else if (depth[p] > db) {
                    if (directChildLoop(loop_head, loop_parent, depth, p, hb, db, n)) |ch| {
                        in_max = @max(in_max, child_carry[ch]);
                    }
                }
            }
        }
        const to = f.terminator(b).edges();
        const is_exit = to[0] < n and to[1] < n and
            !cold[to[0]] and !cold[to[1]] and
            (leavesLoop(depth, loop_head, loop_parent, b, to[0]) !=
                leavesLoop(depth, loop_head, loop_parent, b, to[1]));
        assert(in_max < std.math.maxInt(u32));
        const cur = in_max + @intFromBool(is_exit);
        out_exits[b] = cur;
        if (cur > serial[hb]) serial[hb] = cur;
    }
    return serial;
}

/// How much of 1024 goes the first way when neither side is rare or leaves a loop.
fn share(a: Kind, b: Kind, a_returns: bool, b_returns: bool) u64 {
    if (a_returns != b_returns) return if (a_returns) 1024 / turns else 1024 - 1024 / turns;
    if ((a == .calls) != (b == .calls)) return if (a == .calls) 256 else 768;
    return 512;
}

test "a loop counts its turns, and the side of a trap nothing" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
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
    var arena = heap.ArenaAllocator.init(t.allocator);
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
    var arena = heap.ArenaAllocator.init(t.allocator);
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

test "multi-exit loops preserve flow conservation across serial, parallel, and nested exits" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 1. Serial 8-exit loop: late body blocks stay hot and total exit flow does not exceed `once`.
    {
        var b = try ssa.SsaBuilder.init(a, "serial_exits", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        var body: [8]u32 = undefined;
        for (&body) |*blk| blk.* = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.jump(body[0]);
        for (body, 0..) |blk, i| {
            b.switchToBlock(blk);
            try b.branch(x, body[(i + 1) % body.len], exit);
        }
        b.switchToBlock(exit);
        try b.ret(x);
        const f = try b.finish();
        const prof = try profile(a, &f, u32, &.{}, marked);
        try t.expectEqual(once * turns, prof.often[body[0]]);
        try t.expect(prof.often[body[7]] >= once * (turns - 1));
        try t.expect(prof.often[exit] <= once);
        try t.expect(prof.often[exit] >= once / 2);
    }

    // 2. Parallel 2-arm switch inside a loop (1 exit per arm): serial depth stays 1 and exit equals `once`.
    {
        var b = try ssa.SsaBuilder.init(a, "parallel_exits", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.jump(head);
        b.switchToBlock(head);
        try b.branch(x, left, right);
        b.switchToBlock(left);
        try b.branch(x, head, exit);
        b.switchToBlock(right);
        try b.branch(x, head, exit);
        b.switchToBlock(exit);
        try b.ret(x);
        const f = try b.finish();
        const prof = try profile(a, &f, u32, &.{}, marked);
        try t.expectEqual(once * turns, prof.often[head]);
        try t.expectEqual(once, prof.often[exit]);
    }

    // 3. Outer loop with one exit before and one exit after an inner loop carries serial depth 2.
    {
        var b = try ssa.SsaBuilder.init(a, "nested_serial", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const outer = try b.createBlock();
        const inner = try b.createBlock();
        const after = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.jump(outer);
        b.switchToBlock(outer);
        try b.branch(x, inner, exit);
        b.switchToBlock(inner);
        try b.branch(x, inner, after);
        b.switchToBlock(after);
        try b.branch(x, outer, exit);
        b.switchToBlock(exit);
        try b.ret(x);
        const f = try b.finish();
        const prof = try profile(a, &f, u32, &.{}, marked);
        try t.expect(prof.often[exit] <= once);
        try t.expect(prof.often[after] >= once * (turns - 1));
        try t.expectEqual(once / 2, edgeWeight(&f, prof.often, prof.edge_often, outer, exit));
        try t.expect(edgeWeight(&f, prof.often, prof.edge_often, after, exit) <= once / 2);
    }

    // 4. Irreducible two-entry cycle and unreachable block stay bounded and deterministic.
    {
        var b = try ssa.SsaBuilder.init(a, "irreducible_unreachable", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const dead = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.branch(x, left, right);
        b.switchToBlock(left);
        try b.branch(x, right, exit);
        b.switchToBlock(right);
        try b.branch(x, left, exit);
        b.switchToBlock(dead);
        try b.ret(x);
        b.switchToBlock(exit);
        try b.ret(x);
        const f = try b.finish();
        const p1 = try profile(a, &f, u32, &.{}, marked);
        const p2 = try profile(a, &f, u32, &.{}, marked);
        try t.expectEqualSlices(u32, p1.often, p2.often);
        try t.expectEqual(@as(u32, 0), p1.often[dead]);
        try t.expect(p1.often[left] >= once / 2 and p1.often[right] >= once / 2);
    }
}

test "early-return guard chains preserve main-path frequency while paired returns keep call bias" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 1. Six sequential `if cond { return 0; }` guards (some continuing into calls) before a loop.
    {
        var b = try ssa.SsaBuilder.init(a, "guard_chain", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        var checks: [6]u32 = undefined;
        for (&checks) |*blk| blk.* = try b.createBlock();
        const early_ret = try b.createBlock();
        const loop = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const zero = try b.constU64(0);
        try b.jump(checks[0]);
        for (checks, 0..) |blk, i| {
            b.switchToBlock(blk);
            if (i % 2 == 1) _ = try b.call(0, .u64, &.{x});
            const next = if (i + 1 < checks.len) checks[i + 1] else loop;
            try b.branch(x, next, early_ret);
        }
        b.switchToBlock(early_ret);
        try b.ret(zero);
        b.switchToBlock(loop);
        try b.branch(x, loop, exit);
        b.switchToBlock(exit);
        try b.ret(x);
        const f = try b.finish();
        const prof = try profile(a, &f, u32, &.{}, marked);
        // Main loop stays well above `2 * once` (callee-saved threshold) despite 6 guards + calls.
        try t.expect(prof.often[loop] > 2 * once);
        try t.expect(prof.often[checks[5]] > prof.often[early_ret] / 2);
    }

    // 2. Negative control: fast early return vs slow call-and-return both return immediately,
    //    so call-free fast path still wins 3:1.
    {
        var b = try ssa.SsaBuilder.init(a, "fast_vs_slow_ret", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const fast = try b.createBlock();
        const slow = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.branch(x, fast, slow);
        b.switchToBlock(fast);
        try b.ret(x);
        b.switchToBlock(slow);
        const y = try b.call(0, .u64, &.{x});
        try b.ret(y);
        const f = try b.finish();
        const prof = try profile(a, &f, u32, &.{}, marked);
        try t.expectEqual((once * 3) / 4, prof.often[fast]);
        try t.expectEqual(once / 4, prof.often[slow]);
    }

    // 3. Unwind landing pad off an early-return arm stays cold and does not defeat early-return detection.
    {
        var b = try ssa.SsaBuilder.init(a, "unwind_early_ret", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const early_call = try b.createBlock();
        const early_ret = try b.createBlock();
        const pad = try b.createBlock();
        const loop = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.branch(x, loop, early_call);
        b.switchToBlock(early_call);
        const err_v = try b.call(0, .u64, &.{x});
        try b.unwind(early_ret, pad);
        b.switchToBlock(early_ret);
        try b.ret(err_v);
        b.switchToBlock(pad);
        try b.trap();
        b.switchToBlock(loop);
        try b.branch(x, loop, exit);
        b.switchToBlock(exit);
        try b.ret(x);
        const f = try b.finish();
        const prof = try profile(a, &f, u32, &.{}, marked);
        try t.expect(prof.cold[pad]);
        try t.expectEqual(cold_weight, prof.often[pad]);
        try t.expectEqual(once / turns, prof.often[early_call]);
        try t.expectEqual((once - once / turns) * turns, prof.often[loop]);
    }
}
