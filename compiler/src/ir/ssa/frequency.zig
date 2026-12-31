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

/// Bit in a callee's mask of lost registers: a call of it is statically rare (`cold` / `noreturn`).
pub const rare: u32 = 1 << 31;
/// Bit in a callee's mask: the module has profile samples and bits `24..29` hold `encodeHeat(profile_count)`.
pub const profiled: u32 = 1 << 30;
pub const heat_shift: u5 = 24;
pub const heat_mask: u32 = 0x3f << heat_shift;
/// Non-clobber metadata bits in callee masks preserved across IPRA learning.
pub const meta_mask: u32 = rare | profiled | heat_mask;

comptime {
    assert(rare & profiled == 0);
    assert((rare | profiled) & heat_mask == 0);
    assert(meta_mask == 0xff00_0000);
}

pub fn marked(mask: u32) bool {
    return mask & rare != 0;
}

/// Quantizes a sample count to `0` (zero samples) or `1..63` (`1 + floor(log2(count))`).
pub fn encodeHeat(count: u64) u6 {
    if (count == 0) return 0;
    return @intCast(@min(@as(u32, 63), 64 - @clz(count)));
}

/// Encodes callee coldness and optional quantized profile heat into the top metadata byte of a clobber mask.
/// Returns the exact same bit pattern as before (`rare` or `0`) when `any_profile` is false.
pub fn encodeMaskMeta(any_profile: bool, profile_count: u64, is_rare: bool) u32 {
    const r: u32 = if (is_rare) rare else 0;
    if (!any_profile) return r;
    return r | profiled | (@as(u32, encodeHeat(profile_count)) << heat_shift);
}

/// Extracts quantized profile heat (`0..63`) from a callee clobber mask, or `null` when unprofiled.
pub fn maskHeat(mask: u32) ?u6 {
    return if (mask & profiled != 0) @intCast((mask & heat_mask) >> heat_shift) else null;
}

fn noHeat(comptime Fact: type) fn (Fact) ?u6 {
    return struct {
        fn get(_: Fact) ?u6 {
            return null;
        }
    }.get;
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

pub fn runWithHeat(
    scratch: Allocator,
    f: *const Function,
    comptime Fact: type,
    facts: []const Fact,
    comptime isRare: fn (Fact) bool,
    comptime heatOf: fn (Fact) ?u6,
) ![]u32 {
    return (try profileWithHeat(scratch, f, Fact, facts, isRare, heatOf)).often;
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
    return profileWithHeat(scratch, f, Fact, facts, isRare, noHeat(Fact));
}

pub fn profileWithHeat(
    scratch: Allocator,
    f: *const Function,
    comptime Fact: type,
    facts: []const Fact,
    comptime isRare: fn (Fact) bool,
    comptime heatOf: fn (Fact) ?u6,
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
    const has_profiled_call = try scratch.alloc(bool, n);
    @memset(has_profiled_call, false);
    const block_heat = try scratch.alloc(u6, n);
    @memset(block_heat, 0);
    const queue = try scratch.alloc(u32, n);
    if (seedColdBlocks(
        f,
        Fact,
        facts,
        isRare,
        heatOf,
        order[0..len],
        cold,
        has_call,
        has_profiled_call,
        block_heat,
    )) {
        try markUnreachableFromHot(scratch, f, order[0..len], cold, queue);
        propagateColdPreds(f, order[0..len], number, cold, queue);
    }
    if (try markProfileColdArms(
        scratch,
        f,
        order[0..len],
        number,
        depth,
        loop_head,
        has_call,
        has_profiled_call,
        block_heat,
        cold,
        queue,
    )) {
        try markUnreachableFromHot(scratch, f, order[0..len], cold, queue);
        propagateColdPreds(f, order[0..len], number, cold, queue);
    }
    propagateArmHeat(f, order[0..len], number, depth, cold, has_call, has_profiled_call, block_heat);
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
            const first = profileShare(block_heat, has_profiled_call, to[0], to[1]) orelse
                share(k0, k1, returns_soon[to[0]], returns_soon[to[1]]);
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
/// Also records per-block profiled callee heat when `heatOf` supplies sample heat.
fn seedColdBlocks(
    f: *const Function,
    comptime Fact: type,
    facts: []const Fact,
    comptime isRare: fn (Fact) bool,
    comptime heatOf: fn (Fact) ?u6,
    rpo: []const u32,
    cold: []bool,
    has_call: []bool,
    has_profiled_call: []bool,
    block_heat: []u6,
) bool {
    const n = f.blocks.items.len;
    assert(cold.len == n);
    assert(has_call.len == n);
    assert(has_profiled_call.len == n);
    assert(block_heat.len == n);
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
        var profiled_call = false;
        var unknown_call = false;
        var max_heat: u6 = 0;
        for (ops, aux) |op, target| switch (op) {
            .call => {
                if (target < facts.len) {
                    if (isRare(facts[target])) block_cold = true;
                    if (heatOf(facts[target])) |h| {
                        profiled_call = true;
                        if (h > max_heat) max_heat = h;
                    } else {
                        unknown_call = true;
                    }
                } else {
                    unknown_call = true;
                }
                calls = true;
            },
            .call_indirect => {
                unknown_call = true;
                calls = true;
            },
            .trap => block_cold = true,
            else => {},
        };
        has_call[b] = calls;
        has_profiled_call[b] = profiled_call and !unknown_call;
        block_heat[b] = max_heat;
        if (b != 0 and block_cold) {
            cold[b] = true;
            seeded = true;
        }
    }
    return seeded;
}

fn evictFromPred(
    f: *const Function,
    p: u32,
    cold: []const bool,
    cand: []bool,
    queue: []u32,
    q_len: *usize,
) void {
    const n = f.blocks.items.len;
    const blk = f.blocks.items[p];
    if (blk.inst_end <= blk.inst_start) return;
    const edges = f.terminator(p).edges();
    if (edges[0] == NONE) return;
    for (edges) |next| {
        if (next != NONE and next < n and !cold[next] and !cand[next]) return;
    }
    for (edges) |next| {
        if (next != NONE and next < n and cand[next]) {
            cand[next] = false;
            assert(q_len.* < n);
            queue[q_len.*] = next;
            q_len.* += 1;
        }
    }
}

/// Evicts any candidate in `cand` that is forced by a non-(`cold | cand`) predecessor whose every
/// outgoing edge lands in `cold | cand`. Moving a block out of `cand` is monotone, so each block
/// enters `queue` at most once (`O(V + E)`).
fn evictForcedCandidates(
    f: *const Function,
    rpo: []const u32,
    number: []const u32,
    cold: []const bool,
    cand: []bool,
    queue: []u32,
) void {
    assert(queue.len == f.blocks.items.len);
    var q_len: usize = 0;
    for (rpo) |p| {
        if (!cold[p] and !cand[p]) evictFromPred(f, p, cold, cand, queue, &q_len);
    }
    var q_i: usize = 0;
    while (q_i < q_len) : (q_i += 1) {
        const u = queue[q_i];
        assert(number[u] != NONE);
        evictFromPred(f, u, cold, cand, queue, &q_len);
    }
}

/// Pulls in acyclic call-free predecessors whose every outgoing edge leads to `cold | cand` (never entry `0`).
fn propagateCandPreds(
    f: *const Function,
    rpo: []const u32,
    number: []const u32,
    has_call: []const bool,
    cold: []const bool,
    cand: []bool,
    queue: []u32,
) void {
    const n = f.blocks.items.len;
    assert(queue.len == n);
    assert(has_call.len == n);
    var q_len: usize = 0;
    for (rpo) |b| {
        if (!cand[b]) continue;
        assert(q_len < n);
        queue[q_len] = b;
        q_len += 1;
    }
    var q_i: usize = 0;
    while (q_i < q_len) : (q_i += 1) {
        for (f.predsOf(queue[q_i])) |p| {
            if (p == 0 or cold[p] or cand[p] or has_call[p] or number[p] == NONE) continue;
            const edges = f.terminator(p).edges();
            if (edges[0] == NONE) continue;
            for (edges) |next| {
                if (next != NONE and (next >= n or (!cold[next] and !cand[next]))) break;
            } else {
                assert(q_len < n);
                cand[p] = true;
                queue[q_len] = p;
                q_len += 1;
            }
        }
    }
}

/// Evicts any candidate in `cand` that disconnects a sampled-callee block (`block_heat > 0`),
/// an unknown/indirect call block, or a non-candidate natural loop header from entry.
fn evictAnchorBlockers(
    scratch: Allocator,
    f: *const Function,
    rpo: []const u32,
    number: []const u32,
    depth: []const u32,
    loop_head: []const u32,
    has_call: []const bool,
    has_profiled_call: []const bool,
    block_heat: []const u6,
    cold: []const bool,
    cand: []bool,
    queue: []u32,
) !void {
    const n = f.blocks.items.len;
    assert(queue.len == n);
    assert(has_call.len == n);
    assert(has_profiled_call.len == n);
    assert(block_heat.len == n);
    const visited = try scratch.alloc(bool, n);
    @memset(visited, false);
    queue[0] = 0;
    visited[0] = true;
    var q_len: usize = 1;
    var q_i: usize = 0;
    while (q_i < q_len) : (q_i += 1) {
        const b = queue[q_i];
        const blk = f.blocks.items[b];
        if (blk.inst_end <= blk.inst_start) continue;
        for (f.terminator(b).edges()) |next| {
            if (next >= n or visited[next] or cold[next] or cand[next]) continue;
            assert(q_len < n);
            visited[next] = true;
            queue[q_len] = next;
            q_len += 1;
        }
    }

    const anchor_reach = try scratch.alloc(bool, n);
    @memset(anchor_reach, false);
    q_len = 0;
    for (rpo) |b| {
        if (b == 0 or visited[b] or cold[b]) continue;
        const is_anchor = block_heat[b] > 0 or
            (has_call[b] and !has_profiled_call[b]) or
            (!cand[b] and depth[b] > 0 and loop_head[b] == b);
        if (!is_anchor) continue;
        assert(q_len < n);
        anchor_reach[b] = true;
        queue[q_len] = b;
        q_len += 1;
    }
    if (q_len == 0) return;

    q_i = 0;
    var evicted_any = false;
    while (q_i < q_len) : (q_i += 1) {
        for (f.predsOf(queue[q_i])) |p| {
            if (p == 0 or cold[p] or number[p] == NONE or visited[p] or anchor_reach[p]) continue;
            assert(q_len < n);
            anchor_reach[p] = true;
            queue[q_len] = p;
            q_len += 1;
            if (cand[p]) {
                cand[p] = false;
                evicted_any = true;
            }
        }
    }
    if (evicted_any) evictForcedCandidates(f, rpo, number, cold, cand, queue);
}

/// Promotes safe one-sided 0-sample-callee arms in sampled callers (`f.profile_count != 0`) into
/// `cold`. Evicts candidates forced by a non-cold predecessor or disconnecting any sampled-callee
/// block, unknown/indirect call block, or non-candidate natural loop header from entry.
pub fn markProfileColdArms(
    scratch: Allocator,
    f: *const Function,
    rpo: []const u32,
    number: []const u32,
    depth: []const u32,
    loop_head: []const u32,
    has_call: []const bool,
    has_profiled_call: []const bool,
    block_heat: []const u6,
    cold: []bool,
    queue: []u32,
) !bool {
    const n = f.blocks.items.len;
    assert(cold.len == n);
    assert(queue.len == n);
    assert(has_call.len == n);
    assert(has_profiled_call.len == n);
    assert(block_heat.len == n);
    if (f.profile_count == 0 or n < 2) return false;

    const cand = try scratch.alloc(bool, n);
    @memset(cand, false);
    var any = false;
    for (rpo) |b| {
        if (b != 0 and !cold[b] and has_profiled_call[b] and block_heat[b] == 0) {
            cand[b] = true;
            any = true;
        }
    }
    if (!any) return false;

    propagateCandPreds(f, rpo, number, has_call, cold, cand, queue);
    evictForcedCandidates(f, rpo, number, cold, cand, queue);
    try evictAnchorBlockers(
        scratch,
        f,
        rpo,
        number,
        depth,
        loop_head,
        has_call,
        has_profiled_call,
        block_heat,
        cold,
        cand,
        queue,
    );

    var marked_any = false;
    for (rpo) |b| {
        if (cand[b]) {
            cold[b] = true;
            marked_any = true;
        }
    }
    return marked_any;
}

/// Propagates exclusive single-arm callee heat backward through non-cold, single-entry, call-free
/// straight-line prep blocks (`branch -> prep -> call`) without crossing joins or loops.
fn propagateArmHeat(
    f: *const Function,
    rpo: []const u32,
    number: []const u32,
    depth: []const u32,
    cold: []const bool,
    has_call: []const bool,
    has_profiled_call: []bool,
    block_heat: []u6,
) void {
    const n = f.blocks.items.len;
    assert(has_call.len == n);
    assert(has_profiled_call.len == n);
    assert(block_heat.len == n);
    var idx = rpo.len;
    while (idx > 0) {
        idx -= 1;
        const b = rpo[idx];
        if (b == 0 or cold[b] or has_call[b] or has_profiled_call[b]) continue;
        if (f.predsOf(b).len != 1) continue;
        const blk = f.blocks.items[b];
        if (blk.inst_end <= blk.inst_start) continue;
        const to = f.terminator(b).edges();
        if (to[0] == NONE or to[1] != NONE) continue;
        const next = to[0];
        if (next >= n or cold[next] or !has_profiled_call[next]) continue;
        if (number[next] == NONE or number[next] <= number[b]) continue;
        if (depth[next] != depth[b] or f.predsOf(next).len != 1) continue;
        has_profiled_call[b] = true;
        block_heat[b] = block_heat[next];
    }
}

/// Relative branch weight out of 1024 when both targets carry profiled callee heat.
fn profileShare(
    block_heat: []const u6,
    has_profiled_call: []const bool,
    a: u32,
    b: u32,
) ?u64 {
    if (!has_profiled_call[a] or !has_profiled_call[b]) return null;
    const ha = block_heat[a];
    const hb = block_heat[b];
    if (ha == hb) return null;
    const diff: u6 = if (ha > hb) ha - hb else hb - ha;
    const shift: u6 = @min(diff, 10);
    const ratio: u64 = @as(u64, 1) << shift;
    const major: u64 = (1024 * ratio) / (ratio + 1);
    return if (ha > hb) major else 1024 - major;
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

test "profile metadata encodes log2 heat tiers and keeps unprofiled masks unchanged" {
    const t = std.testing;
    try t.expectEqual(@as(u32, 0), encodeMaskMeta(false, 0, false));
    try t.expectEqual(rare, encodeMaskMeta(false, 0, true));
    try t.expectEqual(@as(?u6, null), maskHeat(encodeMaskMeta(false, 5000, false)));

    try t.expectEqual(@as(u6, 0), encodeHeat(0));
    try t.expectEqual(@as(u6, 1), encodeHeat(1));
    try t.expectEqual(@as(u6, 2), encodeHeat(2));
    try t.expectEqual(@as(u6, 3), encodeHeat(5));
    try t.expectEqual(@as(u6, 13), encodeHeat(5000));
    try t.expectEqual(@as(u6, 63), encodeHeat(std.math.maxInt(u64)));

    const m_zero = encodeMaskMeta(true, 0, false);
    const m_hot = encodeMaskMeta(true, 5000, false);
    const m_rare = encodeMaskMeta(true, 0, true);
    try t.expect(!marked(m_zero));
    try t.expect(!marked(m_hot));
    try t.expect(marked(m_rare));
    try t.expectEqual(@as(?u6, 0), maskHeat(m_zero));
    try t.expectEqual(@as(?u6, 13), maskHeat(m_hot));
    try t.expectEqual(@as(?u6, 0), maskHeat(m_rare));
}

test "PGO cold-arm marking discounts 0-sample callee arms safely and preserves loops and hot anchors" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 1. Sampled hot loop with a 0-sample callee error arm (not attrs.cold) marks only the error arm cold.
    {
        var b = try ssa.SsaBuilder.init(a, "hot_loop_zero_arm", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const hot_step = try b.createBlock();
        const prep = try b.createBlock();
        const zero_arm = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.jump(head);
        b.switchToBlock(head);
        try b.branch(x, hot_step, exit);
        b.switchToBlock(hot_step);
        try b.branch(x, head, prep);
        b.switchToBlock(prep);
        const arg = try b.add(x, try b.constU64(1));
        try b.jump(zero_arm);
        b.switchToBlock(zero_arm);
        _ = try b.call(0, .u64, &.{arg});
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(x);
        var f = try b.finish();

        const masks = [_]u32{encodeMaskMeta(true, 0, false)};
        // Without caller samples, 0-sample callee is not marked cold.
        const unprof = try profileWithHeat(a, &f, u32, &masks, marked, maskHeat);
        try t.expect(!unprof.cold[prep] and !unprof.cold[zero_arm]);
        try t.expect(unprof.often[zero_arm] > cold_weight);

        // With caller samples, prep + zero_arm become cold while loop stays hot.
        f.profile_count = 1000;
        const prof = try profileWithHeat(a, &f, u32, &masks, marked, maskHeat);
        try t.expect(!prof.cold[entry] and !prof.cold[head] and !prof.cold[hot_step] and !prof.cold[exit]);
        try t.expect(prof.cold[prep] and prof.cold[zero_arm]);
        try t.expectEqual(cold_weight, prof.often[prep]);
        try t.expectEqual(cold_weight, prof.often[zero_arm]);
        try t.expectEqual(once * turns, prof.often[head]);
    }

    // 2. Safety: unconditional 0-sample setup before a hot loop must NOT disconnect the hot loop.
    {
        var b = try ssa.SsaBuilder.init(a, "setup_before_loop", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const setup = try b.createBlock();
        const loop = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.jump(setup);
        b.switchToBlock(setup);
        _ = try b.call(0, .u64, &.{x});
        try b.jump(loop);
        b.switchToBlock(loop);
        try b.branch(x, loop, exit);
        b.switchToBlock(exit);
        try b.ret(x);
        var f = try b.finish();
        f.profile_count = 1000;

        const masks = [_]u32{encodeMaskMeta(true, 0, false)};
        const prof = try profileWithHeat(a, &f, u32, &masks, marked, maskHeat);
        try t.expect(!prof.cold[setup] and !prof.cold[loop]);
        try t.expectEqual(once * turns, prof.often[loop]);
    }

    // 3. Safety: early-return guard + 0-sample init before a hot loop must NOT mark init or loop cold.
    {
        var b = try ssa.SsaBuilder.init(a, "guard_init_loop", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const early_ret = try b.createBlock();
        const init = try b.createBlock();
        const loop = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.branch(x, early_ret, init);
        b.switchToBlock(early_ret);
        try b.ret(x);
        b.switchToBlock(init);
        _ = try b.call(0, .u64, &.{x});
        try b.jump(loop);
        b.switchToBlock(loop);
        try b.branch(x, loop, exit);
        b.switchToBlock(exit);
        try b.ret(x);
        var f = try b.finish();
        f.profile_count = 1000;

        const masks = [_]u32{encodeMaskMeta(true, 0, false)};
        const prof = try profileWithHeat(a, &f, u32, &masks, marked, maskHeat);
        try t.expect(!prof.cold[init] and !prof.cold[loop]);
        try t.expect(prof.often[loop] >= once * turns / 2);
    }

    // 4. Safety: symmetric two-arm 0-sample branch before a hot loop keeps both arms and loop non-cold.
    {
        var b = try ssa.SsaBuilder.init(a, "both_zero_arms", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const arm_a = try b.createBlock();
        const arm_b = try b.createBlock();
        const loop = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.branch(x, arm_a, arm_b);
        b.switchToBlock(arm_a);
        _ = try b.call(0, .u64, &.{x});
        try b.jump(loop);
        b.switchToBlock(arm_b);
        _ = try b.call(0, .u64, &.{x});
        try b.jump(loop);
        b.switchToBlock(loop);
        try b.branch(x, loop, exit);
        b.switchToBlock(exit);
        try b.ret(x);
        var f = try b.finish();
        f.profile_count = 1000;

        const masks = [_]u32{encodeMaskMeta(true, 0, false)};
        const prof = try profileWithHeat(a, &f, u32, &masks, marked, maskHeat);
        try t.expect(!prof.cold[arm_a] and !prof.cold[arm_b] and !prof.cold[loop]);
        try t.expectEqual(once * turns, prof.often[loop]);
    }
}

test "PGO relative callee heat biases branch frequencies through exclusive prep blocks" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var b = try ssa.SsaBuilder.init(a, "rel_heat", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const prep_a = try b.createBlock();
    const call_a = try b.createBlock();
    const prep_b = try b.createBlock();
    const call_b = try b.createBlock();
    const join = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    try b.branch(x, prep_a, prep_b);
    b.switchToBlock(prep_a);
    const xa = try b.add(x, try b.constU64(1));
    try b.jump(call_a);
    b.switchToBlock(call_a);
    try b.writeVar(0, call_a, try b.call(0, .u64, &.{xa}));
    try b.jump(join);
    b.switchToBlock(prep_b);
    const xb = try b.add(x, try b.constU64(2));
    try b.jump(call_b);
    b.switchToBlock(call_b);
    try b.writeVar(0, call_b, try b.call(1, .u64, &.{xb}));
    try b.jump(join);
    b.switchToBlock(join);
    try b.ret(try b.readVar(0, join));
    var f = try b.finish();
    f.profile_count = 5000;

    // Unprofiled: both arms are equal (512 each).
    const plain = [_]u32{ 0, 0 };
    const p_plain = try profileWithHeat(a, &f, u32, &plain, marked, maskHeat);
    try t.expectEqual(once / 2, p_plain.often[prep_a]);
    try t.expectEqual(once / 2, p_plain.often[prep_b]);

    // Profiled: 5000 (heat 13) vs 5 (heat 3) -> 1024:1 split (1023 vs 1).
    const hot_first = [_]u32{ encodeMaskMeta(true, 5000, false), encodeMaskMeta(true, 5, false) };
    const p_first = try profileWithHeat(a, &f, u32, &hot_first, marked, maskHeat);
    try t.expectEqual(once - 1, p_first.often[prep_a]);
    try t.expectEqual(once - 1, p_first.often[call_a]);
    try t.expectEqual(cold_weight, p_first.often[prep_b]);
    try t.expectEqual(cold_weight, p_first.often[call_b]);

    // Symmetric flip: 5 vs 5000 flips weights identically.
    const hot_second = [_]u32{ encodeMaskMeta(true, 5, false), encodeMaskMeta(true, 5000, false) };
    const p_second = try profileWithHeat(a, &f, u32, &hot_second, marked, maskHeat);
    try t.expectEqual(cold_weight, p_second.often[prep_a]);
    try t.expectEqual(once - 1, p_second.often[prep_b]);
}

test "PGO guards reject shared joins, mixed unknown/indirect calls, and forced irreducible cycles" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 1. Shared multi-entry join before a hot call must NOT inherit heat to bias an earlier branch.
    {
        var b = try ssa.SsaBuilder.init(a, "shared_join_heat", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const other_pred = try b.createBlock();
        const shared_join = try b.createBlock();
        const hot_call = try b.createBlock();
        const warm_arm = try b.createBlock();
        const exit = try b.createBlock();

        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.branch(x, other_pred, warm_arm);
        b.switchToBlock(other_pred);
        try b.branch(x, shared_join, warm_arm);
        b.switchToBlock(shared_join);
        try b.jump(hot_call);
        b.switchToBlock(hot_call);
        _ = try b.call(0, .u64, &.{x});
        try b.jump(exit);
        b.switchToBlock(warm_arm);
        // Also jump into shared_join from one side so shared_join has 2 preds.
        const c = try b.call(1, .u64, &.{x});
        try b.branch(c, shared_join, exit);
        b.switchToBlock(exit);
        try b.ret(x);

        var f = try b.finish();
        f.profile_count = 5000;
        const plain_masks = [_]u32{ 0, 0 };
        const plain = try profileWithHeat(a, &f, u32, &plain_masks, marked, maskHeat);
        const masks = [_]u32{ encodeMaskMeta(true, 5000, false), encodeMaskMeta(true, 5, false) };
        const prof = try profileWithHeat(a, &f, u32, &masks, marked, maskHeat);
        // Because `shared_join` has 2 preds it must NOT inherit `hot_call`'s heat to bias `other_pred`:
        // block frequencies must remain identical to the unprofiled graph.
        try t.expectEqualSlices(u32, plain.often, prof.often);
    }

    // 2. A block containing a 0-sample direct call PLUS an indirect call (unknown heat) stays non-cold.
    {
        var b = try ssa.SsaBuilder.init(a, "mixed_unknown_call", &.{ .u64, .ptr }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const hot_arm = try b.createBlock();
        const mixed_arm = try b.createBlock();
        const join = try b.createBlock();

        b.switchToBlock(entry);
        const x = try b.param(0);
        const fp = try b.param(1);
        try b.branch(x, hot_arm, mixed_arm);
        b.switchToBlock(hot_arm);
        try b.writeVar(0, hot_arm, try b.add(x, try b.constU64(1)));
        try b.jump(join);
        b.switchToBlock(mixed_arm);
        const z = try b.call(0, .u64, &.{x});
        const ind = try b.callIndirect(fp, .u64, &.{z});
        try b.writeVar(0, mixed_arm, ind);
        try b.jump(join);
        b.switchToBlock(join);
        try b.ret(try b.readVar(0, join));

        var f = try b.finish();
        f.profile_count = 4000;
        const masks = [_]u32{encodeMaskMeta(true, 0, false)};
        const prof = try profileWithHeat(a, &f, u32, &masks, marked, maskHeat);
        try t.expect(!prof.cold[mixed_arm]);
        try t.expect(prof.often[mixed_arm] > cold_weight);
    }

    // 3. Forced irreducible two-entry 0-sample cycle stays bounded, deterministic, and non-cold.
    {
        var b = try ssa.SsaBuilder.init(a, "irreducible_zero_scc", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const exit = try b.createBlock();

        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.branch(x, left, right);
        b.switchToBlock(left);
        _ = try b.call(0, .u64, &.{x});
        try b.branch(x, right, exit);
        b.switchToBlock(right);
        _ = try b.call(0, .u64, &.{x});
        try b.branch(x, left, exit);
        b.switchToBlock(exit);
        try b.ret(x);

        var f = try b.finish();
        f.profile_count = 4000;
        const masks = [_]u32{encodeMaskMeta(true, 0, false)};
        const p1 = try profileWithHeat(a, &f, u32, &masks, marked, maskHeat);
        const p2 = try profileWithHeat(a, &f, u32, &masks, marked, maskHeat);
        try t.expectEqualSlices(u32, p1.often, p2.often);
        try t.expect(!p1.cold[left] and !p1.cold[right]);
    }

    // 4. Predecessor with a hot or indirect call jumping into a 0-sample call block stays non-cold,
    //    and a 0-sample block jumping into an indirect call is evicted instead of disconnecting it.
    {
        var b = try ssa.SsaBuilder.init(a, "call_chains_around_zero", &.{ .u64, .ptr }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const hot_then_zero = try b.createBlock();
        const zero_tail = try b.createBlock();
        const ind_branch = try b.createBlock();
        const ind_then_zero = try b.createBlock();
        const zero_tail2 = try b.createBlock();
        const zero_then_ind = try b.createBlock();
        const ind_tail = try b.createBlock();
        const exit = try b.createBlock();

        b.switchToBlock(entry);
        const x = try b.param(0);
        const fp = try b.param(1);
        try b.branch(x, hot_then_zero, ind_branch);
        b.switchToBlock(hot_then_zero);
        const h = try b.call(1, .u64, &.{x});
        try b.jump(zero_tail);
        b.switchToBlock(zero_tail);
        _ = try b.call(0, .u64, &.{h});
        try b.jump(exit);
        b.switchToBlock(ind_branch);
        try b.branch(x, ind_then_zero, zero_then_ind);
        b.switchToBlock(ind_then_zero);
        const ind1 = try b.callIndirect(fp, .u64, &.{x});
        try b.jump(zero_tail2);
        b.switchToBlock(zero_tail2);
        _ = try b.call(0, .u64, &.{ind1});
        try b.jump(exit);
        b.switchToBlock(zero_then_ind);
        const z2 = try b.call(0, .u64, &.{x});
        try b.jump(ind_tail);
        b.switchToBlock(ind_tail);
        _ = try b.callIndirect(fp, .u64, &.{z2});
        try b.jump(exit);
        b.switchToBlock(exit);
        try b.ret(x);

        var f = try b.finish();
        f.profile_count = 4000;
        const masks = [_]u32{ encodeMaskMeta(true, 0, false), encodeMaskMeta(true, 4000, false) };
        const prof = try profileWithHeat(a, &f, u32, &masks, marked, maskHeat);
        try t.expect(!prof.cold[hot_then_zero]);
        try t.expect(!prof.cold[ind_then_zero]);
        try t.expect(!prof.cold[zero_then_ind]);
        try t.expect(!prof.cold[ind_tail]);
    }
}
