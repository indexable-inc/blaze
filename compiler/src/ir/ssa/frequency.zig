//! How often each block runs, guessed from the graph alone. A turn of a loop counts eight times what enters it. A side
//! that ends the program, throws, or calls what is marked as rare gets next to nothing, and the other side everything.
//! So does what a pass has marked as rare. Otherwise the side that stays in the loop and the side without a call are
//! the likelier ones.
//!
//! Only cost is decided from this, so a wrong guess is slow and never wrong.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("mod.zig");
const Function = ssa.Function;
const NONE = ssa.NONE;

/// The entry. What runs less often than this many times less counts as one.
pub const once: u32 = 1 << 10;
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

pub const Profile = struct { often: []u32, depth: []const u32 };

/// A loop in a seldom chosen branch can still repeat its work on each visit.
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
    try ssa.loopDepths(scratch, f, try scratch.alloc(u32, n), depth);
    const kind = try scratch.alloc(Kind, n);
    @memset(kind, .plain);
    // Backwards, so that a block all of whose ways on are rare is rare too.
    var k = len;
    while (k != 0) {
        k -= 1;
        const b = order[k];
        const end = f.terminator(b);
        if (end.op == .unwind) kind[end.rhs] = .rare;
        kind[b] = look(f, b, Fact, facts, isRare, kind, number);
    }
    const into = try scratch.alloc(u64, n);
    @memset(into, 0);
    into[0] = once;
    for (order[0..len]) |b| {
        const loops = for (f.predsOf(b)) |p| {
            if (number[p] != NONE and number[p] >= number[b]) break true;
        } else false;
        const here: u64 = @max(1, @min(most, into[b] * @as(u64, if (loops) turns else 1)));
        often[b] = @intCast(here);
        const to = f.terminator(b).edges();
        if (to[0] == NONE) continue;
        if (to[1] == NONE) {
            into[to[0]] += here;
            continue;
        }
        const first = share(kind[to[0]], kind[to[1]], depth[b] > depth[to[0]], depth[b] > depth[to[1]]);
        const part = (here * first) >> 10;
        into[to[0]] += part;
        into[to[1]] += here - part;
    }
    return .{ .often = often, .depth = depth };
}

const Kind = enum { plain, calls, rare };

fn look(
    f: *const Function,
    b: u32,
    comptime Fact: type,
    facts: []const Fact,
    comptime isRare: fn (Fact) bool,
    kind: []const Kind,
    number: []const u32,
) Kind {
    const block = f.blocks.items[b];
    const ops = f.insts.items(.op)[block.inst_start..block.inst_end];
    const aux = f.insts.items(.aux)[block.inst_start..block.inst_end];
    if (f.isRare(b)) return .rare;
    var calls = false;
    for (ops, aux) |op, target| switch (op) {
        .call => {
            if (target < facts.len and isRare(facts[target])) return .rare;
            calls = true;
        },
        .call_indirect => calls = true,
        .trap => return .rare,
        else => {},
    };
    const to = f.terminator(b).edges();
    if (to[0] != NONE) for (to) |t| {
        if (t == NONE) continue;
        // A way back is looked at later, and a loop is not rare because of itself.
        if (number[t] <= number[b] or kind[t] != .rare) break;
    } else return .rare;
    return if (calls) .calls else .plain;
}

/// How much of 1024 goes the first way.
fn share(a: Kind, b: Kind, a_leaves: bool, b_leaves: bool) u64 {
    if ((a == .rare) != (b == .rare)) return if (a == .rare) 1 else 1023;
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
    const often = try run(a, &f, u32, &.{}, marked);
    try t.expectEqual(once, often[entry]);
    try t.expectEqual(once * turns, often[head]);
    try t.expectEqual(once * (turns - 1), often[body]);
    try t.expect(often[stop] < once / 100);
    try t.expectEqual(once, often[exit]);
}
