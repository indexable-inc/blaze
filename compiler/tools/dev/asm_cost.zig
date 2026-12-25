//! How long one turn of a loop takes on the machine of asm_arm64.zig. As OSACA does it (Laukemann and others,
//! "Automated Instruction Stream Throughput Prediction"), two floors: the busiest part of the core, and the longest
//! chain of results that goes from one turn into the next. The larger one is the estimate.
//!
//! It takes every load as a hit in the first cache and every branch as guessed right, and a chain is followed only
//! along the likeliest path. A loop that waits for memory or guesses wrong is slower than this says, never faster by
//! much.
const std = @import("std");
const arm = @import("asm_arm64.zig");
const flow = @import("asm_flow.zig");
const S = []const u8;
const Allocator = std.mem.Allocator;
const ArrayList = std.ArrayList;
const Function = flow.Function;
const Insn = arm.Insn;
const Program = flow.Program;
const Reg = arm.Reg;
const Unit = arm.Unit;
const assert = std.debug.assert;
const testing = std.testing;
const DynamicBitSetUnmanaged = std.DynamicBitSetUnmanaged;
const heap = std.heap;

/// From a store to a load of the same place.
const forward_cycles = 5;
/// Turns that a chain is followed for, the first half to settle.
const turns = 32;

/// Where the time of one turn goes. Its blocks without those of inner loops, and how often a turn passes each.
pub const Shares = struct {
    blocks: []const u32,
    share: []const f32,
    /// The likeliest way through, by block.
    path: []const u32,

    pub fn of(shares: Shares, block: u32) f32 {
        for (shares.blocks, shares.share) |one, share| if (one == block) return share;
        return 0;
    }
};

pub const Estimate = struct {
    /// Of one turn.
    cycles: f32,
    instructions: f32,
    /// By the parts of the core alone, and which of them is busiest.
    ports: f32,
    busiest: Unit,
    /// By the chain alone, 0 when no result goes into the next turn, and its instructions in order.
    chain: f32,
    links: []const u32,
};

/// `loop` null: the function without its loops, for one call. `seen`: samples in each block, where there was a run.
/// They say which way a branch goes, and without them each way is as likely.
pub fn sharesOf(a: Allocator, function: Function, loop: ?u32, seen: ?[]const f32) !Shares {
    const all = function.blocks;
    const mass = try a.alloc(f32, all.len);
    @memset(mass, 0);
    const head = if (loop) |i| function.loops[i].head else 0;
    if (all.len > 0) mass[head] = 1;
    var kept: ArrayList(u32) = .empty;
    for (try flow.reversePostorder(a, all)) |block| {
        if (mass[block] == 0) continue;
        if (!isIn(function, loop, block)) continue;
        const child = childOf(function, loop, block);
        if (child == null) try kept.append(a, block);
        const next = try waysOn(a, function, loop, child, block);
        var sum: f32 = 0;
        for (next) |to| sum += likelihood(function, seen, to);
        for (next) |to| mass[to] += mass[block] * likelihood(function, seen, to) / sum;
    }
    const of = try a.alloc(f32, kept.items.len);
    for (of, kept.items) |*share, block| share.* = @min(1, mass[block]);
    return .{ .blocks = kept.items, .share = of, .path = try likeliest(a, function, loop, head, mass) };
}

/// Samples for each instruction, so that a long block is not a likely one, and a little for what no sample hit.
fn likelihood(function: Function, seen: ?[]const f32, block: u32) f32 {
    const samples = seen orelse return 1;
    const one = function.blocks[block];
    return (samples[block] + 0.5) / @as(f32, @floatFromInt(one.end - one.first));
}

fn isIn(function: Function, loop: ?u32, block: u32) bool {
    return if (loop) |i| function.loops[i].holds(block) else true;
}

/// The loop directly inside `loop` that holds the block.
fn childOf(function: Function, loop: ?u32, block: u32) ?u32 {
    var at = function.blocks[block].loop;
    while (at) |inner| {
        if (at == loop) return null;
        const up = function.loops[inner].parent;
        if (up == loop) return inner;
        at = up;
    }
    return null;
}

/// Where a turn goes on after this block: not out of the loop, not back to its head, not to the end of the program.
/// An inner loop is passed as a whole.
fn waysOn(a: Allocator, function: Function, loop: ?u32, child: ?u32, block: u32) ![]const u32 {
    var out: ArrayList(u32) = .empty;
    const from: []const u32 = if (child) |inner| function.loops[inner].blocks else &.{block};
    // Only its head passes an inner loop on.
    if (child) |inner| if (function.loops[inner].head != block) return &.{};
    for (from) |one| {
        for (function.blocks[one].next) |to| {
            if (child) |inner| if (function.loops[inner].holds(to)) continue;
            if (loop) |i| if (to == function.loops[i].head) continue;
            if (!isIn(function, loop, to) or function.blocks[to].dead_end) continue;
            if (std.mem.findScalar(u32, out.items, to) == null) try out.append(a, to);
        }
    }
    return out.items;
}

fn likeliest(a: Allocator, function: Function, loop: ?u32, head: u32, mass: []const f32) ![]const u32 {
    var out: ArrayList(u32) = .empty;
    var at = head;
    var seen: DynamicBitSetUnmanaged = try .initEmpty(a, function.blocks.len);
    while (function.blocks.len > 0 and !seen.isSet(at)) {
        seen.set(at);
        const child = childOf(function, loop, at);
        if (child == null) try out.append(a, at);
        const next = try waysOn(a, function, loop, child, at);
        if (next.len == 0) break;
        at = next[0];
        for (next) |to| {
            if (mass[to] > mass[at]) {
                at = to;
            }
        }
    }
    return out.items;
}

pub const Skip = *const DynamicBitSetUnmanaged;

/// `skip`: instructions, counted from the start of the function, that are taken as gone. That is how a finding asks
/// what the loop would cost without its bounds checks. A load or a store of the stack among them still hands its value
/// on, as a register would, but at no cost.
pub fn estimate(a: Allocator, p: *const Program, function: Function, in: Shares, skip: ?Skip) !Estimate {
    var used: std.enums.EnumArray(Unit, f32) = .initFill(0);
    var instructions: f32 = 0;
    for (in.blocks, in.share) |block, share| {
        for (p.body(function.blocks[block]), function.blocks[block].first..) |insn, i| {
            if (skipped(skip, function, i)) continue;
            instructions += share;
            used.getPtr(.width).* += share * insn.cost.width;
            if (insn.cost.unit != .width) used.getPtr(insn.cost.unit).* += share * insn.cost.uses;
        }
    }
    // A flag or a multiplication takes one of the integer units.
    for ([_]Unit{ .flag, .multiply }) |part| used.getPtr(.integer).* += used.get(part);
    var busiest: Unit = .width;
    var ports: f32 = 0;
    for (std.enums.values(Unit)) |unit| {
        const cycles = used.get(unit) / arm.units.get(unit);
        if (cycles > ports) {
            ports = cycles;
            busiest = unit;
        }
    }
    const carried = try chainOf(a, p, function, in.path, skip);
    return .{
        .cycles = @max(ports, carried.cycles),
        .instructions = instructions,
        .ports = ports,
        .busiest = busiest,
        .chain = carried.cycles,
        .links = carried.links,
    };
}

fn skipped(skip: ?Skip, function: Function, insn: usize) bool {
    return if (skip) |set| set.isSet(insn - function.first) else false;
}

const Place = struct { base: Reg, offset: i64 };
/// One instruction in one turn: when its result is there, and whose result it waited for.
const Done = struct { insn: u32, turn: u32, at: f32, after: ?u32 };

const Chain = struct { cycles: f32, links: []const u32 };

/// Runs the turns with as many units as they like, so that only results are waited for.
fn chainOf(a: Allocator, p: *const Program, function: Function, path: []const u32, skip: ?Skip) !Chain {
    var insns: ArrayList(u32) = .empty;
    var moved: arm.Regs = .empty;
    var free: DynamicBitSetUnmanaged = try .initEmpty(a, function.end - function.first);
    for (path) |block| {
        for (function.blocks[block].first..function.blocks[block].end) |i| {
            if (skipped(skip, function, i)) {
                const access = p.insns[i].mem orelse continue;
                if (!arm.isStackBase(access.base)) continue;
                free.set(i - function.first);
            }
            try insns.append(a, @intCast(i));
            moved.setUnion(p.insns[i].writes);
        }
    }
    if (insns.items.len == 0) return .{ .cycles = 0, .links = &.{} };
    var run: Run = .{ .a = a, .p = p, .moved = moved, .free = free, .first = function.first };
    var ends: [turns]f32 = undefined;
    for (&ends, 0..) |*end, turn| {
        for (insns.items) |i| try run.step(i, @intCast(turn));
        end.* = run.latest;
    }
    const half = turns / 2;
    const cycles = (ends[turns - 1] - ends[half - 1]) / half;
    if (cycles < 0.01) return .{ .cycles = 0, .links = &.{} };
    return .{ .cycles = cycles, .links = try run.links(a) };
}

const Run = struct {
    a: Allocator,
    p: *const Program,
    /// Registers that some instruction of the turn writes.
    moved: arm.Regs,
    /// By instruction from `first` on.
    free: DynamicBitSetUnmanaged,
    first: u32,
    regs: [65]?u32 = @splat(null),
    places: std.AutoHashMapUnmanaged(Place, u32) = .empty,
    done: ArrayList(Done) = .empty,
    latest: f32 = 0,
    last: u32 = 0,

    fn step(run: *Run, i: u32, turn: u32) !void {
        const insn = run.p.insns[i];
        const costs = !run.free.isSet(i - run.first);
        var at: f32 = 0;
        var after: ?u32 = null;
        var base_at: f32 = 0;
        var it = insn.reads.iterator(.{});
        while (it.next()) |reg| {
            const from = run.regs[reg] orelse continue;
            const ready = run.done.items[from].at + if (costs) latency(insn, @intCast(reg)) else 0;
            if (insn.mem != null and insn.mem.?.base == reg) base_at = run.done.items[from].at;
            if (ready > at) {
                at = ready;
                after = from;
            }
        }
        const place = run.fixed(insn);
        if (insn.kind == .load) {
            if (place) |key| {
                if (run.places.get(key)) |from| {
                    const ready = run.done.items[from].at + if (costs) @as(f32, forward_cycles) else 0;
                    if (ready > at) {
                        at = ready;
                        after = from;
                    }
                }
            }
        }
        const id: u32 = @intCast(run.done.items.len);
        try run.done.append(run.a, .{ .insn = i, .turn = turn, .at = at, .after = after });
        if (at > run.latest) {
            run.latest = at;
            run.last = id;
        }
        if (insn.kind == .store) if (place) |key| try run.places.put(run.a, key, id);
        var out = insn.writes.iterator(.{});
        while (out.next()) |reg| run.regs[reg] = id;
        // The address moves on in one cycle, whatever the load takes.
        if (insn.mem) |access| {
            if (access.advance != 0) {
                const moved: u32 = @intCast(run.done.items.len);
                const before = if (run.done.items[id].after) |from| from else null;
                try run.done.append(run.a, .{ .insn = i, .turn = turn, .at = base_at + 1, .after = before });
                run.regs[access.base] = moved;
            }
        }
    }

    /// A place in memory that is the same in every turn.
    fn fixed(run: Run, insn: Insn) ?Place {
        const access = insn.mem orelse return null;
        if (access.index != null or access.advance != 0 or run.moved.isSet(access.base)) return null;
        return .{ .base = access.base, .offset = access.offset };
    }

    /// The instructions of the longest chain that belong to one turn in the middle.
    fn links(run: Run, a: Allocator) ![]const u32 {
        var out: ArrayList(u32) = .empty;
        var at: ?u32 = run.last;
        // Each step goes to an earlier instruction.
        while (at) |id| {
            const one = run.done.items[id];
            if (one.turn == turns - 3) try out.append(a, one.insn);
            if (one.turn < turns - 3) break;
            at = one.after;
        }
        std.mem.reverse(u32, out.items);
        return out.items;
    }
};

/// From this input to the result.
fn latency(insn: Insn, reg: Reg) f32 {
    if (insn.mem) |access| {
        // A store waits for the value it stores no longer than for its address.
        if (insn.kind == .store) return 0;
        return insn.cost.latency + @as(f32, if (access.index == reg) 1 else 0);
    }
    // What is added to a product goes in at the end.
    if (insn.cost.unit == .multiply and insn.cost.latency == 4 and arm.register(insn.operand(3)) == reg) return 1;
    // Only the operand that is shifted waits for the shift.
    if ((insn.cost.unit == .integer or insn.cost.unit == .flag) and insn.cost.uses == 2) {
        const last = insn.operand(if (insn.is("cmp") or insn.is("cmn") or insn.is("tst")) 1 else 2);
        return if (arm.register(last) == reg) 2 else 1;
    }

    return insn.cost.latency;
}

fn estimateText(a: Allocator, text: S) !Estimate {
    const p = try flow.fromText(a, text);
    const function = p.functions[0];
    try testing.expectEqual(1, function.loops.len);
    return estimate(a, &p, function, try sharesOf(a, function, 0, null), null);
}

test "a chain of results bounds a loop that has room to spare" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const found = try estimateText(arena.allocator(),
        \\    1000:  ldr x3, [x0], #0x8
        \\    1004:  eor x2, x2, x3
        \\    1008:  mul x2, x2, x9
        \\    100c:  subs x1, x1, #0x1
        \\    1010:  b.ne 0x1000
        \\    1014:  ret
    );
    try testing.expectApproxEqAbs(4, found.cycles, 0.01);
    try testing.expectEqualSlices(u32, &.{ 1, 2 }, found.links);
    try testing.expectApproxEqAbs(5, found.instructions, 0.01);
}

test "a value kept in memory makes the chain longer" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const found = try estimateText(arena.allocator(),
        \\    1000:  ldr x3, [x0], #0x8
        \\    1004:  ldr x2, [sp, #0x10]
        \\    1008:  eor x2, x2, x3
        \\    100c:  str x2, [sp, #0x10]
        \\    1010:  subs x1, x1, #0x1
        \\    1014:  b.ne 0x1000
        \\    1018:  ret
    );
    try testing.expectApproxEqAbs(6, found.cycles, 0.01);
}

test "a shifted operand waits, the other does not" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const text =
        \\    1000:  ldr w3, [x0], #0x4
        \\    1004:  umull x3, w3, w10
        \\    1008:  eor x2, x2, x3, lsr #35
        \\    100c:  mul x2, x2, x9
        \\    1010:  cmp x0, x1
        \\    1014:  b.ne 0x1000
        \\    1018:  ret
    ;
    const found = try estimateText(arena.allocator(), text);
    try testing.expectApproxEqAbs(4, found.cycles, 0.01);
}

test "the busiest part bounds a loop without a chain, and a way out costs nothing" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const found = try estimateText(arena.allocator(),
        \\0000000000001000 <f>:
        \\    1000:  ldp q0, q1, [x0], #0x20
        \\    1004:  ldp q2, q3, [x0], #0x20
        \\    1008:  ldp q4, q5, [x0], #0x20
        \\    100c:  cbz x5, 0x1020 <f+0x20>
        \\    1010:  subs x1, x1, #0x1
        \\    1014:  b.ne 0x1000 <f>
        \\    1018:  ret
        \\    101c:  nop
        \\    1020:  brk #0x1
    );
    // Three pairs of 16 bytes are six loads, two cycles for three units. The address moves three times.
    try testing.expectApproxEqAbs(2, found.ports, 0.01);
    try testing.expectEqual(Unit.load, found.busiest);
    try testing.expectApproxEqAbs(3, found.chain, 0.01);
    assert(found.cycles == found.chain);
}
