//! How much of a program's time each of its parts takes: from samples, or without a run from how deep in loops the code
//! stands. Both become stacks, so that everything after this is the same for both: the part where the time is, then the
//! one that called it, up to the start.
const std = @import("std");
const cost = @import("asm_cost.zig");
const facts = @import("asm_facts.zig");
const flow = @import("asm_flow.zig");
const samples = @import("asm_samples.zig");
const Side = @import("asm_match.zig").Side;
const S = []const u8;
const Allocator = std.mem.Allocator;
const ArrayList = std.ArrayList;
const Program = flow.Program;
const assert = std.debug.assert;
const mem = std.mem;

/// Without a run every loop is taken to handle so many items, each time that the program comes to it.
pub const items_guess = 16;
/// The guess multiplies loops along calls, which soon says more than anybody knows.
const calls_max = 1000;
/// Calls deeper than this do not raise the guess.
const depth_max = 24;

pub const Place = struct {
    part: u32,
    /// The loop that the instruction is in, of those of its function.
    loop: ?u32,
    insn: u32,
};

pub const Stack = struct {
    /// Innermost first. Empty where nothing of the program was on the stack.
    places: []const Place,
    /// In samples, or in cycles by the guess.
    weight: f64,
    /// The run that it was seen in.
    run: u32 = 0,
    /// The function outside the program that ran, if one did.
    outside: ?S = null,
};

pub const Weights = struct {
    stacks: []const Stack,
    total: f64,
    measured: bool,
    /// Samples in each run.
    runs: []const f64 = &.{},

    /// The time in each part and in all that runs inside it or that it calls, as a share of all.
    pub fn heat(weights: Weights, a: Allocator, side: Side) ![]f32 {
        const out = try a.alloc(f32, side.parts.len);
        @memset(out, 0);
        if (weights.total == 0) return out;
        // The last stack that each part was counted for: a part that calls itself counts once.
        const last = try a.alloc(usize, side.parts.len);
        @memset(last, weights.stacks.len);
        for (weights.stacks, 0..) |stack, i| {
            for (stack.places) |place| {
                var at: ?u32 = place.part;
                while (at) |part| : (at = side.around(part)) {
                    if (last[part] == i) continue;
                    last[part] = i;
                    out[part] += @floatCast(stack.weight / weights.total);
                }
            }
        }
        return out;
    }

    /// Samples in each block of a function.
    pub fn blocks(weights: Weights, a: Allocator, p: Program, index: u32) ![]f32 {
        const function = p.functions[index];
        const out = try a.alloc(f32, function.blocks.len);
        @memset(out, 0);
        for (weights.stacks) |stack| {
            if (stack.places.len == 0 or stack.outside != null) continue;
            const insn = stack.places[0].insn;
            if (insn < function.first or insn >= function.end) continue;
            out[Program.blockOf(function, insn).?] += 1;
        }
        return out;
    }

    /// The time inside each part alone and what it called outside, as a share of all.
    pub fn shares(weights: Weights, a: Allocator, side: Side) ![]f32 {
        const out = try a.alloc(f32, side.parts.len);
        @memset(out, 0);
        if (weights.total == 0) return out;
        for (weights.stacks) |stack| {
            if (stack.places.len > 0) out[stack.places[0].part] += @floatCast(stack.weight / weights.total);
        }
        return out;
    }
};

fn placeOf(side: Side, addr: u64) ?Place {
    const insn = side.p.at(addr & ~@as(u64, 3)) orelse return null;
    const function = side.p.functionOf(insn) orelse return null;
    const block = Program.blockOf(side.p.functions[function], insn) orelse return null;
    const loop = side.p.functions[function].blocks[block].loop;
    return .{ .part = side.partOf(function, loop), .loop = loop, .insn = insn };
}

pub fn measured(a: Allocator, side: Side, runs: []const samples.Samples) !Weights {
    var stacks: ArrayList(Stack) = .empty;
    const counts = try a.alloc(f64, runs.len);
    for (counts, runs) |*to, one| to.* = @floatFromInt(one.list.len);
    for (runs, 0..) |one, run| {
        for (one.list) |sample| {
            var places: ArrayList(Place) = .empty;
            const here = placeOf(side, sample.pc);
            if (here) |place| try places.append(a, place);
            // A function without a frame of its own is missing from the chain, and its return address is in the link
            // register. In one with a frame that register may hold anything that it called last.
            const frameless = if (here) |place|
                !hasFrame(side.p.*, side.p.functions[side.parts[place.part].function])
            else
                true;
            const above: u64 = if (sample.callers.len > 0) sample.callers[0] else 0;
            if (frameless and sample.link != above) {
                if (placeOf(side, sample.link -% 4)) |place| try places.append(a, place);
            }
            for (sample.callers) |caller| {
                // The call stands before the address that it returns to.
                if (placeOf(side, caller -% 4)) |place| try places.append(a, place);
            }
            try stacks.append(a, .{
                .places = places.items,
                .weight = 1,
                .run = @intCast(run),
                .outside = if (here == null) one.names.get(sample.pc) orelse "?" else null,
            });
        }
    }
    return .{ .stacks = stacks.items, .total = @floatFromInt(stacks.items.len), .measured = true, .runs = counts };
}

fn hasFrame(p: Program, function: flow.Function) bool {
    for (p.insns[function.first..function.end]) |insn| {
        if (insn.kind == .store and mem.find(u8, insn.args, "x30") != null) return true;
    }
    return false;
}

/// One stack for each part, up through the caller that the guess makes the busiest.
pub fn guessed(a: Allocator, side: Side) !Weights {
    const p = side.p;
    const calls_of = try a.alloc(f64, p.functions.len);
    const busiest = try a.alloc(?struct { insn: u32, weight: f64 }, p.functions.len);
    // Any function may be called through a pointer.
    @memset(calls_of, 1);
    @memset(busiest, null);
    const entry = p.functionOf(p.at(p.image.entry) orelse return error.NoEntry) orelse return error.NoEntry;
    // Callers before what they call, except where calls go round.
    for (try callOrder(a, p.*, entry)) |i| {
        const function = p.functions[i];
        const turns = try turnsOf(a, side, i);
        for (function.calls) |call| {
            if (call.to != .function) continue;
            const block = function.blocks[Program.blockOf(function, call.at).?];
            if (block.dominator == null or block.dead_end) continue;
            const weight = @min(1e15, calls_of[i] * turnsAt(function, turns, block.loop));
            const to = call.to.function;
            // The busiest caller, not all together: else the helpers that everything calls come first in every program.
            calls_of[to] = @min(calls_max, @max(calls_of[to], weight));
            if (busiest[to] == null or busiest[to].?.weight < weight) {
                busiest[to] = .{ .insn = call.at, .weight = weight };
            }
        }
    }
    var stacks: ArrayList(Stack) = .empty;
    var total: f64 = 0;
    for (p.functions, 0..) |function, i| {
        if (function.blocks.len == 0) continue;
        const turns = try turnsOf(a, side, @intCast(i));
        for (0..function.loops.len + 1) |at| {
            const loop: ?u32 = if (at == function.loops.len) null else @intCast(at);
            const shares = try cost.sharesOf(a, function, loop, null);
            const turn = try cost.estimate(a, p, function, shares, null);
            const weight = calls_of[i] * turnsAt(function, turns, loop) * turn.cycles;
            if (weight == 0) continue;
            const first = function.blocks[if (loop) |l| function.loops[l].head else 0].first;
            var places: ArrayList(Place) = .empty;
            try places.append(a, .{ .part = side.partOf(@intCast(i), loop), .loop = loop, .insn = first });
            var up = i;
            for (0..depth_max) |_| {
                const from = busiest[up] orelse break;
                const place = placeOf(side, p.insns[from.insn].addr) orelse break;
                try places.append(a, place);
                up = side.parts[place.part].function;
            }
            try stacks.append(a, .{ .places = places.items, .weight = weight });
            total += weight;
        }
    }
    return .{ .stacks = stacks.items, .total = total, .measured = false };
}

/// Turns of a loop and of all around it, for one call.
fn turnsAt(function: flow.Function, turns: []const f64, loop: ?u32) f64 {
    var product: f64 = 1;
    var at = loop;
    while (at) |i| : (at = function.loops[i].parent) product = @min(1e12, product * turns[i]);
    return product;
}

/// By loop, for one time that the program comes to it. A loop that takes 16 items in a turn has fewer turns, and the
/// one after it is taken to turn once, as if there were many items.
fn turnsOf(a: Allocator, side: Side, index: u32) ![]f64 {
    const function = side.p.functions[index];
    const out = try a.alloc(f64, function.loops.len);
    const items = try a.alloc(f64, function.loops.len);
    for (out, items, 0..) |*turns, *in_turn, i| {
        const loop: u32 = @intCast(i);
        in_turn.* = try facts.itemsOf(a, side.p, function, loop);
        turns.* = if (retries(side.p.*, function, loop)) 1 else @max(1, items_guess / in_turn.*);
    }
    for (side.parts[side.whole[index] + 1 ..]) |part| {
        if (part.function != index) break;
        var widest: f64 = 0;
        for (part.loops) |loop| widest = @max(widest, items[loop]);
        for (part.loops) |loop| {
            if (items[loop] < widest) {
                out[loop] = 1;
            }
        }
    }
    return out;
}

/// A loop that tries to change a shared value again when another thread was first turns once.
fn retries(p: Program, function: flow.Function, loop: u32) bool {
    for (function.loops[loop].blocks) |block| {
        for (p.body(function.blocks[block])) |insn| {
            for ([_]S{ "ldxr", "ldaxr", "cas", "stxr", "stlxr" }) |op| {
                if (mem.startsWith(u8, insn.op, op)) return true;
            }
        }
    }
    return false;
}

fn callOrder(a: Allocator, p: Program, entry: u32) ![]const u32 {
    var out: ArrayList(u32) = .empty;
    var seen: std.DynamicBitSetUnmanaged = try .initEmpty(a, p.functions.len);
    var stack: ArrayList(struct { function: u32, call: u32 }) = .empty;
    seen.set(entry);
    try stack.append(a, .{ .function = entry, .call = 0 });
    while (stack.items.len > 0) {
        const top = &stack.items[stack.items.len - 1];
        const calls = p.functions[top.function].calls;
        if (top.call == calls.len) {
            try out.append(a, top.function);
            _ = stack.pop();
            continue;
        }
        const to = calls[top.call].to;
        top.call += 1;
        if (to != .function or seen.isSet(to.function)) continue;
        seen.set(to.function);
        try stack.append(a, .{ .function = to.function, .call = 0 });
    }
    mem.reverse(u32, out.items);
    assert(out.items[0] == entry);
    // What only a pointer leads to.
    for (0..p.functions.len) |i| if (!seen.isSet(i)) try out.append(a, @intCast(i));
    return out.items;
}
