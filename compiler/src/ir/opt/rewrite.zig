//! Stage virtual values against original IDs, then fix operands and side tables once.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const order = ssa.order;
const assert = std.debug.assert;
const Plan = @This();
const Id = ssa.ValueId;
const A = std.mem.Allocator;

a: A,
base: usize,
code: std.ArrayList(ssa.Inst) = .empty,
edits: std.ArrayList(order.Splice) = .empty,
move: ?order.Redirect = null,
retained: std.ArrayList(Id) = .empty,
direct: bool = true,

pub fn deinit(p: *Plan) void {
    p.retained.deinit(p.a);
    p.code.deinit(p.a);
    p.edits.deinit(p.a);
}

pub const Handle = enum(u32) { _ };

/// Only requested values survive compaction. Results borrow the plan's storage.
pub const Results = struct {
    values: []const Id,

    pub fn get(r: Results, handle: Handle) Id {
        return r.values[@backingInt(handle)];
    }
};

pub fn retain(p: *Plan, id: Id) !Handle {
    assert(id < p.base + p.code.items.len);
    if (p.retained.items.len >= ssa.NONE) return error.OutOfMemory;
    const handle: Handle = @fromBackingInt(@as(u32, @intCast(p.retained.items.len)));
    try p.retained.append(p.a, id);
    return handle;
}

pub fn emit(p: *Plan, inst: ssa.Inst) !Id {
    const id = p.base + p.code.items.len;
    if (id >= ssa.NONE) return error.OutOfMemory;
    // One-for-one replacements still need a map when they use virtual IDs.
    if (p.direct) {
        if (inst.op == .phi or inst.op.operands() == .arguments or inst.op.operands() == .indirect) p.direct = false;
        if (inst.op.operands() != .none) {
            for ([_]Id{ inst.lhs, inst.rhs, inst.aux }) |v| {
                if (v != ssa.NONE and v >= p.base) p.direct = false;
            }
        }
    }
    try p.code.append(p.a, inst);
    return @intCast(id);
}

/// Takes back what was emitted since the last edit. An attempt that is given up calls this: the next edit would take
/// its instructions along, to where their operands need not exist, and after the last edit they have no place at all.
pub fn giveUp(p: *Plan) void {
    const end: usize = if (p.edits.items.len != 0) p.edits.getLast().end else p.base;
    p.code.shrinkRetainingCapacity(end - p.base);
}

pub fn binary(p: *Plan, op: ssa.Op, lhs: Id, rhs: Id) !Id {
    return p.emit(.{ .op = op, .ty = .u64, .lhs = lhs, .rhs = rhs });
}

pub fn immediate(p: *Plan, op: ssa.Op, lhs: Id, value: u64) !Id {
    return p.binary(op, lhs, try p.emit(ssa.Inst.makeConst(.u64, value)));
}

fn stageRange(p: *Plan, at: Id, result: ?Id) !void {
    const first: Id = if (p.edits.items.len != 0) p.edits.getLast().end else @intCast(p.base);
    const end: Id = @intCast(p.base + p.code.items.len);
    assert(first < end or result != null);
    try p.edits.append(p.a, .{ .at = at, .first = first, .end = end, .result = result });
}

/// Replace a body instruction by any stable ID, including another replaced
/// site. An empty emission can forward an argument or erase a void call.
pub fn replace(p: *Plan, at: Id, result: Id) !void {
    p.direct = false;
    try p.stageRange(at, result);
}

pub fn stage(p: *Plan, at: Id, action: enum { insert, replace }) !void {
    const last: Id = @intCast(p.base + p.code.items.len - 1);
    try p.stageRange(at, if (action == .replace) last else null);
    p.direct = p.direct and action == .replace and p.edits.getLast().first == last;
}

fn earlier(_: void, a: order.Splice, b: order.Splice) bool {
    if (a.at != b.at) return a.at < b.at;
    return a.result == null and b.result != null;
}

/// Reuse the link storage to collapse aliases before threading the list.
/// ID order need not agree with dominance order. No recursive walk.
fn resolve(p: *Plan, aliases: []Id) !void {
    for (p.edits.items) |e| {
        if ((e.result orelse ssa.NONE) < p.base) break;
    } else return;
    assert(aliases.len == p.base);
    for (aliases, 0..) |*id, i| id.* = @intCast(i);
    for (p.edits.items) |e| {
        if (e.result) |to| {
            if (to == e.at or aliases[e.at] != e.at) return error.InvalidRewrite;
            aliases[e.at] = to;
        }
    }
    for (p.edits.items) |*e| {
        var id = e.result orelse continue;
        var fuel = p.edits.items.len;
        while (id < p.base and aliases[id] != id) {
            if (fuel == 0) return error.InvalidRewrite;
            fuel -= 1;
            id = aliases[id];
        }
        var at = e.at;
        while (at != id) {
            const next = aliases[at];
            aliases[at] = id;
            at = next;
        }
        e.result = id;
    }
}

/// After this succeeds, callers can publish phi inputs or retire dead stores.
pub fn prepare(p: *Plan, a: A, f: *ssa.Function) !Prepared {
    assert(p.base == f.insts.len);
    if (p.move) |m| try p.replace(m.old, m.to);
    // An instruction of no edit has no place in the function. `giveUp` takes such back.
    assert(p.code.items.len == 0 or p.edits.items.len != 0 and p.edits.getLast().end == p.base + p.code.items.len);
    if (p.direct) return .{ .plan = p, .f = f, .links = &.{} };
    var removed: usize = 0;
    var sorted = true;
    for (p.edits.items, 0..) |e, i| {
        assert(e.at < p.base and f.insts.items(.op)[e.at] != .block);
        assert(e.result == null or !f.insts.items(.op)[e.at].isTerminator());
        if (e.result) |id| if (id != ssa.NONE and id >= p.base + p.code.items.len) return error.InvalidRewrite;
        removed += @intFromBool(e.result != null);
        if (i != 0 and earlier({}, e, p.edits.items[i - 1])) sorted = false;
    }
    if (!sorted) std.mem.sortUnstable(order.Splice, p.edits.items, {}, earlier);
    const links = try p.a.alloc(Id, p.base + p.code.items.len);
    errdefer p.a.free(links);
    try p.resolve(links[0..p.base]);
    order.splice(links, p.edits.items);
    try f.insts.ensureTotalCapacity(a, links.len - removed);
    return .{ .plan = p, .f = f, .links = links };
}

pub fn commit(p: *Plan, a: A, f: *ssa.Function) !Results {
    const prepared = try p.prepare(a, f);
    defer prepared.deinit();
    return prepared.apply();
}

const Prepared = struct {
    plan: *const Plan,
    f: *ssa.Function,
    links: []Id,

    pub fn deinit(prepared: Prepared) void {
        prepared.plan.a.free(prepared.links);
    }

    pub fn apply(prepared: Prepared) Results {
        const p = prepared.plan;
        const f = prepared.f;
        assert(f.insts.len == p.base);
        assert(prepared.links.len == if (p.direct) 0 else p.base + p.code.items.len);
        const kept = p.retained.items;
        if (p.direct) {
            for (p.edits.items, p.code.items) |e, inst| f.insts.set(e.at, inst);
            for (kept) |*id| {
                if (id.* >= p.base) id.* = p.edits.items[id.* - p.base].at;
            }
        } else {
            compact(f, prepared.links, p.code.items, p.edits.items, kept);
        }
        return .{ .values = kept };
    }
};

/// The links become destinations, then double as a visited set. Remap
/// values and both side tables before overwriting any destination.
pub fn compact(f: *ssa.Function, links: []Id, code: []ssa.Inst, edits: []const order.Splice, kept: []Id) void {
    const remap = ssa.remap;
    const base = f.insts.len;
    const len = order.finish(links, f.blocks.items);
    for (edits) |e| {
        if (e.result) |to| {
            links[e.at] = if (to == ssa.NONE) ssa.NONE else links[to];
        }
    }
    for (kept) |*id| id.* = links[id.*];
    remap.values(f, links);
    for (code) |*inst| remap.operands(inst, links);
    for (edits) |e| {
        if (e.result != null) {
            links[e.at] = ssa.NONE;
        }
    }

    // Each chain ends at a dropped slot, a new slot, or a visited source.
    // Cycles need only one carried instruction, regardless of their length.
    f.insts.len = @max(base, len);
    for (links[0..base], 0..) |target, i| {
        if (target == i or target == ssa.NONE) continue;
        var carry = f.insts.get(i);
        var src: Id = @intCast(i);
        while (true) {
            const dst = links[src];
            links[src] = ssa.NONE;
            if (dst >= base or links[dst] == ssa.NONE) {
                f.insts.set(dst, carry);
                break;
            }
            const displaced = f.insts.get(dst);
            f.insts.set(dst, carry);
            carry = displaced;
            src = dst;
        }
    }
    f.insts.len = len;
    for (links[base..], code) |dst, inst| f.insts.set(dst, inst);
}

test "SSA rewrite remaps moved values, calls and phi inputs in non-topological edit order" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "splice", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const old = try b.constU64(7);
    try b.branch(x, left, right);
    b.switchToBlock(left);
    try b.writeVar(0, left, old);
    try b.jump(exit);
    b.switchToBlock(right);
    try b.writeVar(0, right, x);
    try b.jump(exit);
    b.switchToBlock(exit);
    const joined = try b.readVar(0, exit);
    try b.ret(try b.call(0, .u64, &.{ joined, old }));
    var f = try b.finish();
    defer f.deinit(a);
    var plan = Plan{ .a = a, .base = f.insts.len };
    defer plan.deinit();
    _ = try plan.emit(ssa.Inst.makeConst(.u64, 19));
    try plan.stage(f.blocks.items[right].inst_end - 1, .insert);
    const moved = try plan.emit(ssa.Inst.makeConst(.u64, 7));
    try plan.stage(f.blocks.items[entry].inst_end - 1, .insert);
    plan.move = .{ .old = f.call_args.items[1], .to = moved };
    const before = try plan.retain(f.call_args.items[1]);
    const after = try plan.retain(moved);
    const phi = try plan.retain(f.call_args.items[0]);
    const results = try plan.commit(a, &f);
    try ssa.validateFunc(a, &f, null);
    const args = f.callArgsOf(f.insts.get(f.insts.len - 1).lhs);
    try t.expectEqual(args[1], results.get(before));
    try t.expectEqual(args[1], results.get(after));
    try t.expectEqual(args[0], results.get(phi));
    try t.expectEqual(7, f.constValueAt(args[1]));
    try t.expectEqual(ssa.Op.phi, f.insts.get(args[0]).op);
    for (f.phiArgsOf(args[0])) |inc| {
        try t.expectEqual(if (inc.block == left) args[1] else f.terminator(entry).lhs, inc.value);
    }
}

test "SSA rewrite removes adjacent calls and resolves forward aliases before compaction" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "chain", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const first = try b.call(0, .u64, &.{x});
    const second = try b.call(1, .u64, &.{first});
    _ = try b.call(2, .void, &.{second});
    try b.ret(try b.call(3, .u64, &.{ first, second }));
    var f = try b.finish();
    defer f.deinit(a);
    var p: Plan = .{ .a = a, .base = f.insts.len };
    defer p.deinit();
    const at = f.blocks.items[0].inst_start + 2;
    try p.replace(at, at + 1);
    _ = try p.emit(ssa.Inst.makeConst(.u64, 17));
    try p.replace(at + 1, f.callArgsOf(at)[0]);
    try p.replace(at + 2, ssa.NONE);
    const forwarded = try p.retain(at);
    const erased = try p.retain(at + 2);
    const shifted = try p.retain(f.terminator(0).lhs);
    const results = try p.commit(a, &f);
    try t.expectEqual(1, results.get(forwarded));
    try t.expectEqual(ssa.NONE, results.get(erased));
    try t.expectEqual(f.terminator(0).lhs, results.get(shifted));
    try ssa.validateFunc(a, &f, null);
    try t.expectEqual(@as(usize, 5), f.insts.len);
    try t.expectEqualSlices(Id, &.{ 1, 1 }, f.callArgsOf(f.terminator(0).lhs));
}

test "SSA rewrite rejects alias cycles before changing the function" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "cycle", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.call(1, .u64, &.{try b.call(0, .u64, &.{try b.param(0)})}));
    var f = try b.finish();
    defer f.deinit(a);
    const last = f.terminator(0).lhs;
    const first = f.callArgsOf(last)[0];
    var p: Plan = .{ .a = a, .base = f.insts.len };
    defer p.deinit();
    try p.replace(last, first);
    try p.replace(first, last);
    try std.testing.expectError(error.InvalidRewrite, p.prepare(a, &f));
    try ssa.validateFunc(a, &f, null);
}

test "SSA rewrite retains original and virtual IDs on direct replacements" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "direct", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.constU64(1));
    var f = try b.finish();
    defer f.deinit(a);
    var p: Plan = .{ .a = a, .base = f.insts.len };
    defer p.deinit();
    const site = f.terminator(0).lhs;
    const original = try p.retain(site);
    const inserted = try p.retain(try p.emit(ssa.Inst.makeConst(.u64, 42)));
    try p.stage(site, .replace);
    const results = try p.commit(a, &f);
    try t.expectEqual(site, results.get(original));
    try t.expectEqual(site, results.get(inserted));
    try t.expectEqual(42, f.constValueAt(results.get(inserted)));
}
