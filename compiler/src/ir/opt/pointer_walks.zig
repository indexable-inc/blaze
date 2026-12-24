//! A pointer that walks to an end becomes a counter from 0, and of two values that start alike and step alike one stays.
//!
//! A loop over a slice may hold where it stands as an index or as an address. What is known of loops, and what turns
//! them into vectors, is about an index below a count. So `p = a; while p != a + n { .. p += 1 }` is made to be
//! `i = 0; while i < n { .. i += 1 }`, with `a + i` where `p` was.
//!
//! Why it is the same. Words wrap, and in them `p = a + i * s` holds at the head of each turn: it holds for `i = 0`, and
//! both sides grow by `s`. So every use of `p` may read the right side. A test `p == e` is `i * s == e - a`.
//! - For `s = 1` that is `i == e - a`, whatever `p` is and wherever the test stands.
//! - For `s = 2^k` only `i mod 2^(64 - k)` is known from it. `i` counts up from 0 and the loop ends at the first turn for
//!   which the test holds. That turn comes before `i` reaches `2^(64 - k)`, so there `i` is `n mod 2^(64 - k)`. This
//!   needs that each turn asks, before it does anything else.
//! Where each turn asks first, `i` is never above the count, and `i != n` is `i < n`.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const scev = @import("scev.zig");
const Address = @import("address.zig");
const Plan = @import("rewrite.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;

/// More blocks than this in one loop, and it stays as it is.
const most_blocks = 32;
/// Each change looks at the function anew.
const most_changes = 16;

pub fn run(a: A, f: *F, scratch: A) !bool {
    if (f.blocks.items.len < 3 or f.phi_incomings.items.len < 2) return false;
    var changed = false;
    var from: usize = 1;
    for (0..most_changes) |_| {
        const found = find(f, &from) orelse break;
        switch (found) {
            .same => |s| {
                var plan: Plan = .{ .a = scratch, .base = f.insts.len, .move = .{ .old = s.other, .to = s.first } };
                defer plan.deinit();
                _ = try plan.commit(a, f);
            },
            .walk => |w| try count(a, f, scratch, &w),
        }
        changed = true;
    }
    return changed;
}

const Found = union(enum) {
    same: struct { first: Id, other: Id },
    walk: Walk,
};

const Walk = struct {
    header: Block,
    latch: Block,
    phi: Id,
    r: scev.Recurrence,
    end: Id,
    /// The number of turns is this value, or the distance to the end.
    turns: ?Id,
    /// The test at the head of each turn.
    first: ?Id,
};

/// The first change from block `from` on. Leaves the block where it was found, as a loop may have more than one.
fn find(f: *const F, from: *usize) ?Found {
    while (from.* < f.blocks.items.len) : (from.* += 1) {
        const header: Block = @intCast(from.*);
        const preds = f.predsOf(header);
        if (preds.len != 2 or preds[0] == preds[1]) continue;
        const at = f.blocks.items[header];
        const ops = f.insts.items(.op);
        const first = at.inst_start + 1;
        var top = first;
        while (ops[top] == .phi) top += 1;
        if (top == first) continue;
        for (preds) |latch| {
            var room: [most_blocks]Block = undefined;
            var body: ?[]const Block = null;
            for (first..top) |phi| {
                const r = scev.recurrence(f, @intCast(phi), header, latch) orelse continue;
                body = body orelse loop(f, header, latch, &room) orelse break;
                for (first..phi) |before| {
                    const q = scev.recurrence(f, @intCast(before), header, latch) orelse continue;
                    if (q.stride == r.stride and same(f, q.init, r.init)) return .{ .same = .{ .first = @intCast(before), .other = @intCast(phi) } };
                }
                if (walk(f, header, latch, body.?, @intCast(phi), r)) |w| return .{ .walk = w };
            }
        }
    }
    return null;
}

fn constant(f: *const F, v: Id) ?u64 {
    return if (f.insts.items(.op)[v] == .const_u64) f.constValueAt(v) else null;
}

fn same(f: *const F, x: Id, y: Id) bool {
    if (x == y) return true;
    const k = constant(f, x) orelse return false;
    return k == constant(f, y) orelse return false;
}

/// The blocks from which control comes to `latch` without going through `header`. Null if one of them is where the
/// function starts, which control can then reach without the header, or if there are too many.
fn loop(f: *const F, header: Block, latch: Block, room: []Block) ?[]const Block {
    room[0] = header;
    var len: usize = 1;
    if (latch != header) {
        room[1] = latch;
        len = 2;
    }
    var next: usize = 1;
    while (next < len) : (next += 1) {
        if (room[next] == 0) return null;
        for (f.predsOf(room[next])) |p| {
            if (std.mem.findScalar(Block, room[0..len], p) != null) continue;
            if (len == room.len) return null;
            room[len] = p;
            len += 1;
        }
    }
    return room[0..len];
}

fn walk(f: *const F, header: Block, latch: Block, body: []const Block, phi: Id, r: scev.Recurrence) ?Walk {
    switch (r.stride) {
        1, 2, 4, 8 => {},
        else => return null,
    }
    if (constant(f, r.init) != null) return null;
    // A call and what follows it stand together.
    switch (f.terminator(r.pre).op) {
        .jump, .branch => {},
        else => return null,
    }
    const branch = f.terminator(header);
    var end: ?Id = null;
    var first: ?Id = null;
    var reads = false;
    for (body) |b| {
        const block = f.blocks.items[b];
        for (block.inst_start + 1..block.inst_end) |i| {
            const x = f.insts.get(i);
            if (i == phi) continue;
            var inputs = f.operands(i);
            while (inputs.next()) |input| if (input.value == phi) {
                // An address in a register costs an instruction once the counter is what the loop keeps.
                if (i == r.next) continue;
                if (x.op.accessWidth() == r.stride and input.kind == .lhs and (if (x.op.isStore()) x.aux else x.rhs) == 0) {
                    reads = true;
                    continue;
                }
                if (x.op != .cmp_eq and x.op != .cmp_ne) return null;
            };
            if (x.op != .cmp_eq and x.op != .cmp_ne) continue;
            const mine = for ([2]Id{ x.lhs, x.rhs }) |v| {
                if (v == phi or v == r.next) break v;
            } else continue;
            const other = if (mine == x.lhs) x.rhs else x.lhs;
            if (other == phi or other == r.next or holds(f, body, other)) return null;
            if (end != null and end != other) return null;
            end = other;
            const leaves = if (x.op == .cmp_eq) branch.rhs else branch.aux;
            const asks = mine == phi and b == header and branch.op == .branch and branch.lhs == i and
                branch.rhs != branch.aux and std.mem.findScalar(Block, body, leaves) == null;
            if (asks) first = @intCast(i) else if (r.stride != 1) return null;
        }
    }
    const e = end orelse return null;
    if (!reads or f.insts.items(.ty)[e] != .u64) return null;
    const turns = distance(f, r.init, e, @ctz(@as(u8, @intCast(r.stride))));
    if (r.stride != 1 and (turns == null or first == null)) return null;
    return .{ .header = header, .latch = latch, .phi = phi, .r = r, .end = e, .turns = turns, .first = first };
}

fn holds(f: *const F, body: []const Block, v: Id) bool {
    for (body) |b| if (f.blocks.items[b].inst_start <= v and v < f.blocks.items[b].inst_end) return true;
    return false;
}

fn plain(f: *const F, v: Id) Id {
    var id = v;
    while (f.insts.items(.op)[id] == .copy) id = f.insts.items(.lhs)[id];
    return id;
}

/// `n` where `end` is `start + (n << shift)`.
fn distance(f: *const F, start: Id, end: Id, shift: u6) ?Id {
    const by = Address.between(f, start, end) orelse return null;
    if (by.scale == @as(u32, 1) << @intCast(shift)) return by.index;
    if (by.scale != 1) return null;
    const x = f.insts.get(plain(f, by.index));
    return if (x.op == .shl and constant(f, x.rhs) == shift) x.lhs else null;
}

fn count(a: A, f: *F, scratch: A, w: *const Walk) !void {
    const blocks = f.blocks.items;
    const step: u32 = @intCast(w.r.stride);
    var plan: Plan = .{ .a = scratch, .base = f.insts.len };
    defer plan.deinit();
    const zero = try plan.emit(ssa.Inst.makeConst(.u64, 0));
    const turns = if (w.turns) |n|
        // The distance says nothing of the bits that a step shifts out.
        if (step == 1) n else try plan.immediate(.bit_and, n, @as(u64, std.math.maxInt(u64)) / step)
    else
        try plan.binary(.sub, w.end, w.r.init);
    try plan.stage(blocks[w.r.pre].inst_end - 1, .insert);
    const i = try plan.emit(.{ .op = .phi, .ty = .u64, .lhs = @intCast(f.phi_incomings.items.len), .rhs = 2, .aux = w.header });
    try plan.stage(blocks[w.header].inst_start + 1, .insert);
    const now = try address(&plan, w, i);
    var top = blocks[reader(f, w)].inst_start + 1;
    while (f.insts.items(.op)[top] == .phi) top += 1;
    try plan.stage(top, .insert);
    const next = try plan.immediate(.add, i, 1);
    _ = try address(&plan, w, next);
    try plan.stage(w.r.next, .replace);
    for (0..f.insts.len) |at| {
        const mine = tests(f, w, at) orelse continue;
        const op = f.insts.items(.op)[at];
        const now_at = if (mine == w.phi) i else next;
        _ = try plan.emit(if (w.first == @as(Id, @intCast(at)))
            (if (op == .cmp_ne) .{ .op = .cmp_ult, .ty = .i1, .lhs = now_at, .rhs = turns } else .{ .op = .cmp_ule, .ty = .i1, .lhs = turns, .rhs = now_at })
        else
            .{ .op = op, .ty = .i1, .lhs = now_at, .rhs = turns });
        try plan.stage(@intCast(at), .replace);
    }
    plan.move = .{ .old = w.phi, .to = now };
    try f.phi_incomings.ensureUnusedCapacity(a, 2);
    const prepared = try plan.prepare(a, f);
    defer prepared.deinit();
    f.phi_incomings.appendAssumeCapacity(.{ .block = w.r.pre, .value = zero });
    f.phi_incomings.appendAssumeCapacity(.{ .block = w.latch, .value = next });
    _ = prepared.apply();
}

fn address(plan: *Plan, w: *const Walk, i: Id) !Id {
    if (w.r.stride == 1) return plan.binary(.add, w.r.init, i);
    return plan.emit(.{ .op = .gep, .ty = .u64, .lhs = w.r.init, .rhs = i, .aux = @intCast(w.r.stride) });
}

/// The block that alone reads the address, or the header, which is above all that read it. What is not in the header is
/// not in the way of those who look for a loop that only counts.
fn reader(f: *const F, w: *const Walk) Block {
    var only: ?Block = null;
    for (f.blocks.items, 0..) |block, b| for (block.inst_start + 1..block.inst_end) |i| {
        if (i == w.r.next or tests(f, w, i) != null) continue;
        var inputs = f.operands(i);
        while (inputs.next()) |input| if (input.value == w.phi) {
            if (input.block != null or (only orelse b) != b) return w.header;
            only = @intCast(b);
        };
    };
    return only orelse w.header;
}

/// Which of the two addresses instruction `at` compares with the end, where that is a test that will be one of the
/// counter.
fn tests(f: *const F, w: *const Walk, at: usize) ?Id {
    const x = f.insts.get(at);
    if (x.op != .cmp_eq and x.op != .cmp_ne) return null;
    if (w.r.stride != 1 and w.first != @as(Id, @intCast(at))) return null;
    const mine = if (x.rhs == w.end) x.lhs else if (x.lhs == w.end) x.rhs else return null;
    return if (mine == w.phi or mine == w.r.next) mine else null;
}

test "a walk to an end counts from 0, and one of which that is not known stays" {
    const t = std.testing;
    const a = t.allocator;
    const Case = enum { bytes, words, asked_last, bytes_asked_last, threes, words_to_somewhere, words_from_a_field, words_past_the_field, end_moves, kept_in_the_loop };
    for (std.enums.values(Case)) |case| {
        errdefer std.debug.print("{t}\n", .{case});
        var b = try ssa.SsaBuilder.init(a, "walk", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        const field = case == .words_from_a_field or case == .words_past_the_field;
        const base = try b.param(0);
        const p = if (field) try b.add(base, try b.constU64(8)) else base;
        const n = try b.param(1);
        const step: u64 = switch (case) {
            .bytes, .bytes_asked_last, .end_moves, .kept_in_the_loop => 1,
            .threes => 3,
            else => 4,
        };
        const bytes = if (step == 4) try b.shl(n, try b.constU64(2)) else n;
        const end = switch (case) {
            .words_to_somewhere => try b.param(2),
            // The distance to the field comes last, not where the walk starts.
            .words_from_a_field, .words_past_the_field => try b.add(try b.add(base, bytes), try b.constU64(if (case == .words_from_a_field) 8 else 12)),
            else => try b.add(p, bytes),
        };
        const last = case == .asked_last or case == .bytes_asked_last;
        try b.writeVar(0, entry, p);
        try b.writeVar(1, entry, try b.constU64(0));
        try b.writeVar(2, entry, end);
        try b.jump(head);
        b.switchToBlock(head);
        const at = try b.readVar(0, head);
        const sum = try b.readVar(1, head);
        const to = if (case == .end_moves) try b.readVar(2, head) else end;
        if (last) try b.jump(body) else try b.branch(try b.cmp(.cmp_ne, at, to), body, done);
        b.switchToBlock(body);
        const item = if (step == 4) try b.load32(at, 0) else try b.load8(at, 0);
        const more = try b.add(sum, item);
        const next = try b.add(at, try b.constU64(step));
        try b.writeVar(0, body, next);
        try b.writeVar(1, body, if (case == .kept_in_the_loop) try b.add(more, at) else more);
        try b.writeVar(2, body, if (case == .end_moves) try b.sub(to, item) else to);
        if (last) try b.branch(try b.cmp(.cmp_eq, next, to), done, head) else try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(done);
        try b.ret(try b.readVar(1, done));
        var f = try b.finish();
        defer f.deinit(a);
        const taken = switch (case) {
            .bytes, .words, .words_from_a_field, .bytes_asked_last => true,
            else => false,
        };
        try t.expectEqual(taken, try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        const below = std.mem.countScalar(ssa.Op, f.insts.items(.op), .cmp_ult);
        try t.expectEqual(@as(usize, @intFromBool(taken and !last)), below);
        try t.expect(!try run(a, &f, a));
    }
}

test "of two values that start and step alike one stays" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]u64{ 1, 2 }) |other| {
        var b = try ssa.SsaBuilder.init(a, "twins", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const from = try b.param(1);
        try b.writeVar(0, entry, from);
        try b.writeVar(1, entry, from);
        try b.jump(head);
        b.switchToBlock(head);
        const x = try b.readVar(0, head);
        const y = try b.readVar(1, head);
        try b.writeVar(0, head, try b.add(x, try b.constU64(1)));
        try b.writeVar(1, head, try b.add(y, try b.constU64(other)));
        try b.branch(try b.cmp(.cmp_ult, x, n), head, done);
        try b.sealBlock(head);
        b.switchToBlock(done);
        try b.ret(try b.sub(x, y));
        var f = try b.finish();
        defer f.deinit(a);
        try t.expectEqual(other == 1, try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
    }
}
