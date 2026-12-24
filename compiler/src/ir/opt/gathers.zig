//! Loads of neighbouring bytes that are only put together again are one load.
//!
//! `a[0] | a[1] << 8 | a[2] << 16 | a[3] << 24` is how a program reads a word whose byte order it names. The parts may
//! be of any width and stand in any order. Together they must be 2, 4 or 8 bytes, each at the shift where a load of the
//! whole would put it, which is little-endian on every target.
//!
//! The load of the whole stands where the last of the parts stood. It reads the same bytes, so it faults if and only if
//! one of the parts did. Nothing between the first and the last part writes memory or leaves, so the bytes are the same
//! and no part of the program can tell which of the parts faulted. No part has another reader, so all of them go.
//!
//! A slot of the stack that is written in smaller parts is left alone: a load that needs more than one store waits until
//! all of them have reached the cache.
//!
//! The parts do not overlap in the result, so `+` and `^` join them as `|` does.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Plan = @import("rewrite.zig");
const Allocator = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const NONE = ssa.NONE;

/// A word whose bytes come from memory: byte `k` from `origin + k`, for each bit `k` of `filled`. The others are zero.
const Piece = struct {
    base: Id = NONE,
    origin: i64 = 0,
    /// None: the value is no such word.
    filled: u8 = 0,
    /// The last of its loads, and what last changed memory before any of them.
    last: Id = NONE,
    since: Id = NONE,

    fn with(x: Piece, y: Piece) ?Piece {
        if (x.base != y.base or x.origin != y.origin or x.since != y.since or x.filled & y.filled != 0) return null;
        return .{ .base = x.base, .origin = x.origin, .filled = x.filled | y.filled, .last = @max(x.last, y.last), .since = x.since };
    }

    /// The bytes as one load, if they are neighbours and as many as one load reads.
    fn whole(x: Piece) ?struct { op: ssa.Op, offset: u32, shift: u8 } {
        const width = @popCount(x.filled);
        const first = @ctz(x.filled);
        if (@as(u16, x.filled) != ((@as(u16, 1) << width) - 1) << @intCast(first)) return null;
        const op: ssa.Op = switch (width) {
            2 => .load16,
            4 => .load32,
            8 => .load64,
            else => return null,
        };
        return .{ .op = op, .offset = @intCast(x.origin + first), .shift = 8 * @as(u8, first) };
    }
};

pub fn run(a: Allocator, f: *F, scratch: Allocator) !bool {
    const ops = f.insts.items(.op);
    var narrow: usize = 0;
    for (ops) |op| narrow += @intFromBool(op == .load8 or op == .load16 or op == .load32);
    if (narrow < 2) return false;

    const pieces = try scratch.alloc(Piece, ops.len);
    defer scratch.free(pieces);
    @memset(pieces, .{});
    const uses = try scratch.alloc(u32, ops.len);
    defer scratch.free(uses);
    @memset(uses, 0);
    for (0..ops.len) |i| {
        var inputs = f.operands(i);
        while (inputs.next()) |input| uses[input.value] += 1;
    }
    // The narrowest store to each address.
    const written = try scratch.alloc(u8, ops.len);
    defer scratch.free(written);
    @memset(written, 16);
    for (ops, f.insts.items(.lhs)) |op, to| if (op.isStore()) {
        written[to] = @min(written[to], op.accessWidth());
    };
    var plan: Plan = .{ .a = scratch, .base = ops.len };
    defer plan.deinit();
    for (f.blocks.items) |block| {
        var since = block.inst_start;
        for (block.inst_start + 1..block.inst_end) |at| {
            const i: Id = @intCast(at);
            if (ops[i].isSideEffecting()) since = i;
            pieces[i] = piece(f, pieces, uses, i, since);
        }
        // From the end, so that the whole comes before its parts.
        var i = block.inst_end;
        while (i > block.inst_start + 1) {
            i -= 1;
            if (joins(ops[i])) try load(&plan, f, pieces, written, i);
        }
    }
    if (plan.edits.items.len == 0) return false;
    _ = try plan.commit(a, f);
    return true;
}

fn joins(op: ssa.Op) bool {
    return op == .bit_or or op == .bit_xor or op == .add;
}

fn piece(f: *const F, pieces: []const Piece, uses: []const u32, i: Id, since: Id) Piece {
    const x = f.insts.get(i);
    if (x.ty != .u64) return .{};
    switch (x.op) {
        .load8, .load16, .load32 => return .{
            .base = x.lhs,
            .origin = x.rhs,
            .filled = (@as(u8, 1) << @intCast(x.op.accessWidth())) - 1,
            .last = i,
            .since = since,
        },
        .shl => {
            var moved = pieces[x.lhs];
            if (moved.filled == 0 or uses[x.lhs] != 1 or f.insts.items(.op)[x.rhs] != .const_u64) return .{};
            const k = f.constValueAt(x.rhs);
            if (k % 8 != 0 or k / 8 > @clz(moved.filled)) return .{};
            moved.origin -= @intCast(k / 8);
            moved.filled <<= @intCast(k / 8);
            return moved;
        },
        .bit_or, .bit_xor, .add => {
            if (x.lhs == x.rhs or uses[x.lhs] != 1 or uses[x.rhs] != 1) return .{};
            if (pieces[x.lhs].filled == 0 or pieces[x.rhs].filled == 0) return .{};
            return pieces[x.lhs].with(pieces[x.rhs]) orelse .{};
        },
        else => return .{},
    }
}

/// Reads `root` at once, and marks what it was made from as done.
fn load(plan: *Plan, f: *const F, pieces: []Piece, written: []const u8, root: Id) !void {
    const bytes = pieces[root];
    if (bytes.filled == 0) return;
    const whole = bytes.whole() orelse return;
    if (f.insts.items(.op)[bytes.base] == .stack_alloc and written[bytes.base] < whole.op.accessWidth()) return;
    const read = try plan.emit(.{ .op = whole.op, .ty = .u64, .lhs = bytes.base, .rhs = whole.offset });
    try plan.stage(bytes.last, .insert);
    const value = if (whole.shift == 0) read else try plan.immediate(.shl, read, whole.shift);
    try plan.replace(root, value);
    // The loads are at most eight, and those of what is open share no byte.
    var open: [16]Id = undefined;
    var count: usize = 1;
    open[0] = root;
    while (count != 0) {
        count -= 1;
        const i = open[count];
        pieces[i] = .{};
        const x = f.insts.get(i);
        if (i != root) try plan.replace(i, NONE);
        switch (x.op) {
            .load8, .load16, .load32 => {},
            .shl => {
                open[count] = x.lhs;
                count += 1;
            },
            else => {
                open[count..][0..2].* = .{ x.lhs, x.rhs };
                count += 2;
            },
        }
    }
}

const Case = struct {
    name: []const u8,
    /// Which byte of the word stands at each place in memory.
    order: []const u8,
    join: ssa.Op = .bit_or,
    /// Before the last of the loads.
    between: enum { nothing, store, call, branch } = .nothing,
    /// The store comes after all loads, and before what joins them.
    after: bool = false,
    /// The first byte has another reader.
    shared: bool = false,
    /// The last byte is joined first.
    backwards: bool = false,
    /// All bytes of the word are this much higher.
    up: u8 = 0,
    /// Memory that no part reads.
    gap: bool = false,
    /// The one load that is made. Null: none.
    whole: ?ssa.Op,
    /// How many bytes are still read alone when there is one.
    alone: usize = 0,
};

const cases = [_]Case{
    .{ .name = "word", .order = &.{ 0, 1, 2, 3 }, .whole = .load32 },
    .{ .name = "word from its end", .order = &.{ 0, 1, 2, 3 }, .backwards = true, .whole = .load32 },
    .{ .name = "half", .order = &.{ 0, 1 }, .whole = .load16 },
    .{ .name = "long", .order = &.{ 0, 1, 2, 3, 4, 5, 6, 7 }, .whole = .load64 },
    .{ .name = "sum", .order = &.{ 0, 1, 2, 3 }, .join = .add, .whole = .load32 },
    .{ .name = "difference", .order = &.{ 0, 1, 2, 3 }, .join = .bit_xor, .whole = .load32 },
    .{ .name = "higher", .order = &.{ 0, 1, 2, 3 }, .up = 3, .whole = .load32 },
    .{ .name = "big-endian", .order = &.{ 3, 2, 1, 0 }, .whole = null },
    .{ .name = "three", .order = &.{ 0, 1, 2 }, .whole = .load16, .alone = 1 },
    .{ .name = "masked", .order = &.{ 0, 1, 2, 3 }, .join = .bit_and, .whole = null },
    .{ .name = "gap", .order = &.{ 0, 1, 2, 3 }, .gap = true, .whole = .load16, .alone = 2 },
    .{ .name = "written", .order = &.{ 0, 1, 2, 3 }, .between = .store, .whole = .load16, .alone = 2 },
    .{ .name = "called", .order = &.{ 0, 1, 2, 3 }, .between = .call, .whole = .load16, .alone = 2 },
    .{ .name = "read if it is there", .order = &.{ 0, 1, 2, 3 }, .between = .branch, .whole = null },
    .{ .name = "written after", .order = &.{ 0, 1, 2, 3 }, .between = .store, .after = true, .whole = .load32 },
    .{ .name = "read twice", .order = &.{ 0, 1, 2, 3 }, .shared = true, .whole = null },
};

fn program(case: Case) !F {
    var b = try ssa.SsaBuilder.init(std.testing.allocator, case.name, &.{ .ptr, .ptr }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const p = try b.param(0);
    var bytes: [8]Id = undefined;
    for (0..case.order.len + 1) |k| {
        const last = k + 1 == case.order.len;
        if (k == case.order.len - @intFromBool(!case.after)) switch (case.between) {
            .nothing => {},
            // Through another pointer, which may be the same.
            .store => try b.store8(try b.param(1), try b.constU64(0xEE), 1),
            .call => _ = try b.call(0, .void, &.{}),
            // The last byte may be past the end of the memory, and is read only when it is not.
            .branch => {
                const there = try b.createBlock();
                const missing = try b.createBlock();
                try b.branch(try b.cmp(.cmp_ne, try b.param(1), try b.constU64(0)), there, missing);
                b.switchToBlock(missing);
                try b.ret(bytes[0]);
                b.switchToBlock(there);
            },
        };
        if (k < case.order.len) bytes[k] = try b.load8(p, @intCast(5 + k + @intFromBool(case.gap and last)));
    }
    var sum: ?Id = null;
    for (0..case.order.len) |n| {
        const at = if (case.backwards) case.order.len - 1 - n else n;
        const k = 8 * @as(u64, case.order[at] + case.up);
        const part = if (k == 0) bytes[at] else try b.shl(bytes[at], try b.constU64(k));
        sum = if (sum) |s| try b.binop(case.join, .u64, s, part) else part;
    }
    try b.ret(if (case.shared) try b.mul(sum.?, bytes[0]) else sum.?);
    return b.finish();
}

test "bytes that make a word are read at once, unless it could be told" {
    const t = std.testing;
    const a = t.allocator;
    for (cases) |case| {
        errdefer std.debug.print("case {s}\n", .{case.name});
        var f = try program(case);
        defer f.deinit(a);
        try t.expectEqual(case.whole != null, try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        if (case.whole) |op| try t.expectEqual(1, std.mem.countScalar(ssa.Op, ops, op));
        try t.expectEqual(if (case.whole != null) case.alone else case.order.len, std.mem.countScalar(ssa.Op, ops, .load8));
        if (case.between == .call or case.between == .branch) continue;
        // The second pointer is the first: the store changes a byte that was read before it.
        var before = try program(case);
        defer before.deinit(a);
        try t.expectEqual(try answer(&before), try answer(&f));
    }
}

/// What a function of one block gives for a pointer to known bytes, twice.
fn answer(f: *const F) !u64 {
    var memory: [24]u8 = undefined;
    for (&memory, 0..) |*byte, k| byte.* = @intCast(0x81 + 3 * k);
    var values: [64]u64 = undefined;
    for (0..f.insts.len) |i| {
        const x = f.insts.get(i);
        values[i] = switch (x.op) {
            .param => 0,
            .const_u64 => x.constVal(),
            .load8, .load16, .load32, .load64 => std.mem.readVarInt(u64, memory[values[x.lhs] + x.rhs ..][0..x.op.accessWidth()], .little),
            .store8 => {
                memory[values[x.lhs] + x.aux] = @truncate(values[x.rhs]);
                continue;
            },
            .ret => return values[x.lhs],
            else => if (x.op.operands() == .pair) ssa.meaning.binary(x.op, values[x.lhs], values[x.rhs]).? else continue,
        };
    }
    return error.NoReturn;
}

test "words read by bytes at p + k need no address but p" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "f", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const p = try b.param(0);
    var words: [2]Id = undefined;
    for (&words, 0..) |*word, k| for (0..4) |at| {
        const byte = try b.load8(try b.add(p, try b.constU64(4 * k + at)), 0);
        word.* = if (at == 0) byte else try b.bitOr(word.*, try b.shl(byte, try b.constU64(8 * at)));
    };
    try b.ret(try b.mul(words[0], words[1]));
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const id = try m.addFunction(a, try b.finish());
    _ = try @import("driver.zig").optimizeModule(a, &m);
    const ops = m.functions.items[id].insts.items(.op);
    try t.expectEqual(2, std.mem.countScalar(ssa.Op, ops, .load32));
    for ([_]ssa.Op{ .load8, .add, .shl, .bit_or }) |op| try t.expectEqual(null, std.mem.findScalar(ssa.Op, ops, op));
}
