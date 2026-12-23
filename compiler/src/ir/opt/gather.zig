//! Bytes that lie side by side in memory and are put side by side into a word are one load. `[r, rr, g, gg, ..]` in a
//! slice pattern and `u32::from_le_bytes([a, b, c, d])` are written byte by byte. The other order is one load whose
//! bytes change places.
//!
//! Why nothing else changes: every byte of the wide load was read by a load that always ran, in one block, and nothing
//! between the first and the last of them writes or orders memory, leaves the block or stops the program. So the wide
//! load, at the place of the first, can not fail where they did not and reads what they read. The targets are
//! little-endian and load a word from any address.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Plan = @import("rewrite.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const NONE = ssa.NONE;

/// Bytes `lane..lane + width` of the word are those from `at` on, behind `root`.
const Part = struct {
    lane: u8,
    width: u8,
    root: Id,
    at: u64,
    load: Id,
    /// Nobody else wants the bytes by themselves.
    own: bool,
    block: u32,
    /// The part that holds the bytes before these, once it took them in.
    taken: bool = false,

    fn before(_: void, x: Part, y: Part) bool {
        return x.lane < y.lane;
    }
};

/// The parts of one word, which has eight bytes at most.
const Gather = struct {
    f: *const F,
    uses: []const u32,
    blocks: []const u32,
    parts: [8]Part = undefined,
    len: usize = 0,
    /// What else is in the word.
    rest: [8]Id = undefined,
    others: usize = 0,

    fn uncopy(g: *const Gather, value: Id) Id {
        var v = value;
        for (0..8) |_| {
            if (v >= g.f.insts.len or g.f.insts.items(.op)[v] != .copy) break;
            v = g.f.insts.items(.lhs)[v];
        }
        return v;
    }

    fn constant(g: *const Gather, value: Id) ?u64 {
        const v = g.uncopy(value);
        return if (v < g.f.insts.len and g.f.insts.items(.op)[v] == .const_u64) g.f.constValueAt(v) else null;
    }

    /// The operands of all the ORs below `id` that only this word reads. False when there are too many.
    fn split(g: *Gather, id: Id, ty: ssa.IrType, whole: bool) bool {
        const x = g.f.insts.get(id);
        if (x.op == .bit_or and x.ty == ty and (whole or g.uses[id] == 1)) return g.split(x.lhs, ty, false) and g.split(x.rhs, ty, false);
        if (g.len + g.others == g.parts.len) return false;
        if (g.part(id, ty)) |p| {
            g.parts[g.len] = p;
            g.len += 1;
        } else {
            g.rest[g.others] = id;
            g.others += 1;
        }
        return true;
    }

    fn part(g: *const Gather, id: Id, ty: ssa.IrType) ?Part {
        const f = g.f;
        var lane: u64 = 0;
        var v = id;
        const x = f.insts.get(id);
        if (x.op == .shl) {
            // Someone else needs the shifted byte anyway.
            if (x.ty != ty or g.uses[id] != 1) return null;
            const by = g.constant(x.rhs) orelse return null;
            if (by % 8 != 0) return null;
            lane = by / 8;
            v = x.lhs;
        }
        const direct = v;
        v = g.uncopy(v);
        if (v >= f.insts.len) return null;
        const load = f.insts.get(v);
        const width = load.op.accessWidth();
        if (!load.op.isLoad() or width > 4 or load.ty != ty) return null;
        if (lane + width > ty.byteWidth()) return null;
        var root = load.lhs;
        var at: u64 = load.rhs;
        for (0..16) |_| {
            if (root >= f.insts.len) return null;
            const step = f.insts.get(root);
            switch (step.op) {
                .reinterpret => root = step.lhs,
                .copy => {
                    // Others may trust that only this borrow reaches the memory, so the wide load goes through it too.
                    // What nobody writes may be read through anyone.
                    if (ssa.Borrow.decode(step)) |borrow| if (borrow.exclusive or !borrow.frozen) break;
                    root = step.lhs;
                },
                .add => if (g.constant(step.rhs)) |c| {
                    at +%= c;
                    root = step.lhs;
                } else if (g.constant(step.lhs)) |c| {
                    at +%= c;
                    root = step.rhs;
                } else break,
                .gep => {
                    at +%= (g.constant(step.rhs) orelse break) *% step.aux;
                    root = step.lhs;
                },
                // A byte that this function stored comes sooner from the store than a word that spans two stores.
                .stack_alloc => return null,
                else => break,
            }
        }
        return .{ .lane = @intCast(lane), .width = width, .root = root, .at = at, .load = v, .own = v == direct and g.uses[v] == 1, .block = g.blocks[v] };
    }

    /// The parts that fill `size` bytes from that of `first` on, in the order of the lanes. Empty when they do not.
    fn run(g: *const Gather, first: usize, size: u8, turned: bool, out: *[8]u8) []const u8 {
        const head = g.parts[first];
        var n: usize = 0;
        var filled: u8 = 0;
        for (g.parts[first..g.len], first..) |p, i| {
            const lane = p.lane - head.lane;
            if (lane > filled or p.taken) return &.{};
            // Two parts with one lane are no load.
            if (lane < filled) return &.{};
            if (p.root != head.root or p.block != head.block) return &.{};
            const at = if (turned) head.at -% lane else head.at +% lane;
            if (p.at != at or turned and p.width != 1) return &.{};
            out[n] = @intCast(i);
            n += 1;
            filled += p.width;
            if (filled == size) return if (n > 1 and g.quiet(out[0..n]) != null) out[0..n] else &.{};
            if (filled > size) return &.{};
        }
        return &.{};
    }

    /// Where the wide load goes: nothing between the loads writes, and one of them goes away.
    fn quiet(g: *const Gather, parts: []const u8) ?Id {
        var first: Id = NONE;
        var last: Id = 0;
        var gone = false;
        for (parts) |i| {
            first = @min(first, g.parts[i].load);
            last = @max(last, g.parts[i].load);
            gone = gone or g.parts[i].own;
        }
        if (!gone) return null;
        for (g.f.insts.items(.op)[first..last]) |op| switch (op) {
            // A division by zero may stop the program before the later bytes are read.
            .udiv, .sdiv, .urem => return null,
            else => if (op.isSideEffecting()) return null,
        };
        return first;
    }
};

pub fn run(gpa: A, f: *F, scratch: A) !bool {
    const ops = f.insts.items(.op);
    if (std.mem.findScalar(ssa.Op, ops, .bit_or) == null or std.mem.findScalar(ssa.Op, ops, .shl) == null) return false;
    var arena = std.heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    const a = arena.allocator();
    const uses = try a.alloc(u32, ops.len);
    @memset(uses, 0);
    // An OR below another is no word of its own.
    const inner = try a.alloc(bool, ops.len);
    @memset(inner, false);
    for (ops, 0..) |op, i| {
        var inputs = f.operands(i);
        while (inputs.next()) |input| if (input.value < ops.len) {
            uses[input.value] += 1;
            if (op == .bit_or and ops[input.value] == .bit_or and f.insts.items(.ty)[i] == f.insts.items(.ty)[input.value]) inner[input.value] = true;
        };
    }
    const blocks = try a.alloc(u32, ops.len);
    for (f.blocks.items, 0..) |b, k| @memset(blocks[b.inst_start..b.inst_end], @intCast(k));
    var plan: Plan = .{ .a = a, .base = ops.len };
    for (ops, 0..) |op, i| {
        const ty = f.insts.items(.ty)[i];
        if (op != .bit_or or ty != .u64 and ty != .u32 or inner[i] and uses[i] == 1) continue;
        var g: Gather = .{ .f = f, .uses = uses, .blocks = blocks };
        if (!g.split(@intCast(i), ty, true) or g.len < 2) continue;
        std.mem.sort(Part, g.parts[0..g.len], {}, Part.before);
        var words: [4]struct { lane: u8, value: Id } = undefined;
        var n: usize = 0;
        for ([_]u8{ 8, 4, 2 }) |size| for (0..g.len) |first| {
            if (g.parts[first].taken) continue;
            var found: [8]u8 = undefined;
            const turned, const parts = for ([_]bool{ false, true }) |turned| {
                // Two bytes the other way round take more to turn than to load.
                if (turned and size == 2) continue;
                const parts = g.run(first, size, turned, &found);
                if (parts.len != 0) break .{ turned, parts };
            } else continue;
            const low = g.parts[parts[if (turned) parts.len - 1 else 0]];
            const offset = std.math.cast(u32, low.at) orelse continue;
            for (parts) |k| g.parts[k].taken = true;
            const wide = try plan.emit(.{ .op = switch (size) {
                8 => .load64,
                4 => .load32,
                else => .load16,
            }, .ty = ty, .lhs = low.root, .rhs = offset });
            const value = if (turned) try turn(&plan, wide, ty, size) else wide;
            try plan.stage(g.quiet(parts).?, .insert);
            // A load stays even if nobody reads it, because it could fail. The wide one fails for all of these.
            for (parts) |k| if (g.parts[k].own) try plan.replace(g.parts[k].load, wide);
            words[n] = .{ .lane = g.parts[first].lane, .value = value };
            n += 1;
        };
        if (n == 0) continue;
        var word: Id = NONE;
        for (words[0..n]) |w| word = try join(&plan, word, if (w.lane == 0) w.value else try plan.emit(.{
            .op = .shl,
            .ty = ty,
            .lhs = w.value,
            .rhs = try plan.emit(ssa.Inst.makeConst(.u64, @as(u64, w.lane) * 8)),
        }), ty);
        for (g.parts[0..g.len]) |p| if (!p.taken) {
            word = try join(&plan, word, if (p.lane == 0) p.load else try plan.emit(.{
                .op = .shl,
                .ty = ty,
                .lhs = p.load,
                .rhs = try plan.emit(ssa.Inst.makeConst(.u64, @as(u64, p.lane) * 8)),
            }), ty);
        };
        for (g.rest[0..g.others]) |id| word = try join(&plan, word, id, ty);
        // Where the wide load is the whole word, nothing is written here.
        if (plan.edits.getLast().end == plan.base + plan.code.items.len) {
            try plan.replace(@intCast(i), word);
        } else try plan.stage(@intCast(i), .replace);
    }
    if (plan.edits.items.len == 0) return false;
    _ = try plan.commit(gpa, f);
    return true;
}

fn join(plan: *Plan, word: Id, more: Id, ty: ssa.IrType) !Id {
    return if (word == NONE) more else plan.emit(.{ .op = .bit_or, .ty = ty, .lhs = word, .rhs = more });
}

/// The exchange of halves that a back end has one instruction for.
fn turn(plan: *Plan, value: Id, ty: ssa.IrType, size: u8) !Id {
    var v = value;
    var by: u64 = 8;
    while (by < @as(u64, size) * 8) : (by *= 2) {
        const all: u64 = if (size == 8) std.math.maxInt(u64) else std.math.maxInt(u32);
        const mask = try plan.emit(ssa.Inst.makeConst(.u64, all & @as(u64, switch (by) {
            8 => 0x00ff_00ff_00ff_00ff,
            16 => 0x0000_ffff_0000_ffff,
            else => 0xffff_ffff,
        })));
        const k = try plan.emit(ssa.Inst.makeConst(.u64, by));
        const down = try plan.emit(.{ .op = .bit_and, .ty = ty, .lhs = try plan.emit(.{ .op = .lsr, .ty = ty, .lhs = v, .rhs = k }), .rhs = mask });
        const up = try plan.emit(.{ .op = .shl, .ty = ty, .lhs = try plan.emit(.{ .op = .bit_and, .ty = ty, .lhs = v, .rhs = mask }), .rhs = k });
        v = try plan.emit(.{ .op = .bit_or, .ty = ty, .lhs = down, .rhs = up });
    }
    return v;
}

test "bytes side by side are one load, in either order, and not across a write or a gap" {
    const t = std.testing;
    const Case = struct {
        /// Where the byte of each lane lies. Null is a byte from elsewhere.
        at: []const ?u32,
        /// A write to the same memory before this lane is read.
        written: usize = 99,
        /// The byte of this lane is wanted by itself too.
        kept: usize = 99,
        /// Each byte is read through a borrow of its own.
        borrowed: ?ssa.Borrow = null,
        /// How many loads of 1, 2, 4 and 8 bytes are left.
        left: [4]usize,
    };
    for ([_]Case{
        .{ .at = &.{ 1, 2, 3, 4 }, .left = .{ 0, 0, 1, 0 } },
        .{ .at = &.{ 1, 2, 3, 4, 5, 6 }, .left = .{ 0, 1, 1, 0 } },
        .{ .at = &.{ 8, 9, 10, 11, 12, 13, 14, 15 }, .left = .{ 0, 0, 0, 1 } },
        .{ .at = &.{ 5, 4, 3, 2 }, .left = .{ 0, 0, 1, 0 } },
        .{ .at = &.{ 9, 8, 7, 6, 5, 4, 3, 2 }, .left = .{ 0, 0, 0, 1 } },
        .{ .at = &.{ null, 3, 4, null }, .left = .{ 0, 1, 0, 0 } },
        .{ .at = &.{ 1, 2, 3, 4 }, .kept = 2, .left = .{ 1, 0, 1, 0 } },
        .{ .at = &.{ 1, 2, 3, 4 }, .borrowed = .{ .input = 0, .frozen = true }, .left = .{ 0, 0, 1, 0 } },
        .{ .at = &.{ 1, 2, 3, 4 }, .borrowed = .{ .input = 0, .exclusive = true }, .left = .{ 4, 0, 0, 0 } },
        // A gap, the same byte twice, two bytes the other way round, and a write in the middle.
        .{ .at = &.{ 1, 3, 5, 7 }, .left = .{ 4, 0, 0, 0 } },
        .{ .at = &.{ 1, 1 }, .left = .{ 1, 0, 0, 0 } },
        .{ .at = &.{ 2, 1 }, .left = .{ 2, 0, 0, 0 } },
        .{ .at = &.{ 1, 2, 3, 4 }, .written = 2, .left = .{ 0, 2, 0, 0 } },
        .{ .at = &.{ 1, 2, 3, 4 }, .written = 1, .left = .{ 2, 1, 0, 0 } },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "word", &.{ .ptr, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const other = try b.param(1);
        var word: Id = NONE;
        var sum = try b.constU64(0);
        for (case.at, 0..) |from, lane| {
            if (lane == case.written) try b.store8(p, other, 3);
            // As a slice pattern has it: a reference to the byte, and then what is behind it.
            const byte = if (from) |at| byte: {
                if (at % 2 == 0 and case.borrowed == null) break :byte try b.load8(p, at);
                const here = try b.gep(p, try b.constU64(at), 1);
                break :byte try b.load8(if (case.borrowed != null) try b.know(here, .{ .nonzero = true }) else here, 0);
            } else other;
            if (lane == case.kept) sum = try b.add(sum, byte);
            const part = if (lane == 0) byte else try b.shl(byte, try b.constU64(lane * 8));
            word = if (word == NONE) part else try b.bitOr(word, part);
        }
        // Two answers in one: a change of either shows.
        try b.ret(try b.add(try b.mul(sum, try b.constU64(0x1_0000_0001)), word));
        var f = try b.finish();
        if (case.borrowed) |x| for (0..f.insts.len) |i| {
            if (ssa.Known.decode(f.insts.get(i)) == null) continue;
            f.insts.items(.rhs)[i] = @bitCast(x);
            f.insts.items(.aux)[i] = 1;
        };
        const before = try answer(&f);
        const changed = try run(a, &f, a);
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(before, try answer(&f));
        try t.expectEqual(case.left[1] + case.left[2] + case.left[3] != 0, changed);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(before, try answer(&f));
        var left: [4]usize = @splat(0);
        for (f.insts.items(.op)) |op| if (op.isLoad()) {
            left[@ctz(op.accessWidth())] += 1;
        };
        t.expectEqual(case.left, left) catch |err| {
            std.debug.print("{any}\n", .{case});
            return err;
        };
    }
}

/// What a function of one block gives for memory whose bytes all differ.
fn answer(f: *const F) !u64 {
    var bytes: [32]u8 = undefined;
    for (&bytes, 0..) |*x, i| x.* = @intCast(i * 7 + 129 & 255);
    var values: [256]u64 = @splat(0);
    for (0..f.insts.len) |i| {
        const x = f.insts.get(i);
        const l = if (x.lhs < i) values[x.lhs] else 0;
        const r = if (x.rhs < i) values[x.rhs] else 0;
        switch (x.op) {
            .block, .nop => {},
            .param => values[i] = if (x.aux == 0) 0 else 0x5e,
            .const_u64 => values[i] = x.constVal(),
            .copy => values[i] = l,
            .gep => values[i] = l + r * x.aux,
            .add => values[i] = l +% r,
            .mul => values[i] = l *% r,
            .shl => values[i] = l << @intCast(r),
            .lsr => values[i] = l >> @intCast(r),
            .bit_and => values[i] = l & r,
            .bit_or => values[i] = l | r,
            .store8 => bytes[l + x.aux] = @truncate(r),
            .load8, .load16, .load32, .load64 => values[i] = std.mem.readVarInt(u64, bytes[l + x.rhs ..][0..x.op.accessWidth()], .little),
            .ret => return l,
            else => return error.UnexpectedInstruction,
        }
    }
    return error.MissingReturn;
}
