//! Two shifts of one word, joined, are a rotation, which every target has as one instruction.
//!
//! This is the last thing done to a function before it gets registers. The optimizer knows shifts only: its rules and
//! kernels look for them. Here a rotation is one value again, wherever its shifts stand, so that it takes one register
//! less and can be the shifted operand of the operation that uses it.
//!
//! `x << s | x >> t` is `x` rotated right by `t` when the counts add up to 0 modulo 64, because a count is taken modulo
//! 64. Then no bit of the two parts meets another, so `^` and `+` do the same as `|`. A count of zero makes both parts
//! `x`, which only `|` forgives.
//!
//! A value of 32 bits is a word whose high half is zero. When `x` is one and `s + t` is 32, the low half of the same
//! expression is that of `x` rotated in 32 bits, and its high half is what `s` pushed out. So it is a rotation when
//! nobody reads the high half, or when a mask took it away.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const F = ssa.Function;
const Id = ssa.ValueId;
const opt = @import("../ir/opt.zig");
const Wanted = opt.wanted.Wanted;
const BitCount = opt.BitCount;
const math = std.math;
const mem = std.mem;

/// `lowered` is a copy of `original` that may change. It is made here when there was none.
pub fn lower(scratch: mem.Allocator, original: *const F, lowered: *?F) !void {
    if (!opt.passes.runs(.rotations)) return;
    const seen: *const F = if (lowered.*) |*f| f else original;
    var whole = false;
    var halves = false;
    for (0..seen.insts.len) |i| {
        whole = whole or match(seen, @intCast(i)) != null;
        halves = halves or matchHalf(seen, @intCast(i)) != null;
    }
    if (!whole and !halves) return;
    if (lowered.* == null) lowered.* = try original.clone(scratch);
    const f = &lowered.*.?;
    if (whole) {
        for (0..f.insts.len) |i| {
            if (match(f, @intCast(i))) |found| {
                f.insts.set(i, .{ .op = .ror, .ty = .u64, .lhs = found.word, .rhs = found.by });
            }
        }
    }
    if (halves and !try turnHalves(scratch, f) and !whole) return;
    const uses = try scratch.alloc(u32, f.insts.len);
    sweep(f, uses);
}

/// Removes shifts that nobody needs any more.
fn sweep(f: *F, uses: []u32) void {
    std.debug.assert(uses.len == f.insts.len);
    @memset(uses, 0);
    for (0..uses.len) |i| {
        var inputs = f.operands(i);
        while (inputs.next()) |input| uses[input.value] += 1;
    }
    // What only made the shifts. A value stands after those it is made from.
    var i = uses.len;
    while (i > 0) {
        i -= 1;
        if (uses[i] != 0) continue;
        switch (f.insts.items(.op)[i]) {
            .shl, .lsr, .sub, .bit_and => {
                uses[f.insts.items(.lhs)[i]] -= 1;
                uses[f.insts.items(.rhs)[i]] -= 1;
            },
            .const_u64 => {},
            else => continue,
        }
        f.insts.set(i, .{ .op = .nop, .ty = .void });
    }
}

const Rotation = struct { word: Id, by: Id };

fn match(f: *const F, i: Id) ?Rotation {
    const join = f.insts.get(i);
    switch (join.op) {
        .bit_or, .bit_xor, .add => {},
        else => return null,
    }
    if (join.ty != .u64) return null;
    const ops = f.insts.items(.op);
    const left = if (ops[join.lhs] == .shl) join.lhs else join.rhs;
    const right = if (left == join.lhs) join.rhs else join.lhs;
    if (ops[left] != .shl or ops[right] != .lsr) return null;
    const up = f.insts.get(left);
    const down = f.insts.get(right);
    const tys = f.insts.items(.ty);
    if (up.lhs != down.lhs or up.ty != .u64 or down.ty != .u64 or tys[up.lhs] != .u64) return null;
    if (ops[up.rhs] == .const_u64 and ops[down.rhs] == .const_u64) {
        const s: u6 = @truncate(f.constValueAt(up.rhs));
        const t: u6 = @truncate(f.constValueAt(down.rhs));
        // Zero is a shift by nothing, which stays one. The last step of turning all bits or all bytes around belongs to
        // the one instruction that does this.
        const turns = s == 32 and BitCount.init(f).reversed(up.lhs, u64, 16, 8) != null;
        return if (s != 0 and s +% t == 0 and !turns) .{ .word = up.lhs, .by = down.rhs } else null;
    }
    if (join.op != .bit_or or tys[down.rhs] != .u64) return null;
    return if (negated(f, up.rhs, down.rhs) or negated(f, down.rhs, up.rhs))
        .{ .word = up.lhs, .by = low(f, down.rhs) }
    else
        null;
}

/// Whether `x` is minus `y` modulo 64.
fn negated(f: *const F, x: Id, y: Id) bool {
    const sub = f.insts.get(low(f, x));
    if (sub.op != .sub or f.insts.items(.op)[sub.lhs] != .const_u64) return false;
    return f.constValueAt(sub.lhs) % 64 == 0 and low(f, sub.rhs) == low(f, y);
}

/// A word with the same six low bits.
fn low(f: *const F, id: Id) Id {
    const mask = f.insts.get(id);
    if (mask.op != .bit_and or f.insts.items(.op)[mask.rhs] != .const_u64) return id;
    return if (f.constValueAt(mask.rhs) & 63 == 63) mask.lhs else id;
}

const low_half = math.maxInt(u32);

fn turnHalves(scratch: mem.Allocator, f: *F) !bool {
    var tree = try ssa.computeDominators(scratch, f);
    defer tree.deinit(scratch);
    const order = tree.rpo_order;
    const short = try shorts(scratch, f, order);
    defer scratch.free(short);
    const wanted = try Wanted.of(f, order, scratch);
    defer scratch.free(wanted.bits);
    const bits = BitCount.init(f);
    var turned_any = false;
    var plan: opt.Rewrite = .{ .a = scratch, .base = f.insts.len };
    defer plan.deinit();
    for (0..f.insts.len) |i| {
        const found = matchHalf(f, @intCast(i)) orelse continue;
        if (!short[found.shifted] or !found.masked and wanted.bits[i] > low_half) continue;
        // As in `match`.
        if (found.middle and bits.reversed(found.word, u32, 8, 8) != null) continue;
        if (found.by != ssa.NONE) {
            f.insts.set(i, .{ .op = .ror32, .ty = .u64, .lhs = found.word, .rhs = found.by });
        } else {
            const by = try plan.emit(ssa.Inst.makeConst(.u64, found.by_imm));
            _ = try plan.emit(.{ .op = .ror32, .ty = .u64, .lhs = found.word, .rhs = by });
            try plan.stage(@intCast(i), .replace);
        }
        turned_any = true;
    }
    if (!turned_any) return false;
    if (plan.edits.items.len != 0) {
        _ = plan.commit(scratch, f) catch |e| switch (e) {
            error.OutOfMemory => |full| return full,
            error.InvalidRewrite => unreachable,
        };
    }
    // A rotation reads and leaves no high half, so masks before and after it go.
    const ops = f.insts.items(.op);
    for (0..f.insts.len) |i| {
        var inputs = f.operands(i);
        while (inputs.next()) |input| {
            const inner = strip(f, input.value);
            if (inner != input.value and ops[inner] == .ror32) input.set(f, i, inner);
        }
    }
    // `opt.Rewrite` inserts constants in-place without altering block CFG, so `order` stays valid.
    var later: opt.wanted.Later = .{};
    defer later.deinit(scratch);
    _ = try opt.wanted.reread(f, &.{}, order, &later, scratch);
    std.debug.assert(later.zeroed.items.len == 0);
    return true;
}

/// For each value, whether its high half is zero. A phi is when all that comes in is, and may be one of them itself: so
/// this starts with yes for all, and takes back until nothing changes.
fn shorts(scratch: mem.Allocator, f: *const F, order: []const ssa.BlockId) ![]const bool {
    const short = try scratch.alloc(bool, f.insts.len);
    @memset(short, true);
    // Each turn follows one more loop into the next. After this many, nothing is known.
    for (0..8) |_| {
        var changed = false;
        for (order) |b| {
            const block = f.blocks.items[b];
            for (block.inst_start + 1..block.inst_end) |i| {
                if (!short[i] or isShort(f, short, i)) continue;
                short[i] = false;
                changed = true;
            }
        }
        if (!changed) return short;
    }
    @memset(short, false);
    return short;
}

fn isShort(f: *const F, short: []const bool, i: usize) bool {
    const x = f.insts.get(i);
    return switch (x.op) {
        .const_u64 => x.constVal() <= low_half,
        .load8, .load16, .load32, .ror32 => x.ty == .u64,
        .bit_and => short[x.lhs] or short[x.rhs],
        .bit_or, .bit_xor => short[x.lhs] and short[x.rhs],
        .copy => x.ty == .u64 and short[x.lhs],
        .lsr => short[x.lhs] or f.insts.items(.op)[x.rhs] == .const_u64 and f.constValueAt(x.rhs) % 64 >= 32,
        .select => short[x.rhs] and short[x.aux],
        .phi => for (f.phiArgsOf(i)) |arg| {
            if (!short[arg.value]) break false;
        } else true,
        else => x.op.isCompare(),
    };
}

/// `shifted` is what the right shift reads: `word`, perhaps with a mask that a rotation does not need.
/// When `by == ssa.NONE`, `by_imm` holds the 32-bit rotate amount synthesized from a folded high-half shift.
const Half = struct { word: Id, shifted: Id, by: Id, by_imm: u64 = 0, masked: bool, middle: bool };

/// A rotation in 32 bits if the high half of `shifted` is zero.
fn matchHalf(f: *const F, i: Id) ?Half {
    const join = f.insts.get(i);
    switch (join.op) {
        .bit_or, .bit_xor, .add => {},
        else => return null,
    }
    if (join.ty != .u64) return null;
    const ops = f.insts.items(.op);
    const swapped = ops[join.lhs] == .lsr;
    const right = if (swapped) join.lhs else join.rhs;
    const outer = if (swapped) join.rhs else join.lhs;
    const left = strip(f, outer);
    if (ops[left] != .shl or ops[right] != .lsr) return null;
    const up = f.insts.get(left);
    const down = f.insts.get(right);
    if (up.ty != .u64 or down.ty != .u64) return null;
    if (ops[up.rhs] != .const_u64 or ops[down.rhs] != .const_u64) return null;
    const s = f.constValueAt(up.rhs);
    const t = f.constValueAt(down.rhs);
    if (s == 0 or s >= 32) return null;
    if (t == 32 - s) {
        const word = strip(f, down.lhs);
        if (word != strip(f, up.lhs) or f.insts.items(.ty)[word] != .u64) return null;
        return .{ .word = word, .shifted = down.lhs, .by = down.rhs, .masked = left != outer, .middle = s == 16 };
    }
    // Folded high-half rotation: `((base >> 32) << s) | (base >> (64 - s))` == `ror32(base >> 32, 32 - s)`.
    if (t == 64 - s) {
        const up_word = strip(f, up.lhs);
        const hi = f.insts.get(up_word);
        if (hi.op == .lsr and hi.ty == .u64 and hi.lhs == down.lhs and
            ops[hi.rhs] == .const_u64 and f.constValueAt(hi.rhs) == 32)
        {
            return .{
                .word = up_word,
                .shifted = up_word,
                .by = ssa.NONE,
                .by_imm = 32 - s,
                .masked = left != outer,
                .middle = s == 16,
            };
        }
    }
    return null;
}

/// A word with the same low half, if `id` is that half alone: with a mask, or shifted out and back again.
fn strip(f: *const F, id: Id) Id {
    const x = f.insts.get(id);
    if (x.ty != .u64) return id;
    const ops = f.insts.items(.op);
    switch (x.op) {
        .bit_and => return if (ops[x.rhs] == .const_u64 and f.constValueAt(x.rhs) == low_half) x.lhs else id,
        .lsr => {
            const out = f.insts.get(x.lhs);
            if (out.op != .shl or out.ty != .u64) return id;
            for ([_]Id{ x.rhs, out.rhs }) |by| if (ops[by] != .const_u64 or f.constValueAt(by) != 32) return id;
            return out.lhs;
        },
        else => return id,
    }
}

test "two shifts become a rotation only when their counts fit" {
    const t = std.testing;
    const a = t.allocator;
    const Case = struct {
        join: ssa.Op = .bit_or,
        up: u64 = 13,
        down: u64 = 51,
        other: bool = false,
        kept: bool = false,
        turned: bool,
    };
    for ([_]Case{
        .{ .turned = true },
        .{ .join = .bit_xor, .turned = true },
        .{ .join = .add, .turned = true },
        .{ .kept = true, .turned = true },
        .{ .up = 64 + 13, .turned = true },
        .{ .up = 12, .turned = false },
        .{ .up = 0, .down = 0, .turned = false },
        .{ .join = .bit_and, .turned = false },
        .{ .other = true, .turned = false },
    }) |case| {
        var b = try ssa.SsaBuilder.init(a, "f", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const up = try b.shl(x, try b.constU64(case.up));
        // They need not be neighbours.
        const between = try b.mul(x, try b.param(1));
        const down = try b.lsr(if (case.other) try b.param(1) else x, try b.constU64(case.down));
        const joined = try b.binop(case.join, .u64, up, down);
        try b.ret(try b.add(try b.mul(joined, between), if (case.kept) up else x));
        var before = try b.finish();
        defer before.deinit(a);
        var f = try turned(&before);
        defer f.deinit(a);
        try t.expectEqual(@intFromBool(case.turned), mem.countScalar(ssa.Op, f.insts.items(.op), .ror));
        try t.expectEqual(
            @as(usize, if (!case.turned or case.kept) 1 else 0),
            mem.countScalar(ssa.Op, f.insts.items(.op), .shl),
        );
        try same(&before, &f, &.{ 0x8000_0000_0000_0001, 0x0123_4567_89ab_cdef, math.maxInt(u64), 0 });
    }
}

test "a rotation by a word is one for every count, zero too" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]ssa.Op{ .bit_or, .bit_xor }) |join| {
        for ([_]u64{ 0, 64, 32 }) |whole| {
            for ([_]bool{ true, false }) |leftwards| {
                var b = try ssa.SsaBuilder.init(a, "f", &.{ .u64, .u64 }, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const x = try b.param(0);
                const by = try b.bitAnd(try b.param(1), try b.constU64(63));
                const rest = try b.sub(try b.constU64(whole), by);
                const up = try b.shl(x, if (leftwards) by else rest);
                const down = try b.lsr(x, if (leftwards) rest else by);
                try b.ret(try b.binop(join, .u64, up, down));
                var before = try b.finish();
                defer before.deinit(a);
                var f = try turned(&before);
                defer f.deinit(a);
                const fits = join == .bit_or and whole % 64 == 0;
                try t.expectEqual(@intFromBool(fits), mem.countScalar(ssa.Op, f.insts.items(.op), .ror));
                // The count is taken modulo 64 anyway, so its mask goes too.
                if (fits and !leftwards) try t.expectEqual(null, mem.findScalar(ssa.Op, f.insts.items(.op), .bit_and));
                var counts: [70]u64 = undefined;
                for (&counts, 0..) |*k, n| k.* = n;
                try same(&before, &f, &counts);
            }
        }
    }
}

test "two shifts of a word of 32 bits become a rotation when nobody sees the high half" {
    const t = std.testing;
    const a = t.allocator;
    const Case = struct {
        k: u64 = 13,
        up: u64 = 0,
        join: ssa.Op = .bit_or,
        /// Where the high half of the word is taken away.
        input: enum { mask, shifts, sum_of_masks, no } = .mask,
        output: enum { mask, left_arm, rotated_again, no } = .mask,
        other: bool = false,
        turned: bool = true,
    };
    for ([_]Case{
        .{},
        .{ .k = 1, .join = .bit_xor },
        .{ .k = 31, .join = .add },
        .{ .k = 16 },
        .{ .input = .sum_of_masks },
        .{ .input = .shifts },
        .{ .output = .left_arm },
        .{ .output = .rotated_again },
        .{ .input = .no, .turned = false },
        .{ .output = .no, .turned = false },
        .{ .up = 1, .turned = false },
        .{ .k = 32, .turned = false },
        .{ .join = .bit_and, .turned = false },
        .{ .other = true, .turned = false },
    }) |case| {
        var b = try ssa.SsaBuilder.init(a, "f", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const mask = try b.constU64(low_half);
        const word = switch (case.input) {
            .mask => try b.bitAnd(x, mask),
            .shifts => try b.lsr(try b.shl(x, try b.constU64(32)), try b.constU64(32)),
            .sum_of_masks => try b.bitXor(try b.bitAnd(x, mask), try b.bitAnd(try b.add(x, y), mask)),
            .no => x,
        };
        const up = try b.shl(if (case.other) y else word, try b.constU64(32 - case.k + case.up));
        const down = try b.lsr(word, try b.constU64(case.k));
        const joined = try b.binop(case.join, .u64, down, if (case.output == .left_arm) try b.bitAnd(up, mask) else up);
        try b.ret(switch (case.output) {
            .mask => try b.bitAnd(joined, mask),
            .left_arm, .no => joined,
            .rotated_again => again: {
                const sum = try b.bitAnd(try b.add(joined, y), mask);
                break :again try b.bitAnd(
                    try b.bitOr(try b.shl(sum, try b.constU64(7)), try b.lsr(sum, try b.constU64(25))),
                    mask,
                );
            },
        });
        var before = try b.finish();
        defer before.deinit(a);
        var f = try turned(&before);
        defer f.deinit(a);
        const ops = f.insts.items(.op);
        const count: usize = if (!case.turned) 0 else if (case.output == .rotated_again) 2 else 1;
        try t.expectEqual(count, mem.countScalar(ssa.Op, ops, .ror32));
        // The rotation is the mask.
        if (case.turned) {
            for ([_]ssa.Op{ .bit_and, .shl, .lsr }) |op| try t.expectEqual(null, mem.findScalar(ssa.Op, ops, op));
        }
        try same(&before, &f, &.{ 0, 1, 1 << 32, 0x8000_0000_8000_0001, 0xfeed_face_8123_4567, math.maxInt(u64) });
    }
}

test "the high half of a word that goes round a loop is zero when it was and stays so" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]bool{ true, false }) |starts_short| {
        for ([_]bool{ true, false }) |stays_short| {
            var arena = std.heap.ArenaAllocator.init(a);
            defer arena.deinit();
            var b = try ssa.SsaBuilder.init(arena.allocator(), "f", &.{ .u64, .u64 }, .u64);
            const entry = try b.createBlock();
            const loop = try b.createBlock();
            const end = try b.createBlock();
            b.switchToBlock(entry);
            const mask = try b.constU64(low_half);
            const x = try b.param(0);
            try b.declareVar(0, .u64);
            try b.writeVar(0, entry, if (starts_short) try b.bitAnd(x, mask) else x);
            try b.jump(loop);
            b.switchToBlock(loop);
            const word = try b.readVar(0, loop);
            const up = try b.shl(word, try b.constU64(25));
            const down = try b.lsr(word, try b.constU64(7));
            const next = try b.bitOr(if (stays_short) try b.bitAnd(up, mask) else up, down);
            try b.writeVar(0, loop, next);
            try b.branch(try b.cmp(.cmp_ult, next, try b.param(1)), loop, end);
            b.switchToBlock(end);
            try b.ret(next);
            var before = try b.finish();
            var f = try turned(&before);
            defer f.deinit(a);
            try t.expectEqual(
                @intFromBool(starts_short and stays_short),
                mem.countScalar(ssa.Op, f.insts.items(.op), .ror32),
            );
        }
    }
}

test "a rotated word is an operand of the logical operation that uses it" {
    const t = std.testing;
    const a = t.allocator;
    const aarch64 = @import("aarch64.zig");
    const jit = @import("jit.zig");
    for ([_]ssa.Op{ .bit_xor, .bit_or, .bit_and, .add, .sub }) |use| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        for ([_]bool{ false, true }) |by_word| {
            var b = try ssa.SsaBuilder.init(a, "f", &.{ .u64, .u64 }, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const x = try b.param(0);
            const y = try b.param(1);
            const s = if (by_word) y else try b.constU64(13);
            const up = try b.shl(x, s);
            const between = try b.mul(x, y);
            const down = try b.lsr(x, if (by_word) try b.sub(try b.constU64(64), s) else try b.constU64(51));
            try b.ret(try b.binop(use, .u64, between, try b.bitOr(up, down)));
            _ = try m.addFunction(a, try b.finish());
        }
        var arm = try aarch64.compileModule(a, &m, .native, .native());
        defer arm.deinit(a);
        const enc = @import("aarch64/enc.zig");
        const alone = enc.extrReg(0, 0, 0, 51);
        const expected = switch (use) {
            .bit_xor => enc.eorRegShift(0, 0, 0, .ror, 51),
            .bit_or => enc.orrRegShift(0, 0, 0, .ror, 51),
            .bit_and => enc.andRegShift(0, 0, 0, .ror, 51),
            else => alone,
        };
        var found: usize = 0;
        for (arm.words.items[0..arm.code_words]) |word| {
            const w = word & 0xFFE0_FC00;
            if (w == expected) found += 1 else try t.expect(w != alone);
        }
        try t.expectEqual(1, found);

        var arena = if (@import("builtin").cpu.arch == .x86_64) run: {
            var x86 = try @import("x86_64.zig").compileModule(a, &m, .native);
            defer x86.deinit(a);
            break :run try jit.JitArena.load(a, &x86);
        } else if (jit.arm_host) try jit.JitArena.load(a, &arm) else continue;
        defer arena.deinit();
        // On x86-64 `.native` is the convention of System V, on Windows too.
        const c: std.lang.CallingConvention = if (@import("builtin").cpu.arch == .x86_64)
            .{ .x86_64_sysv = .{} }
        else
            .c;
        for (m.functions.items, 0..) |*f, id| {
            const machine = try arena.getFn(*const fn (u64, u64) callconv(c) u64, @intCast(id));
            for ([_]u64{ 0x8000_0000_0000_0001, 0x0123_4567_89ab_cdef, math.maxInt(u64) }) |x| {
                for (0..70) |y| {
                    try t.expectEqual(value(f, .{ x, y }), machine(x, y));
                }
            }
        }
    }
}

fn turned(f: *const F) !F {
    const a = std.testing.allocator;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var lowered: ?F = null;
    try lower(arena.allocator(), f, &lowered);
    var after = try (if (lowered) |*g| g else f).clone(a);
    errdefer after.deinit(a);
    try ssa.validateFunc(a, &after, null);
    return after;
}

/// Both functions of two words give the same for every pair of these.
fn same(x: *const F, y: *const F, words: []const u64) !void {
    for (words) |p| {
        for (words) |q| {
            try std.testing.expectEqual(value(x, .{ p, q }), value(y, .{ p, q }));
            try std.testing.expectEqual(
                value(x, .{ p *% 0x9e37_79b9_7f4a_7c15, q }),
                value(y, .{ p *% 0x9e37_79b9_7f4a_7c15, q }),
            );
        }
    }
}

/// Of a function with one block.
fn value(f: *const F, params: [2]u64) u64 {
    var values: [32]u64 = undefined;
    for (0..f.insts.len) |i| {
        const x = f.insts.get(i);
        values[i] = switch (x.op) {
            .block, .nop => continue,
            .param => params[x.aux],
            .const_u64 => x.constVal(),
            .ret => return values[x.lhs],
            else => ssa.meaning.binary(x.op, values[x.lhs], values[x.rhs]).?,
        };
    }
    unreachable;
}

test "folded high-half 32-bit rotation turns into ror32" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "hi_ror32", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const pair = try b.param(0);
    const hi = try b.lsr(pair, try b.constU64(32));
    const up = try b.shl(hi, try b.constU64(25));
    const down = try b.lsr(pair, try b.constU64(39));
    const rot = try b.bitAnd(try b.bitOr(up, down), try b.constU64(low_half));
    try b.ret(rot);
    var before = try b.finish();
    defer before.deinit(a);
    var after = try turned(&before);
    defer after.deinit(a);
    const ror_idx = mem.findScalar(ssa.Op, after.insts.items(.op), .ror32) orelse return error.TestUnexpectedResult;
    try t.expectEqual(@as(u64, 7), after.constValueAt(after.insts.items(.rhs)[ror_idx]));
    try same(&before, &after, &.{ 0, 1, 0x8000_0001_0000_0000, 0xdead_beef_cafe_babe, math.maxInt(u64) });

    // Negative guard: narrow `.u16` shifts truncate to 16 bits and must NOT fold into `ror32`.
    for ([_]bool{ false, true }) |narrow_down| {
        var nb = try ssa.SsaBuilder.init(a, "narrow_shift", &.{ .u64, .u64 }, .u64);
        defer nb.deinit();
        nb.switchToBlock(try nb.createBlock());
        const np = try nb.param(0);
        const nhi = try nb.lsr(np, try nb.constU64(32));
        const nup = try nb.binop(.shl, if (narrow_down) .u64 else .u16, nhi, try nb.constU64(8));
        const ndown = try nb.binop(.lsr, if (narrow_down) .u16 else .u64, np, try nb.constU64(56));
        const nrot = try nb.bitAnd(try nb.bitOr(nup, ndown), try nb.constU64(low_half));
        try nb.ret(nrot);
        var nf = try nb.finish();
        defer nf.deinit(a);
        var nafter = try turned(&nf);
        defer nafter.deinit(a);
        try t.expectEqual(@as(?usize, null), mem.findScalar(ssa.Op, nafter.insts.items(.op), .ror32));
    }
}
