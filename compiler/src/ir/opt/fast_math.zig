//! Exact strength reductions. SSA arithmetic and shifts use full 64-bit
//! registers even when the producer (e.g. load32) has narrower provenance.
//! No reassociation or contraction permission is encoded on scalar FP ops.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const A = std.mem.Allocator;
const Id = ssa.ValueId;
const Inst = ssa.Inst;
const Op = ssa.Op;
const heap = std.heap;
const math = std.math;
const mem = std.mem;
const testing = std.testing;

/// Generic over the word so that a test can try every 8-bit divisor.
fn Magic(comptime T: type) type {
    return struct {
        multiplier: T,
        shift: Log,
        add: bool,

        const w = @bitSizeOf(T);
        const Log = math.Log2Int(T);
        const Double = @Int(.unsigned, 2 * w);

        // M = ceil(2^(w+k)/d). The upward error in the scaled numerator
        // is below 1/d if M*d - 2^(w+k) <= 2^k. Signed numerators only
        // reach 2^(w-1) in magnitude, so start one bit lower at the same
        // error threshold (the endpoint -2^(w-1) permits error exactly 1/d
        // because truncation rounds a negative quotient up after flooring).
        // Otherwise take one more bit and compensate for the multiplier's
        // top bit.
        fn init(d: T, comptime signed: bool) @This() {
            const log: Log = @intCast(w - 1 - @clz(d));
            const k = log - @as(Log, @intFromBool(signed));
            const scale = @as(Double, 1) << (w + @as(math.Log2Int(Double), k));
            const m = scale / d;
            const rest: T = @intCast(scale - m * d);
            if (d - rest <= @as(T, 1) << log) return .{ .multiplier = @intCast(m + 1), .shift = k, .add = false };
            return .{
                .multiplier = @truncate(2 * m + @as(Double, @intFromBool(rest >= d - rest)) + 1),
                .shift = log,
                .add = true,
            };
        }
    };
}

fn binary(op: Op, x: Id, y: Id) Inst {
    return .{ .op = op, .ty = .u64, .lhs = x, .rhs = y };
}

fn constant(f: *const ssa.Function, id: Id) ?u64 {
    return if (f.insts.items(.op)[id] == .const_u64) f.constValueAt(id) else null;
}

const Plan = @import("rewrite.zig");

fn imm(p: *Plan, x: u64) !Id {
    return p.emit(Inst.makeConst(.u64, x));
}

fn unsignedQuotient(p: *Plan, comptime T: type, x: Id, d: T) !Inst {
    if (math.isPowerOfTwo(d)) return binary(.lsr, x, try imm(p, @ctz(d)));
    const m = Magic(T).init(d, false);
    var high = try p.emit(binary(.umulh, x, try imm(p, m.multiplier)));
    if (m.add) {
        const delta = try p.emit(binary(.sub, x, high));
        const half = try p.emit(binary(.lsr, delta, try imm(p, 1)));
        high = try p.emit(binary(.add, high, half));
    }
    return binary(.lsr, high, try imm(p, m.shift));
}

fn signedQuotient(p: *Plan, comptime T: type, x: Id, c: T) !Inst {
    const top = @bitSizeOf(T) - 1;
    const negative = c >> top != 0;
    const d = if (negative) 0 -% c else c;
    const sign = try p.emit(binary(.asr, x, try imm(p, top)));
    if (math.isPowerOfTwo(d)) {
        // Bias negative dividends so the shift truncates toward zero.
        const bias = try p.emit(binary(.bit_and, sign, try imm(p, d - 1)));
        const biased = try p.emit(binary(.add, x, bias));
        const q = binary(.asr, biased, try imm(p, @ctz(d)));
        return if (negative) binary(.sub, try imm(p, 0), try p.emit(q)) else q;
    }
    const m = Magic(T).init(d, true);
    var high = try p.emit(binary(.smulh, x, try imm(p, m.multiplier)));
    // SMULH interpreted M >= 2^(w-1) as M - 2^w.
    if (m.add) high = try p.emit(binary(.add, high, x));
    const q = if (m.shift == 0) high else try p.emit(binary(.asr, high, try imm(p, m.shift)));
    // Rounding the multiplier upward puts every negative dividend
    // just below its exact quotient, even at multiples of d.
    return if (negative) binary(.sub, sign, q) else binary(.sub, q, sign);
}

fn remainder(p: *Plan, x: Id, y: Id, quotient: Id) !Inst {
    return binary(.sub, x, try p.emit(binary(.mul, quotient, y)));
}

/// `x op c`, where y holds the constant c.
fn integer(p: *Plan, comptime T: type, op: Op, x: Id, y: Id, c: T) !?Inst {
    switch (op) {
        .udiv => if (c > 1) return try unsignedQuotient(p, T, x, c),
        .urem => if (c != 0) {
            if (math.isPowerOfTwo(c)) return binary(.bit_and, x, try imm(p, c - 1));
            const q = try p.emit(try unsignedQuotient(p, T, x, c));
            return try remainder(p, x, y, q);
        },
        // Keep the exceptional INT_MIN / -1 case visible.
        .sdiv => if (c > 1 and c != math.maxInt(T)) return try signedQuotient(p, T, x, c),
        .mul => if (c >= 3) {
            const plus = math.isPowerOfTwo(c - 1);
            const pow = if (plus) c - 1 else c +% 1;
            if (pow == 0 or !math.isPowerOfTwo(pow)) return null;
            const shifted = try p.emit(binary(.shl, x, try imm(p, @ctz(pow))));
            return binary(if (plus) .add else .sub, shifted, x);
        },
        else => unreachable,
    }
    return null;
}

fn reduce(p: *Plan, f: *const ssa.Function, inst: Inst, quotient: Id) !?Inst {
    var x = inst.lhs;
    var y = inst.rhs;
    if (inst.op.isCommutative() or inst.op == .fmul or inst.op == .fadd) {
        if (constant(f, x) != null) mem.swap(Id, &x, &y);
    }
    const c = constant(f, y) orelse {
        // The division stays in place, including its zero check. Whenever
        // execution reaches this remainder the same divisor was nonzero.
        if (inst.op != .urem or quotient == ssa.NONE) return null;
        const q = f.insts.get(quotient);
        std.debug.assert(q.op == .udiv);
        if (q.ty != inst.ty or q.lhs != x or q.rhs != y) return null;
        return try remainder(p, x, y, quotient);
    };
    const inner = f.insts.get(x);
    if (inner.op == .const_u64) return null;
    switch (inst.op) {
        .udiv, .urem, .sdiv, .mul => return integer(p, u64, inst.op, x, y, c),
        .fdiv => {
            if (inst.ty == .f32) {
                const c32: u32 = @truncate(c);
                const exponent = (c32 >> 23) & 255;
                if (exponent == 0 or exponent == 255 or @as(u23, @truncate(c32)) != 0) return null;
                const bits: u32 = if (exponent == 254) @as(u32, 1) << 22 else (254 - exponent) << 23;
                return .{
                    .op = .fmul,
                    .ty = .f32,
                    .lhs = x,
                    .rhs = try p.emit(Inst.makeConst(.f32, (c32 & (@as(u32, 1) << 31)) | bits)),
                };
            }
            const exponent = (c >> 52) & 2047;
            if (exponent == 0 or exponent == 2047 or @as(u52, @truncate(c)) != 0) return null;
            // The reciprocal of 2^1023 is subnormal but still exact.
            const bits = if (exponent == 2046) @as(u64, 1) << 51 else (2046 - exponent) << 52;
            return .{
                .op = .fmul,
                .ty = inst.ty,
                .lhs = x,
                .rhs = try p.emit(Inst.makeConst(inst.ty, (c & (@as(u64, 1) << 63)) | bits)),
            };
        },
        .fmul, .fadd => {
            const two_bits: u64 = if (inst.ty == .f32) 0x40000000 else 0x4000000000000000;
            const one_bits: u64 = if (inst.ty == .f32) 0x3f800000 else 0x3ff0000000000000;
            const neg0_bits: u64 = if (inst.ty == .f32) 0x80000000 else 0x8000000000000000;
            const c_val: u64 = if (inst.ty == .f32) @as(u32, @truncate(c)) else c;
            if (inst.op == .fmul and c_val == two_bits) return .{ .op = .fadd, .ty = inst.ty, .lhs = x, .rhs = x };
            // A raw GPR can carry a signaling NaN, and -0 + 0 is +0.
            // Integer conversions guarantee both hazards are absent.
            const converted = inner.op == .u64_to_f64 or inner.op == .i64_to_f64;
            const quiet = converted or switch (inner.op) {
                .fadd, .fsub, .fmul, .fdiv, .fsqrt => true,
                else => false,
            };
            if ((inst.op == .fmul and quiet and c_val == one_bits) or
                (inst.op == .fadd and ((converted and c_val == 0) or (quiet and c_val == neg0_bits))))
                return .{ .op = .copy, .ty = inst.ty, .lhs = x };
        },
        else => unreachable,
    }
    return null;
}

pub fn run(a: A, f: *ssa.Function, scratch: A) !u32 {
    var plan = Plan{ .a = scratch, .base = f.insts.len };
    defer plan.deinit();
    // The most recent unsigned division in this block dominates the use.
    var quotient: Id = ssa.NONE;
    for (f.insts.items(.op), 0..) |op, i| {
        switch (op) {
            .block => {
                quotient = ssa.NONE;
                continue;
            },
            .mul, .udiv, .sdiv, .urem, .fmul, .fdiv, .fadd => {},
            else => continue,
        }
        const inst = f.insts.get(i);
        if (inst.lhs >= plan.base or inst.rhs >= plan.base) continue;
        const is_float_op = op == .fmul or op == .fdiv or op == .fadd;
        if (is_float_op) {
            if (!inst.ty.isFloat()) continue;
        } else if (inst.ty != .u64 and inst.ty != .u32) continue;

        if (op == .udiv) quotient = @intCast(i);
        var replacement = try reduce(&plan, f, inst, quotient) orelse continue;
        replacement.ty = inst.ty;
        _ = try plan.emit(replacement);
        try plan.stage(@intCast(i), .replace);
    }
    if (plan.edits.items.len == 0) return 0;
    _ = try plan.commit(a, f);
    return @intCast(plan.edits.items.len);
}

test "fast_math integer reductions hold for every 8-bit operand and constant" {
    const value = ssa.meaning.lanes;
    const V = @Vector(256, u8);
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const x: V = std.simd.iota(u8, 256);
    var reduced: [4]u32 = @splat(0);
    inline for (.{ Op.udiv, .urem, .sdiv, .mul }, &reduced) |op, *count| {
        for (0..256) |c| {
            var plan = Plan{ .a = arena.allocator(), .base = 2 };
            const y: V = @splat(@intCast(c));
            const last = try integer(&plan, u8, op, 0, 1, @intCast(c)) orelse continue;
            count.* += 1;
            _ = try plan.emit(last);
            const at = try arena.allocator().alloc(V, 2 + plan.code.items.len);
            at[0..2].* = .{ x, y };
            for (plan.code.items, at[2..]) |inst, *out| out.* = switch (inst.op) {
                .const_u64 => @splat(@intCast(inst.constVal())),
                inline .add, .sub, .mul, .umulh, .smulh, .bit_and, .shl, .lsr, .asr => |o| value(
                    u8,
                    256,
                    o,
                    at[inst.lhs],
                    at[inst.rhs],
                ),
                else => return error.UnexpectedOp,
            };
            errdefer std.debug.print("{t} by {d}\n", .{ op, c });
            try testing.expect(@reduce(.And, at[at.len - 1] == value(u8, 256, op, x, y)));
        }
    }
    try testing.expectEqual([4]u32{ 254, 255, 253, 12 }, reduced);
}

fn differential(op: Op, c: u64, inputs: []const u64) !void {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const ty: ssa.IrType = if (op == .fmul or op == .fdiv) .f64 else .u64;
    var b = try ssa.SsaBuilder.init(a, "strength", &.{ty}, ty);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.binop(op, ty, try b.param(0), try b.constTyped(ty, c)));
    var f = try b.finish();
    defer f.deinit(a);
    try testing.expectEqual(1, try run(a, &f, arena.allocator()));
    try ssa.validateFunc(a, &f, null);
    try testing.expect(mem.findScalar(Op, f.insts.items(.op), op) == null);
    const magnitude = if (op == .sdiv and c >> 63 != 0) 0 -% c else c;
    if ((op == .sdiv or op == .udiv or op == .urem) and !math.isPowerOfTwo(magnitude)) {
        try testing.expect(mem.findScalar(Op, f.insts.items(.op), if (op == .sdiv) .smulh else .umulh) != null);
    }

    // Execute the actual replacement graph, including remapped IDs.
    const fold = ssa.meaning.binary;
    const values = try arena.allocator().alloc(u64, f.insts.len);
    for (inputs) |x| {
        for (0..f.insts.len) |i| {
            const inst = f.insts.get(i);
            values[i] = switch (inst.op) {
                .block => continue,
                .param => x,
                .const_u64 => inst.constVal(),
                .ret => {
                    try testing.expectEqual(fold(op, x, c).?, values[inst.lhs]);
                    break;
                },
                else => fold(inst.op, values[inst.lhs], values[inst.rhs]) orelse return error.UnexpectedOp,
            };
        }
    }
}

test "fast_math exact quotient and remainder at multiples and word boundaries" {
    const max = math.maxInt(u64);
    const min = 1 << 63;
    for ([_]u64{
        2,   3,       4,       5,    7,          8,          9,          10,      15,
        16,  31,      100,     1000, 0x7fffffff, 0x80000000, 0xffffffff, 1 << 32, min - 1,
        min, min + 1, max - 1, max,
    }) |d| {
        const last = max / d * d;
        const edge = (min - 1) / d * d;
        const inputs = [_]u64{
            0,                  1,          d - 1,      d,          d +% 1,
            0 -% d,             1 -% d,     max - d,    last - 1,   last,
            last +% 1,          edge -% 1,  edge,       edge + 1,   0 -% edge,
            1 -% edge,          max - edge, 0x7fffffff, 0x80000000, 0xffffffff,
            0xffffffff80000000, min - 1,    min,        min + 1,    max - 1,
            max,
        };
        try differential(.udiv, d, &inputs);
        try differential(.urem, d, &inputs);
        if (d != max) try differential(.sdiv, d, &inputs);
        if (d < min) try differential(.sdiv, 0 -% d, &inputs);
        if (d >= 3 and d <= 15 and d != 4 and d != 8 and d != 10) try differential(.mul, d, &inputs);
    }
}

test "fast_math exact reciprocal and doubling preserve signed zero and subnormals" {
    const inputs = [_]u64{
        0,                  1 << 63,            1,                  0x8000000000000001, 0x0010000000000000,
        0x3ff0000000000000, 0x7fefffffffffffff, 0x7ff0000000000000,
    };
    for ([_]u64{ 0x4000000000000000, 0xc010000000000000, 0x0010000000000000, 0x7fe0000000000000 }) |d| {
        try differential(.fdiv, d, &inputs);
    }
    try differential(.fmul, 0x4000000000000000, &inputs);
}

test "fast_math reuse an unsigned quotient without moving a trap or a store" {
    const t = testing;
    const a = t.allocator;
    const empty: ssa.Module = .{};
    for (std.enums.values(enum { both, guarded, signed, swapped, sibling })) |case| {
        var b = try ssa.SsaBuilder.init(a, "divide", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        if (case == .guarded or case == .sibling) {
            const other = try b.createBlock();
            const body = try b.createBlock();
            try b.branch(try b.cmp(.cmp_eq, y, try b.constU64(0)), other, body);
            b.switchToBlock(other);
            if (case == .guarded) try b.trap() else try b.ret(try b.udiv(x, y));
            b.switchToBlock(body);
        }
        const slot = try b.stackAlloc(8, 8);
        const q = switch (case) {
            .both, .guarded => try b.udiv(x, y),
            .signed => try b.sdiv(x, y),
            .swapped => try b.udiv(y, x),
            .sibling => x,
        };
        try b.store64(slot, q, 0);
        const r = try b.urem(x, y);
        try b.ret(try b.add(try b.load64(slot, 0), r));
        var f = try b.finish();
        defer f.deinit(a);
        const reuse = case == .both or case == .guarded;
        try t.expectEqual(@intFromBool(reuse), try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(@intFromBool(!reuse), mem.countScalar(Op, f.insts.items(.op), .urem));
        if (!reuse) continue;
        for ([_][2]u64{ .{ 0, 1 }, .{ 5, 7 }, .{ 10, 3 }, .{ 1 << 63, 8 }, .{ ~@as(u64, 0), 7 } }) |pair| {
            var i = ssa.Interp.init(a, &empty, .{});
            const n, const d = pair;
            const result = try i.run(&f, &.{ .{ .word = n }, .{ .word = d } });
            try t.expectEqual(n / d + n % d, try result.bits());
        }
        var i = ssa.Interp.init(a, &empty, .{});
        const stopped = i.run(&f, &.{ .{ .word = 1 }, .{ .word = 0 } });
        try t.expectError(if (case == .guarded) error.Trap else error.Unknown, stopped);
        if (case == .both) try t.expectEqual(Op.udiv, i.stopped.?);
        try t.expectEqual(0, i.written.count());
    }
}

test "fast_math leaves trapping divisors, inexact reciprocals and signaling NaNs alone" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var b = try ssa.SsaBuilder.init(a, "strict", &.{.u64}, .f64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const zero = try b.constU64(0);
    const quotient = try b.udiv(x, zero);
    const exceptional = try b.sdiv(quotient, try b.constU64(math.maxInt(u64)));
    const raw = try b.fmul(try b.reinterpret(exceptional, .f64), try b.constTyped(.f64, 0x3ff0000000000000));
    const sum = try b.fadd(raw, try b.constTyped(.f64, 0));
    try b.ret(try b.fdiv(sum, try b.constTyped(.f64, 0x4008000000000000)));
    var f = try b.finish();
    defer f.deinit(a);
    try testing.expectEqual(0, try run(a, &f, arena.allocator()));
}

pub const DiamondMode = enum {
    /// Only zero-extra-work arms (constants, copies, and at most one `csinc`/`csneg`/`csinv`).
    idle_only,
    /// Also allow small pure total single-cycle integer ALU arms to flatten into `select`s.
    cheap_alu,
};

const ArmCost = struct {
    alu: u8 = 0,
    idle: bool = true,
};

const max_arm_alu: u8 = 2;
const max_diamond_alu: u8 = 4;
const max_idle_phis: usize = 8;
const max_alu_phis: usize = 2;

/// Classifies an if-conversion arm. Returns `null` if the block contains any memory, call,
/// division, multiply, float, vector, trapping, borrow, or excess ALU instruction.
fn armCost(f: *const ssa.Function, blk: ssa.BlockInfo) ?ArmCost {
    std.debug.assert(blk.inst_end >= blk.inst_start + 2);
    const ops = f.insts.items(.op);
    var cs_free: u8 = 1;
    var cost: ArmCost = .{};
    for (blk.inst_start + 1..blk.inst_end - 1) |i| {
        const x = f.insts.get(i);
        switch (x.op) {
            .const_u64, .nop => {},
            .copy => if (ssa.Borrow.decode(x) != null) return null,
            .add, .sub, .bit_xor => |op| {
                const at = if (op == .sub) x.lhs else x.rhs;
                const word: u64 = switch (op) {
                    .add => 1,
                    .sub => 0,
                    else => math.maxInt(u64),
                };
                const is_cs = cs_free != 0 and
                    x.ty == .u64 and
                    at < ops.len and
                    ops[at] == .const_u64 and
                    f.insts.get(at).constVal() == word;
                if (is_cs) {
                    cs_free -= 1;
                } else {
                    if (!x.ty.isInt()) return null;
                    cost.idle = false;
                }
                cost.alu += 1;
                if (!cost.idle and cost.alu > max_arm_alu) return null;
            },
            .bit_and,
            .bit_or,
            .shl,
            .lsr,
            .asr,
            .ror,
            .ror32,
            .cmp_eq,
            .cmp_ne,
            .cmp_lt,
            .cmp_le,
            .cmp_ult,
            .cmp_ule,
            .select,
            .adds_c,
            .subs_b,
            => {
                if (!x.ty.isInt()) return null;
                cost.idle = false;
                cost.alu += 1;
                if (cost.alu > max_arm_alu) return null;
            },
            else => return null,
        }
    }
    return cost;
}

/// The arm runs whichever way the branch goes from now on.
fn always(f: *ssa.Function, arm: ssa.BlockInfo) void {
    for (arm.inst_start + 1..arm.inst_end - 1) |i| ssa.unsay(f, @intCast(i));
}

fn canConvertPhis(f: *const ssa.Function, join: u32, p1: u32, p2: u32, max_phis: usize) bool {
    const blk = f.blocks.items[join];
    var id = blk.inst_start + 1;
    var count: usize = 0;
    while (id < blk.inst_end and f.insts.items(.op)[id] == .phi) : (id += 1) {
        const phi = f.insts.get(id);
        if (phi.rhs != 2) return false;
        if (!phi.ty.isInt() and !phi.ty.isFloat() and phi.ty != .ptr) return false;
        const args = f.phiArgsOf(id);
        const match = (args[0].block == p1 and args[1].block == p2) or (args[0].block == p2 and args[1].block == p1);
        if (!match) return false;
        for (0..2) |k| {
            if (toldApart(f, args[k].value, args[1 - k].value) and !asked(f, join, id)) return false;
        }
        count += 1;
        if (count > max_phis) return false;
    }
    return true;
}

/// Whether the claim in the arm of `x` tells the two ways apart: it is not zero, and the other one is.
fn toldApart(f: *const ssa.Function, x: Id, other: Id) bool {
    const claim = ssa.Known.decode(f.insts.get(x)) orelse return false;
    return claim.nonzero and f.insts.items(.op)[other] == .const_u64 and f.constValueAt(other) == 0;
}

/// Whether somebody asks if `id` is zero where `told` can answer. A choice forgets the claim. So an `Option<&T>` that a
/// function only hands on stays two ways, and the test behind the call goes where each of them leads.
fn asked(f: *const ssa.Function, join: u32, id: Id) bool {
    var next: ?Part = .{ .block = join, .first = id + 1 };
    for (0..told_blocks) |_| {
        const part = next orelse return false;
        for (part.first..f.blocks.items[part.block].inst_end) |i| {
            const x = f.insts.get(i);
            switch (x.op) {
                .branch => if (x.lhs == id) return true,
                .cmp_eq, .cmp_ne => {
                    const zero = if (x.lhs == id) x.rhs else if (x.rhs == id) x.lhs else continue;
                    if (f.insts.items(.op)[zero] == .const_u64 and f.constValueAt(zero) == 0) return true;
                },
                else => {},
            }
        }
        next = part.onward(f);
    }
    return false;
}

fn rewriteJoinPhis(f: *ssa.Function, join: u32, cond: Id, true_pred: u32, false_pred: u32) void {
    const blk = f.blocks.items[join];
    var id = blk.inst_start + 1;
    while (id < blk.inst_end and f.insts.items(.op)[id] == .phi) : (id += 1) {
        const phi = f.insts.get(id);
        const args = f.phiArgsOf(id);
        const ti: usize = @intFromBool(args[0].block != true_pred);
        std.debug.assert(args[ti].block == true_pred and args[1 - ti].block == false_pred);
        for ([_]bool{ true, false }) |way| {
            if (toldApart(f, args[if (way) ti else 1 - ti].value, args[if (way) 1 - ti else ti].value)) {
                told(f, join, id, cond, way);
            }
        }
        f.insts.set(id, .{
            .op = .select,
            .ty = phi.ty,
            .lhs = cond,
            .rhs = args[ti].value,
            .aux = args[1 - ti].value,
        });
    }
}

/// `id` is zero if and only if `cond` is not `some`, which the claim in the arm says and nobody knows once the arm
/// always runs. So the tests in its block, and in those that only it goes on to, ask `cond` from now on: `if let
/// Some(x) = slice.get(i)` is one comparison.
fn told(f: *ssa.Function, join: u32, id: Id, cond: Id, some: bool) void {
    var next: ?Part = .{ .block = join, .first = id + 1 };
    for (0..told_blocks) |_| {
        const part = next orelse return;
        answer(f, part.first, f.blocks.items[part.block].inst_end, id, cond, some);
        next = part.onward(f);
    }
}

/// As many as an inlined call or two leave behind.
const told_blocks = 8;

const Part = struct {
    block: u32,
    first: Id,

    /// The block that only this one goes on to.
    fn onward(part: Part, f: *const ssa.Function) ?Part {
        const end = f.terminator(part.block);
        if (end.op != .jump or f.blocks.items[end.aux].preds_len != 1) return null;
        return .{ .block = end.aux, .first = f.blocks.items[end.aux].inst_start + 1 };
    }
};

fn answer(f: *ssa.Function, first: Id, last: Id, id: Id, cond: Id, some: bool) void {
    for (first..last) |i| {
        var x = f.insts.get(i);
        switch (x.op) {
            .cmp_eq, .cmp_ne => {
                const zero = if (x.lhs == id) x.rhs else if (x.rhs == id) x.lhs else continue;
                if (f.insts.items(.op)[zero] != .const_u64 or f.constValueAt(zero) != 0) continue;
                x.op = if ((x.op == .cmp_ne) == some) .cmp_ne else .cmp_eq;
                x.lhs = cond;
                x.rhs = zero;
            },
            .branch => {
                if (x.lhs != id) continue;
                x.lhs = cond;
                if (!some) mem.swap(u32, &x.rhs, &x.aux);
            },
            else => continue,
        }
        f.insts.set(i, x);
    }
}

const DiamondMatch = union(enum) {
    diamond: struct { left: u32, right: u32, join: u32 },
    triangle: struct { arm: u32, join: u32, arm_true: bool },
};

fn matchDiamondAt(f: *const ssa.Function, bi: u32, mode: DiamondMode) ?DiamondMatch {
    const blocks = f.blocks.items;
    const block = blocks[bi];
    const br = f.insts.get(block.inst_end - 1);
    if (br.op != .branch or br.rhs == br.aux or br.rhs == 0 or br.aux == 0) return null;
    const left_id = br.rhs;
    const right_id = br.aux;
    if (left_id == bi or right_id == bi) return null;
    const left = blocks[left_id];
    const right = blocks[right_id];

    // Case 1: Diamond (bi -> left_id, right_id -> join).
    if (left.preds_len == 1 and
        right.preds_len == 1 and
        f.predsOf(left_id)[0] == bi and
        f.predsOf(right_id)[0] == bi)
    {
        const lx = f.insts.get(left.inst_end - 1);
        const rx = f.insts.get(right.inst_end - 1);
        if (lx.op == .jump and rx.op == .jump and lx.aux == rx.aux and lx.aux != 0) {
            const join = lx.aux;
            if (join != bi and join != left_id and join != right_id and blocks[join].preds_len == 2) {
                const lc = armCost(f, left);
                const rc = armCost(f, right);
                if (lc != null and rc != null) {
                    const both_idle = lc.?.idle and rc.?.idle;
                    const fits = both_idle or (mode == .cheap_alu and
                        lc.?.alu <= max_arm_alu and
                        rc.?.alu <= max_arm_alu and
                        lc.?.alu + rc.?.alu <= max_diamond_alu);
                    const max_phis = if (both_idle) max_idle_phis else max_alu_phis;
                    if (fits and canConvertPhis(f, join, left_id, right_id, max_phis)) {
                        return .{ .diamond = .{ .left = left_id, .right = right_id, .join = join } };
                    }
                }
            }
        }
    }

    // Case 2: Triangle (bi -> arm -> join and bi -> join).
    for ([_]struct { arm: u32, join: u32, arm_true: bool }{
        .{ .arm = left_id, .join = right_id, .arm_true = true },
        .{ .arm = right_id, .join = left_id, .arm_true = false },
    }) |tri| {
        const arm_blk = blocks[tri.arm];
        if (arm_blk.preds_len != 1 or f.predsOf(tri.arm)[0] != bi) continue;
        const ax = f.insts.get(arm_blk.inst_end - 1);
        if (ax.op != .jump or ax.aux != tri.join) continue;
        if (blocks[tri.join].preds_len != 2) continue;
        const ac = armCost(f, arm_blk) orelse continue;
        if (!ac.idle and (mode != .cheap_alu or ac.alu > max_arm_alu)) continue;
        const max_phis = if (ac.idle) max_idle_phis else max_alu_phis;
        if (!canConvertPhis(f, tri.join, tri.arm, bi, max_phis)) continue;
        return .{ .triangle = .{ .arm = tri.arm, .join = tri.join, .arm_true = tri.arm_true } };
    }
    return null;
}

/// Fast read-only probe for whether `selectDiamondsWith(a, f, .cheap_alu)` has any candidate in `f`.
pub fn hasCheapDiamond(f: *const ssa.Function) bool {
    if (f.blocks.items.len < 3) return false;
    for (0..f.blocks.items.len) |bi_usize| {
        if (matchDiamondAt(f, @intCast(bi_usize), .cheap_alu) != null) return true;
    }
    return false;
}

/// Two ways that compute nothing or bounded cheap pure integer ALU and meet again
/// (`bi -> L, R -> join`, or `bi -> arm -> join` and `bi -> join`) become choices between two values.
/// No instruction gets another number.
pub fn selectDiamonds(a: A, f: *ssa.Function) !bool {
    return selectDiamondsWith(a, f, .cheap_alu);
}

pub fn selectDiamondsWith(a: A, f: *ssa.Function, mode: DiamondMode) !bool {
    const blocks = f.blocks.items;
    if (blocks.len < 3) return false;
    var touched = try @import("../../fast/bitset.zig").Bitset.init(a, blocks.len);
    defer touched.deinit(a);
    var changed = false;
    for (blocks, 0..) |block, bi_usize| {
        const bi: u32 = @intCast(bi_usize);
        if (touched.get(bi)) continue;
        const found = matchDiamondAt(f, bi, mode) orelse continue;
        const end = block.inst_end - 1;
        const br = f.insts.get(end);
        switch (found) {
            .diamond => |d| {
                if (touched.get(d.left) or touched.get(d.right) or touched.get(d.join)) continue;
                const left = blocks[d.left];
                const right = blocks[d.right];
                rewriteJoinPhis(f, d.join, br.lhs, d.left, d.right);
                always(f, left);
                always(f, right);
                f.insts.set(end, .{ .op = .jump, .ty = .void, .aux = d.left });
                f.insts.set(left.inst_end - 1, .{ .op = .jump, .ty = .void, .aux = d.right });
                touched.set(bi);
                touched.set(d.left);
                touched.set(d.right);
                touched.set(d.join);
                changed = true;
            },
            .triangle => |tri| {
                if (touched.get(tri.arm) or touched.get(tri.join)) continue;
                const arm_blk = blocks[tri.arm];
                const true_pred = if (tri.arm_true) tri.arm else bi;
                const false_pred = if (tri.arm_true) bi else tri.arm;
                rewriteJoinPhis(f, tri.join, br.lhs, true_pred, false_pred);
                always(f, arm_blk);
                f.insts.set(end, .{ .op = .jump, .ty = .void, .aux = tri.arm });
                touched.set(bi);
                touched.set(tri.arm);
                touched.set(tri.join);
                changed = true;
            },
        }
    }
    if (changed) try @import("cfg.zig").rebuildPreds(a, f);
    return changed;
}

test "fast_math lowers typed f64/f32 power-of-two fdiv and empty float select diamond" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var b = try ssa.SsaBuilder.init(a, "f64_div", &.{ .f64, .f64 }, .f64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const join = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const y = try b.param(1);
    const half = try b.fdiv(x, try b.constTyped(.f64, @bitCast(@as(f64, 2.0))));
    try b.declareVar(0, .f64);
    try b.branch(try b.cmp(.fcmp_lt, half, y), left, right);
    b.switchToBlock(left);
    try b.writeVar(0, left, half);
    try b.jump(join);
    b.switchToBlock(right);
    try b.writeVar(0, right, y);
    try b.jump(join);
    b.switchToBlock(join);
    try b.ret(try b.readVar(0, join));
    var f = try b.finish();
    defer f.deinit(a);
    try testing.expectEqual(@as(u32, 1), try run(a, &f, arena.allocator()));
    _ = try selectDiamonds(a, &f);
    _ = try @import("cfg.zig").simplify(a, &f, a, null);
    try ssa.validateFunc(a, &f, null);
    try testing.expect(mem.findScalar(Op, f.insts.items(.op), .fdiv) == null);
    try testing.expect(mem.findScalar(Op, f.insts.items(.op), .fmul) != null);
    try testing.expect(mem.findScalar(Op, f.insts.items(.op), .select) != null);
}

test "a pointer that is not null behind its test may be null before it" {
    const t = testing;
    // `match p.as_ref() { Some(v) => v, None => made }`, with the arms in both orders and with an arm on either side.
    for (0..4) |form| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "guarded", &.{.u64}, .u64);
        const entry = try b.createBlock();
        const some = try b.createBlock();
        const none = try b.createBlock();
        const join = try b.createBlock();
        const swapped = form & 1 != 0;
        const triangle = form & 2 != 0;
        b.switchToBlock(entry);
        const p = try b.param(0);
        const zero = try b.constU64(0);
        try b.declareVar(0, .u64);
        try b.writeVar(0, entry, zero);
        const other = if (triangle) join else none;
        const empty = try b.cmp(if (swapped) .cmp_ne else .cmp_eq, p, zero);
        if (swapped) try b.branch(empty, some, other) else try b.branch(empty, other, some);
        b.switchToBlock(some);
        try b.writeVar(0, some, try b.know(p, .{ .nonzero = true }));
        try b.jump(join);
        b.switchToBlock(none);
        if (triangle) try b.ret(zero) else {
            try b.writeVar(0, none, zero);
            try b.jump(join);
        }
        b.switchToBlock(join);
        const option = try b.readVar(0, join);
        try b.ret(try b.select(.u64, try b.cmp(.cmp_eq, option, zero), try b.constU64(7), option));
        var f = try b.finish();
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const m: ssa.Module = .{};
        for ([_][2]u64{ .{ 0, 7 }, .{ 5, 5 } }) |case| {
            errdefer std.debug.print("form {d}, {d}\n", .{ form, case[0] });
            var i = ssa.Interp.init(a, &m, .{});
            try t.expectEqual(case[1], try (try i.run(&f, &.{.{ .word = case[0] }})).bits());
        }
    }
}

test "an option of a reference that is only handed on stays two ways, and one that is asked is one value" {
    const t = testing;
    for ([_]bool{ false, true }) |answers| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "get", &.{ .u64, .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const there = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const first = try b.param(0);
        const zero = try b.constU64(0);
        try b.declareVar(0, .u64);
        try b.writeVar(0, entry, zero);
        try b.branch(try b.cmp(.cmp_ult, try b.param(1), try b.param(2)), there, join);
        b.switchToBlock(there);
        try b.writeVar(0, there, try b.know(first, .{ .nonzero = true }));
        try b.jump(join);
        b.switchToBlock(join);
        const option = try b.readVar(0, join);
        try b.ret(if (answers)
            try b.select(.u64, try b.cmp(.cmp_eq, option, zero), try b.constU64(7), option)
        else
            option);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        try t.expectEqual(answers, try selectDiamonds(a, &f));
        try ssa.validateFunc(a, &f, null);
    }
}

test "fast_math selectDiamonds converts bounded pure ALU diamonds and triangles" {
    const t = testing;
    const a = t.allocator;
    const inputs = [_][2]u64{ .{ 10, 0 }, .{ 10, 127 }, .{ 10, 128 }, .{ 10, 255 }, .{ 99, 0x1ff } };

    // Diamond: left `acc + b`, right `acc + (b & 0x7f)` (3 total pure ALU ops, 1 phi).
    {
        var b = try ssa.SsaBuilder.init(a, "alu_diamond", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const acc = try b.param(0);
        const val = try b.param(1);
        try b.branch(try b.cmp(.cmp_ult, val, try b.constU64(128)), left, right);
        b.switchToBlock(left);
        try b.writeVar(0, left, try b.add(acc, val));
        try b.jump(join);
        b.switchToBlock(right);
        const masked = try b.bitAnd(val, try b.constU64(0x7f));
        try b.writeVar(0, right, try b.add(acc, masked));
        try b.jump(join);
        b.switchToBlock(join);
        try b.ret(try b.readVar(0, join));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        try t.expect(!try selectDiamondsWith(a, f, .idle_only));
        try t.expect(try selectDiamondsWith(a, f, .cheap_alu));
        _ = try @import("cfg.zig").simplify(a, f, a, null);
        try ssa.validateFunc(a, f, null);
        try t.expectEqual(@as(usize, 1), mem.countScalar(Op, f.insts.items(.op), .select));
        for (inputs) |pair| {
            var vm = ssa.Interp.init(a, &m, .{});
            const args = [_]ssa.Interp.Value{ .{ .word = pair[0] }, .{ .word = pair[1] } };
            try t.expectEqual(
                try (try vm.call(orig_id, &args)).bits(),
                try (try vm.call(opt_id, &args)).bits(),
            );
        }
    }

    // Triangle: arm `(b & 0x7f) + acc` (2 ALU ops), bypass `acc`.
    {
        var b = try ssa.SsaBuilder.init(a, "alu_triangle", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const arm = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const acc = try b.param(0);
        const val = try b.param(1);
        try b.writeVar(0, entry, acc);
        try b.branch(try b.cmp(.cmp_ult, val, try b.constU64(128)), arm, join);
        b.switchToBlock(arm);
        const masked = try b.bitAnd(val, try b.constU64(0x7f));
        try b.writeVar(0, arm, try b.add(acc, masked));
        try b.jump(join);
        b.switchToBlock(join);
        try b.ret(try b.readVar(0, join));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        try t.expect(!try selectDiamondsWith(a, f, .idle_only));
        try t.expect(try selectDiamonds(a, f));
        _ = try @import("cfg.zig").simplify(a, f, a, null);
        try ssa.validateFunc(a, f, null);
        try t.expectEqual(@as(usize, 1), mem.countScalar(Op, f.insts.items(.op), .select));
        for (inputs) |pair| {
            var vm = ssa.Interp.init(a, &m, .{});
            const args = [_]ssa.Interp.Value{ .{ .word = pair[0] }, .{ .word = pair[1] } };
            try t.expectEqual(
                try (try vm.call(orig_id, &args)).bits(),
                try (try vm.call(opt_id, &args)).bits(),
            );
        }
    }
}

test "fast_math selectDiamonds rejects memory, div, mul, call, borrow, excess ALU, and excess phis" {
    const t = testing;
    const a = t.allocator;
    const Case = enum { load, store, udiv, mul, call, three_alu, three_phis, borrow };
    for (std.enums.values(Case)) |case| {
        var b = try ssa.SsaBuilder.init(a, "reject_diamond", &.{ .u64, .u64, .ptr }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const cond = try b.param(0);
        const x = try b.param(1);
        const ptr = try b.param(2);
        const two = try b.constU64(2);
        try b.branch(cond, left, right);
        b.switchToBlock(left);
        switch (case) {
            .load => try b.writeVar(0, left, try b.load64(ptr, 0)),
            .store => {
                try b.store64(ptr, x, 0);
                try b.writeVar(0, left, x);
            },
            .udiv => try b.writeVar(0, left, try b.udiv(x, two)),
            .mul => try b.writeVar(0, left, try b.mul(x, two)),
            .call => try b.writeVar(0, left, try b.call(0, .u64, &.{x})),
            .three_alu => {
                const s1 = try b.add(x, two);
                const s2 = try b.bitXor(s1, two);
                const s3 = try b.sub(s2, two);
                try b.writeVar(0, left, s3);
            },
            .three_phis => {
                try b.writeVar(0, left, try b.add(x, two));
                try b.writeVar(1, left, x);
                try b.writeVar(2, left, two);
            },
            .borrow => {
                const c = try b.add(x, two);
                try b.writeVar(0, left, c);
            },
        }
        try b.jump(join);
        b.switchToBlock(right);
        try b.writeVar(0, right, x);
        if (case == .three_phis) {
            try b.writeVar(1, right, two);
            try b.writeVar(2, right, x);
        }
        try b.jump(join);
        b.switchToBlock(join);
        var res = try b.readVar(0, join);
        if (case == .three_phis) {
            res = try b.add(res, try b.readVar(1, join));
            res = try b.add(res, try b.readVar(2, join));
        }
        try b.ret(res);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        if (case == .borrow) {
            const add_id = mem.findScalar(Op, f.insts.items(.op), .add).?;
            f.insts.set(add_id, .{
                .op = .copy,
                .ty = .u64,
                .lhs = f.insts.items(.lhs)[add_id],
                .rhs = @bitCast(ssa.Borrow{ .input = 2, .alignment = 8, .bytes = 8 }),
                .aux = 1,
            });
        }
        errdefer std.debug.print("unexpected conversion for case={s}\n", .{@tagName(case)});
        try t.expect(!try selectDiamonds(a, &f));
        try ssa.validateFunc(a, &f, null);
    }
}
