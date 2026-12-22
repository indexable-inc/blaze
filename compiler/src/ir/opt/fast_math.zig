//! Exact strength reductions. SSA arithmetic and shifts use full 64-bit
//! registers even when the producer (e.g. load32) has narrower provenance.
//! No reassociation or contraction permission is encoded on scalar FP ops.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const A = std.mem.Allocator;
const Id = ssa.ValueId;
const Inst = ssa.Inst;
const Op = ssa.Op;

/// Generic over the word so that a test can try every 8-bit divisor.
fn Magic(comptime T: type) type {
    return struct {
        multiplier: T,
        shift: Log,
        add: bool,

        const w = @bitSizeOf(T);
        const Log = std.math.Log2Int(T);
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
            const scale = @as(Double, 1) << (w + @as(std.math.Log2Int(Double), k));
            const m = scale / d;
            const rest: T = @intCast(scale - m * d);
            if (d - rest <= @as(T, 1) << log) return .{ .multiplier = @intCast(m + 1), .shift = k, .add = false };
            return .{ .multiplier = @truncate(2 * m + @as(Double, @intFromBool(rest >= d - rest)) + 1), .shift = log, .add = true };
        }
    };
}

fn binary(op: Op, x: Id, y: Id) Inst {
    return .{ .op = op, .ty = .u64, .lhs = x, .rhs = y };
}

fn constant(f: *const ssa.Function, id: Id) ?u64 {
    return if (f.insts.items(.op)[id] == .const_u64) f.constValueAt(id) else null;
}

const Edit = struct { at: Id, first: usize, replacement: Inst };

// Inserted operands use a temporary ID namespace above the old function.
// Commit once, backwards, then renumber forward references and side tables.
const Plan = struct {
    scratch: A,
    base: usize,
    arg_base: usize,
    args: std.ArrayListUnmanaged(Id) = .empty,
    extra: std.ArrayListUnmanaged(Inst) = .empty,

    fn emit(p: *Plan, inst: Inst) !Id {
        const id: Id = @intCast(p.base + p.extra.items.len);
        try p.extra.append(p.scratch, inst);
        return id;
    }
    fn imm(p: *Plan, x: u64) !Id {
        return p.emit(Inst.makeConst(.u64, x));
    }
    fn quotient(p: *Plan, comptime T: type, x: Id, d: T) !Inst {
        if (std.math.isPowerOfTwo(d)) return binary(.lsr, x, try p.imm(@ctz(d)));
        const m = Magic(T).init(d, false);
        var high = try p.emit(binary(.umulh, x, try p.imm(m.multiplier)));
        if (m.add) {
            const delta = try p.emit(binary(.sub, x, high));
            const half = try p.emit(binary(.lsr, delta, try p.imm(1)));
            high = try p.emit(binary(.add, high, half));
        }
        return binary(.lsr, high, try p.imm(m.shift));
    }
    fn signed(p: *Plan, comptime T: type, x: Id, c: T) !Inst {
        const top = @bitSizeOf(T) - 1;
        const negative = c >> top != 0;
        const d = if (negative) 0 -% c else c;
        const sign = try p.emit(binary(.asr, x, try p.imm(top)));
        if (std.math.isPowerOfTwo(d)) {
            // Bias negative dividends so the shift truncates toward zero.
            const bias = try p.emit(binary(.bit_and, sign, try p.imm(d - 1)));
            const biased = try p.emit(binary(.add, x, bias));
            const q = binary(.asr, biased, try p.imm(@ctz(d)));
            return if (negative) binary(.sub, try p.imm(0), try p.emit(q)) else q;
        }
        const m = Magic(T).init(d, true);
        const start: Id = @intCast(p.arg_base + p.args.items.len);
        const multiplier = try p.imm(m.multiplier);
        try p.args.appendSlice(p.scratch, &.{ x, multiplier });
        var high = try p.emit(.{ .op = .syscall, .ty = .u64, .lhs = start, .rhs = 2, .aux = ssa.SMULH });
        // SMULH interpreted M >= 2^(w-1) as M - 2^w.
        if (m.add) high = try p.emit(binary(.add, high, x));
        const q = if (m.shift == 0) high else try p.emit(binary(.asr, high, try p.imm(m.shift)));
        // Rounding the multiplier upward puts every negative dividend
        // just below its exact quotient, even at multiples of d.
        return if (negative) binary(.sub, sign, q) else binary(.sub, q, sign);
    }

    /// `x op c`, where y holds the constant c.
    fn integer(p: *Plan, comptime T: type, op: Op, x: Id, y: Id, c: T) !?Inst {
        switch (op) {
            .udiv => if (c > 1) return try p.quotient(T, x, c),
            .urem => if (c != 0) {
                if (std.math.isPowerOfTwo(c)) return binary(.bit_and, x, try p.imm(c - 1));
                const q = try p.emit(try p.quotient(T, x, c));
                return binary(.sub, x, try p.emit(binary(.mul, q, y)));
            },
            // Keep the exceptional INT_MIN / -1 case visible.
            .sdiv => if (c > 1 and c != std.math.maxInt(T)) return try p.signed(T, x, c),
            .mul => if (c >= 3) {
                const plus = std.math.isPowerOfTwo(c - 1);
                const pow = if (plus) c - 1 else c +% 1;
                if (pow == 0 or !std.math.isPowerOfTwo(pow)) return null;
                const shifted = try p.emit(binary(.shl, x, try p.imm(@ctz(pow))));
                return binary(if (plus) .add else .sub, shifted, x);
            },
            else => unreachable,
        }
        return null;
    }

    fn reduce(p: *Plan, f: *const ssa.Function, inst: Inst) !?Inst {
        var x = inst.lhs;
        var y = inst.rhs;
        if (inst.op.isCommutative() or inst.op == .fmul or inst.op == .fadd) {
            if (constant(f, x) != null) std.mem.swap(Id, &x, &y);
        }
        const c = constant(f, y) orelse return null;
        const inner = f.insts.get(x);
        if (inner.op == .const_u64) return null;
        switch (inst.op) {
            .udiv, .urem, .sdiv, .mul => return p.integer(u64, inst.op, x, y, c),
            .fdiv => {
                const exponent = (c >> 52) & 2047;
                if (exponent == 0 or exponent == 2047 or @as(u52, @truncate(c)) != 0) return null;
                // The reciprocal of 2^1023 is subnormal but still exact.
                const bits = if (exponent == 2046) @as(u64, 1) << 51 else (2046 - exponent) << 52;
                return binary(.fmul, x, try p.imm((c & (@as(u64, 1) << 63)) | bits));
            },
            .fmul, .fadd => {
                if (inst.op == .fmul and c == 0x4000000000000000) return binary(.fadd, x, x);
                // A raw GPR can carry a signaling NaN, and -0 + 0 is +0.
                // Integer conversions guarantee both hazards are absent.
                const converted = inner.op == .u64_to_f64 or inner.op == .i64_to_f64;
                const quiet = converted or switch (inner.op) {
                    .fadd, .fsub, .fmul, .fdiv, .fsqrt => true,
                    else => false,
                };
                if ((inst.op == .fmul and quiet and c == 0x3ff0000000000000) or
                    (inst.op == .fadd and ((converted and c == 0) or (quiet and c == 0x8000000000000000))))
                    return .{ .op = .copy, .ty = .u64, .lhs = x };
            },
            else => unreachable,
        }
        return null;
    }
};

pub fn run(a: A, f: *ssa.Function, scratch: A) !u32 {
    var plan = Plan{ .scratch = scratch, .base = f.insts.len, .arg_base = f.call_args.items.len };
    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    for (f.insts.items(.op), 0..) |op, i| {
        switch (op) {
            .mul, .udiv, .sdiv, .urem, .fmul, .fdiv, .fadd => {},
            else => continue,
        }
        const inst = f.insts.get(i);
        if (inst.lhs >= plan.base or inst.rhs >= plan.base) continue;
        if (inst.ty != .u64 and inst.ty != .u32) continue;
        const first = plan.extra.items.len;
        var replacement = try plan.reduce(f, inst) orelse continue;
        replacement.ty = inst.ty;
        try edits.append(scratch, .{ .at = @intCast(i), .first = first, .replacement = replacement });
    }
    if (edits.items.len == 0) return 0;
    if (plan.extra.items.len == 0) {
        for (edits.items) |edit| f.insts.set(edit.at, edit.replacement);
        return @intCast(edits.items.len);
    }
    const map = try scratch.alloc(Id, plan.base + plan.extra.items.len);
    try f.call_args.ensureUnusedCapacity(a, plan.args.items.len);
    try f.insts.resize(a, map.len);
    f.call_args.appendSliceAssumeCapacity(plan.args.items);
    var cursor = edits.items.len;
    var end = plan.extra.items.len;
    var i = plan.base;
    while (i != 0) {
        i -= 1;
        map[i] = @intCast(i + end);
        if (cursor == 0 or edits.items[cursor - 1].at != i) {
            f.insts.set(i + end, f.insts.get(i));
            continue;
        }
        cursor -= 1;
        const edit = edits.items[cursor];
        f.insts.set(i + end, edit.replacement);
        while (end > edit.first) {
            end -= 1;
            map[plan.base + end] = @intCast(i + end);
            f.insts.set(i + end, plan.extra.items[end]);
        }
    }
    for (f.blocks.items) |*block| {
        block.inst_start = map[block.inst_start];
        block.inst_end = map[block.inst_end - 1] + 1;
    }
    @import("remap.zig").values(f, map);
    return @intCast(edits.items.len);
}

test "fast_math integer reductions hold for every 8-bit operand and constant" {
    const value = @import("rules.zig").value;
    const V = @Vector(256, u8);
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const x: V = std.simd.iota(u8, 256);
    var reduced: [4]u32 = @splat(0);
    inline for (.{ Op.udiv, .urem, .sdiv, .mul }, &reduced) |op, *count| {
        for (0..256) |c| {
            var plan = Plan{ .scratch = arena.allocator(), .base = 2, .arg_base = 0 };
            const y: V = @splat(@intCast(c));
            const last = try plan.integer(u8, op, 0, 1, @intCast(c)) orelse continue;
            count.* += 1;
            _ = try plan.emit(last);
            const at = try arena.allocator().alloc(V, 2 + plan.extra.items.len);
            at[0..2].* = .{ x, y };
            for (plan.extra.items, at[2..]) |inst, *out| out.* = switch (inst.op) {
                .const_u64 => @splat(@intCast(inst.constVal())),
                .syscall => blk: {
                    try std.testing.expectEqual(ssa.SMULH, inst.aux);
                    const S = @Vector(256, i16);
                    const l: @Vector(256, i8) = @bitCast(at[plan.args.items[inst.lhs]]);
                    const r: @Vector(256, i8) = @bitCast(at[plan.args.items[inst.lhs + 1]]);
                    const high: @Vector(256, i8) = @truncate((@as(S, l) * @as(S, r)) >> @splat(8));
                    break :blk @bitCast(high);
                },
                inline .add, .sub, .mul, .umulh, .bit_and, .shl, .lsr, .asr => |o| value(u8, 256, o, at[inst.lhs], at[inst.rhs]),
                else => return error.UnexpectedOp,
            };
            errdefer std.debug.print("{t} by {d}\n", .{ op, c });
            try std.testing.expect(@reduce(.And, at[at.len - 1] == value(u8, 256, op, x, y)));
        }
    }
    try std.testing.expectEqual([4]u32{ 254, 255, 253, 12 }, reduced);
}

fn differential(op: Op, c: u64, inputs: []const u64) !void {
    const a = std.testing.allocator;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var b = try ssa.SsaBuilder.init(a, "strength", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.binop(op, .u64, try b.param(0), try b.constU64(c)));
    var f = try b.finish();
    defer f.deinit(a);
    try std.testing.expectEqual(1, try run(a, &f, arena.allocator()));
    try @import("validate.zig").validateFunc(a, &f, null);
    try std.testing.expect(std.mem.findScalar(Op, f.insts.items(.op), op) == null);
    const magnitude = if (op == .sdiv and c >> 63 != 0) 0 -% c else c;
    if ((op == .sdiv or op == .udiv or op == .urem) and !std.math.isPowerOfTwo(magnitude)) {
        try std.testing.expect(std.mem.findScalar(Op, f.insts.items(.op), if (op == .sdiv) .syscall else .umulh) != null);
    }

    // Execute the actual replacement graph, including remapped IDs.
    const fold = @import("const_fold.zig").foldBinop;
    const values = try arena.allocator().alloc(u64, f.insts.len);
    for (inputs) |x| {
        for (0..f.insts.len) |i| {
            const inst = f.insts.get(i);
            values[i] = switch (inst.op) {
                .block => continue,
                .param => x,
                .const_u64 => inst.constVal(),
                .syscall => blk: {
                    try std.testing.expectEqual(ssa.SMULH, inst.aux);
                    const args = f.callArgsOf(@intCast(i));
                    try std.testing.expectEqual(2, args.len);
                    const lhs: i64 = @bitCast(values[args[0]]);
                    const rhs: i64 = @bitCast(values[args[1]]);
                    break :blk @bitCast(@as(i64, @intCast((@as(i128, lhs) * rhs) >> 64)));
                },
                .ret => {
                    try std.testing.expectEqual(fold(op, x, c).?, values[inst.lhs]);
                    break;
                },
                else => fold(inst.op, values[inst.lhs], values[inst.rhs]) orelse return error.UnexpectedOp,
            };
        }
    }
}

test "fast_math exact quotient and remainder at multiples and word boundaries" {
    const max = std.math.maxInt(u64);
    const min = 1 << 63;
    for ([_]u64{ 2, 3, 4, 5, 7, 8, 9, 10, 15, 16, 31, 100, 1000, 0x7fffffff, 0x80000000, 0xffffffff, 1 << 32, min - 1, min, min + 1, max - 1, max }) |d| {
        const last = max / d * d;
        const edge = (min - 1) / d * d;
        const inputs = [_]u64{ 0, 1, d - 1, d, d +% 1, 0 -% d, 1 -% d, max - d, last - 1, last, last +% 1, edge -% 1, edge, edge + 1, 0 -% edge, 1 -% edge, max - edge, 0x7fffffff, 0x80000000, 0xffffffff, 0xffffffff80000000, min - 1, min, min + 1, max - 1, max };
        try differential(.udiv, d, &inputs);
        try differential(.urem, d, &inputs);
        if (d != max) try differential(.sdiv, d, &inputs);
        if (d < min) try differential(.sdiv, 0 -% d, &inputs);
        if (d >= 3 and d <= 15 and d != 4 and d != 8 and d != 10) try differential(.mul, d, &inputs);
    }
}

test "fast_math exact reciprocal and doubling preserve signed zero and subnormals" {
    const inputs = [_]u64{ 0, 1 << 63, 1, 0x8000000000000001, 0x0010000000000000, 0x3ff0000000000000, 0x7fefffffffffffff, 0x7ff0000000000000 };
    for ([_]u64{ 0x4000000000000000, 0xc010000000000000, 0x0010000000000000, 0x7fe0000000000000 }) |d| try differential(.fdiv, d, &inputs);
    try differential(.fmul, 0x4000000000000000, &inputs);
}

test "fast_math leaves trapping divisors, inexact reciprocals and signaling NaNs alone" {
    const a = std.testing.allocator;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var b = try ssa.SsaBuilder.init(a, "strict", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const zero = try b.constU64(0);
    const quotient = try b.udiv(x, zero);
    const exceptional = try b.sdiv(quotient, try b.constU64(std.math.maxInt(u64)));
    const raw = try b.fmul(exceptional, try b.constU64(0x3ff0000000000000));
    const sum = try b.fadd(raw, zero);
    try b.ret(try b.fdiv(sum, try b.constU64(0x4008000000000000)));
    var f = try b.finish();
    defer f.deinit(a);
    try std.testing.expectEqual(0, try run(a, &f, arena.allocator()));
}

// Convert min/max diamonds and the wrapping absolute-value idiom to a
// select. Only a subtraction may move onto a formerly untaken path. Keep
// that arm so its value still dominates the select after CFG compaction.
pub fn selectDiamonds(f: *ssa.Function) void {
    const blocks = f.blocks.items;
    if (blocks.len < 4) return;
    for (blocks) |block| {
        const end = block.inst_end - 1;
        const br = f.insts.get(end);
        if (br.op != .branch or br.rhs == br.aux or br.rhs == 0 or br.aux == 0) continue;
        const left = blocks[br.rhs];
        const right = blocks[br.aux];
        if (left.preds_len != 1 or right.preds_len != 1) continue;
        const l = left.inst_end - left.inst_start;
        const r = right.inst_end - right.inst_start;
        if (l > 3 or r > 3 or (l == 3 and r == 3)) continue;
        const x = f.insts.get(left.inst_end - 1);
        const y = f.insts.get(right.inst_end - 1);
        if (x.op != .jump or y.op != .jump or x.aux != y.aux or x.aux == 0) continue;
        const join = blocks[x.aux];
        const id = join.inst_start + 1;
        const phi = f.insts.get(id);
        if (phi.op != .phi or phi.rhs != 2 or phi.ty != .u64 or f.insts.items(.op)[id + 1] == .phi) continue;
        const args = f.phiArgsOf(id);
        const yes: usize = @intFromBool(args[0].block != br.rhs);
        if (args[yes].block != br.rhs or args[1 - yes].block != br.aux) continue;
        const a = args[yes].value;
        const b = args[1 - yes].value;
        const cmp = f.insts.get(br.lhs);
        if (cmp.op != .cmp_lt and cmp.op != .cmp_le and cmp.op != .cmp_ult and cmp.op != .cmp_ule) continue;
        if (l == 3 or r == 3) {
            const sub = f.insts.get(if (l == 3) left.inst_start + 1 else right.inst_start + 1);
            if (sub.op != .sub or (constant(f, sub.lhs) orelse continue) != 0) continue;
            if (sub.rhs != (if (l == 3) b else a)) continue;
        } else if (!((a == cmp.lhs and b == cmp.rhs) or (a == cmp.rhs and b == cmp.lhs))) continue;
        f.insts.set(id, .{ .op = .select, .ty = phi.ty, .lhs = br.lhs, .rhs = a, .aux = b });
        const keep = if (r == 3) br.aux else br.rhs;
        f.insts.items(.rhs)[end] = keep;
        f.insts.items(.aux)[end] = keep;
    }
}
