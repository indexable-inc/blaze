//! The complete population-count identity shared by scalar and vector selection.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Function = ssa.Function;
const math = std.math;
const Pattern = @This();

f: *const Function,
ops: []const ssa.Op,
l: []const u32,
r: []const u32,

pub fn lit(p: Pattern, v: u32, k: u64) bool {
    return p.ops[v] == .const_u64 and p.f.constValueAt(v) == k;
}

pub fn with(p: Pattern, v: u32, tag: ssa.Op, k: u64) ?u32 {
    if (p.ops[v] != tag or p.f.insts.items(.ty)[v] != .u64) return null;
    if (p.lit(p.r[v], k)) return p.l[v];
    if (tag.isCommutative() and p.lit(p.l[v], k)) return p.r[v];
    return null;
}

fn isWordOp(p: Pattern, v: u32, tag: ssa.Op) bool {
    return p.ops[v] == tag and p.f.insts.items(.ty)[v] == .u64;
}

pub fn narrow(p: Pattern, comptime Word: type, v: u32) ?u32 {
    return if (Word == u64) v else p.with(v, .bit_and, math.maxInt(Word));
}

pub fn source(p: Pattern, i: u32, comptime Word: type) ?u32 {
    return p.sourceShifted(i, Word, 0);
}

pub fn sourceShifted(p: Pattern, i: u32, comptime Word: type, extra_shift: u6) ?u32 {
    const ones = math.maxInt(Word);
    const shift = @as(u64, @bitSizeOf(Word) - 8) + extra_shift;
    if (shift >= @bitSizeOf(Word)) return null;
    // The multiply accumulates byte totals modulo the word width. Without
    // truncation, shifting the full product would leave extra high bits.
    const product = p.narrow(Word, p.with(i, .lsr, shift) orelse return null) orelse return null;
    const bytes = p.with(product, .mul, 0x0101010101010101 & ones) orelse return null;
    // `& 0x0f0f0f0f`, `pairs <= 0x66666666`, and `sub` (whose upper bits are masked out by `0x55555555`
    // and `0x33333333` bits 30..31 = 0) depend strictly on bits 0..31 even after `wanted_bits` elides `& 0xffffffff`.
    const sum_raw = p.with(bytes, .bit_and, 0x0f0f0f0f0f0f0f0f & ones) orelse return null;
    const sum = p.narrow(Word, sum_raw) orelse sum_raw;
    if (!p.isWordOp(sum, .add)) return null;
    const groups = @min(p.l[sum], p.r[sum]);
    if (p.with(@max(p.l[sum], p.r[sum]), .lsr, 4) != groups) return null;
    const pairs = p.narrow(Word, groups) orelse groups;
    if (!p.isWordOp(pairs, .add)) return null;
    const a = p.with(p.l[pairs], .bit_and, 0x3333333333333333 & ones) orelse return null;
    const b = p.with(p.r[pairs], .bit_and, 0x3333333333333333 & ones) orelse return null;
    const dif = @min(a, b);
    if (p.with(@max(a, b), .lsr, 2) != dif) return null;
    const sub = p.narrow(Word, dif) orelse dif;
    if (!p.isWordOp(sub, .sub)) return null;
    const x = p.l[sub];
    const half_bits = p.with(p.r[sub], .bit_and, 0x5555555555555555 & ones) orelse return null;
    if (p.with(half_bits, .lsr, 1) != x) return null;
    return x;
}

pub fn knownZeroUpper16(p: Pattern, v: u32) bool {
    if (v >= p.ops.len) return false;
    const ty = p.f.insts.items(.ty)[v];
    return switch (p.ops[v]) {
        .load8, .load16 => ty == .u64,
        .const_u64 => p.f.constValueAt(v) <= math.maxInt(u16),
        .bit_and => ty == .u64 and ((p.ops[p.l[v]] == .const_u64 and p.f.constValueAt(p.l[v]) <= math.maxInt(u16)) or
            (p.ops[p.r[v]] == .const_u64 and p.f.constValueAt(p.r[v]) <= math.maxInt(u16))),
        .lsr => ty == .u64 and p.ops[p.r[v]] == .const_u64 and (p.f.constValueAt(p.r[v]) & 63) >= 48,
        else => p.ops[v].isCompare(),
    };
}

fn knownZeroUpper32(p: Pattern, v: u32) bool {
    const ty = p.f.insts.items(.ty)[v];
    return switch (p.ops[v]) {
        .load8, .load16, .load32 => true,
        .const_u64 => p.f.constValueAt(v) <= math.maxInt(u32),
        .bit_and => ty == .u64 and ((p.ops[p.l[v]] == .const_u64 and p.f.constValueAt(p.l[v]) <= math.maxInt(u32)) or
            (p.ops[p.r[v]] == .const_u64 and p.f.constValueAt(p.r[v]) <= math.maxInt(u32))),
        .lsr => ty == .u64 and p.ops[p.r[v]] == .const_u64 and (p.f.constValueAt(p.r[v]) & 63) >= 32,
        else => p.ops[v].isCompare(),
    };
}

// After the highest one is smeared through the word, the complement
// has exactly the leading zeros set. Every stage must use its own input twice.
fn leading(p: Pattern, comptime Word: type, inverse: u32) ?u32 {
    const ones = math.maxInt(Word);
    var v = p.with(inverse, .bit_xor, ones) orelse
        (if (Word == u32) p.with(inverse, .bit_xor, math.maxInt(u64)) else null) orelse
        return null;
    var shift: u64 = @bitSizeOf(Word) / 2;
    while (shift != 0) : (shift >>= 1) {
        if (!p.isWordOp(v, .bit_or)) return null;
        const a = p.l[v];
        const b = p.r[v];
        const x: u32, const base: u32 = if (p.with(b, .lsr, shift)) |s|
            .{ a, s }
        else if (p.with(a, .lsr, shift)) |s|
            .{ b, s }
        else
            return null;
        if (base != x) {
            // `(base | c) >> shift == base >> shift` when `c >> shift == 0`.
            if (!p.isWordOp(x, .bit_or)) return null;
            const other = if (p.l[x] == base) p.r[x] else if (p.r[x] == base) p.l[x] else return null;
            if (p.ops[other] != .const_u64 or (p.f.constValueAt(other) >> @intCast(shift)) != 0) return null;
        }
        v = x;
    }
    // Without the input mask or a zero-upper-32 proof, upper bits can enter the low word during smearing.
    if (Word == u32) {
        return p.with(v, .bit_and, ones) orelse if (p.knownZeroUpper32(v)) v else null;
    }
    return v;
}

/// The number of bits of `src` that are one, or before the first or after the last one. Without `wide`, of its low
/// word.
pub const Count = struct { kind: enum { ones, leading, trailing }, wide: bool, src: u32 };

/// The count that `i` is, as `rust/mono/bits.zig` and most programs write it.
pub fn count(p: Pattern, i: u32) ?Count {
    return p.countShifted(i, 0);
}

/// Same as `count`, allowing an extra right-shift folded into the final `lsr` (e.g. `ctz(x) >> 2` -> `>> 58`).
pub fn countShifted(p: Pattern, i: u32, extra_shift: u6) ?Count {
    return p.countOfShifted(i, u64, extra_shift) orelse p.countOfShifted(i, u32, extra_shift);
}

fn countOfShifted(p: Pattern, i: u32, comptime Word: type, extra_shift: u6) ?Count {
    const ones = math.maxInt(Word);
    const x = p.sourceShifted(i, Word, extra_shift) orelse return null;
    if (leading(p, Word, x)) |src| return .{ .kind = .leading, .wide = Word == u64, .src = src };
    if (p.isWordOp(x, .bit_and)) {
        for ([_]u32{ p.l[x], p.r[x] }, [_]u32{ p.r[x], p.l[x] }) |inv, diff| {
            const v = p.with(inv, .bit_xor, ones) orelse
                (if (Word == u32) p.with(inv, .bit_xor, math.maxInt(u64)) else null) orelse
                continue;
            const dec = p.narrow(Word, diff) orelse diff;
            if (p.with(dec, .sub, 1) == v or
                p.with(dec, .add, ones) == v or
                (Word == u32 and p.with(dec, .add, math.maxInt(u64)) == v))
            {
                return .{ .kind = .trailing, .wide = Word == u64, .src = p.with(v, .bit_and, ones) orelse v };
            }
        }
    }
    return .{ .kind = .ones, .wide = Word == u64, .src = p.with(x, .bit_and, ones) orelse x };
}

/// How many zeros are below the lowest one of a word, 64 if there is none, in the words that `count` knows. `e` has
/// `binary` and `immediate` of `rewrite.zig`.
pub fn trailing(e: anytype, x: u32) !u32 {
    return population(
        e,
        try e.binary(.bit_and, try e.immediate(.bit_xor, x, math.maxInt(u64)), try e.immediate(.sub, x, 1)),
    );
}

/// The zeros above the highest one.
pub fn highest(e: anytype, x: u32) !u32 {
    var v = x;
    for (0..6) |k| v = try e.binary(.bit_or, v, try e.immediate(.lsr, v, @as(u64, 1) << @intCast(k)));
    return population(e, try e.immediate(.bit_xor, v, math.maxInt(u64)));
}

fn population(e: anytype, below: u32) !u32 {
    const pairs = try e.binary(
        .sub,
        below,
        try e.immediate(.bit_and, try e.immediate(.lsr, below, 1), 0x5555_5555_5555_5555),
    );
    const fours = 0x3333_3333_3333_3333;
    const nibbles = try e.binary(
        .add,
        try e.immediate(.bit_and, pairs, fours),
        try e.immediate(.bit_and, try e.immediate(.lsr, pairs, 2), fours),
    );
    const bytes = try e.immediate(
        .bit_and,
        try e.binary(.add, nibbles, try e.immediate(.lsr, nibbles, 4)),
        0x0f0f_0f0f_0f0f_0f0f,
    );
    return e.immediate(.lsr, try e.immediate(.mul, bytes, 0x0101_0101_0101_0101), 56);
}

pub fn init(f: *const Function) Pattern {
    return .{ .f = f, .ops = f.insts.items(.op), .l = f.insts.items(.lhs), .r = f.insts.items(.rhs) };
}

fn swapMask(comptime Word: type, s: u6) u64 {
    return switch (s) {
        1 => 0x5555_5555_5555_5555 & math.maxInt(Word),
        2 => 0x3333_3333_3333_3333 & math.maxInt(Word),
        4 => 0x0f0f_0f0f_0f0f_0f0f & math.maxInt(Word),
        8 => 0x00ff_00ff_00ff_00ff & math.maxInt(Word),
        16 => 0x0000_ffff_0000_ffff & math.maxInt(Word),
        32 => 0x0000_0000_ffff_ffff,
        else => unreachable,
    };
}

const StageNodes = struct {
    ids: *[64]u32,
    len: u8 = 0,

    fn add(self: *StageNodes, id: u32) void {
        std.debug.assert(self.len < self.ids.len);
        self.ids[self.len] = id;
        self.len += 1;
    }
};

/// True when `masked` is `bit_and(plain, M)` where `M` preserves every bit of `kept_mask`
/// (and clears bits above `Word` whenever the arm itself did not apply a mask).
fn maskedSource(
    p: Pattern,
    masked: u32,
    plain: u32,
    kept_mask: u64,
    arm_masked: bool,
    comptime Word: type,
) bool {
    if (!p.isWordOp(masked, .bit_and)) return false;
    const other = if (p.l[masked] == plain) p.r[masked] else if (p.r[masked] == plain) p.l[masked] else return false;
    if (p.ops[other] != .const_u64) return false;
    const m = p.f.constValueAt(other);
    return (m & kept_mask) == kept_mask and (arm_masked or m <= math.maxInt(Word));
}

fn unswapStage(p: Pattern, comptime Word: type, v: u32, s: u6, nodes: ?*StageNodes) ?u32 {
    const outer_narrow = if (Word != u64) p.narrow(Word, v) else null;
    const outer_masked = Word == u64 or outer_narrow != null;
    const join = outer_narrow orelse v;
    if (!p.isWordOp(join, .bit_or)) return null;
    const mask = swapMask(Word, s);
    const shifted_mask = mask << s;
    const half = s == @bitSizeOf(Word) / 2;
    for ([_]u32{ p.l[join], p.r[join] }, [_]u32{ p.r[join], p.l[join] }) |down_raw, up_raw| {
        const down_narrow = if (Word != u64) p.narrow(Word, down_raw) else null;
        const down_0 = down_narrow orelse down_raw;
        var down_inner: u32 = ssa.NONE;
        var down_masked = true;
        const src_d: u32 = blk: {
            if (p.with(down_0, .bit_and, mask)) |shifted| {
                if (p.with(shifted, .lsr, s)) |x| {
                    down_inner = shifted;
                    break :blk x;
                }
            }
            if (p.with(down_0, .lsr, s)) |inner| {
                if (p.with(inner, .bit_and, shifted_mask)) |x| {
                    down_inner = inner;
                    break :blk x;
                }
                // Half-width stage on u32/u64 reads the prior stage whose upper bits are zero;
                // on u16 this is the only stage, so require a zero-upper-16 proof.
                if (half and (Word != u16 or p.knownZeroUpper16(inner))) {
                    down_masked = false;
                    break :blk inner;
                }
            }
            continue;
        };
        const up_narrow = if (Word != u64) p.narrow(Word, up_raw) else null;
        const up_0 = up_narrow orelse up_raw;
        const up_masked = outer_masked or up_narrow != null;
        var up_inner: u32 = ssa.NONE;
        var up_has_mask = true;
        const src_u: u32 = blk: {
            if (p.with(up_0, .shl, s)) |inner| {
                if (p.with(inner, .bit_and, mask)) |x| {
                    up_inner = inner;
                    break :blk x;
                }
                if (half and up_masked) {
                    up_has_mask = false;
                    break :blk inner;
                }
            }
            if (p.with(up_0, .bit_and, shifted_mask)) |shifted| {
                if (p.with(shifted, .shl, s)) |x| {
                    up_inner = shifted;
                    break :blk x;
                }
            }
            continue;
        };
        const d_norm = p.narrow(Word, src_d) orelse src_d;
        const u_norm = p.narrow(Word, src_u) orelse src_u;
        const res: u32 = if (src_d == src_u or d_norm == u_norm)
            d_norm
        else if (p.maskedSource(src_d, u_norm, mask, down_masked, Word))
            src_d
        else if (p.maskedSource(src_u, d_norm, shifted_mask, up_has_mask and down_masked, Word))
            src_u
        else
            continue;
        if (nodes) |n| {
            if (v != join) n.add(v);
            n.add(join);
            if (down_raw != down_0) n.add(down_raw);
            n.add(down_0);
            if (down_inner != ssa.NONE) n.add(down_inner);
            if (up_raw != up_0) n.add(up_raw);
            n.add(up_0);
            if (up_inner != ssa.NONE) n.add(up_inner);
        }
        return res;
    }
    return null;
}

/// Recognizes the full log2(width) bit-reversal swap network for u32 or u64.
pub fn reverseBits(p: Pattern, i: u32, comptime Word: type) ?u32 {
    return p.reversed(i, Word, @bitSizeOf(Word) / 2, 1);
}

/// The same down to whole bytes: `swap_bytes`, and so `from_be_bytes`. The result has no bit above the word.
pub fn reverseBytes(p: Pattern, i: u32, comptime Word: type) ?u32 {
    const from = p.reversed(i, Word, @bitSizeOf(Word) / 2, 8) orelse return null;
    return if (@import("../passes.zig").runs(.byte_order)) from else null;
}

/// Groups of `half` bits change places, then the halves of each group, down to groups of `last` bits.
pub fn reversed(p: Pattern, i: u32, comptime Word: type, half: u6, last: u6) ?u32 {
    var v = i;
    var s = half;
    while (true) {
        v = unswapStage(p, Word, v, s, null) orelse return null;
        if (s == last) return v;
        s >>= 1;
    }
}

pub const SwapMatch = struct { src: u32, nodes: []const u32 };

/// Collects every internal instruction of a matched swap network (excluding the source value) into `out`.
pub fn collectSwap(p: Pattern, i: u32, comptime Word: type, half: u6, last: u6, out: *[64]u32) ?SwapMatch {
    var nodes: StageNodes = .{ .ids = out };
    var v = i;
    var s = half;
    while (true) {
        v = unswapStage(p, Word, v, s, &nodes) orelse return null;
        if (s == last) return .{ .src = v, .nodes = out[0..nodes.len] };
        s >>= 1;
    }
}

/// Marks what only a replaced value needed as `.dead`. `uses` counts the uses that are left.
/// Keep shared intermediates and leave last-use fusion proofs intact.
pub fn prune(scratch: std.mem.Allocator, f: *const Function, kinds: anytype, uses: []const u32) !void {
    if (kinds.len == 0) return;
    const counts = try scratch.dupe(u32, uses);
    markDead(f, kinds, counts);
}

pub fn markDead(f: *const Function, kinds: anytype, counts: []u32) void {
    var i = counts.len;
    while (i > 0) {
        i -= 1;
        if (counts[i] != 0) continue;
        switch (f.insts.items(.op)[i]) {
            .add, .sub, .bit_xor, .bit_and, .bit_or, .mul, .lsr, .shl, .ror, .ror32, .cmp_lt, .cmp_le => {
                counts[f.insts.items(.lhs)[i]] -= 1;
                counts[f.insts.items(.rhs)[i]] -= 1;
                kinds[i] = .dead;
            },
            .const_u64 => kinds[i] = .dead,
            else => {},
        }
    }
}

test "bit_count recognizes u32 popcnt, ctz, and clz when intermediate 32-bit masks are elided" {
    const t = std.testing;
    const a = t.allocator;
    const Builder = ssa.SsaBuilder;
    const buildSwar = struct {
        fn ones32(b: *Builder, x: u32, mask_product: bool) !u32 {
            const sub = try b.sub(x, try b.bitAnd(try b.lsr(x, try b.constU64(1)), try b.constU64(0x5555_5555)));
            const pairs = try b.add(
                try b.bitAnd(sub, try b.constU64(0x3333_3333)),
                try b.bitAnd(try b.lsr(sub, try b.constU64(2)), try b.constU64(0x3333_3333)),
            );
            const sum = try b.bitAnd(
                try b.add(pairs, try b.lsr(pairs, try b.constU64(4))),
                try b.constU64(0x0f0f_0f0f),
            );
            var prod = try b.mul(sum, try b.constU64(0x0101_0101));
            if (mask_product) prod = try b.bitAnd(prod, try b.constU64(0xffff_ffff));
            return b.lsr(prod, try b.constU64(24));
        }
    }.ones32;

    // 1. u16::trailing_zeros form (`(p & 0xffff) | 0x10000`, 64-bit `~s & (s - 1)`, no intermediate u32 masks).
    {
        var b = try Builder.init(a, "ctz16", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const stopped = try b.bitOr(try b.bitAnd(p, try b.constU64(0xffff)), try b.constU64(0x10000));
        const low_ones = try b.bitAnd(
            try b.bitXor(stopped, try b.constU64(math.maxInt(u64))),
            try b.sub(stopped, try b.constU64(1)),
        );
        const res = try buildSwar(&b, low_ones, true);
        try b.ret(res);
        var f = try b.finish();
        defer f.deinit(a);
        const res_id = f.insts.items(.lhs)[f.insts.len - 1];
        const c = init(&f).count(res_id) orelse return error.TestUnexpectedResult;
        try t.expectEqual(.trailing, c.kind);
        try t.expect(!c.wide);
        try t.expectEqual(.bit_or, f.insts.items(.op)[c.src]);
    }

    // 2. Elided-narrow u32::count_ones matches; missing product mask is refused.
    for ([_]bool{ true, false }) |mask_product| {
        var b = try Builder.init(a, "ones32", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const res = try buildSwar(&b, p, mask_product);
        try b.ret(res);
        var f = try b.finish();
        defer f.deinit(a);
        const res_id = f.insts.items(.lhs)[f.insts.len - 1];
        const got = init(&f).count(res_id);
        if (mask_product) {
            const c = got orelse return error.TestUnexpectedResult;
            try t.expectEqual(.ones, c.kind);
            try t.expect(!c.wide);
            try t.expectEqual(.param, f.insts.items(.op)[c.src]);
        } else {
            try t.expectEqual(@as(?Count, null), got);
        }
    }

    // 3. u32::leading_zeros with known-zero-upper-32 input matches; unmasked 64-bit param is refused.
    for ([_]bool{ true, false }) |masked_in| {
        var b = try Builder.init(a, "clz32", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const src = if (masked_in) try b.bitAnd(p, try b.constU64(0xffff)) else p;
        var v = src;
        for ([_]u64{ 1, 2, 4, 8, 16 }) |by| v = try b.bitOr(v, try b.lsr(v, try b.constU64(by)));
        const inv = try b.bitXor(v, try b.constU64(math.maxInt(u64)));
        const res = try buildSwar(&b, inv, true);
        try b.ret(res);
        var f = try b.finish();
        defer f.deinit(a);
        const res_id = f.insts.items(.lhs)[f.insts.len - 1];
        const c = init(&f).count(res_id) orelse return error.TestUnexpectedResult;
        if (masked_in) {
            try t.expectEqual(.leading, c.kind);
            try t.expect(!c.wide);
            try t.expectEqual(.bit_and, f.insts.items(.op)[c.src]);
        } else {
            // Without a zero-upper-32 proof, smearing can pull bit 32+ into the low word, so do not match `.leading`.
            try t.expectEqual(.ones, c.kind);
        }
    }

    // 4. Negative controls: shift-by-64 wraps to shift-by-0 (not zero-upper-32); `.u16` intermediate is refused.
    {
        var b = try Builder.init(a, "clz_wrap64", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = try b.lsr(try b.param(0), try b.constU64(64));
        var v = src;
        for ([_]u64{ 1, 2, 4, 8, 16 }) |by| v = try b.bitOr(v, try b.lsr(v, try b.constU64(by)));
        const inv = try b.bitXor(v, try b.constU64(math.maxInt(u64)));
        const res = try buildSwar(&b, inv, true);
        try b.ret(res);
        var f = try b.finish();
        defer f.deinit(a);
        const res_id = f.insts.items(.lhs)[f.insts.len - 1];
        const c = init(&f).count(res_id) orelse return error.TestUnexpectedResult;
        try t.expectEqual(.ones, c.kind);
    }
    {
        var b = try Builder.init(a, "ones_u16_mid", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const half_bits = try b.bitAnd(try b.lsr(p, try b.constU64(1)), try b.constU64(0x5555_5555));
        const sub_u16 = try b.binop(.sub, .u16, p, half_bits);
        const pairs = try b.add(
            try b.bitAnd(sub_u16, try b.constU64(0x3333_3333)),
            try b.bitAnd(try b.lsr(sub_u16, try b.constU64(2)), try b.constU64(0x3333_3333)),
        );
        const sum = try b.bitAnd(
            try b.add(pairs, try b.lsr(pairs, try b.constU64(4))),
            try b.constU64(0x0f0f_0f0f),
        );
        const prod = try b.bitAnd(try b.mul(sum, try b.constU64(0x0101_0101)), try b.constU64(0xffff_ffff));
        const res = try b.lsr(prod, try b.constU64(24));
        try b.ret(res);
        var f = try b.finish();
        defer f.deinit(a);
        const res_id = f.insts.items(.lhs)[f.insts.len - 1];
        try t.expectEqual(@as(?Count, null), init(&f).count(res_id));
    }
    // 5. Negative controls for leading(): narrow `.u16` base!=x bit_or and `.u16`-typed load64 must fall back to `.ones`.
    {
        var b = try Builder.init(a, "clz_narrow_or", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const base = try b.bitAnd(try b.param(0), try b.constU64(0xffff_ffff));
        const x_u16 = try b.binop(.bit_or, .u16, base, try b.constU64(1));
        var v = try b.bitOr(x_u16, try b.lsr(base, try b.constU64(1)));
        for ([_]u64{ 2, 4, 8, 16 }) |by| v = try b.bitOr(v, try b.lsr(v, try b.constU64(by)));
        const inv = try b.bitXor(v, try b.constU64(math.maxInt(u64)));
        const res = try buildSwar(&b, inv, true);
        try b.ret(res);
        var f = try b.finish();
        defer f.deinit(a);
        const res_id = f.insts.items(.lhs)[f.insts.len - 1];
        const c = init(&f).count(res_id) orelse return error.TestUnexpectedResult;
        try t.expectEqual(.ones, c.kind);
    }
    {
        var b = try Builder.init(a, "clz_u16_load64", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = try b.load64(try b.param(0), 0);
        var v = src;
        for ([_]u64{ 1, 2, 4, 8, 16 }) |by| v = try b.bitOr(v, try b.lsr(v, try b.constU64(by)));
        const inv = try b.bitXor(v, try b.constU64(math.maxInt(u64)));
        const res = try buildSwar(&b, inv, true);
        try b.ret(res);
        var f = try b.finish();
        defer f.deinit(a);
        for (f.insts.items(.op), f.insts.items(.ty)) |op, *ty| {
            if (op == .load64) ty.* = .u16;
        }
        const res_id = f.insts.items(.lhs)[f.insts.len - 1];
        const c = init(&f).count(res_id) orelse return error.TestUnexpectedResult;
        try t.expectEqual(.ones, c.kind);
    }
}

test "bit_count recognizes u16/u32/u64 reverseBytes, masked inputs, and rejects unsafe u16 forms" {
    const t = std.testing;
    const a = t.allocator;
    const Builder = ssa.SsaBuilder;

    // 1. u16 byte-swap from load16 with elided `& 0xff` on the shifted-down arm.
    {
        var b = try Builder.init(a, "swap16_load", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const w = try b.load16(try b.param(0), 0);
        const res = try b.bitOr(
            try b.lsr(w, try b.constU64(8)),
            try b.shl(try b.bitAnd(w, try b.constU64(0xff)), try b.constU64(8)),
        );
        try b.ret(res);
        var f = try b.finish();
        defer f.deinit(a);
        const res_id = f.insts.items(.lhs)[f.insts.len - 1];
        const src = init(&f).reverseBytes(res_id, u16) orelse return error.TestUnexpectedResult;
        try t.expectEqual(.load16, f.insts.items(.op)[src]);
        try t.expect(init(&f).knownZeroUpper16(src));
    }

    // 2. u16 byte-swap from arbitrary u64 param with `x & 0xffff` on the right-shifted arm.
    {
        var b = try Builder.init(a, "swap16_param", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const down = try b.lsr(try b.bitAnd(p, try b.constU64(0xffff)), try b.constU64(8));
        const up = try b.shl(try b.bitAnd(p, try b.constU64(0xff)), try b.constU64(8));
        try b.ret(try b.bitOr(down, up));
        var f = try b.finish();
        defer f.deinit(a);
        const res_id = f.insts.items(.lhs)[f.insts.len - 1];
        const src = init(&f).reverseBytes(res_id, u16) orelse return error.TestUnexpectedResult;
        try t.expectEqual(.param, f.insts.items(.op)[src]);
        try t.expect(!init(&f).knownZeroUpper16(src));
    }

    // 3. Masked input `(x & 0x00ff_ffff).swap_bytes()` where scalar folded `((x & 0x00ff_ffff) & 0x00ff_00ff)`.
    {
        var b = try Builder.init(a, "swap32_masked24", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const m24 = try b.bitAnd(p, try b.constU64(0x00ff_ffff));
        const s1 = try b.bitOr(
            try b.bitAnd(try b.lsr(m24, try b.constU64(8)), try b.constU64(0x00ff_00ff)),
            try b.shl(try b.bitAnd(p, try b.constU64(0x00ff_00ff)), try b.constU64(8)),
        );
        const s2 = try b.bitOr(
            try b.lsr(s1, try b.constU64(16)),
            try b.shl(try b.bitAnd(s1, try b.constU64(0xffff)), try b.constU64(16)),
        );
        try b.ret(s2);
        var f = try b.finish();
        defer f.deinit(a);
        const res_id = f.insts.items(.lhs)[f.insts.len - 1];
        const src = init(&f).reverseBytes(res_id, u32) orelse return error.TestUnexpectedResult;
        try t.expectEqual(.bit_and, f.insts.items(.op)[src]);
        var buf: [64]u32 = undefined;
        const matched = init(&f).collectSwap(res_id, u32, 16, 8, &buf) orelse return error.TestUnexpectedResult;
        try t.expectEqual(src, matched.src);
        try t.expect(matched.nodes.len >= 6);
        try t.expectEqual(@as(?usize, null), std.mem.findScalar(u32, matched.nodes, src));
    }

    // 4. Negative controls: unmasked param >> 8 leaks upper bits; unmasked load16 << 8 leaks bits 16..23;
    //    partial mask `0x00ff_fffe` does not preserve `0x00ff_00ff`.
    {
        var b = try Builder.init(a, "neg_u16_hi", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const res = try b.bitOr(
            try b.lsr(p, try b.constU64(8)),
            try b.shl(try b.bitAnd(p, try b.constU64(0xff)), try b.constU64(8)),
        );
        try b.ret(res);
        var f = try b.finish();
        defer f.deinit(a);
        try t.expectEqual(@as(?u32, null), init(&f).reverseBytes(f.insts.items(.lhs)[f.insts.len - 1], u16));
    }
    {
        var b = try Builder.init(a, "neg_u16_up", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const w = try b.load16(try b.param(0), 0);
        const res = try b.bitOr(try b.lsr(w, try b.constU64(8)), try b.shl(w, try b.constU64(8)));
        try b.ret(res);
        var f = try b.finish();
        defer f.deinit(a);
        try t.expectEqual(@as(?u32, null), init(&f).reverseBytes(f.insts.items(.lhs)[f.insts.len - 1], u16));
    }
    {
        var b = try Builder.init(a, "neg_masked_mismatch", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const bad = try b.bitAnd(p, try b.constU64(0x00ff_fffe));
        const s1 = try b.bitOr(
            try b.bitAnd(try b.lsr(bad, try b.constU64(8)), try b.constU64(0x00ff_00ff)),
            try b.shl(try b.bitAnd(p, try b.constU64(0x00ff_00ff)), try b.constU64(8)),
        );
        const s2 = try b.bitOr(
            try b.lsr(s1, try b.constU64(16)),
            try b.shl(try b.bitAnd(s1, try b.constU64(0xffff)), try b.constU64(16)),
        );
        try b.ret(s2);
        var f = try b.finish();
        defer f.deinit(a);
        try t.expectEqual(@as(?u32, null), init(&f).reverseBytes(f.insts.items(.lhs)[f.insts.len - 1], u32));
    }
}
