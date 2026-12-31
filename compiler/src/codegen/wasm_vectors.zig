//! Operations on 16 bytes, as the vector instructions that every engine has had since 2023.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const Body = @import("wasm_body.zig").Body;
const code = @import("wasm_op.zig");
const V = ssa.ValueId;
const Op = ssa.VectorOp;

const prefix = 0xfd;
const op = struct {
    const load = 0;
    const store = 11;
    const constant = 12;
    const shuffle = 13;
    const swizzle = 14;
    const splat8 = 15;
    const splat32 = 17;
    const splat64 = 18;
    const splat_double = 20;
    const first8 = 22;
    const lane32 = 27;
    const lane64 = 29;
    const replace64 = 30;
    const @"and" = 78;
    const @"or" = 80;
    const pick = 82;
    const count8 = 98;
    const bitmask8 = 100;
    const narrow16 = 102;
    const max8 = 121;
    const min8 = 119;
    const pairs8 = 125;
    const pairs16 = 127;
    const shl8 = 107;
    const shl16 = 139;
    const shr16 = 141;
    const add8 = 110;
    const add16 = 142;
    const mul16 = 149;
    const add32 = 174;
    const mul32 = 181;
    const low32 = 201;
    const high32 = 202;
    const add64 = 206;
};

pub fn access(b: *Body, kind: enum { load, store }, offset: u32) !void {
    try simd(b, if (kind == .load) op.load else op.store);
    try b.w.byte(0);
    try b.w.uleb(offset);
}

fn simd(b: *Body, number: u32) !void {
    try b.w.byte(prefix);
    try b.w.uleb(number);
}

pub const Comparison = enum(u8) {
    gt8 = 40,
    le8 = 42,
    gt16 = 50,
    le16 = 52,

    pub fn emit(c: Comparison, b: *Body, x: ssa.Inst) !void {
        std.debug.assert(x.op == .v128);
        std.debug.assert(x.ty.isVector());
        try b.get(x.lhs, .u8x16);
        try b.get(x.rhs, .u8x16);
        try simd(b, @backingInt(c));
    }
};

/// In a commutative operation with a repeated byte, return the other operand.
fn other(f: *const ssa.Function, x: ssa.Inst, byte: u8) ?V {
    for ([_]V{ x.lhs, x.rhs }, [_]V{ x.rhs, x.lhs }) |id, value| {
        const v = f.insts.get(id);
        if (v.op != .v128) continue;
        const splat = Op.decode(v.aux) orelse continue;
        const c = f.insts.get(v.lhs);
        if (c.op == .const_u64 and c.ty == .u64 and splat.repeated(c.constVal()) == byte) return value;
    }
    return null;
}

/// An unsigned saturated difference is zero exactly when a <= b.
/// Complementing that mask gives a > b. Keep the subtraction's operand order.
pub fn comparison(f: *const ssa.Function, x: *ssa.Inst) ?Comparison {
    std.debug.assert(x.op == .v128);
    const invert = x.aux == Op.vxor128.encode() or x.aux == Op.xor.encode();
    const eq = if (invert) f.insts.get(other(f, x.*, 0xff) orelse return null) else x.*;
    if (eq.op != .v128) return null;
    const half = eq.aux == Op.veq_u16x8.encode();
    if (!half and eq.aux != Op.veq_u8x16.encode() and eq.aux != Op.eq.encode()) return null;
    const diff = f.insts.get(other(f, eq, 0) orelse return null);
    const sub: Op = if (half) .vqsub_u16x8 else .vqsub_u8x16;
    if (diff.op != .v128 or diff.aux != sub.encode()) return null;
    x.lhs = diff.lhs;
    x.rhs = diff.rhs;
    if (half) return if (invert) .gt16 else .le16;
    return if (invert) .gt8 else .le8;
}

/// The one instruction that does all of it, for two vectors.
fn single(o: Op) ?u32 {
    return switch (o) {
        .eq, .veq_u8x16 => 35,
        .vgt_i8x16 => 39,
        .veq_u16x8 => 45,
        .vgt_i16x8 => 49,
        .veq_u32x4 => 55,
        .vgt_i32x4 => 59,
        .and_, .vand128 => op.@"and",
        .or_, .vor128 => op.@"or",
        .xor, .vxor128 => 81,
        .vadd_u8x16 => op.add8,
        .vqadd_i8x16 => 111,
        .vqadd_u8x16 => 112,
        .vsub_u8x16 => 113,
        .vqsub_i8x16 => 114,
        .vqsub_u8x16 => 115,
        .vadd_u16x8 => op.add16,
        .vqadd_i16x8 => 143,
        .vqadd_u16x8 => 144,
        .vsub_u16x8 => 145,
        .vqsub_i16x8 => 146,
        .vqsub_u16x8 => 147,
        .vmul_u16x8 => op.mul16,
        .vadd_u32x4 => op.add32,
        .vsub_u32x4 => 177,
        .vmul_u32x4 => op.mul32,
        .vadd_u64x2 => op.add64,
        .vsub_u64x2 => 209,
        .vmul_u64x2 => 213,
        .vadd_f32x4 => 228,
        .vsub_f32x4 => 229,
        .vmul_f32x4 => 230,
        .vdiv_f32x4 => 231,
        .vadd_f64x2 => 240,
        .vsub_f64x2 => 241,
        .vmul_f64x2 => 242,
        .vdiv_f64x2 => 243,
        // A number that is too large gives zero, as on ARM.
        .tbl => op.swizzle,
        else => null,
    };
}

/// Which bytes of two vectors, one behind the other, make the result.
fn bytes(o: Op, aux: u32) ?[16]u8 {
    var out: [16]u8 = undefined;
    const Kind = enum { low, high, even, odd };
    const kind: Kind, const width: u8 = switch (o) {
        .vlow_u8x16 => .{ .low, 1 },
        .vlow_u16x8 => .{ .low, 2 },
        .vlow_u32x4 => .{ .low, 4 },
        .vlow_u64x2 => .{ .low, 8 },
        .vhigh_u8x16 => .{ .high, 1 },
        .vhigh_u16x8 => .{ .high, 2 },
        .vhigh_u32x4 => .{ .high, 4 },
        .vhigh_u64x2 => .{ .high, 8 },
        .veven_u8x16 => .{ .even, 1 },
        .veven_u16x8 => .{ .even, 2 },
        .veven_u32x4 => .{ .even, 4 },
        .vodd_u8x16 => .{ .odd, 1 },
        .vodd_u16x8 => .{ .odd, 2 },
        .vodd_u32x4 => .{ .odd, 4 },
        .vwindow => {
            const by = (Op.turn(aux) orelse return null).by;
            for (&out, 0..) |*to, i| to.* = @intCast(i + by);
            return out;
        },
        else => return null,
    };
    for (&out, 0..) |*to, i| {
        const at: u8 = @intCast(i);
        const slot = at / width;
        to.* = at % width + width * switch (kind) {
            .low, .high => slot / 2 + (slot % 2) * (16 / width) + @as(u8, if (kind == .high) 8 / width else 0),
            .even => 2 * slot,
            .odd => 2 * slot + 1,
        };
    }
    return out;
}

const Inputs = struct {
    ids: []const V,
    /// Whether the operands are vectors or the addresses of some.
    from: enum { values, slots },

    fn vector(in: Inputs, b: *Body, k: usize) !void {
        if (k >= in.ids.len) return error.InvalidWasmOperand;
        if (in.from == .values) return b.get(in.ids[k], .u8x16);
        try b.address(in.ids[k]);
        try access(b, .load, 0);
    }

    fn word(in: Inputs, b: *Body, k: usize, t: ssa.IrType) !void {
        if (k >= in.ids.len) return error.InvalidWasmOperand;
        try b.get(in.ids[k], t);
    }
};

pub fn emit(b: *Body, aux: u32, ids: []const V, from: @FieldType(Inputs, "from"), result: ssa.IrType) !void {
    const o = Op.decode(aux) orelse return error.UnsupportedWasmOperation;
    const in: Inputs = .{ .ids = ids, .from = from };
    if (from == .values) {
        if (!o.valued()) return error.UnsupportedWasmOperation;
        if (result.isVector() != o.vectorResult()) return error.WasmTypeMismatch;
        return operation(b, o, aux, in);
    }
    if (ids.len != o.arity()) return error.InvalidWasmOperand;
    if (o == .vstore128) {
        try b.address(ids[1]);
        try in.vector(b, 0);
        return access(b, .store, 0);
    }
    if (!o.vectorResult()) {
        if (result == .void) return error.UnsupportedWasmOperation;
        return operation(b, o, aux, in);
    }
    if (result != .void) return error.WasmTypeMismatch;
    try b.address(ids[ids.len - 1]);
    try operation(b, o, aux, in);
    try access(b, .store, 0);
}

/// Leaves the vector or the word on the stack.
fn operation(b: *Body, o: Op, aux: u32, in: Inputs) !void {
    if (single(o)) |number| {
        try in.vector(b, 0);
        try in.vector(b, 1);
        return simd(b, number);
    }
    if (bytes(o, aux)) |order| {
        try in.vector(b, 0);
        try in.vector(b, 1);
        return shuffle(b, order);
    }
    switch (o) {
        .load, .vload128 => try in.vector(b, 0),
        .splat => {
            try in.word(b, 0, .u32);
            try simd(b, op.splat8);
        },
        .vsplat32 => {
            try in.word(b, 0, .u32);
            try simd(b, op.splat32);
        },
        .vsplat64 => {
            const double = try b.typeOf(in.ids[0]) == .f64;
            try in.word(b, 0, if (double) .f64 else .u64);
            try simd(b, if (double) op.splat_double else op.splat64);
        },
        .viota64 => {
            try in.word(b, 0, .u64);
            try simd(b, op.splat64);
            try constant(b, .{ 0, 1 });
            try simd(b, op.add64);
        },
        .vwords => {
            try in.word(b, 0, .u64);
            try simd(b, op.splat64);
            try in.word(b, 1, .u64);
            try lane(b, op.replace64, 1);
        },
        .vword0, .vword1 => {
            try in.vector(b, 0);
            try lane(b, op.lane64, @intFromBool(o == .vword1));
        },
        .max, .min => {
            try in.vector(b, 0);
            for ([_]u8{ 8, 4, 2, 1 }) |by| {
                try keep(b);
                try kept(b);
                try kept(b);
                try kept(b);
                var order: [16]u8 = undefined;
                for (&order, 0..) |*to, i| to.* = @intCast((i + by) % 16);
                try shuffle(b, order);
                try simd(b, if (o == .max) op.max8 else op.min8);
            }
            try lane(b, op.first8, 0);
            try b.w.byte(code.extend_u);
        },
        .sum, .vsum_u8x16, .vpopcnt128 => {
            try in.vector(b, 0);
            if (o == .vpopcnt128) try simd(b, op.count8);
            try simd(b, op.pairs8);
            try simd(b, op.pairs16);
            try sum(b);
            // At most 16 times 255.
            if (o == .sum) try b.w.slice(&.{ code.i64_const, 0xff, 0x01, code.i64_and });
        },
        .vsum_u32x4 => {
            try in.vector(b, 0);
            try sum(b);
        },
        .vsum_f64x2 => {
            try in.vector(b, 0);
            try keep(b);
            for (0..2) |k| {
                try kept(b);
                try lane(b, op.lane64, @intCast(k));
                try b.w.reinterpret(.u64, .f64);
            }
            try b.w.byte(0xa0); // f64.add
        },
        .vsum_u64x2 => {
            try in.vector(b, 0);
            try halves(b);
        },
        .vcnt128 => {
            try in.vector(b, 0);
            try simd(b, op.count8);
        },
        .vf32_to_f64_lo => {
            try in.vector(b, 0);
            try simd(b, 94); // f64x2.promote_low_f32x4
        },
        .vf32_to_f64_hi => {
            try in.vector(b, 0);
            try in.vector(b, 0);
            try shuffle(b, .{ 8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15 });
            try simd(b, 94); // f64x2.promote_low_f32x4
        },
        .vpaddl_u8x16 => {
            try in.vector(b, 0);
            try simd(b, op.pairs8);
        },
        .vmask_u8x16 => {
            try in.vector(b, 0);
            try simd(b, op.bitmask8);
            try b.w.byte(code.extend_u);
        },
        .rev16 => {
            var order: [16]u8 = undefined;
            for (&order, 0..) |*to, i| to.* = @intCast(i ^ 1);
            try in.vector(b, 0);
            try in.vector(b, 0);
            try shuffle(b, order);
        },
        .pmax, .vpairs_u8x16, .vpairs_u16x8, .vpairs_u32x4 => {
            const even: Op, const odd: Op, const join: u32 = switch (o) {
                .pmax => .{ .veven_u8x16, .vodd_u8x16, op.max8 },
                .vpairs_u8x16 => .{ .veven_u8x16, .vodd_u8x16, op.add8 },
                .vpairs_u16x8 => .{ .veven_u16x8, .vodd_u16x8, op.add16 },
                else => .{ .veven_u32x4, .vodd_u32x4, op.add32 },
            };
            for ([_]Op{ even, odd }) |half| {
                try in.vector(b, 0);
                try in.vector(b, 1);
                try shuffle(b, bytes(half, 0).?);
            }
            try simd(b, join);
        },
        .vmla_u32x4 => {
            try in.vector(b, 0);
            try in.vector(b, 1);
            try simd(b, op.mul32);
            try in.vector(b, 2);
            try simd(b, op.add32);
        },
        .vpick128 => {
            try in.vector(b, 0);
            try in.vector(b, 1);
            try in.vector(b, 2);
            try simd(b, op.pick);
        },
        // The products of the even bytes and of the odd ones, of which only the low half counts.
        .vmul_u8x16 => {
            try in.vector(b, 0);
            try in.vector(b, 1);
            try simd(b, op.mul16);
            try constant(b, @splat(0x00ff_00ff_00ff_00ff));
            try simd(b, op.@"and");
            for (0..2) |k| {
                try in.vector(b, k);
                try turned(b, op.shr16, 8);
            }
            try simd(b, op.mul16);
            try turned(b, op.shl16, 8);
            try simd(b, op.@"or");
        },
        .vshli, .vshri, .vsari, .vroli => {
            const turn = Op.turn(aux) orelse return error.UnsupportedWasmOperation;
            // Each width has its three shifts 32 numbers behind those of the last.
            const left = op.shl8 + 32 * @as(u32, std.math.log2_int(u8, turn.width / 8));
            try in.vector(b, 0);
            switch (o) {
                .vshli => try turned(b, left, turn.by),
                .vshri => try turned(b, left + 2, turn.by),
                .vsari => try turned(b, left + 1, turn.by),
                else => {
                    try turned(b, left, turn.by);
                    try in.vector(b, 0);
                    try turned(b, left + 2, turn.width - turn.by);
                    try simd(b, op.@"or");
                },
            }
        },
        // Each word of 16 bits to the right, and then its low byte.
        .shrn => {
            if (b.f.insts.items(.op)[in.ids[1]] != .const_u64) return error.UnsupportedWasmOperation;
            const by = b.f.constValueAt(in.ids[1]);
            if (by == 0 or by > 8) return error.UnsupportedWasmOperation;
            try in.vector(b, 0);
            try turned(b, op.shr16, @intCast(by));
            try constant(b, @splat(0x00ff_00ff_00ff_00ff));
            try simd(b, op.@"and");
            try keep(b);
            try kept(b);
            try kept(b);
            try simd(b, op.narrow16);
            try lane(b, op.lane64, 0);
        },
        .vshuf_u32x4 => {
            if (b.f.insts.items(.op)[in.ids[1]] != .const_u64) return error.UnsupportedWasmOperation;
            const imm8 = std.math.cast(u8, b.f.constValueAt(in.ids[1])) orelse return error.UnsupportedWasmOperation;
            try in.vector(b, 0);
            try in.vector(b, 0);
            var mask: [16]u8 = undefined;
            for (0..4) |lane_i| {
                const src_lane: u8 = (imm8 >> @intCast(2 * lane_i)) & 3;
                for (0..4) |byte| mask[4 * lane_i + byte] = 4 * src_lane + @as(u8, @intCast(byte));
            }
            try shuffle(b, mask);
        },
        // A product and a sum with one rounding are in no engine without a flag, a shift for each lane by its own
        // number is only on ARM, and code for that processor has no meaning here.
        else => return error.UnsupportedWasmOperation,
    }
}

fn keep(b: *Body) !void {
    try b.setLocal(b.vector);
}

fn kept(b: *Body) !void {
    try b.getLocal(b.vector);
}

fn lane(b: *Body, number: u32, index: u8) !void {
    try simd(b, number);
    try b.w.byte(index);
}

fn turned(b: *Body, number: u32, by: u8) !void {
    try b.w.byte(code.i32_const);
    try b.w.sleb(by);
    try simd(b, number);
}

fn shuffle(b: *Body, order: [16]u8) !void {
    try simd(b, op.shuffle);
    try b.w.slice(&order);
}

fn constant(b: *Body, words: [2]u64) !void {
    try simd(b, op.constant);
    for (words) |word| {
        var text: [8]u8 = undefined;
        std.mem.writeInt(u64, &text, word, .little);
        try b.w.slice(&text);
    }
}

/// The four lanes of 32 bits as one word. The sum may need two bits more.
fn sum(b: *Body) !void {
    try keep(b);
    try kept(b);
    try simd(b, op.low32);
    try kept(b);
    try simd(b, op.high32);
    try simd(b, op.add64);
    try halves(b);
}

fn halves(b: *Body) !void {
    try keep(b);
    for (0..2) |k| {
        try kept(b);
        try lane(b, op.lane64, @intCast(k));
    }
    try b.w.byte(code.i64_add);
}
