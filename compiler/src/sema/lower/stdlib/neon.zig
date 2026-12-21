const root = @import("../../lower.zig");
const std = root.std;
const resolve = root.resolve;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;

pub fn neonMax(self: *FnLowerer, x: ValueId, y: ValueId) !ValueId {
    return self.b.select(.u64, try self.b.cmp(.cmp_ult, x, y), y, x);
}

pub fn neonVector(self: *FnLowerer, suffix: []const u8, wide: bool) !TypeId {
    for (resolve.neon_lanes) |lane| {
        if (!std.mem.eql(u8, lane, suffix)) continue;
        const bits = try std.fmt.parseInt(u32, lane[1..], 10);
        const width: u32 = if (wide) 128 else 64;
        var buf: [16]u8 = undefined;
        const name = try std.fmt.bufPrint(&buf, "{s}int{s}x{d}_t", .{ if (lane[0] == 'u') "u" else "", lane[1..], width / bits });
        return try self.tctx.neonType(self.gpa, self.ws, name) orelse error.UnsupportedConstruct;
    }
    return error.UnsupportedConstruct;
}

pub fn lowerNeonFamily(self: *FnLowerer, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const split = std.mem.indexOfScalar(u8, name, '_') orelse return null;
    const stem = name[0..split];
    const suffix = name[split + 1 ..];
    const wide = std.mem.endsWith(u8, stem, "q");
    if (std.mem.eql(u8, stem, "vreinterpret") or std.mem.eql(u8, stem, "vreinterpretq")) {
        if (args.len != 1) return error.UnsupportedConstruct;
        const sep = std.mem.indexOfScalar(u8, suffix, '_') orelse return error.UnsupportedConstruct;
        const dst = try self.neonVector(suffix[0..sep], wide);
        const source_ty = try self.neonVector(suffix[sep + 1 ..], wide);
        const input = try self.lowerExprWithHint(args[0], source_ty);
        if (input.kind != .agg_ptr or self.tctx.layoutOf(input.ty).size != self.tctx.layoutOf(dst).size) return error.UnsupportedConstruct;
        return .{ .kind = .agg_ptr, .ty = dst, .val = input.val };
    }
    const combine = std.mem.eql(u8, stem, "vcombine");
    if (!combine and !std.mem.eql(u8, stem, "vdup") and !std.mem.eql(u8, stem, "vdupq")) return null;
    if (args.len != @as(usize, if (combine) 2 else 1)) return error.UnsupportedConstruct;
    if (!combine and !std.mem.startsWith(u8, suffix, "n_")) return error.UnsupportedConstruct;
    const ty = try self.neonVector(if (combine) suffix else suffix[2..], wide or combine);
    const layout = self.tctx.layoutOf(ty);
    const out = try self.emitEntryAlloca(layout.size, layout.@"align");
    if (combine) {
        const half = try self.neonVector(suffix, false);
        for (args, 0..) |arg, i| {
            const v = try self.lowerExprWithHint(arg, half);
            try self.emitStoreTyped(out, @intCast(i * 8), half, v);
        }
    } else {
        const elem = self.tctx.types.items(.a)[ty];
        const v = try self.lowerExprWithHint(args[0], elem);
        const step = self.tctx.layoutOf(elem).size;
        var off: u32 = 0;
        while (off < layout.size) : (off += step) try self.emitStoreTyped(out, off, elem, v);
    }
    return .{ .kind = .agg_ptr, .ty = ty, .val = out };
}

pub fn lowerNeon(self: *FnLowerer, op: resolve.NeonIntrinsic, args: []const NodeIndex) anyerror!Val {
    const arity: usize = switch (op) {
        .vcreate_u64, .vget_low_u8, .vrev64q_u8, .vcgtzq_s8, .vld1q_u8, .vmaxvq_u8 => 1,
        .vextq_u8, .vsetq_lane_u64, .vmla_n_s32, .vmlaq_n_s32, .vmlaq_n_s16 => 3,
        .vaddq_u16, .vshr_n_u32, .vshll_n_u16, .vqdmulh_n_s32, .vqdmulhq_n_s32, .vqdmulhq_n_s16 => 2,
        .vst1q_u8, .vceqq_u8, .vandq_u8, .vorrq_u8, .veorq_u8, .vpmaxq_u8, .vshrn_n_u16, .vshrq_n_u8, .vqtbl1q_u8, .vget_lane_u64, .vgetq_lane_u64 => 2,
    };
    if (args.len != arity) return error.UnsupportedConstruct;
    const hint: TypeId = switch (op) {
        .vcreate_u64, .vsetq_lane_u64 => typeck.TY_U64,
        .vld1q_u8, .vst1q_u8 => try self.tctx.internPtr(self.gpa, typeck.TY_U8, op == .vst1q_u8),
        else => typeck.TY_ERROR,
    };
    const x = try self.toScalar(try self.lowerExprWithHint(args[0], hint));
    const y_hint = switch (op) {
        .vqdmulh_n_s32, .vqdmulhq_n_s32 => typeck.TY_I32,
        .vqdmulhq_n_s16 => typeck.TY_I16,
        else => typeck.TY_ERROR,
    };
    const y = if (arity >= 2) try self.toScalar(try self.lowerExprWithHint(args[1], y_hint)) else undefined;
    const b = &self.b;
    const name: []const u8 = switch (op) {
        .vst1q_u8 => {
            try self.emitCopyBytes(x, y, 16);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        },
        .vget_lane_u64, .vgetq_lane_u64 => {
            const ptr = if (op == .vget_lane_u64) x else try b.gep(x, try b.bitAnd(y, try b.constU64(1)), 8);
            return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try b.load64(ptr, 0) };
        },
        .vmaxvq_u8 => {
            var maximum = try b.load8(x, 0);
            for (1..16) |k| maximum = try self.neonMax(maximum, try b.load8(x, @intCast(k)));
            return .{ .kind = .scalar, .ty = typeck.TY_U8, .val = maximum };
        },
        .vcreate_u64 => "uint64x1_t",
        .vsetq_lane_u64 => "uint64x2_t",
        .vaddq_u16 => "uint16x8_t",
        .vshr_n_u32 => "uint32x2_t",
        .vshll_n_u16 => "uint32x4_t",
        .vmla_n_s32, .vqdmulh_n_s32 => "int32x2_t",
        .vmlaq_n_s32, .vqdmulhq_n_s32 => "int32x4_t",
        .vmlaq_n_s16, .vqdmulhq_n_s16 => "int16x8_t",
        .vget_low_u8, .vshrn_n_u16 => "uint8x8_t",
        else => "uint8x16_t",
    };
    const ty = try self.tctx.neonType(self.gpa, self.ws, name) orelse return error.UnsupportedConstruct;
    const layout = self.tctx.layoutOf(ty);
    const out = try self.emitEntryAlloca(layout.size, layout.@"align");
    switch (op) {
        .vcreate_u64 => try b.store64(out, x, 0),
        .vget_low_u8 => try self.emitCopyBytes(out, x, 8),
        .vsetq_lane_u64 => {
            const lane = try self.toScalar(try self.lowerExpr(args[2]));
            try self.emitCopyBytes(out, y, 16);
            try b.store64(try b.gep(out, try b.bitAnd(lane, try b.constU64(1)), 8), x, 0);
        },
        .vrev64q_u8 => for (0..16) |i| {
            const off: u32 = @intCast(i);
            try b.store8(out, try b.load8(x, off ^ 7), off);
        },
        .vcgtzq_s8, .vaddq_u16, .vshr_n_u32, .vshll_n_u16, .vmla_n_s32, .vmlaq_n_s32, .vmlaq_n_s16, .vqdmulh_n_s32, .vqdmulhq_n_s32, .vqdmulhq_n_s16 => {
            const elem = self.tctx.types.items(.a)[ty];
            const source_ty = switch (op) {
                .vcgtzq_s8 => typeck.TY_I8,
                .vshll_n_u16 => typeck.TY_U16,
                else => elem,
            };
            const step = self.tctx.layoutOf(elem).size;
            const factor = switch (op) {
                .vmla_n_s32, .vmlaq_n_s32, .vmlaq_n_s16 => try self.toScalar(try self.lowerExprWithHint(args[2], elem)),
                .vqdmulh_n_s32, .vqdmulhq_n_s32, .vqdmulhq_n_s16 => try self.signExtendFromType(y, elem),
                else => undefined,
            };
            var off: u32 = 0;
            while (off < layout.size) : (off += step) {
                const lhs = (try self.emitLoadTyped(x, if (op == .vshll_n_u16) off / 2 else off, source_ty)).val;
                const result = switch (op) {
                    .vcgtzq_s8 => try b.select(.u64, try b.cmp(.cmp_lt, try b.constU64(0), lhs), try b.constU64(255), try b.constU64(0)),
                    .vaddq_u16 => try b.add(lhs, (try self.emitLoadTyped(y, off, elem)).val),
                    .vshr_n_u32 => try b.lsr(lhs, y),
                    .vshll_n_u16 => try b.shl(lhs, y),
                    .vmla_n_s32, .vmlaq_n_s32, .vmlaq_n_s16 => try b.add(lhs, try b.mul((try self.emitLoadTyped(y, off, elem)).val, factor)),
                    .vqdmulh_n_s32, .vqdmulhq_n_s32, .vqdmulhq_n_s16 => blk: {
                        // Shift one bit less to avoid overflowing a doubled MIN * MIN.
                        const high = try b.asr(try b.mul(lhs, factor), try b.constU64(step * 8 - 1));
                        const limit = try b.constU64(if (step == 2) 0x7fff else 0x7fff_ffff);
                        break :blk try b.select(.u64, try b.cmp(.cmp_lt, limit, high), limit, high);
                    },
                    else => unreachable,
                };
                try self.emitStoreTyped(out, off, elem, .{ .kind = .scalar, .ty = elem, .val = result });
            }
        },
        .vld1q_u8 => try self.emitCopyBytes(out, x, 16),
        .vandq_u8, .vorrq_u8, .veorq_u8 => for ([_]u32{ 0, 8 }) |off| {
            const lhs = try b.load64(x, off);
            const rhs = try b.load64(y, off);
            const word = switch (op) {
                .vandq_u8 => try b.bitAnd(lhs, rhs),
                .vorrq_u8 => try b.bitOr(lhs, rhs),
                .veorq_u8 => try b.bitXor(lhs, rhs),
                else => unreachable,
            };
            try b.store64(out, word, off);
        },
        .vextq_u8 => {
            const n = try self.toScalar(try self.lowerExpr(args[2]));
            const pair = try self.emitEntryAlloca(32, 8);
            try self.emitCopyBytes(pair, x, 16);
            try self.emitCopyBytes(try b.gep(pair, try b.constU64(16), 1), y, 16);
            const start = try b.gep(pair, try b.bitAnd(n, try b.constU64(15)), 1);
            try self.emitCopyBytes(out, start, 16);
        },
        .vshrn_n_u16, .vshrq_n_u8, .vpmaxq_u8, .vceqq_u8, .vqtbl1q_u8 => for (0..layout.size) |lane| {
            const k: u32 = @intCast(lane);
            const byte = switch (op) {
                .vshrn_n_u16 => try b.lsr((try self.emitLoadTyped(x, 2 * k, typeck.TY_U16)).val, y),
                .vshrq_n_u8 => try b.lsr(try b.load8(x, k), y),
                .vpmaxq_u8 => blk: {
                    const source_ptr = if (k < 8) x else y;
                    const off = 2 * (k % 8);
                    break :blk try self.neonMax(try b.load8(source_ptr, off), try b.load8(source_ptr, off + 1));
                },
                .vceqq_u8 => blk: {
                    const eq = try b.cmp(.cmp_eq, try b.load8(x, k), try b.load8(y, k));
                    break :blk try b.select(.u64, eq, try b.constU64(255), try b.constU64(0));
                },
                .vqtbl1q_u8 => blk: {
                    const idx = try b.load8(y, k);
                    // Bound the address before loading, even for discarded lanes.
                    const ptr = try b.gep(x, try b.bitAnd(idx, try b.constU64(15)), 1);
                    const valid = try b.cmp(.cmp_ult, idx, try b.constU64(16));
                    break :blk try b.select(.u64, valid, try b.load8(ptr, 0), try b.constU64(0));
                },
                else => unreachable,
            };
            try b.store8(out, byte, k);
        },
        else => unreachable,
    }
    return .{ .kind = .agg_ptr, .ty = ty, .val = out };
}
