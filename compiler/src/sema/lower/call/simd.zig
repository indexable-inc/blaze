const root = @import("../../lower.zig");
const std = root.std;
const tc = root.typeck;
const Val = root.Val;
const CallSite = @import("dispatch.zig").CallSite;

const Op = enum { alignr_epi8, shuffle_epi8, extract_epi64, broadcastsi128_si256, permute2x128_si256, permute4x64_epi64, unpacklo_epi8, unpackhi_epi8, set1_epi8, cmpeq_epi8, and_si128, loadu_si128, load_si128, setzero_si128, set_epi64x, cvtsi128_si64, movemask_epi8, cmpgt_epi8, add_epi64, or_si128, mul_epu32, mullo_epi16, mulhi_epu16, sub_epi16, srli_epi64, srli_epi16, slli_epi16, slli_epi32, shuffle_epi32, shuffle };
const registry = @import("registry.zig");
const VectorCall = struct { op: Op, bytes: u32 };
const vectors = blk: {
    var table: std.EnumArray(registry.Op, ?VectorCall) = .initFill(null);
    table.set(._mm_alignr_epi8, .{ .op = .alignr_epi8, .bytes = 16 });
    table.set(._mm_shuffle_epi8, .{ .op = .shuffle_epi8, .bytes = 16 });
    table.set(._mm_extract_epi64, .{ .op = .extract_epi64, .bytes = 16 });
    table.set(._mm256_broadcastsi128_si256, .{ .op = .broadcastsi128_si256, .bytes = 32 });
    table.set(._mm256_permute2x128_si256, .{ .op = .permute2x128_si256, .bytes = 32 });
    table.set(._mm256_permute4x64_epi64, .{ .op = .permute4x64_epi64, .bytes = 32 });
    table.set(._mm256_unpacklo_epi8, .{ .op = .unpacklo_epi8, .bytes = 32 });
    table.set(._mm256_unpackhi_epi8, .{ .op = .unpackhi_epi8, .bytes = 32 });
    table.set(._mm_set1_epi8, .{ .op = .set1_epi8, .bytes = 16 });
    table.set(._mm_cmpeq_epi8, .{ .op = .cmpeq_epi8, .bytes = 16 });
    table.set(._mm_and_si128, .{ .op = .and_si128, .bytes = 16 });
    table.set(._mm_loadu_si128, .{ .op = .loadu_si128, .bytes = 16 });
    table.set(._mm_load_si128, .{ .op = .load_si128, .bytes = 16 });
    table.set(._mm_setzero_si128, .{ .op = .setzero_si128, .bytes = 16 });
    table.set(._mm_set_epi64x, .{ .op = .set_epi64x, .bytes = 16 });
    table.set(._mm_cvtsi128_si64, .{ .op = .cvtsi128_si64, .bytes = 16 });
    table.set(._mm_movemask_epi8, .{ .op = .movemask_epi8, .bytes = 16 });
    table.set(._mm_cmpgt_epi8, .{ .op = .cmpgt_epi8, .bytes = 16 });
    table.set(._mm_add_epi64, .{ .op = .add_epi64, .bytes = 16 });
    table.set(._mm_or_si128, .{ .op = .or_si128, .bytes = 16 });
    table.set(._mm_mul_epu32, .{ .op = .mul_epu32, .bytes = 16 });
    table.set(._mm_mullo_epi16, .{ .op = .mullo_epi16, .bytes = 16 });
    table.set(._mm_mulhi_epu16, .{ .op = .mulhi_epu16, .bytes = 16 });
    table.set(._mm_sub_epi16, .{ .op = .sub_epi16, .bytes = 16 });
    table.set(._mm_srli_epi64, .{ .op = .srli_epi64, .bytes = 16 });
    table.set(._mm_srli_epi16, .{ .op = .srli_epi16, .bytes = 16 });
    table.set(._mm_slli_epi16, .{ .op = .slli_epi16, .bytes = 16 });
    table.set(._mm_slli_epi32, .{ .op = .slli_epi32, .bytes = 16 });
    table.set(._mm_shuffle_epi32, .{ .op = .shuffle_epi32, .bytes = 16 });
    table.set(._MM_SHUFFLE, .{ .op = .shuffle, .bytes = 16 });
    table.set(._mm256_alignr_epi8, .{ .op = .alignr_epi8, .bytes = 32 });
    table.set(._mm256_shuffle_epi8, .{ .op = .shuffle_epi8, .bytes = 32 });
    table.set(._mm256_extract_epi64, .{ .op = .extract_epi64, .bytes = 32 });
    table.set(._mm256_set1_epi8, .{ .op = .set1_epi8, .bytes = 32 });
    table.set(._mm256_cmpeq_epi8, .{ .op = .cmpeq_epi8, .bytes = 32 });
    table.set(._mm256_and_si256, .{ .op = .and_si128, .bytes = 32 });
    table.set(._mm256_or_si256, .{ .op = .or_si128, .bytes = 32 });
    table.set(._mm256_movemask_epi8, .{ .op = .movemask_epi8, .bytes = 32 });
    table.set(._mm256_load_si256, .{ .op = .load_si128, .bytes = 32 });
    table.set(._mm256_loadu_si256, .{ .op = .loadu_si128, .bytes = 32 });
    table.set(._mm256_srli_epi16, .{ .op = .srli_epi16, .bytes = 32 });
    break :blk table;
};

pub fn lower(self: *root.FnLowerer, site: *const CallSite) anyerror!?Val {
    if (site.scoped_owner != null) return null;
    const vector = vectors.get(site.member_op orelse return null) orelse return null;
    const op = vector.op;
    const bytes = vector.bytes;
    const args = site.args;
    const count: usize = switch (op) {
        .broadcastsi128_si256 => 1,
        .alignr_epi8, .permute2x128_si256 => 3,
        .setzero_si128 => 0,
        .set1_epi8, .loadu_si128, .load_si128, .cvtsi128_si64, .movemask_epi8 => 1,
        .shuffle => 4,
        else => 2,
    };
    if (args.len != count) return error.UnsupportedConstruct;
    const imm: u32 = switch (op) {
        .alignr_epi8, .permute2x128_si256, .permute4x64_epi64, .extract_epi64 => std.math.cast(u8, tc.evalConstInAst(site.a, self.ws, self.res, self.tctx, self.file_id, args[count - 1], &self.subst, 0) orelse return error.UnsupportedConstruct) orelse return error.UnsupportedConstruct,
        else => 0,
    };
    const b = &self.b;
    const ty = (try vectorType(self, if (bytes == 32) "__m256i" else "__m128i")).?;
    var values: [4]root.ValueId = undefined;
    for (args, 0..) |arg, i| {
        const hint = switch (op) {
            .broadcastsi128_si256 => (try vectorType(self, "__m128i")).?,
            .alignr_epi8, .permute2x128_si256, .permute4x64_epi64, .extract_epi64 => if (i == count - 1) tc.TY_I32 else ty,
            .set1_epi8 => tc.TY_I8,
            .set_epi64x => tc.TY_I64,
            .shuffle => tc.TY_I32,
            .loadu_si128, .load_si128 => try self.tctx.internPtr(self.gpa, ty, false),
            .srli_epi64, .srli_epi16, .slli_epi16, .slli_epi32, .shuffle_epi32 => if (i == 0) ty else tc.TY_I32,
            else => ty,
        };
        values[i] = try self.toScalar(try self.lowerExprWithHint(arg, hint));
    }
    const zero = try b.constU64(0);
    const x = if (count > 0) values[0] else zero;
    const y = if (count > 1) values[1] else zero;
    const out = try self.emitEntryAlloca(bytes, bytes);
    switch (op) {
        .shuffle => {
            var mask = zero;
            for (values) |v| mask = try b.bitOr(try b.shl(mask, try b.constU64(2)), v);
            return .{ .kind = .scalar, .ty = tc.TY_I32, .val = mask };
        },
        .loadu_si128, .load_si128 => try self.emitCopyBytes(out, x, bytes),
        .extract_epi64 => {
            if (imm >= bytes / 8) return error.UnsupportedConstruct;
            return .{ .kind = .scalar, .ty = tc.TY_I64, .val = try b.load64(x, imm * 8) };
        },
        .broadcastsi128_si256 => {
            try self.emitCopyBytes(out, x, 16);
            try self.emitCopyBytes(try b.add(out, try b.constU64(16)), x, 16);
        },
        .permute4x64_epi64 => for (0..4) |i| {
            const src = (imm >> @intCast(2 * i)) & 3;
            try b.store64(out, try b.load64(x, src * 8), @intCast(8 * i));
        },
        .permute2x128_si256 => for (0..2) |i| {
            const ctl = imm >> @intCast(4 * i);
            const src = if (ctl & 2 == 0) x else y;
            for (0..2) |j| {
                const value = if (ctl & 8 != 0) zero else try b.load64(src, (ctl & 1) * 16 + @as(u32, @intCast(8 * j)));
                try b.store64(out, value, @intCast(16 * i + 8 * j));
            }
        },
        .alignr_epi8, .shuffle_epi8, .unpacklo_epi8, .unpackhi_epi8 => for (0..bytes) |i| {
            const off: u32 = @intCast(i);
            const base = off & ~@as(u32, 15);
            const lane = off & 15;
            const value = switch (op) {
                .alignr_epi8 => blk: {
                    const pos = lane + imm;
                    break :blk if (pos >= 32) zero else try b.load8(if (pos < 16) y else x, base + (pos & 15));
                },
                .shuffle_epi8 => blk: {
                    const ctl = try b.load8(y, off);
                    const src = try b.gep(x, try b.bitAnd(ctl, try b.constU64(15)), 1);
                    break :blk try b.select(.u64, try b.cmp(.cmp_ult, ctl, try b.constU64(128)), try b.load8(src, base), zero);
                },
                .unpacklo_epi8, .unpackhi_epi8 => try b.load8(if (lane % 2 == 0) x else y, base + lane / 2 + @as(u32, if (op == .unpackhi_epi8) 8 else 0)),
                else => unreachable,
            };
            try b.store8(out, value, off);
        },
        .set1_epi8 => {
            const word = try b.mul(try b.bitAnd(x, try b.constU64(255)), try b.constU64(0x0101010101010101));
            for (0..bytes / 8) |i| try b.store64(out, word, @intCast(i * 8));
        },
        .cmpeq_epi8 => for (0..bytes) |i| {
            const off: u32 = @intCast(i);
            const eq = try b.cmp(.cmp_eq, try b.load8(x, off), try b.load8(y, off));
            try b.store8(out, try b.sub(zero, eq), off);
        },
        .setzero_si128, .set_epi64x => {
            try b.store64(out, y, 0);
            try b.store64(out, x, 8);
        },
        .cvtsi128_si64 => return .{ .kind = .scalar, .ty = tc.TY_I64, .val = try b.load64(x, 0) },
        .movemask_epi8 => {
            var mask = zero;
            for (0..bytes) |i| {
                const bit = try b.lsr(try b.load8(x, @intCast(i)), try b.constU64(7));
                mask = try b.bitOr(mask, try b.shl(bit, try b.constU64(i)));
            }
            return .{ .kind = .scalar, .ty = tc.TY_I32, .val = mask };
        },
        .cmpgt_epi8 => for (0..bytes) |i| {
            const off: u32 = @intCast(i);
            const bias = try b.constU64(128);
            const lhs = try b.bitXor(try b.load8(x, off), bias);
            const rhs = try b.bitXor(try b.load8(y, off), bias);
            try b.store8(out, try b.sub(zero, try b.cmp(.cmp_ult, rhs, lhs)), off);
        },
        .shuffle_epi32 => for (0..4) |i| {
            const idx = try b.bitAnd(try b.lsr(y, try b.constU64(i * 2)), try b.constU64(3));
            try b.store32(out, try b.load32(try b.gep(x, idx, 4), 0), @intCast(i * 4));
        },
        .add_epi64, .and_si128, .or_si128, .mul_epu32, .srli_epi64 => for (0..bytes / 8) |i| {
            const off: u32 = @intCast(i * 8);
            const a = try b.load64(x, off);
            const result = switch (op) {
                .add_epi64 => try b.add(a, try b.load64(y, off)),
                .and_si128 => try b.bitAnd(a, try b.load64(y, off)),
                .or_si128 => try b.bitOr(a, try b.load64(y, off)),
                .mul_epu32 => try b.mul(try b.load32(x, off), try b.load32(y, off)),
                .srli_epi64 => try b.select(.u64, try b.cmp(.cmp_ult, y, try b.constU64(64)), try b.lsr(a, y), zero),
                else => unreachable,
            };
            try b.store64(out, result, off);
        },
        .mullo_epi16, .mulhi_epu16, .sub_epi16, .slli_epi16, .srli_epi16, .slli_epi32 => {
            const elem = if (op == .slli_epi32) tc.TY_U32 else tc.TY_U16;
            const step = self.tctx.layoutOf(elem).size;
            var off: u32 = 0;
            while (off < bytes) : (off += step) {
                const a = (try self.emitLoadTyped(x, off, elem)).val;
                const result = switch (op) {
                    .mullo_epi16, .mulhi_epu16 => blk: {
                        const prod = try b.mul(a, (try self.emitLoadTyped(y, off, elem)).val);
                        break :blk if (op == .mulhi_epu16) try b.lsr(prod, try b.constU64(16)) else prod;
                    },
                    .sub_epi16 => try b.sub(a, (try self.emitLoadTyped(y, off, elem)).val),
                    .slli_epi16, .slli_epi32, .srli_epi16 => try b.select(.u64, try b.cmp(.cmp_ult, y, try b.constU64(step * 8)), if (op == .srli_epi16) try b.lsr(a, y) else try b.shl(a, y), zero),
                    else => unreachable,
                };
                try self.emitStoreTyped(out, off, elem, .{ .kind = .scalar, .ty = elem, .val = result });
            }
        },
    }
    return .{ .kind = .agg_ptr, .ty = ty, .val = out };
}

pub fn vectorType(self: *root.FnLowerer, name: []const u8) !?root.TypeId {
    return self.tctx.x86Vector(self.gpa, self.ws, name);
}
