const root = @import("../../lower.zig");
const std = root.std;
const tc = root.typeck;
const Val = root.Val;
const CallSite = @import("dispatch.zig").CallSite;

const Op = enum { loadu_si128, load_si128, setzero_si128, set_epi64x, cvtsi128_si64, movemask_epi8, cmpgt_epi8, add_epi64, or_si128, mul_epu32, mullo_epi16, mulhi_epu16, sub_epi16, srli_epi64, srli_epi16, slli_epi16, slli_epi32, shuffle_epi32, shuffle };
const names = std.StaticStringMap(Op).initComptime(blk: {
    var pairs: [std.meta.fieldNames(Op).len]struct { []const u8, Op } = undefined;
    for (std.meta.fieldNames(Op), 0..) |field, i| {
        const op: Op = @fromBackingInt(@intCast(i));
        pairs[i] = .{ if (op == .shuffle) "_MM_SHUFFLE" else "_mm_" ++ field, op };
    }
    break :blk pairs;
});

pub fn lower(self: *root.FnLowerer, site: *const CallSite) anyerror!?Val {
    const name = if (site.imported_fn) |alias| self.ws.interner.get(alias.name) else site.last_str;
    const op = names.get(name) orelse return null;
    if (site.scoped_owner != null) return null;
    const args = site.args;
    const count: usize = switch (op) {
        .setzero_si128 => 0,
        .loadu_si128, .load_si128, .cvtsi128_si64, .movemask_epi8 => 1,
        .shuffle => 4,
        else => 2,
    };
    if (args.len != count) return error.UnsupportedConstruct;
    const b = &self.b;
    const ty = try self.tctx.internArray(self.gpa, tc.TY_U64, 2);
    var values: [4]root.ValueId = undefined;
    for (args, 0..) |arg, i| {
        const hint = switch (op) {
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
    const out = try self.emitEntryAlloca(16, 16);
    switch (op) {
        .shuffle => {
            var mask = zero;
            for (values) |v| mask = try b.bitOr(try b.shl(mask, try b.constU64(2)), v);
            return .{ .kind = .scalar, .ty = tc.TY_I32, .val = mask };
        },
        .loadu_si128, .load_si128 => try self.emitCopyBytes(out, x, 16),
        .setzero_si128, .set_epi64x => {
            try b.store64(out, y, 0);
            try b.store64(out, x, 8);
        },
        .cvtsi128_si64 => return .{ .kind = .scalar, .ty = tc.TY_I64, .val = try b.load64(x, 0) },
        .movemask_epi8 => {
            var mask = zero;
            for (0..16) |i| {
                const bit = try b.lsr(try b.load8(x, @intCast(i)), try b.constU64(7));
                mask = try b.bitOr(mask, try b.shl(bit, try b.constU64(i)));
            }
            return .{ .kind = .scalar, .ty = tc.TY_I32, .val = mask };
        },
        .cmpgt_epi8 => for (0..16) |i| {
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
        .add_epi64, .or_si128, .mul_epu32, .srli_epi64 => for (0..2) |i| {
            const off: u32 = @intCast(i * 8);
            const a = try b.load64(x, off);
            const result = switch (op) {
                .add_epi64 => try b.add(a, try b.load64(y, off)),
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
            while (off < 16) : (off += step) {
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
    const lanes: u32 = if (std.mem.eql(u8, name, "__m128i")) 2 else if (std.mem.eql(u8, name, "__m256i")) 4 else return null;
    return try self.tctx.internArray(self.gpa, tc.TY_U64, lanes);
}
