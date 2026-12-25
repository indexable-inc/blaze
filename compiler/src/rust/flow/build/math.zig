const hir = @import("../../body/hir.zig");
const ty = @import("../../types/ty.zig");
const g = @import("../graph.zig");
const layout = @import("../../layout/mod.zig");

fn signedMin(ts: ty.Types, t: ty.Ty) ?u128 {
    const p = ts.get(t).prim;
    return switch (p) {
        .i8, .i16, .i32, .i64, .i128, .isize => @as(u128, 1) << @intCast(layout.primitive(p, ts.word()).size * 8 - 1),
        .u8, .u16, .u32, .u64, .u128, .usize, .f16, .f32, .f64, .f128, .never, .str, .bool, .char => null,
    };
}

fn compare(s: anytype, o: hir.Origin, value: g.Operand, t: ty.Ty, bits: u128) anyerror!g.Operand {
    const flag = try s.temp(.bool, o);
    const constant = try s.integer(t, bits);
    try s.assign(flag, .{ .binary = .{ .op = .eq, .lhs = value, .rhs = constant } }, o);
    return .{ .copy = flag };
}

pub fn neg(s: anytype, o: hir.Origin, dest: g.Place, t: ty.Ty, value: g.Operand) anyerror!void {
    if (s.ts.tag(t) != .prim) return error.GapOverloadedNeg;
    if (s.overflow) {
        if (signedMin(s.ts, t)) |min| {
            try s.assertion(try compare(s, o, value, t, min), false, .overflow_neg, o);
        }
    }
    try s.assign(dest, .{ .unary = .{ .op = .neg, .value = value } }, o);
}

pub fn binary(
    s: anytype,
    o: hir.Origin,
    dest: g.Place,
    op: hir.Op,
    t: ty.Ty,
    lhs: g.Operand,
    rhs: g.Operand,
) anyerror!void {
    const integer = if (s.ts.tag(t) == .ptr) switch (op) {
        .eq, .ne, .lt, .le, .gt, .ge => false,
        .add,
        .sub,
        .mul,
        .div,
        .rem,
        .bit_and,
        .bit_or,
        .bit_xor,
        .shl,
        .shr,
        .and_,
        .or_,
        => return error.GapOverloadedBinary,
    } else if (s.ts.tag(t) != .prim) return error.GapOverloadedBinary else switch (s.ts.get(t).prim) {
        .i8, .i16, .i32, .i64, .i128, .isize, .u8, .u16, .u32, .u64, .u128, .usize => true,
        .f16, .f32, .f64, .f128, .bool, .char => false,
        .str, .never => return error.GapBinaryType,
    };
    const kind: g.BinaryOp = switch (op) {
        .and_, .or_ => return error.ExpectedShortCircuit,
        inline else => |k| @field(g.BinaryOp, @tagName(k)),
    };
    if (integer) switch (op) {
        .div, .rem => {
            // Both traps are mandatory even when overflow checking is off.
            const zero = try compare(s, o, rhs, t, 0);
            try s.assertion(zero, false, if (op == .div) .div_by_zero else .rem_by_zero, o);
            if (signedMin(s.ts, t)) |min| {
                const negative_one = try compare(s, o, rhs, t, ~@as(u128, 0));
                const minimum = try compare(s, o, lhs, t, min);
                const both = try s.temp(.bool, o);
                try s.assign(both, .{ .binary = .{ .op = .bit_and, .lhs = negative_one, .rhs = minimum } }, o);
                try s.assertion(.{ .copy = both }, false, .{ .overflow = kind }, o);
            }
        },
        .add, .sub, .mul, .shl, .shr => if (s.overflow) {
            const fields = try s.ts.list(&.{ .of(.ty, t), .of(.ty, .bool) });
            const pair = try s.temp(try s.ts.make(.{ .tuple = .{ .elems = fields } }), o);
            try s.assign(pair, .{ .checked = .{ .op = kind, .lhs = lhs, .rhs = rhs } }, o);
            const flag = try s.project(pair, .{ .field = .{ .index = 1, .ty = .bool } });
            try s.assertion(.{ .copy = flag }, false, .{ .overflow = kind }, o);
            const result = try s.project(pair, .{ .field = .{ .index = 0, .ty = t } });
            return s.assign(dest, .{ .use = .{ .copy = result } }, o);
        },
        .bit_and, .bit_or, .bit_xor, .eq, .ne, .lt, .le, .gt, .ge => {},
        .and_, .or_ => return error.ExpectedShortCircuit,
    };
    try s.assign(dest, .{ .binary = .{ .op = kind, .lhs = lhs, .rhs = rhs } }, o);
}
