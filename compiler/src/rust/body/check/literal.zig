//! Only the token can select a constructor. Coercing a str value here would
//! also convert locals and let an unresolved parameter choose a type.
const hir = @import("../hir.zig");
const T = ty.Term;
const calls = @import("calls.zig");
const assoc = @import("associated.zig");
const solver = @import("../../types/solve/root.zig");

const ty = @import("../../types/ty.zig");
const Literal = @import("../../types/query.zig").Literal;
const Form = union(@import("../../items/literal.zig").Kind) { text, list: T, number };
const ops = @import("ops.zig");

pub fn convert(c: anytype, e: hir.Expr, expected: ?T, form: Form) anyerror!?T {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "literal")) return null;
    const want = c.table.shallow(expected orelse return null);
    const k = c.ts.get(want);
    if (k == .ref and k.ref.mutability != .not) return null;
    const target = if (k == .ref) c.table.shallow(k.ref.ty) else want;
    if (c.ts.tag(target) != .adt) return null;
    const i = @backingInt(e);
    const origin = c.b.expr_origins[i];
    if (c.b.editionAt(origin) != .blaze2027) return null;
    if (!c.q.db.indexed) return error.MissingImplIndex;
    const def = try c.q.literal(c.ts.get(target).adt.def, form) orelse return null;
    const parent = c.q.parent(def) orelse return error.LiteralImplMissing;
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
    const m = try assoc.attempt(c, &s, e, target, .{ .parent = parent, .item = def, .is_trait = false }, false, true) orelse return null;
    const constant = (try c.q.signature(def)).constness == .const_;
    if (!constant and c.const_context != .not) return c.fault(e, .not_const, target, .err);
    const tys = c.ts.items(c.ts.field(try calls.signature(c, def, m.args), .sig, .tys));
    const input = try c.table.resolve(tys[0].term());
    const node = c.b.exprs[i];
    const value: ?Literal = switch (form) {
        .text => .{ .text = node.lit.str },
        .number => blk: {
            const negative = node == .unary;
            const x = if (negative) c.b.exprs[@backingInt(node.unary.value)].lit.int else node.lit.int;
            if (!fits(c.ts, input, x.value, negative)) return c.fault(e, .integer_out_of_range, input, .err);
            if (negative) _ = try c.expr(node.unary.value, input);
            break :blk .{ .number = if (negative) 0 -% x.value else x.value };
        },
        .list => |length| blk: {
            const array = c.ts.get(input).array;
            if (!try @import("../../types/relate.zig").eq(&c.table, array.len, length))
                return c.fault(e, .mismatched_types, input, target);
            const saved = c.const_context;
            defer c.const_context = saved;
            if (constant) c.const_context = .const_;
            if (node == .repeat) {
                _ = try c.expr(node.repeat.value, array.elem);
            } else for (c.b.list(node.array)) |child| _ = try c.expr(child, array.elem);
            break :blk null;
        },
    };
    const args = try c.table.resolve(m.args);
    const ft = try assoc.resolved(c, e, def, args);
    const output = try c.table.resolve(tys[1].term());
    c.resolution[i].item.literal = if (constant) .constant else .runtime;
    if (!constant) return output;
    const result = if (k == .ref and c.ts.tag(output) != .ref) try ops.reference(c.ts, output, .not) else output;
    // Open calls are promoted with the enclosing instance, after substitution.
    const scalar = value orelse return result;
    if (result.isLocal() or ft.isLocal() or c.ts.flags(ft).has_param) return result;
    const above = c.q.db.above orelse return error.GapLiteralEvaluator;
    if (try above.literal(c.q, c.b.owner, ft, result, .{ .scalar = scalar })) |message| {
        return c.add(.{ .origin = origin, .code = .literal_panic, .name = message });
    }
    return result;
}

fn fits(ts: ty.Types, input: T, magnitude: u128, negative: bool) bool {
    const k = ts.get(input);
    const signed = if (k == .arbitrary_int) k.arbitrary_int.value.signed else ops.class(ts, input) == .signed;
    if (negative and !signed) return false;
    const bits: u8 = if (k == .arbitrary_int) k.arbitrary_int.value.bits else @import("../passes/patterns.zig").width(k.prim);
    const limit = @as(u129, 1) << (bits - @as(u8, @intFromBool(signed)));
    return magnitude < limit or (negative and magnitude == limit);
}
