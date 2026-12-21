//! Keep coercion directional. Equating the two reference types would
//! incorrectly weaken the mutability of every other use of the source.
const std = @import("std");
const t = @import("../typeck/types.zig");
const E = error{OutOfMemory};
const S = []const u8;

fn isRef(tag: t.TypeTag) bool {
    return tag == .ref_imm or tag == .ref_mut;
}

fn name(b: anytype, ty: u32, depth: u8) E!?S {
    if (depth >= 32 or ty >= b.ctx.types.len) return null;
    if (ty == b.str_ref) return "&str";
    switch (ty) {
        t.TY_VOID => return "()",
        t.TY_NEVER => return "!",
        t.TY_SLICE_U8 => return "&[u8]",
        t.TY_ERROR => return null,
        else => {},
    }
    const row = b.ctx.types.get(ty);
    switch (row.tag) {
        .via => {
            const inner = try name(b, row.a, depth + 1) orelse return null;
            return try std.fmt.allocPrint(b.a, "{s} via {s}", .{ inner, b.ws.interner.get(b.res.witnesses.items[row.b].name) });
        },
        .set_ty => {
            const inner = try name(b, row.a, depth + 1) orelse return null;
            return try std.fmt.allocPrint(b.a, "BTreeSet<{s}>", .{inner});
        },
        .prim => return b.ctx.builtinOwner(ty),
        .generic_param => return b.ws.interner.get(@fromBackingInt(row.a)),
        .struct_ty, .enum_ty => return b.ws.interner.get(b.ctx.structNameSym(ty) orelse return null),
        .ref_imm, .ref_mut => {
            const inner = try name(b, row.a, depth + 1) orelse return null;
            return try std.fmt.allocPrint(b.a, "&{s}{s}", .{ if (row.tag == .ref_mut) "mut " else "", inner });
        },
        .slice => {
            const elem = try name(b, row.a, depth + 1) orelse return null;
            return try std.fmt.allocPrint(b.a, "[{s}]", .{elem});
        },
        .array => {
            const elem = try name(b, row.a, depth + 1) orelse return null;
            return try std.fmt.allocPrint(b.a, "[{s}; {d}]", .{ elem, row.b });
        },
        else => return null,
    }
}

fn describe(b: anytype, ty: u32) E!?S {
    if (b.infer.kindOf(ty)) |kind| return switch (kind) {
        .integer => "{integer}",
        .float => "{float}",
        .any => null,
    };
    return name(b, ty, 0);
}

pub fn coerce(b: anytype, n: u32, actual: u32, expected: u32) E!u32 {
    const from = b.infer.resolve(actual);
    if (from == t.TY_ERROR) return b.unknown("expression type");
    if (from == t.TY_NEVER or expected == t.TY_ERROR) return from;
    const to = b.infer.resolve(expected);
    if (to == t.TY_ERROR) return b.unknown("expected type");
    if (try b.infer.unify(b.a, from, to)) return b.infer.resolve(to);

    if (from < b.ctx.types.len and to < b.ctx.types.len) {
        const src = b.ctx.types.get(from);
        const dst = b.ctx.types.get(to);
        if (b.ctx.witness_types.len != 0 and converts(b.ctx, from, to, 0)) return to;
        // The interner reserves a primitive ID for the shared byte slice.
        if (to == t.TY_SLICE_U8 and isRef(src.tag)) {
            const child = b.ctx.types.get(src.a);
            if ((child.tag == .slice or child.tag == .array or child.tag == .vec_ty) and child.a == t.TY_U8) return to;
            if (child.tag != .prim) return b.unknown("byte slice coercion");
        }
        if (src.tag == .array and dst.tag == .array and (src.b == 0 or dst.b == 0)) return b.unknown("array length");
        if (isRef(src.tag) and isRef(dst.tag)) {
            if (src.a >= b.ctx.types.len or dst.a >= b.ctx.types.len or src.a == t.TY_ERROR or dst.a == t.TY_ERROR)
                return b.unknown("reference target");
            const inner = b.ctx.types.get(src.a);
            const target = b.ctx.types.get(dst.a);
            if (src.tag == .ref_mut or dst.tag == .ref_imm) {
                if (src.a == dst.a) return to;
                if (inner.tag == .array and target.tag == .slice and inner.a == target.a and inner.a != t.TY_ERROR) return to;
                if (inner.tag == .string_ty and dst.a == t.TY_STR) return to;
            }
            // A user-provided Deref or unsizing impl could still apply.
            if (inner.tag != .prim or target.tag != .prim) return b.unknown("reference coercion");
        }
    }
    const want = try describe(b, to) orelse return b.unknown("target coercion");
    const got = try describe(b, from) orelse return b.unknown("source coercion");
    if (std.mem.eql(u8, want, got)) return b.unknown("generic arguments");
    try b.fail(b.tok[n], "E0308", try std.fmt.allocPrint(b.a, "expected `{s}`, found `{s}`", .{ want, got }));
    return t.TY_ERROR;
}

fn converts(ctx: *const @import("../typeck/context.zig").TypeContext, from: u32, to: u32, depth: u8) bool {
    if (from == to) return true;
    if (depth == 32) return false;
    const x = ctx.types.get(from);
    const y = ctx.types.get(to);
    if (x.tag == .via) return x.a == to;
    if (y.tag == .via) return y.a == from;
    if (x.tag != y.tag or x.b != y.b) return false;
    switch (x.tag) {
        .ref_imm, .ref_mut, .array, .slice => return converts(ctx, x.a, y.a, depth + 1),
        .tuple => {
            for (ctx.extra_types.items[x.a..][0..x.b], ctx.extra_types.items[y.a..][0..y.b]) |l, r| {
                if (!converts(ctx, l, r, depth + 1)) return false;
            }
            return true;
        },
        else => return false,
    }
}
