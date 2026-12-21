//! Primitive operator rules. Resolve both operands before constraining them:
//! even a primitive left operand can have an impl with a user-defined RHS.
const t = @import("../typeck/types.zig");
const lookup = @import("../typeck/intern.zig").lookup;
const E = error{OutOfMemory};
const unknown = t.TY_ERROR;

const Scalar = enum { integer, float, boolean, character };
fn scalar(b: anytype, id: u32) ?Scalar {
    return switch (b.infer.defaultType(id)) {
        t.TY_U8...t.TY_ISIZE, t.TY_U128, t.TY_I128 => .integer,
        t.TY_F32, t.TY_F64 => .float,
        t.TY_BOOL => .boolean,
        t.TY_CHAR => .character,
        else => null,
    };
}

fn referent(b: anytype, id: u32) ?u32 {
    const ty = b.infer.resolve(id);
    if (ty >= b.ctx.types.len) return null;
    return switch (b.ctx.types.items(.tag)[ty]) {
        .ref_imm, .ref_mut => b.ctx.types.items(.a)[ty],
        else => null,
    };
}

fn borrow(b: anytype, n: u32, expected: u32) E!u32 {
    if (b.is(b.tok[n] + 1, "raw")) return b.unknown("raw borrow");
    const twice = b.is(b.tok[n], "&&");
    const hint = if (twice) referent(b, expected) orelse unknown else expected;
    const target = referent(b, hint) orelse unknown;
    const numeric = b.tag[b.left[n]] == .expr_literal and (scalar(b, target) == .integer or scalar(b, target) == .float);
    const inner = b.infer.resolve(try b.expr(b.left[n], if (numeric) target else unknown));
    if (inner == unknown or inner >= b.ctx.types.len) return b.unknown("borrow type");
    const ty = lookup(b.ctx, if (b.right[n] == 1) .ref_mut else .ref_imm, inner, 0) orelse return b.unknown("reference type");
    if (!twice) return ty;
    return lookup(b.ctx, .ref_imm, ty, 0) orelse b.unknown("reference type");
}

fn unary(b: anytype, n: u32, expected: u32) E!u32 {
    const tok = b.tok[n];
    const op = b.lex.tokens.items(.tag)[tok];
    if (op == .amp or op == .amp_amp) return borrow(b, n, expected);
    const raw = try b.expr(b.left[n], unknown);
    if (op == .star) return referent(b, raw) orelse b.unknown("Deref");
    const value = referent(b, raw) orelse raw;
    const kind = scalar(b, value) orelse return b.unknown("unary operator");
    switch (op) {
        .bang => if (kind == .integer or kind == .boolean) return value,
        .minus => {
            if (kind == .float) return value;
            if (kind == .integer) {
                const ty = b.infer.resolve(value);
                if (b.infer.kindOf(ty) != null) {
                    if (scalar(b, expected) != .integer) return b.unknown("signed integer constraint");
                    _ = try b.coerce(n, ty, expected);
                }
                if (b.ctx.isSigned(b.infer.defaultType(ty))) return value;
                try b.fail(tok, "E0600", "expected a signed number for negation, found an unsigned integer");
                return unknown;
            }
        },
        else => return b.unknown("unary operator"),
    }
    try b.fail(tok, "E0600", if (op == .bang) "expected bool or integer for !, found another primitive" else "expected a number for negation, found a nonnumeric primitive");
    return unknown;
}

pub fn operator(b: anytype, n: u32, expected: u32) E!u32 {
    if (b.tag[n] == .expr_unary) return unary(b, n, expected);
    const tok = b.tok[n];
    const op = b.lex.tokens.items(.tag)[tok];
    const assign = b.tag[n] == .expr_assign;
    if (op == .amp_amp or op == .pipe_pipe) {
        const lhs = try b.expr(b.left[n], t.TY_BOOL);
        const rhs = try b.expr(b.right[n], t.TY_BOOL);
        if (lhs == unknown or rhs == unknown) return unknown;
        return t.TY_BOOL;
    }
    if (assign) switch (b.tag[b.left[n]]) {
        .expr_path, .expr_field => {},
        .expr_unary => if (!b.is(b.tok[b.left[n]], "*")) return b.unknown("assignment target"),
        else => return b.unknown("assignment target"),
    };
    const left = try b.expr(b.left[n], unknown);
    if (left == unknown) return unknown;
    if (op == .eq) {
        const value = try b.expr(b.right[n], left);
        return if (value == unknown) unknown else t.TY_VOID;
    }
    const right = try b.expr(b.right[n], unknown);
    const comparison = switch (op) {
        .eq_eq, .bang_eq, .lt, .lt_eq, .gt, .gt_eq => true,
        else => false,
    };
    const left_ref = referent(b, left);
    const right_ref = referent(b, right);
    if ((assign and left_ref != null) or (comparison and (left_ref == null) != (right_ref == null))) return b.unknown("reference operator");
    const x = left_ref orelse left;
    const y = right_ref orelse right;
    const a = scalar(b, x) orelse return b.unknown("operator trait");
    const c = scalar(b, y) orelse return b.unknown("operator trait");
    const shift = switch (op) {
        .shl, .shr, .shl_eq, .shr_eq => true,
        else => false,
    };
    const allowed = switch (op) {
        .plus, .minus, .star, .slash, .percent, .plus_eq, .minus_eq, .star_eq, .slash_eq, .percent_eq => a == .integer or a == .float,
        .amp, .pipe, .caret, .amp_eq, .pipe_eq, .caret_eq => a == .integer or a == .boolean,
        .shl, .shr, .shl_eq, .shr_eq => a == .integer and c == .integer,
        else => comparison,
    };
    if (!allowed) {
        try b.fail(tok, "E0369", "expected primitive operands supporting this operator, found incompatible primitives");
        return unknown;
    }
    if (!shift) _ = try b.coerce(b.right[n], y, x);
    if (assign) return t.TY_VOID;
    return if (comparison) t.TY_BOOL else x;
}
