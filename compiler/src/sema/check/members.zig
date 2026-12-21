//! Read declarations without computing offsets or mutating the shared interner.
const std = @import("std");
const t = @import("../typeck/types.zig");
const E = error{OutOfMemory};
const S = []const u8;
const poison = t.TY_ERROR;

pub fn member(b: anytype, n: u32, expected: u32) E!u32 {
    _ = expected;
    var ty = b.infer.resolve(try b.expr(b.left[n], poison));
    var shared = false;
    var depth: u32 = 0;
    while (ty < b.ctx.types.len) : (depth += 1) {
        if (depth == 64) return b.unknown("autoderef depth");
        switch (b.ctx.types.items(.tag)[ty]) {
            .ref_imm => shared = true,
            .ref_mut => {},
            .box_ty => if (b.ctx.types.items(.b)[ty] != 0) {
                shared = true;
            },
            else => break,
        }
        ty = b.ctx.types.items(.a)[ty];
    }
    const name = b.text(b.tok[n]);
    if (ty == poison) return b.unknown("receiver type");
    if (b.ast.method_turbofish.contains(n)) return b.unknown("method type arguments");
    if (ty >= b.ctx.types.len) {
        if (b.tag[n] != .expr_method_call or ty >= 0x80000000) return b.unknown("receiver type");
        const bound = @import("goals.zig").singleBound(b, ty) orelse return b.unknown("generic method");
        return boundMethod(b, n, ty, bound, shared);
    }
    if (b.ctx.types.items(.tag)[ty] == .via) {
        const row = b.ctx.types.get(ty);
        ty = row.a;
        if (b.tag[n] == .expr_method_call) {
            if (b.ws.interner.lookup(name)) |method| {
                if (b.res.witness_methods.get(.{ .witness = @fromBackingInt(@intCast(row.b)), .name = method })) |item|
                    return invoke(b, n, item, ty, shared, false);
            }
        }
    }
    const tag = b.ctx.types.items(.tag)[ty];
    if (tag == .generic_param and b.tag[n] == .expr_method_call) {
        const bound = @import("goals.zig").singleBound(b, ty) orelse return b.unknown("generic method");
        return boundMethod(b, n, ty, bound, shared);
    }
    const id = b.ctx.types.items(.a)[ty];
    if (b.tag[n] == .expr_field) {
        if (tag == .tuple) {
            const index = std.fmt.parseInt(u32, name, 10) catch return b.unknown("tuple field");
            if (index >= b.ctx.types.items(.b)[ty]) return missingField(b, n, "tuple", null);
            return concrete(b, b.ctx.extra_types.items[id + index]);
        }
        if (tag != .struct_ty) return b.unknown("field receiver");
        return field(b, n, id);
    }
    const sym = b.ws.interner.lookup(name) orelse t.SymId.empty;
    if (tag == .dyn_trait) {
        const owner = b.ctx.dynTraitSym(ty) orelse return b.unknown("dyn trait");
        return boundMethod(b, n, ty, owner, shared);
    }
    if (tag == .struct_ty or tag == .enum_ty) {
        const owner = if (tag == .struct_ty) b.ctx.structs.items(.item_id)[id] else b.ctx.enums.items(.item_id)[id];
        if (owner >= b.res.items.len) return b.unknown("synthetic receiver");
        if (b.res.methodAt(.{ .item = owner }, b.sourceName(b.tok[n], sym))) |item| {
            if (b.res.next_method.contains(item)) return b.unknown("multiple method candidates");
            return invoke(b, n, item, ty, shared, false);
        }
        return b.unknown("trait or Deref method");
    }
    if (b.ctx.isInt(ty)) return integer(b, n, ty, sym);
    if (ty == t.TY_STR or tag == .slice or tag == .array) {
        if (b.is(b.tok[n], "len")) return checkArgs(b, n, &.{}, t.TY_USIZE);
        if (b.is(b.tok[n], "is_empty")) return checkArgs(b, n, &.{}, t.TY_BOOL);
    }
    return b.unknown("method receiver");
}

fn boundMethod(b: anytype, n: u32, ty: u32, owner: t.SymId, shared: bool) E!u32 {
    const name = b.ws.interner.lookup(b.text(b.tok[n])) orelse return b.unknown("bound method");
    const decl = b.res.lookupInScope(b.scope, owner) orelse return b.unknown("trait declaration");
    const methods = b.res.virtual_methods.get(decl) orelse return b.unknown("trait methods");
    var found: ?u32 = null;
    for (methods.items) |item| {
        if (b.res.items.items(.name)[item] != name) continue;
        if (found != null and found != item) return b.unknown("ambiguous trait method");
        found = item;
    }
    return invoke(b, n, found orelse return b.unknown("bound method"), ty, shared, true);
}

fn concrete(b: anytype, ty: u32) u32 {
    if (ty == poison or ty >= b.ctx.types.len) return b.unknown("member type");
    return switch (b.ctx.types.items(.tag)[ty]) {
        .type_var, .generic_param => b.unknown("member substitution"),
        else => ty,
    };
}

fn field(b: anytype, n: u32, id: u32) E!u32 {
    const st = &b.ctx.structs;
    const owner = st.items(.item_id)[id];
    if (owner >= b.res.items.len or st.items(.is_union)[id]) return b.unknown("union or synthetic field");
    const start = st.items(.field_start)[id];
    const len = st.items(.field_len)[id];
    const name = b.text(b.tok[n]);
    var hint: ?S = null;
    if (st.items(.is_tuple)[id]) {
        const idx = std.fmt.parseInt(u32, name, 10) catch return b.unknown("tuple struct field");
        if (idx < len) return concrete(b, b.ctx.fields.items(.ty)[start + idx]);
    } else {
        const sym = b.ws.interner.lookup(name);
        const fields = b.ctx.fields.items(.name)[start..][0..len];
        for (fields, 0..) |candidate, index| {
            if (sym == candidate) return concrete(b, b.ctx.fields.items(.ty)[start + index]);
        }
        if (!b.closed) return b.unknown("field or Deref");
        for (fields) |candidate| {
            const spelling = b.ws.interner.get(candidate);
            if (near(name, spelling)) {
                if (hint != null) {
                    hint = null;
                    break;
                }
                hint = spelling;
            }
        }
    }
    if (!b.closed) return b.unknown("field or Deref");
    if (b.ws.interner.lookup("Deref")) |deref| {
        if (b.res.hasItemTraitImpl(owner, deref)) return b.unknown("Deref field");
    }
    return missingField(b, n, b.ws.interner.get(st.items(.name)[id]), hint);
}

const near = @import("names.zig").near;

fn missingField(b: anytype, n: u32, owner: S, hint: ?S) E!u32 {
    const token = b.tok[n];
    const suggestion = if (hint) |h| try std.fmt.allocPrint(b.a, "; did you mean `{s}`?", .{h}) else "";
    try b.fail(token, "E0609", try std.fmt.allocPrint(b.a, "expected a field of `{s}`, found `{s}`{s}", .{ owner, b.text(token), suggestion }));
    return poison;
}

fn invoke(b: anytype, n: u32, item: u32, ty: u32, shared: bool, dynamic: bool) E!u32 {
    const sig = b.ctx.fn_sigs.rows[item] orelse return b.unknown("method signature");
    const params = b.ctx.fnSigParams(sig);
    if (params.len == 0 or !params[0].is_self) return b.unknown("associated function");
    const receiver = params[0];
    for (params[1..]) |p| if (std.mem.startsWith(u8, b.ws.interner.get(p.name), "__cap_")) return b.unknown("implicit capability");
    if (shared and receiver.self_is_mut) return b.unknown("mutable receiver");
    if (dynamic) {
        if (!receiver.self_is_ref) return b.unknown("dyn receiver");
    } else if (ty != sig.owner_type_id) return b.unknown("generic impl");
    if (sig.inputs.len != 0) return b.unknown("impl Trait method input");
    const result = concrete(b, sig.ret_ty);
    if (result == poison) return poison;
    for (params[1..]) |p| if (concrete(b, p.ty) == poison) return poison;
    const args = b.ast.callArgs(n);
    if (args.len != params.len - 1) return arity(b, n, params.len - 1, args.len);
    for (params[1..], args) |p, arg| {
        if (try b.expr(arg, p.ty) == poison) return poison;
    }
    return result;
}

fn arity(b: anytype, n: u32, want: usize, got: usize) E!u32 {
    try b.fail(b.tok[n], "E0061", try std.fmt.allocPrint(b.a, "method expected {d} arguments, found {d}", .{ want, got }));
    return poison;
}

fn checkArgs(b: anytype, n: u32, params: []const u32, result: u32) E!u32 {
    const args = b.ast.callArgs(n);
    if (args.len != params.len) return arity(b, n, params.len, args.len);
    for (args, params) |arg, param| {
        if (try b.expr(arg, param) == poison) return poison;
    }
    return result;
}

const IntegerMethod = enum {
    count_ones,
    count_zeros,
    trailing_zeros,
    trailing_ones,
    leading_ones,
    leading_zeros,
    ilog2,
    ilog10,
    reverse_bits,
    swap_bytes,
    to_le,
    to_be,
    wrapping_neg,
    wrapping_abs,
    abs,
    signum,
    is_positive,
    is_negative,
    is_power_of_two,
    rotate_left,
    rotate_right,
    wrapping_shl,
    wrapping_shr,
    pow,
    wrapping_pow,
    saturating_pow,
    wrapping_add,
    wrapping_sub,
    wrapping_mul,
    wrapping_div,
    wrapping_rem,
    saturating_add,
    saturating_sub,
    saturating_mul,
    saturating_div,
    rem_euclid,
    div_euclid,
    ilog,
};

// Rust 1.99 core::num integer declarations without local signatures,
// plus prelude traits. Do not diagnose absence for these names.
const Prelude = enum {
    to_string,
    clone,
    clone_from,
    into,
    try_into,
    eq,
    ne,
    gt,
    ge,
    lt,
    le,
    partial_cmp,
    cmp,
    min,
    max,
    clamp,
    abs_diff,
    as_ascii,
    as_ascii_unchecked,
    bit_width,
    borrowing_sub,
    carrying_add,
    carrying_carryless_mul,
    carrying_mul,
    carrying_mul_add,
    carryless_mul,
    cast_signed,
    cast_unsigned,
    checked_abs,
    checked_add,
    checked_add_signed,
    checked_add_unsigned,
    checked_cast_signed,
    checked_cast_unsigned,
    checked_div,
    checked_div_euclid,
    checked_div_exact,
    checked_ilog,
    checked_ilog10,
    checked_ilog2,
    checked_isqrt,
    checked_mul,
    checked_neg,
    checked_next_multiple_of,
    checked_next_power_of_two,
    checked_pow,
    checked_rem,
    checked_rem_euclid,
    checked_shl,
    checked_shr,
    checked_signed_diff,
    checked_sub,
    checked_sub_signed,
    checked_sub_unsigned,
    clamp_magnitude,
    deposit_bits,
    div_ceil,
    div_exact,
    div_floor,
    eq_ignore_ascii_case,
    escape_ascii,
    extract_bits,
    from_be,
    from_be_bytes,
    from_le,
    from_le_bytes,
    from_ne_bytes,
    from_str_radix,
    funnel_shl,
    funnel_shr,
    highest_one,
    is_ascii,
    is_ascii_alphabetic,
    is_ascii_alphanumeric,
    is_ascii_control,
    is_ascii_digit,
    is_ascii_graphic,
    is_ascii_hexdigit,
    is_ascii_lowercase,
    is_ascii_octdigit,
    is_ascii_punctuation,
    is_ascii_uppercase,
    is_ascii_whitespace,
    is_multiple_of,
    is_utf16_surrogate,
    isolate_highest_one,
    isolate_lowest_one,
    isqrt,
    lowest_one,
    make_ascii_lowercase,
    make_ascii_uppercase,
    max_value,
    midpoint,
    min_value,
    next_multiple_of,
    next_power_of_two,
    overflowing_abs,
    overflowing_add,
    overflowing_add_signed,
    overflowing_add_unsigned,
    overflowing_div,
    overflowing_div_euclid,
    overflowing_mul,
    overflowing_neg,
    overflowing_pow,
    overflowing_rem,
    overflowing_rem_euclid,
    overflowing_shl,
    overflowing_shr,
    overflowing_sub,
    overflowing_sub_signed,
    overflowing_sub_unsigned,
    saturating_abs,
    saturating_add_signed,
    saturating_add_unsigned,
    saturating_cast_signed,
    saturating_cast_unsigned,
    saturating_neg,
    saturating_sub_signed,
    saturating_sub_unsigned,
    shl_exact,
    shr_exact,
    strict_abs,
    strict_add,
    strict_add_signed,
    strict_add_unsigned,
    strict_cast_signed,
    strict_cast_unsigned,
    strict_div,
    strict_div_euclid,
    strict_mul,
    strict_neg,
    strict_pow,
    strict_rem,
    strict_rem_euclid,
    strict_shl,
    strict_shr,
    strict_sub,
    strict_sub_signed,
    strict_sub_unsigned,
    to_ascii_lowercase,
    to_ascii_uppercase,
    to_be_bytes,
    to_le_bytes,
    to_ne_bytes,
    unbounded_shl,
    unbounded_shr,
    unchecked_add,
    unchecked_disjoint_bitor,
    unchecked_div_exact,
    unchecked_funnel_shl,
    unchecked_funnel_shr,
    unchecked_mul,
    unchecked_neg,
    unchecked_shl,
    unchecked_shl_exact,
    unchecked_shr,
    unchecked_shr_exact,
    unchecked_sub,
    unsigned_abs,
    widening_carryless_mul,
    widening_mul,
    wrapping_add_signed,
    wrapping_add_unsigned,
    wrapping_div_euclid,
    wrapping_next_power_of_two,
    wrapping_rem_euclid,
    wrapping_sub_signed,
    wrapping_sub_unsigned,
};

fn integer(b: anytype, n: u32, ty: u32, sym: t.SymId) E!u32 {
    const token = b.tok[n];
    const name = b.text(token);
    const signed = b.ctx.isSigned(ty);
    if (std.meta.stringToEnum(IntegerMethod, name)) |method| {
        return switch (method) {
            .count_ones, .count_zeros, .trailing_zeros, .trailing_ones, .leading_ones, .leading_zeros, .ilog2, .ilog10 => checkArgs(b, n, &.{}, t.TY_U32),
            .reverse_bits, .swap_bytes, .to_le, .to_be, .wrapping_neg => checkArgs(b, n, &.{}, ty),
            .abs, .wrapping_abs, .signum => if (signed) checkArgs(b, n, &.{}, ty) else b.unknown("unsigned extension method"),
            .is_positive, .is_negative => if (signed) checkArgs(b, n, &.{}, t.TY_BOOL) else b.unknown("unsigned extension method"),
            .is_power_of_two => if (!signed) checkArgs(b, n, &.{}, t.TY_BOOL) else b.unknown("signed extension method"),
            .rotate_left, .rotate_right, .wrapping_shl, .wrapping_shr, .pow, .wrapping_pow, .saturating_pow => checkArgs(b, n, &.{t.TY_U32}, ty),
            .wrapping_add, .wrapping_sub, .wrapping_mul, .wrapping_div, .wrapping_rem, .saturating_add, .saturating_sub, .saturating_mul, .saturating_div, .rem_euclid, .div_euclid => checkArgs(b, n, &.{ty}, ty),
            .ilog => checkArgs(b, n, &.{ty}, t.TY_U32),
        };
    }
    if (!b.closed) return b.unknown("integer extension method");
    const owner = b.ctx.builtinOwner(ty) orelse return b.unknown("primitive owner");
    if (b.ws.interner.lookup(owner)) |key| {
        if (b.res.methodAt(.{ .builtin = key }, b.sourceName(token, sym))) |item| return invoke(b, n, item, ty, false, false);
    }
    if (sym != .empty or std.meta.stringToEnum(Prelude, name) != null) return b.unknown("integer trait method");

    var candidate: ?S = null;
    for (std.meta.fieldNames(IntegerMethod)) |spelling| {
        if (!near(name, spelling)) continue;
        if (candidate != null) {
            candidate = null;
            break;
        }
        candidate = spelling;
    }
    const hint = if (candidate) |h| try std.fmt.allocPrint(b.a, "; did you mean `{s}`?", .{h}) else "";
    try b.fail(token, "E0599", try std.fmt.allocPrint(b.a, "expected a method of `{s}`, found no method named `{s}`{s}", .{ owner, name, hint }));
    return poison;
}
