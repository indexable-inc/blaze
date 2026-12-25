const std = @import("std");
const h = @import("../hir.zig");
const ty = @import("../../types/ty.zig");
const T = ty.Term;
const t = @import("../typed.zig");
const ops = @import("ops.zig");
const body = @import("mod.zig");

pub fn assembly(c: anytype, x: *const h.Asm) anyerror!T {
    var branches = false;
    for (x.operands) |op| switch (op) {
        .in => |v| try inputValue(c, v.value),
        .out => |v| if (v.place.unwrap()) |p| {
            try ops.place(c, p);
            _ = try c.expr(p, null);
        },
        .in_out => |v| {
            const p = v.place.unwrap() orelse {
                try inputValue(c, v.value);
                continue;
            };
            if (p == v.value) _ = try c.expr(p, null) else {
                try inputValue(c, v.value);
                _ = try c.expr(p, null);
            }
            try ops.place(c, p);
        },
        .const_ => |d| {
            const value = if (c.q.kind(d) == .anon_const)
                c.table.shallow(try c.anonymous(d, null))
            else
                try c.q.typeOf(d);
            if (c.ts.tag(value) == .infer and c.ts.field(value, .infer, .kind) == .int) continue;
            if (!ops.integer(ops.class(c.ts, value))) return error.AssemblyConstantType;
        },
        .sym => |p| {
            if (p.base != .res or p.base.res != .def or p.rest.len != 0 or p.args.len != 0) {
                return error.AssemblySymbolPath;
            }
            const d = p.base.res.def;
            switch (c.q.kind(d)) {
                .fn_ => if ((try c.q.generics(d)).count() != 0) return error.GenericAssemblySymbol,
                .static => {},
                else => return error.AssemblySymbolKind,
            }
        },
        .label => |e| {
            branches = true;
            _ = try c.expr(e, .unit);
        },
    };
    return if (x.kind != .inline_ or (x.options.noreturn and !branches)) .never else .unit;
}

/// A value that is only read: a reference is passed as a pointer, and the name of a function as one to it.
fn inputValue(c: anytype, e: h.Expr) !void {
    const from = try @import("calls.zig").known(c, try c.expr(e, null));
    const to = try passed(c, from);
    if (to != from) _ = try ops.coerce(c, e, from, to);
}

fn passed(c: anytype, v: T) !T {
    return switch (c.ts.get(v)) {
        .ref => |r| c.ts.make(.{ .ptr = .{ .ty = r.ty, .mutability = r.mutability } }),
        .fn_def => |f| @import("calls.zig").pointer(c, f.def, f.args),
        else => v,
    };
}

/// The operands have types that their registers take, and the two halves of a split register agree.
pub fn validate(c: anytype, x: *const h.Asm) !void {
    for (x.operands) |op| switch (op) {
        .in => |v| _ = try operand(c, v.reg, v.value, .input),
        .out => |v| if (v.place.unwrap()) |p| {
            _ = try operand(c, v.reg, p, .place);
        },
        .in_out => |v| {
            const place = v.place.unwrap();
            const a = try operand(c, v.reg, v.value, if (place == v.value) .place else .input);
            if (place) |p| if (!std.meta.eql(a, try operand(c, v.reg, p, .place))) return error.AssemblyRegisterWidth;
        },
        .const_, .sym, .label => {},
    };
}

fn operand(c: anytype, reg: anytype, e: h.Expr, use: enum { input, place }) !registers.Value {
    const own = c.expr_ty[@backingInt(e)];
    const v = try registers.value(c, if (use == .input) try passed(c, own) else own);
    try registers.takes(c.q.text(reg.name), reg.explicit, v);
    if (registers.feature(c.q.text(reg.name), reg.explicit, v)) |x| {
        if (!@import("../../items/processor.zig").has(c.q, c.b.owner, x)) return error.AssemblyTargetFeature;
    }
    return v;
}

const registers = @import("registers.zig");
const ids = @import("../../ids.zig");

pub fn formatConstructor(q: anytype, name: ids.Symbol) !ids.Def {
    const owner = q.lang(.format_argument) orelse return error.MissingFormatArgument;
    var found: ?ids.Def = null;
    for (q.inherentItems(.{ .def = owner }, name)) |item| {
        if (q.kind(item) != .assoc_fn) continue;
        if (found != null) return error.AmbiguousFormatConstructor;
        found = item;
    }
    return found orelse error.MissingFormatConstructor;
}

pub fn format(c: anytype, x: *const h.Format) anyerror!T {
    const d = c.q.lang(.format_arguments) orelse return error.MissingFormatArguments;
    for (x.args) |e| _ = try c.expr(e, null);
    for (x.pieces) |piece| switch (piece) {
        .text => {},
        .arg => |p| {
            if (p.index >= x.args.len) return error.FormatArgumentIndex;
            const e = x.args[p.index];
            const value = c.expr_ty[@backingInt(e)];
            const calls = @import("calls.zig");
            const ctor = try formatConstructor(c.q, p.constructor);
            const args = try calls.freshArgs(c, ctor);
            const sig = c.ts.get(try calls.signature(c, ctor, args)).sig;
            const terms = c.ts.items(sig.tys);
            if (terms.len != 2) return error.FormatConstructorSignature;
            const input = c.ts.get(terms[0].term());
            if (input != .ref or input.ref.mutability != .not) return error.FormatConstructorSignature;
            if (!try @import("../../types/relate.zig").eq(&c.table, value, input.ref.ty)) {
                return error.FormatConstructorInput;
            }
            try calls.bounds(c, e, ctor, args);
            for ([_]h.Format.Amount{ p.options.width, p.options.precision }) |count| {
                if (count != .arg) continue;
                if (count.arg >= x.args.len) return error.FormatCountIndex;
                const at = x.args[count.arg];
                // The library's constructor takes a `&usize`, so `width` can be any reference to one.
                var actual = try calls.known(c, c.expr_ty[@backingInt(at)]);
                while (c.ts.get(actual) == .ref) actual = try calls.known(c, c.ts.field(actual, .ref, .ty));
                // An overloaded `Deref` coerces too.
                if (c.ts.tag(actual) == .adt) return error.GapFormatCountDeref;
                if (!try @import("../../types/relate.zig").eq(&c.table, actual, .usize)) {
                    return c.fault(at, .mismatched_types, actual, .usize);
                }
            }
        },
    };
    const g = try c.q.generics(d);
    for (g.own) |param| if (param.sort != .region) return error.FormatArgumentsParameters;
    return c.ts.make(.{ .adt = .{ .def = d, .args = try @import("calls.zig").freshArgs(c, d) } });
}

pub fn offset(c: anytype, e: h.Expr, x: @FieldType(h.Node, "offset_of")) anyerror!T {
    // An offset is the same for all lifetimes.
    _ = try c.lowered(x.ty, null);
    var value = c.ty_nodes[@backingInt(x.ty)];
    var root = c.b.owner;
    while (c.q.parent(root)) |up| root = up;
    const start = c.offsets.items.len;
    const names = c.b.list(x.fields);
    var at: usize = 0;
    while (at < names.len) : (at += 1) {
        value = try @import("calls.zig").known(c, value);
        var step: t.Offset = .{ .ty = value, .variant = 0, .field = undefined };
        switch (c.ts.get(value)) {
            .adt => |a| {
                const adt = try c.q.adt(a.def);
                if (adt.kind == .enum_) {
                    if (!try c.q.enables(root, "offset_of_enum")) return c.fault(e, .other, value, .err);
                    step.variant = for (adt.variants, 0..) |v, i| {
                        if (c.q.name(v.def) == names[at]) break @intCast(i);
                    } else return c.fault(e, .other, value, .err);
                    // A variant is no place of its own.
                    at += 1;
                    if (at == names.len) return c.fault(e, .other, value, .err);
                }
                const variant = adt.variants[step.variant];
                const fs = try body.indexFields(c, variant.def, variant.fields);
                step.field = try body.fieldIndex(c, variant.def, fs, names[at]) orelse
                    return c.fault(e, .no_field, value, .err);
                const f = fs[step.field];
                if (adt.kind != .enum_ and !try @import("../visibility.zig").visible(c.q, f, c.b.owner)) {
                    return c.fault(e, .private, value, .err);
                }
                value = try body.fieldType(c, f, a.args);
            },
            .tuple => |tuple| {
                step.field = std.fmt.parseUnsigned(u32, c.q.text(names[at]), 10) catch
                    return c.fault(e, .no_field, value, .err);
                const elems = c.ts.items(tuple.elems);
                if (step.field >= elems.len) return c.fault(e, .no_field, value, .err);
                value = elems[step.field].term();
            },
            else => return error.OffsetOfBase,
        }
        try c.offsets.append(c.a, step);
        // A slice's alignment is known, so its place is too.
        const slice = c.ts.tag(value) == .slice or value == T.prim(.str);
        if (slice and try c.q.enables(root, "offset_of_slice")) continue;
        const tr = c.q.lang(.sized) orelse continue;
        try c.pending.append(c.a, .{ .at = e, .pred = try c.ts.traitGoal(tr, try c.ts.list(&.{.of(.ty, value)})) });
    }
    c.resolution[@backingInt(e)] = .{ .offset = .{
        .start = @intCast(start),
        .len = @intCast(c.offsets.items.len - start),
    } };
    return .usize;
}
