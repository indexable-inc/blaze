const std = @import("std");
const h = @import("../hir.zig");
const ty = @import("../../types/ty.zig");
const T = ty.Term;
const ops = @import("ops.zig");
const body = @import("mod.zig");

pub fn assembly(c: anytype, x: *const h.Asm) anyerror!T {
    var branches = false;
    for (x.operands) |op| switch (op) {
        .in => |v| _ = try c.expr(v.value, null),
        .out => |v| if (v.place.unwrap()) |p| {
            try ops.place(c, p);
            _ = try c.expr(p, null);
        },
        .in_out => |v| {
            _ = try c.expr(v.value, null);
            if (v.place.unwrap()) |p| {
                try ops.place(c, p);
                if (p != v.value) _ = try c.expr(p, null);
            }
        },
        .const_ => |d| {
            const value = if (c.q.kind(d) == .anon_const) c.table.shallow(try c.anonymous(d, null)) else try c.q.typeOf(d);
            if (c.ts.tag(value) == .infer and c.ts.get(value).infer.kind == .int) continue;
            if (!ops.integer(ops.class(c.ts, value))) return error.AssemblyConstantType;
        },
        .sym => |p| {
            if (p.base != .res or p.base.res != .def or p.rest.len != 0 or p.args.len != 0) return error.AssemblySymbolPath;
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
    return if (x.options.noreturn and !branches) .never else .unit;
}

const Width = enum { byte, half, word, double, quad, pointer, float16, float32, float64, float128 };

fn width(ts: ty.Types, v: T) !Width {
    return switch (ts.get(v)) {
        .prim => |p| switch (p) {
            .i8, .u8 => .byte,
            .i16, .u16 => .half,
            .i32, .u32 => .word,
            .i64, .u64 => .double,
            .i128, .u128 => .quad,
            .isize, .usize => .pointer,
            .f16 => .float16,
            .f32 => .float32,
            .f64 => .float64,
            .f128 => .float128,
            .bool, .char, .str, .never => error.InvalidAssemblyOperand,
        },
        .fn_ptr => .pointer,
        .ptr => |p| if (ops.thin(ts, p.ty)) .pointer else error.AssemblyPointerMetadata,
        else => error.AssemblyOperandType,
    };
}

// Register class and ABI legality require a target. Here the two halves
// of a split register must agree even if their Rust types differ.
pub fn validate(c: anytype, x: *const h.Asm) !void {
    for (x.operands) |op| switch (op) {
        .in => |v| _ = try width(c.ts, c.expr_ty[@backingInt(v.value)]),
        .out => |v| if (v.place.unwrap()) |p| {
            _ = try width(c.ts, c.expr_ty[@backingInt(p)]);
        },
        .in_out => |v| {
            const a = try width(c.ts, c.expr_ty[@backingInt(v.value)]);
            if (v.place.unwrap()) |p| {
                const b = try width(c.ts, c.expr_ty[@backingInt(p)]);
                if (a != b) return error.AssemblyRegisterWidth;
            }
        },
        .const_, .sym, .label => {},
    };
}

const ids = @import("../../ids.zig");

pub fn formatConstructor(q: anytype, name: ids.Symbol) !ids.Def {
    const owner = q.lang(.format_argument) orelse return error.MissingFormatArgument;
    var found: ?ids.Def = null;
    for (q.inherentImpls(.{ .def = owner })) |parent| {
        for (q.children(parent)) |item| {
            if (q.kind(item) != .assoc_fn or q.name(item) != name) continue;
            if (found != null) return error.AmbiguousFormatConstructor;
            found = item;
        }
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
            if (!try @import("../../types/relate.zig").eq(&c.table, value, input.ref.ty)) return error.FormatConstructorInput;
            try calls.bounds(c, e, ctor, args);
            for ([_]h.Format.Amount{ p.options.width, p.options.precision }) |count| {
                if (count != .arg) continue;
                if (count.arg >= x.args.len) return error.FormatCountIndex;
                const at = x.args[count.arg];
                const actual = c.expr_ty[@backingInt(at)];
                if (!try @import("../../types/relate.zig").eq(&c.table, actual, .usize)) return c.fault(at, .mismatched_types, actual, .usize);
            }
        },
    };
    const g = try c.q.generics(d);
    for (g.own) |param| if (param.sort != .region) return error.FormatArgumentsParameters;
    return c.ts.make(.{ .adt = .{ .def = d, .args = try @import("calls.zig").freshArgs(c, d) } });
}

pub fn offset(c: anytype, e: h.Expr, x: @FieldType(h.Node, "offset_of")) anyerror!T {
    var value = try c.written(x.ty, .{ .expr = e });
    var root = c.b.owner;
    while (c.q.parent(root)) |up| root = up;
    for (c.b.list(x.fields)) |name| {
        switch (c.ts.get(value)) {
            .adt => |a| {
                const fs = try body.fields(c, a.def);
                const i = try body.fieldIndex(c, a.def, fs, name) orelse return c.fault(e, .no_field, value, .err);
                if (!try @import("../visibility.zig").visible(c.q, fs[i], c.b.owner)) return c.fault(e, .private, value, .err);
                value = try body.fieldType(c, fs[i], a.args);
            },
            .tuple => |tuple| {
                const i = std.fmt.parseUnsigned(u32, c.q.text(name), 10) catch return c.fault(e, .no_field, value, .err);
                const elems = c.ts.items(tuple.elems);
                if (i >= elems.len) return c.fault(e, .no_field, value, .err);
                value = elems[i].term();
            },
            else => return error.OffsetOfBase,
        }
        // A slice's alignment is known, so its place is too.
        const slice = c.ts.tag(value) == .slice or value == T.prim(.str);
        if (slice and @import("../../items/data.zig").hasFeature(c.q, root, "offset_of_slice")) continue;
        const tr = c.q.lang(.sized) orelse continue;
        try c.pending.append(c.a, .{ .at = e, .pred = try c.ts.make(.{ .is_trait = .{ .regions = 0, .trait = tr, .args = try c.ts.list(&.{.of(.ty, value)}), .polarity = .positive, .constness = .not } }) });
    }
    return .usize;
}

// Item projection search reads where-clause indices from the owner's
// declaration. They cannot index an expansion buffer, even for a nested
// generic argument. Explicit qualifications do not search those clauses.
pub fn checkBuffer(c: anytype, place: @import("../../names/defs.zig").Place, depth: u16) anyerror!void {
    if (depth >= 256) return error.BodyTypeDepth;
    const tree = @import("../../syntax/tree.zig");
    const tr = &c.q.src(c.b.owner, place).tree;
    const expanded = place.buffer != c.q.row(c.b.owner).place.buffer;
    switch (tr.get(place.node)) {
        .ty_macro => {
            const out = c.q.db.crates[c.b.owner.crate].output(place) orelse return error.UnexpandedBodyType;
            try checkBuffer(c, out, depth + 1);
        },
        inline .bound_use, .bound_trait, .path, .segment, .angle_args, .paren_args, .assoc_eq, .assoc_bound, .ty_path, .ty_ref, .ty_ptr, .ty_slice, .ty_array, .ty_tuple, .ty_union, .ty_via, .ty_paren, .ty_impl, .ty_dyn, .ty_fn, .param => |x, tag| {
            if (tag == .path and expanded) {
                if (x.qself != .none) {
                    if (x.trait_len == 0 or x.segments.len != x.trait_len + 1) return error.ExpandedAssociatedType;
                } else {
                    const part = c.q.db.crates[c.b.owner.crate].path(place) orelse return error.UnresolvedExpandedType;
                    if (part.unresolved != 0) return error.ExpandedAssociatedType;
                }
            }
            inline for (comptime std.meta.fieldNames(@TypeOf(x))) |field| {
                const child = @field(x, field);
                if (@TypeOf(child) == tree.List) {
                    for (tr.list(child)) |n| try checkBuffer(c, .{ .buffer = place.buffer, .node = n }, depth + 1);
                }
                if (@TypeOf(child) == tree.Index and child != .none) try checkBuffer(c, .{ .buffer = place.buffer, .node = child }, depth + 1);
            }
        },
        else => {},
    }
}
