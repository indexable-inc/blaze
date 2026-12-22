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
            const value = if (c.q.kind(d) == .anon_const) try c.anonymous(d, null) else try c.q.typeOf(d);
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

pub fn format(c: anytype, x: *const h.Format) anyerror!T {
    const d = c.q.lang(.format_arguments) orelse return error.MissingFormatArguments;
    for (x.args) |e| _ = try c.expr(e, null);
    for (x.pieces) |piece| switch (piece) {
        .text => {},
        .arg => |p| {
            if (p.index >= x.args.len) return error.FormatArgumentIndex;
            const e = x.args[p.index];
            const value = c.expr_ty[@backingInt(e)];
            const args = try c.ts.list(&.{.of(.ty, value)});
            const pred = try c.ts.make(.{ .is_trait = .{ .trait = p.trait, .args = args, .regions = 0, .constness = .not, .polarity = .positive } });
            try c.pending.append(c.a, .{ .at = e, .pred = pred });
            for ([_]h.Format.Count{ p.options.width, p.options.precision }) |count| {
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
    for (c.b.list(x.fields)) |name| {
        switch (c.ts.get(value)) {
            .adt => |a| {
                const fs = try body.fields(c, a.def);
                const i = c.field_index.get(.{ .owner = a.def, .name = name }) orelse return c.fault(e, .no_field, value, .err);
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
    }
    return .usize;
}

// Item type queries address nodes in the owner's buffer. Macro input
// paths live in their own buffer and must use its resolution instead.
pub fn expandedType(c: anytype, place: @import("../../names/defs.zig").Place) anyerror!T {
    const tree = &c.q.src(c.b.owner, place).tree;
    if (tree.tag(place.node) != .ty_path) return error.ExpandedBodyType;
    const p = tree.as(.ty_path, place.node).path;
    const x = tree.as(.path, p);
    for (tree.list(x.segments)) |segment| if (tree.as(.segment, segment).args != .none) return error.ExpandedTypeArguments;
    const r = c.q.db.crates[c.b.owner.crate].path(.{ .buffer = place.buffer, .node = p }) orelse return error.UnresolvedExpandedType;
    if (r.unresolved != 0) return error.ExpandedAssociatedType;
    return switch (r.res) {
        .prim => |prim| .prim(prim),
        .def => |d| switch (c.q.kind(d)) {
            .param_type => c.q.param(d),
            .struct_, .enum_, .union_, .type_alias => if ((try c.q.generics(d)).count() == 0) c.q.typeOf(d) else error.ExpandedTypeParameters,
            else => error.ExpandedTypeItem,
        },
        else => error.ExpandedTypePath,
    };
}
