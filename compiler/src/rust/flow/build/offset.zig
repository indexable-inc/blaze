//! `offset_of!`: one call of the library's intrinsic for each field of the path, and their sum. The instance
//! knows the layout, so the calls stay calls until then.
const std = @import("std");
const hir = @import("../../body/hir.zig");
const typed = @import("../../body/typed.zig");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const g = @import("../graph.zig");
const T = ty.Ty;

/// `function` is the intrinsic for the type that holds the field.
pub const Step = struct { function: T, field: u32 };

pub fn collect(a: std.mem.Allocator, solver: anytype, h: *const hir.Body, t: *const typed.Typed, x: @FieldType(hir.Node, "offset_of")) ![]const Step {
    const ts = solver.ts;
    const q = solver.q;
    const def = q.lang(.offset_of) orelse return error.GapOffset;
    if ((try q.generics(def)).count() != 1) return error.GapOffset;
    const names = h.list(x.fields);
    const out = try a.alloc(Step, names.len);
    var value = try fold.erase(ts, t.ty_nodes[@backingInt(x.ty)]);
    for (names, out) |name, *step| {
        if (ts.flags(value).has_alias and (try solver.normalize(&value)).status != .yes) return error.GapOffset;
        const args = try ts.list(&.{.of(.ty, value)});
        step.function = try ts.make(.{ .fn_def = .{ .def = def, .args = args } });
        switch (ts.get(value)) {
            .adt => |adt| {
                const info = try q.adt(adt.def);
                if (info.kind == .enum_) return error.GapOffset;
                const fields = info.variants[0].fields;
                step.field = for (fields, 0..) |f, i| {
                    if (q.name(f) == name) break @intCast(i);
                } else try position(q.text(name), fields.len);
                value = try fold.erase(ts, try fold.subst(ts, try q.typeOf(fields[step.field]), adt.args));
            },
            .tuple => |tuple| {
                const elems = ts.items(tuple.elems);
                step.field = try position(q.text(name), elems.len);
                value = elems[step.field].term();
            },
            else => return error.GapOffset,
        }
    }
    return out;
}

fn position(text: []const u8, count: usize) !u32 {
    const i = std.fmt.parseUnsigned(u32, text, 10) catch return error.InvalidField;
    return if (i < count) i else error.InvalidField;
}

pub fn emit(s: anytype, i: usize, d: g.Place) anyerror!void {
    const steps = s.facts.offsets.get(i) orelse return error.GapOffset;
    const o = s.h.expr_origins[i];
    var sum: ?g.Place = null;
    for (steps, 1..) |step, n| {
        const last = n == steps.len;
        const at = if (last and sum == null) d else try s.temp(.usize, o);
        try @import("format.zig").call(s, step.function, &.{ try number(s.ts, 0), try number(s.ts, step.field) }, at, o);
        if (sum) |before| {
            const next = if (last) d else try s.temp(.usize, o);
            try s.assign(next, .{ .binary = .{ .op = .add, .lhs = .{ .copy = before }, .rhs = .{ .copy = at } } }, o);
            sum = next;
        } else sum = at;
    }
    if (sum == null) return error.GapOffset;
}

fn number(ts: ty.Types, n: u32) !g.Operand {
    const u: T = .prim(.u32);
    return .{ .constant = .{ .ty = u, .value = .{ .term = try ts.make(.{ .ct_int = .{ .ty = u, .w0 = n, .w1 = 0, .w2 = 0, .w3 = 0 } }) } } };
}
