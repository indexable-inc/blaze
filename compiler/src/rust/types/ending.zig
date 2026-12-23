//! The same associated error for signature inference and for the generated call.
const ty = @import("ty.zig");
const fold = @import("fold.zig");
const std = @import("std");
const T = ty.Ty;

/// A nonempty row means that ordinary Rust drop glue would miss an End.
/// Keep ! in the row so even an infallible leaf forces structural cleanup.
pub const Parts = struct {
    rows: @import("../map.zig").Map(T, Row) = .empty,

    const Row = struct {
        direct: bool = false,
        errors: []const T = &.{},
    };

    pub fn derived(p: *const Parts, t: T) bool {
        const row = p.rows.get(t) orelse return false;
        return !row.direct and row.errors.len != 0;
    }

    pub fn get(p: *Parts, solver: anytype, t: T, depth: usize) anyerror!Row {
        const ts = solver.ts;
        const k = ts.get(t);
        if (k != .adt and k != .tuple and k != .array) return .{};
        if (ts.flags(t).has_infer or ts.flags(t).has_err) return .{};
        if (p.rows.get(t)) |row| return row;
        if (depth >= 64) return error.GapAggregateDropDepth;
        const a = solver.table.a;
        try p.rows.put(a, t, .{});
        var row: Row = .{};
        defer p.rows.getPtr(t).?.* = row;
        var errors: std.ArrayList(T) = .empty;
        if (k == .array) {
            const len = ts.get(k.array.len);
            if (len == .ct_int and len.ct_int.w0 | len.ct_int.w1 | len.ct_int.w2 | len.ct_int.w3 == 0) return row;
            row.errors = (try p.get(solver, k.array.elem, depth + 1)).errors;
            return row;
        }
        if (k == .tuple) {
            for (ts.items(k.tuple.elems)) |arg| try p.add(solver, arg.term(), depth, &errors);
        } else {
            if (solver.q.lang(.drop)) |drop| {
                var impls = solver.q.implsOf(solver.table.home, drop, .of(ts, t));
                if (impls.next() != null) return row;
            }
            if (try lookup(solver, t)) |err| {
                row.direct = true;
                try errors.append(a, err);
            } else {
                const info = try solver.q.adt(k.adt.def);
                if (info.flags.manually_drop or info.kind == .union_) return row;
                for (info.variants) |variant| for (variant.fields) |field| {
                    try p.add(solver, try held(solver, field, k.adt.args), depth, &errors);
                };
            }
        }
        row.errors = errors.items;
        return row;
    }

    fn add(p: *Parts, solver: anytype, t: T, depth: usize, errors: *std.ArrayList(T)) !void {
        const child = try p.get(solver, t, depth + 1);
        for (child.errors) |err| {
            if (std.mem.indexOfScalar(T, errors.items, err) == null) try errors.append(solver.table.a, err);
        }
    }
};

/// The type of a field of a value with these arguments, as concrete as the bounds make it.
pub fn held(solver: anytype, field: @import("../ids.zig").Def, args: anytype) !ty.Ty {
    const ts = solver.ts;
    const written = try fold.erase(ts, try fold.subst(ts, try solver.q.typeOf(field), args));
    if (!ts.flags(written).has_alias) return written;
    var concrete = written;
    return if ((try solver.normalize(&concrete)).status == .yes) fold.erase(ts, concrete) else written;
}

pub fn lookup(solver: anytype, t: ty.Ty) !?ty.Ty {
    const ts = solver.ts;
    if (ts.tag(t) != .adt or ts.flags(t).has_infer) return null;
    const tr = solver.q.lang(.end) orelse return null;
    // The blanket implementation exposes explicit calls. Implicit cleanup
    // keeps the original Drop glue, including field drops and unwind edges.
    if (solver.q.lang(.drop)) |drop| {
        var destructors = solver.q.implsOf(solver.table.home, drop, .of(ts, t));
        if (destructors.next() != null) return null;
    }
    const args = try ts.list(&.{.of(.ty, t)});
    if (try solver.selectImpl(tr, args) == null) return null;
    const item = solver.q.lang(.end_error) orelse return error.MissingLangItem;
    var err = try ts.make(.{ .alias = .{ .kind = .projection, .def = item, .args = args } });
    if ((try solver.normalize(&err)).status != .yes) return error.UnwrittenBodyType;
    const result = try solver.table.resolve(err);
    if (ts.tag(result) == .alias or result.isLocal()) return error.UnwrittenBodyType;
    return result;
}
