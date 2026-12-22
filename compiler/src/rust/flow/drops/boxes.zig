//! Reaches what a box owns through the pointer inside it, so that code
//! generation and evaluation only dereference references and pointers, and only measure those.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const g = @import("../graph.zig");
const ty = @import("../../types/ty.zig");
const types = @import("../../types/mod.zig");
const A = std.mem.Allocator;

pub fn lower(a: A, ts: ty.Types, solver: anytype, b: *const g.Body) !g.Body {
    var s = Boxes(@TypeOf(solver)){ .a = a, .ts = ts, .solver = solver, .b = b };
    for (b.statements) |stmt| try s.scan(stmt);
    for (b.operands) |op| try s.scan(op);
    for (b.blocks) |block| try s.scan(block.terminator);
    if (s.moved.count() == 0 and s.measured.count() == 0) return b.*;
    var out = b.*;
    out.projections = s.projections.items;
    out.statements = try s.copy(g.Statement, b.statements);
    out.operands = try s.copy(g.Operand, b.operands);
    const blocks = try a.dupe(g.BlockInfo, b.blocks);
    for (blocks) |*block| s.rewrite(&block.terminator);
    out.blocks = blocks;
    return out;
}

fn Boxes(comptime Solver: type) type {
    return struct {
        a: A,
        ts: ty.Types,
        solver: Solver,
        b: *const g.Body,
        /// The new path of each place that goes through a box.
        moved: IdMap(g.Place, g.Range) = .empty,
        /// The path to the pointer inside each box whose length or vtable is read. Elsewhere the same place is the box.
        measured: IdMap(g.Place, g.Range) = .empty,
        /// The fields from a box to its pointer.
        inside: IdMap(ty.Ty, []const g.Projection) = .empty,
        projections: std.ArrayList(g.Projection) = .empty,

        const S = @This();

        fn scan(s: *S, value: anytype) anyerror!void {
            const T = @TypeOf(value);
            if (T == g.Place) return s.place(value, false);
            if (T == g.Rvalue) if (measures(value)) |p| return s.place(p, true);
            switch (@typeInfo(T)) {
                .@"union" => switch (value) {
                    inline else => |payload| try s.scan(payload),
                },
                .@"struct" => inline for (comptime std.meta.fieldNames(T)) |name| try s.scan(@field(value, name)),
                .optional => if (value) |payload| try s.scan(payload),
                else => {},
            }
        }

        fn measures(value: g.Rvalue) ?g.Place {
            if (value != .unary or value.unary.op != .ptr_metadata) return null;
            return switch (value.unary.value) {
                .copy, .move => |p| p,
                .constant => null,
            };
        }

        fn place(s: *S, p: g.Place, measured: bool) !void {
            const path = s.b.projection(p);
            var t = s.b.locals[@backingInt(p.local)].ty;
            const boxed = for (path) |step| {
                if (step == .deref and s.ts.tag(t) == .adt) break true;
                t = try g.stepType(s.ts, t, step);
            } else measured and s.ts.tag(t) == .adt;
            const paths = if (measured) &s.measured else &s.moved;
            if (!boxed or paths.contains(p)) return;
            if (s.projections.items.len == 0) try s.projections.appendSlice(s.a, s.b.projections);
            const start = std.math.cast(u32, s.projections.items.len) orelse return error.TooManyDropProjections;
            t = s.b.locals[@backingInt(p.local)].ty;
            for (path) |step| {
                if (step == .deref and s.ts.tag(t) == .adt) try s.projections.appendSlice(s.a, try s.pointer(t));
                try s.projections.append(s.a, step);
                t = try g.stepType(s.ts, t, step);
            }
            if (measured and s.ts.tag(t) == .adt) try s.projections.appendSlice(s.a, try s.pointer(t));
            try paths.put(s.a, p, .{ .start = start, .len = std.math.cast(u32, s.projections.items.len - start) orelse return error.TooManyDropProjections });
        }

        fn pointer(s: *S, box: ty.Ty) ![]const g.Projection {
            if (s.inside.get(box)) |known| return known;
            var out: std.ArrayList(g.Projection) = .empty;
            var t = box;
            while (true) switch (s.ts.get(t)) {
                .ptr, .pattern => break,
                .adt => |adt| {
                    const info = try s.solver.q.adt(adt.def);
                    if (info.kind != .struct_ or info.variants[0].fields.len == 0 or out.items.len == 8) return error.GapBoxPointer;
                    t = try types.fold.erase(s.ts, try types.fold.subst(s.ts, try s.solver.q.typeOf(info.variants[0].fields[0]), adt.args));
                    _ = try s.solver.normalize(&t);
                    try out.append(s.a, .{ .field = .{ .index = 0, .ty = t } });
                },
                else => return error.GapBoxPointer,
            };
            try s.inside.put(s.a, box, out.items);
            return out.items;
        }

        fn copy(s: *S, comptime T: type, items: []const T) ![]const T {
            const out = try s.a.dupe(T, items);
            for (out) |*x| s.rewrite(x);
            return out;
        }

        fn rewrite(s: *S, value: anytype) void {
            const T = @typeInfo(@TypeOf(value)).pointer.child;
            if (T == g.Place) {
                if (s.moved.get(value.*)) |path| value.path = path;
                return;
            }
            if (T == g.Rvalue) if (measures(value.*)) |p| {
                if (s.measured.get(p)) |path| switch (value.unary.value) {
                    .copy, .move => |*q| q.path = path,
                    .constant => unreachable,
                };
                return;
            };
            switch (@typeInfo(T)) {
                .@"union" => switch (value.*) {
                    inline else => |*payload| s.rewrite(payload),
                },
                .@"struct" => inline for (comptime std.meta.fieldNames(T)) |name| s.rewrite(&@field(value, name)),
                .optional => if (value.*) |*payload| s.rewrite(payload),
                else => {},
            }
        }
    };
}
