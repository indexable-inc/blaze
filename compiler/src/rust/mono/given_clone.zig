//! Clone only the fields of the active variant. Calls use the requested
//! method again, so a field's written implementation still wins.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const T = ty.Ty;

pub fn emit(b: anytype, queue: anytype, key: T) !void {
    const ts = queue.ts;
    const t = ts.items(ts.get(key).fn_def.args)[0].term();
    const a = ts.get(t).adt;
    const adt = try queue.q.adt(a.def);
    const out = try b.local(t);
    const self = try b.local(try ts.make(.{ .ref = .{ .ty = t, .mutability = .not, .region = .re_erased } }));
    const first: ?usize = if (adt.kind == .enum_) try b.dispatch(self, adt) else null;
    var parts: std.ArrayList(T) = .empty;
    for (adt.variants, 0..) |v, i| {
        const variant: u32 = @intCast(i);
        if (first) |base| {
            b.targets.items[base + i].block = @fromBackingInt(std.math.cast(u32, b.blocks.items.len) orelse
                return error.TooManyGlueBlocks);
        }
        parts.clearRetainingCapacity();
        for (v.fields) |id| try parts.append(b.a, try queue.concrete(try queue.q.typeOf(id), a.args));
        try fields(b, queue, key, out, self, parts.items, if (first != null) variant else null, .{ .adt = .{
            .def = a.def,
            .variant = variant,
            .args = a.args,
        } });
    }
    try b.finish(queue, key, 1);
}

pub fn fields(
    b: anytype,
    queue: anytype,
    key: T,
    out: g.Local,
    self: g.Local,
    parts: []const T,
    variant: ?u32,
    kind: g.Aggregate,
) !void {
    const ts = queue.ts;
    const method = ts.get(key).fn_def.def;
    const base = b.blocks.items.len;
    const start = b.operands.items.len;
    const n = parts.len;
    const limit = std.math.maxInt(u32);
    if (base >= limit or n > (limit - base - 1) / 2) return error.TooManyGlueBlocks;
    if (start > limit or n > (limit - start) / 2) return error.TooManyOperands;
    // Keep the inputs and outputs contiguous, one range each.
    const operands = try b.operands.addManyAsSlice(b.a, 2 * n);
    const values = operands[n..];
    for (parts, 0..) |field, i| {
        const ref = try b.borrow(self, variant, @intCast(i), field, ts);
        const item = try ts.make(.{ .fn_def = .{ .def = method, .args = try ts.list(&.{.of(.ty, field)}) } });
        const result = try b.local(field);
        operands[i] = .{ .copy = .of(ref) };
        values[i] = .{ .move = .of(result) };
        try b.end(.{ .call = .{
            .callee = .{ .constant = .{ .ty = item, .value = .zero_sized } },
            .args = .{ .start = @intCast(start + i), .len = 1 },
            .dest = .of(result),
            .target = @fromBackingInt(@intCast(base + i + 1)),
            .unwind = if (b.unwind == .resume_ and i != 0)
                .{ .cleanup = @fromBackingInt(@intCast(base + n + i)) }
            else
                b.unwind,
        } });
    }
    try b.statements.append(b.a, .{ .assign = .{ .place = .of(out), .value = .{ .aggregate = .{
        .kind = kind,
        .fields = .{ .start = @intCast(start + n), .len = @intCast(n) },
    } } } });
    try b.end(.return_);
    // When clone i unwinds only [0, i) own values. Drop them last first.
    if (b.unwind == .resume_ and n > 1) {
        for (values[0 .. n - 1], 0..) |value, i| {
            try b.dropUnwinding(value.move.local, if (i == 0) base + 2 * n else base + n + i);
        }
        try b.resumeUnwinding();
    }
}
