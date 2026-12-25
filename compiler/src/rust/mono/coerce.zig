//! `Box<T>` to `Box<dyn Trait>` and every other `CoerceUnsized` struct: the same fields,
//! with the one pointer among them made wide.
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const code = @import("../code/lower.zig");
const places = @import("../code/places.zig");
const T = ty.Ty;
const Rewrite = @import("intrinsics.zig").Rewrite;
const records = @import("../code/records.zig");

pub fn structs(queue: anytype, r: *Rewrite, depth: u32) !void {
    for (r.blocks) |*block| {
        const range = block.statements;
        const found = for (try code.range(g.Statement, r.b.statements, range)) |stmt| {
            if (cast(r.ts, stmt) != null) break true;
        } else false;
        if (!found) continue;
        try r.start();
        block.statements = .{ .start = @intCast(r.statements.items.len), .len = 0 };
        for (range.start..range.start + range.len) |i| {
            const stmt = r.statements.items[i];
            if (cast(r.ts, stmt)) |c| {
                const value = try r.home(block, c.value);
                try fields(queue, r, block, stmt.assign.place, c.ty, value, try r.typeOf(.{ .move = value }), depth);
            } else try r.push(block, stmt);
        }
    }
}

fn cast(ts: ty.Types, stmt: g.Statement) ?@FieldType(g.Rvalue, "cast") {
    if (stmt != .assign or stmt.assign.value != .cast) return null;
    const c = stmt.assign.value.cast;
    return if (c.kind == .unsize and ts.tag(c.ty) == .adt) c else null;
}

fn fields(
    queue: anytype,
    r: *Rewrite,
    block: *g.BlockInfo,
    dest: g.Place,
    to: T,
    src: g.Place,
    from: T,
    depth: u32,
) anyerror!void {
    const ts = r.ts;
    if (from == to) {
        if (to != T.unit) try r.push(block, .{ .assign = .{ .place = dest, .value = .{ .use = .{ .move = src } } } });
        return;
    }
    switch (ts.get(to)) {
        .ref, .ptr => {
            try queue.dispatch.vtable(queue, try places.pointee(ts, from), try places.pointee(ts, to), depth);
            try r.push(block, .{ .assign = .{
                .place = dest,
                .value = .{ .cast = .{ .kind = .unsize, .value = .{ .move = src }, .ty = to } },
            } });
        },
        .pattern => |p| {
            if (ts.tag(from) != .pattern) return error.InvalidUnsize;
            const thin = ts.get(from).pattern.ty;
            const narrow = try r.temporary(block, thin, try r.transmute(queue, .{ .move = src }, thin));
            const wide = try r.temporary(block, p.ty, null);
            try fields(queue, r, block, wide, p.ty, narrow, thin, depth);
            try r.push(block, .{ .assign = .{
                .place = dest,
                .value = try r.transmute(queue, .{ .move = wide }, to),
            } });
        },
        .adt => |x| {
            if (ts.tag(from) != .adt or ts.get(from).adt.def != x.def) return error.InvalidUnsize;
            const old = try records.lookup(&queue.records, from);
            const new = try records.lookup(&queue.records, to);
            if (new.enumeration != null or new.overlay or old.fields.len != new.fields.len) return error.InvalidUnsize;
            // A marker of the pointee changes its type and has nothing to move.
            if (new.info.size == 0) return;
            for (old.fields, new.fields, 0..) |a, b, i| {
                const part = try r.extend(dest, &.{.{ .field = .{ .index = @intCast(i), .ty = b } }});
                const whole = try r.extend(src, &.{.{ .field = .{ .index = @intCast(i), .ty = a } }});
                try fields(queue, r, block, part, b, whole, a, depth);
            }
        },
        else => return error.InvalidUnsize,
    }
}
