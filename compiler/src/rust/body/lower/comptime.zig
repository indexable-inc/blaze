//! `inline for` keeps its shape. Its members are known only from types.
const h = @import("../hir.zig");
const t = @import("../../syntax/tree.zig");

fn mark(b: anytype) h.Unroll.Mark {
    return .{
        .expr = @intCast(b.exprs.items.len),
        .pat = @intCast(b.pats.items.len),
        .local = @intCast(b.locals.items.len),
    };
}

pub fn loop(b: anytype, i: t.Index, x: @FieldType(t.Node, "expr_for")) @import("mod.zig").Error!h.Expr {
    const src = &b.names.sources()[@backingInt(b.buffer)];
    const query = @import("../../names/defs.zig").Reflection.domain(src, b.symbols, x.iter);
    const domain = if (query) |r| if (r.from_value)
        try b.push(x.iter, .{ .borrow = .{ .value = try b.expr(r.args), .raw = false, .mutability = .not } })
    else
        try b.push(x.iter, .{ .path = try b.pathStore(.{
            .base = .{ .lang = switch (r.kind) {
                .variants => .blaze_variants,
                .fields => .blaze_fields,
            } },
            .args = try b.genericArgs(r.args, 0),
            .rest = &.{},
        }) }) else try b.expr(x.iter);
    const id = try b.push(i, .err);
    if (x.label != .none) try b.labels.put(b.a, b.placeOf(i), id);
    const outer = b.scope.target;
    b.scope.target = id;
    defer b.scope.target = outer;
    const u = try b.a.create(h.Unroll);
    u.index = b.unrolled;
    b.unrolled += 1;
    u.domain = domain;
    u.from_value = if (query) |r| r.from_value else false;
    u.first = mark(b);
    u.pat = try b.pat(x.pat, .{});
    u.body = try b.expr(x.body);
    u.last = mark(b);
    b.exprs.items[@backingInt(id)] = .{ .inline_for = u };
    return id;
}
