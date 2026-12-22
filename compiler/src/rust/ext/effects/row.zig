const std = @import("std");
const rust = @import("../../mod.zig");
pub const Effect = enum(u4) { panic, alloc, block, diverge, io, @"suspend", positions, unbounded, state };
pub const Row = u9;
pub const all = std.math.maxInt(Row);
pub fn bit(e: Effect) Row {
    return @as(Row, 1) << @backingInt(e);
}
pub fn word(e: Effect) []const u8 {
    return @tagName(e);
}
pub const cycle = bit(.diverge) | bit(.unbounded);
const Mark = enum { noalloc, nonblocking, nopanic, pure, sans_io };
pub fn mark(name: []const u8) ?Mark {
    return std.meta.stringToEnum(Mark, name);
}
fn limit(m: Mark) Row {
    return switch (m) {
        .noalloc => ~bit(.alloc),
        .nonblocking => ~bit(.block),
        .nopanic => ~bit(.panic),
        .pure => bit(.panic) | bit(.alloc) | cycle,
        .sans_io => ~bit(.io),
    };
}

const Q = rust.session.Database.Worker;
const Def = rust.ids.Def;
fn marks(q: *Q, d: Def, inherited: bool) !Row {
    var allowed: Row = all;
    for (q.attrs(d)) |place| {
        const tree = &q.src(d, place).tree;
        if (tree.tag(place.node) != .attr) continue;
        const attr = tree.as(.attr, place.node);
        const segments = tree.list(tree.as(.path, attr.path).segments);
        if (segments.len != 2) continue;
        const v = q.db.crates[d.crate].view(place.buffer);
        if (!std.mem.eql(u8, v.word(@backingInt(tree.token(segments[0]))), "blaze")) continue;
        const m = mark(v.word(@backingInt(tree.token(segments[1])))) orelse continue;
        if (inherited and m != .sans_io) continue;
        if (attr.args.start != attr.args.end) return error.GapEffectArguments;
        allowed &= limit(m);
    }
    return allowed;
}
pub fn declared(q: *Q, d: Def, foreign: bool) !Row {
    var allowed = try marks(q, d, false);
    const node = q.node(d);
    if (node == .item_fn) {
        const range = node.item_fn.effects;
        if (range.start != range.end) {
            const v = q.db.crates[d.crate].view(q.row(d).place.buffer);
            var row: Row = 0;
            var i = @backingInt(range.start) + 2;
            while (i < @backingInt(range.end) - 1) : (i += 2) {
                const name = v.word(i);
                const mask = inline for (std.meta.tags(Effect)) |e| {
                    if (std.mem.eql(u8, name, word(e))) break bit(e);
                } else return error.UnknownEffect;
                if (row & mask != 0) return error.DuplicateEffect;
                row |= mask;
            }
            allowed &= row;
        } else allowed &= @import("../safe/mod.zig").unwritten(q, d);
    }
    if (!foreign) {
        var parent = q.parent(d);
        while (parent) |p| : (parent = q.parent(p)) allowed &= try marks(q, p, true);
    }
    return allowed;
}
