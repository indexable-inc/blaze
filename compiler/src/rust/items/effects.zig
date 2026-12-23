//! The effects a declaration allows: its `#[blaze::*]` attributes, its written row, or what its edition implies.
const std = @import("std");
const effect = @import("../effect.zig");
const Def = @import("../ids.zig").Def;
const Row = effect.Row;
const Mark = effect.Mark;
const Effect = effect.Effect;
const data = @import("data.zig");
const reads = @import("../types/reads.zig");

pub fn attributes(q: anytype, d: Def) !std.EnumSet(Mark) {
    return (try read(q, d)).marks;
}

const Attributes = struct {
    footprint: ?effect.Footprint = null,
    marks: std.EnumSet(Mark) = .empty,
    checked: std.EnumSet(Mark) = .empty,
};

pub fn footprint(q: anytype, d: Def) !?effect.Footprint {
    return (try read(q, d)).footprint;
}

fn read(q: anytype, d: Def) !Attributes {
    var result: Attributes = .{};
    for (q.attrs(d)) |place| {
        const tree = &q.src(d, place).tree;
        if (tree.tag(place.node) != .attr) continue;
        const attr = tree.as(.attr, place.node);
        const segments = tree.list(tree.as(.path, attr.path).segments);
        if (segments.len != 2) continue;
        const words = q.src(d, place).tokens.text;
        if (!std.mem.eql(u8, q.text(words.at(@backingInt(tree.token(segments[0])))), "blaze")) continue;
        const m = effect.mark(q.text(words.at(@backingInt(tree.token(segments[1]))))) orelse continue;

        result.marks.insert(m);
        if (attr.args.start == attr.args.end) {
            if (m == .footprint) return error.GapEffectArguments;
            result.checked.insert(m);
            continue;
        }
        const i = @backingInt(attr.args.start);
        const tags = q.src(d, place).tokens.tags[i..@backingInt(attr.args.end)];
        if (tags.len == 0 or tags[0] != .l_paren) return error.GapEffectArguments;
        switch (m) {
            .nopanic, .pure, .noalloc, .nonblocking => try trustReason(q, words, i + 1, tags[1..]),
            .footprint => {
                if (result.footprint != null or tags.len < 3 or tags[1] != .ident or tags[2] != .comma)
                    return error.GapEffectArguments;
                result.footprint = std.meta.stringToEnum(effect.Footprint, q.text(words.at(i + 1))) orelse return error.GapEffectArguments;
                try trustReason(q, words, i + 3, tags[3..]);
            },
            .sans_io, .linear, .consumes, .must_handle, .drop_with, .reflect, .module => return error.GapEffectArguments,
        }
    }
    return result;
}

fn trustReason(q: anytype, words: anytype, i: usize, tags: anytype) !void {
    if (tags.len != 4 or tags[0] != .ident or
        !std.mem.eql(u8, q.text(words.at(i)), "trusted") or tags[1] != .eq or
        (tags[2] != .str_lit and tags[2] != .raw_str_lit) or tags[3] != .r_paren)
        return error.GapEffectArguments;
    const reason = @import("../syntax/lexer.zig").unescapeStringLit(q.a, q.text(words.at(i + 2)), @fromBackingInt(@backingInt(tags[2]))) catch |err| switch (err) {
        error.InvalidLiteral => return error.GapEffectArguments,
        error.OutOfMemory => return error.OutOfMemory,
    };
    defer q.a.free(reason);
    if (reason.len == 0) return error.GapEffectArguments;
}

fn limit(marks: std.EnumSet(Mark)) Row {
    var allowed: Row = effect.all;
    var iter = marks.iterator();
    while (iter.next()) |m| allowed &= effect.limit(m);
    return allowed;
}

pub fn declared(q: anytype, d: Def, foreign: bool) !Row {
    return (try contract(q, d, foreign)).allowed;
}

pub const Contract = struct { allowed: Row, trusted: Row };

pub fn written(q: anytype, d: Def, range: @import("../syntax/tree.zig").Range) !Row {
    const v = q.fact(d, .shell).view(q.column(d, .place).buffer);
    var row: Row = 0;
    var i = @backingInt(range.start) + 2;
    while (i < @backingInt(range.end) - 1) : (i += 2) {
        const name = v.word(i);
        const mask = inline for (std.meta.tags(Effect)) |e| {
            if (std.mem.eql(u8, name, effect.word(e))) break effect.bit(e);
        } else return error.UnknownEffect;
        if (row & mask != 0) return error.DuplicateEffect;
        row |= mask;
    }
    return row;
}

pub fn contract(q: anytype, d: Def, foreign: bool) !Contract {
    // The `main` that runs a crate's tests is not in its text, so no rule of the crate is about it: it reads arguments,
    // prints and may panic. Each test it calls still keeps every rule.
    if (d == q.db.crates.inReuseKey()[d.crate].harness) return .{ .allowed = effect.all, .trusted = 0 };
    const attrs = try read(q, d);
    var allowed = limit(attrs.marks);
    // An independent, checked mark still requires proof, even where limits overlap.
    var trusted = ~allowed & limit(attrs.checked);
    const node = q.node(d);
    if (node == .item_fn) {
        if (node.item_fn.flags.pure) allowed = 0;
        const range = node.item_fn.effects;
        if (range.start != range.end) {
            allowed &= try written(q, d, range);
        } else allowed &= unwritten(q, d);
    }
    // The promise is about what the crate gives others. A test may report what it saw, and what it calls is held to it.
    if (!foreign and !tested(q, d)) if (q.parent(d)) |p| if (try within(q, p)) {
        allowed &= effect.limit(.sans_io);
        trusted &= effect.limit(.sans_io);
    };
    return .{ .allowed = allowed, .trusted = trusted };
}

/// Whether `module` or one around it is `sans_io`. Remembered: every function below asks.
fn within(q: anytype, module: Def) !bool {
    if (q.sans_io.get(module)) |known| {
        if (reads.from(q)) |r| {
            var at: ?Def = module;
            while (at) |m| : (at = q.parent(m)) r.fact(m, .shell);
        }
        return known;
    }
    const result = (try attributes(q, module)).contains(.sans_io) or if (q.parent(module)) |p| try within(q, p) else false;
    try q.sans_io.put(q.a, module, result);
    return result;
}

/// Effects a function may have when it writes no row. A panic is a surprise in `blaze-2026.11`, so only tests have it
/// unasked. In `blaze-2027` a row is a promise: without one the effects are inferred, and `blaze sig` prints them.
pub fn unwritten(q: anytype, d: Def) Row {
    if (q.db.crates.inReuseKey()[d.crate].options.edition != .blaze or tested(q, d)) return effect.all;
    return effect.all & ~effect.bit(.panic);
}

/// `#[test]`, or below `#[cfg(test)]`.
fn tested(q: anytype, d: Def) bool {
    if (data.hasAttribute(q, d, .@"test")) return true;
    var at: ?Def = d;
    while (at) |x| : (at = q.parent(x)) if (data.underTest(q, x)) return true;
    return false;
}
