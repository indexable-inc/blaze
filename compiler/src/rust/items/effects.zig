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
    denied: Row = 0,
    checked: Row = 0,
    exceptions: Row = 0,
    limits: Row = 0,
    origin: ?@import("../names/defs.zig").Place = null,
};

pub fn footprint(q: anytype, d: Def) !?effect.Footprint {
    return (try read(q, d)).footprint;
}

fn read(q: anytype, d: Def) !Attributes {
    return parse(q, d, 0);
}

pub fn describeLimit(q: anytype, d: Def, bit: Row, msg: *std.ArrayList(u8), a: std.mem.Allocator) !void {
    var at: ?Def = d;
    while (at) |owner| : (at = q.parent(owner)) {
        if (owner != d and q.kind(owner) != .module) continue;
        const place = (try parse(q, owner, bit)).origin orelse continue;
        if (try q.db.crates.unkept[owner.crate].find(place, null)) |spot|
            try msg.print(a, " (limit at {s}:{d})", .{ spot.file, spot.line() });
        return;
    }
    const package = q.db.crates.inReuseKey()[d.crate].options.limit;
    if (package.bits & bit != 0)
        try msg.print(a, " (limit at {s}:{d})", .{ package.file, package.line });
}

fn parse(q: anytype, d: Def, sought: Row) !Attributes {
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
        result.denied |= ~effect.limit(m);
        if (attr.args.start == attr.args.end) {
            if (m == .footprint or m == .limit or m == .may) return error.GapEffectArguments;
            result.checked |= ~effect.limit(m);
            continue;
        }
        const i = @backingInt(attr.args.start);
        const tags = q.src(d, place).tokens.tags[i..@backingInt(attr.args.end)];
        if (tags.len == 0 or tags[0] != .l_paren) return error.GapEffectArguments;
        switch (m) {
            .limit, .may => {
                if (tags.len < 3 or tags[tags.len - 1] != .r_paren) return error.GapEffectArguments;
                var bits: Row = 0;
                var trusted = false;
                var j: usize = 1;
                while (j < tags.len - 1) : (j += 2) {
                    if (tags[j] != .ident) return error.GapEffectArguments;
                    const name = q.text(words.at(i + j));
                    if (std.mem.eql(u8, name, "trusted")) {
                        if (bits == 0 or m == .may or q.kind(d) == .module) return error.GapEffectArguments;
                        try trustReason(q, words, i + j, tags[j..]);
                        trusted = true;
                        break;
                    }
                    const e = std.meta.stringToEnum(Effect, name) orelse return error.UnknownEffect;
                    if (bits & effect.bit(e) != 0) return error.DuplicateEffect;
                    bits |= effect.bit(e);
                    if (j + 1 < tags.len - 1 and tags[j + 1] != .comma) return error.GapEffectArguments;
                }
                if (m == .may) {
                    if (q.kind(d) != .fn_ and q.kind(d) != .assoc_fn) return error.GapEffectArguments;
                    result.exceptions |= bits;
                } else {
                    result.denied |= bits;
                    result.limits |= bits;
                    if (!trusted) {
                        result.checked |= bits;
                        if (bits & sought != 0) result.origin = place;
                    }
                }
            },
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
    const attrs = try read(q, d);
    var allowed = ~attrs.denied;
    // An independent, checked mark still requires proof, even where limits overlap.
    var trusted = attrs.denied & ~attrs.checked;
    const node = q.node(d);
    if (node == .item_fn) {
        if (node.item_fn.flags.pure) allowed = 0;
        const range = node.item_fn.effects;
        if (range.start != range.end) {
            allowed &= try written(q, d, range);
        } else allowed &= unwritten(q, d);
    }
    // A crate's rule is about what the crate says. The `main` that runs its tests is not in its text: it reads arguments
    // and prints, and each test it calls still keeps the rule.
    const crate = q.db.crates.inReuseKey()[d.crate];
    if (!foreign and d != crate.harness) if (q.parent(d)) |p| {
        const inherited = (try within(q, p) | crate.options.limit.bits) & ~attrs.exceptions;
        allowed &= ~inherited;
        trusted &= ~inherited;
    };
    return .{ .allowed = allowed, .trusted = trusted };
}

/// Cache the union, replaying the same shell reads on a hit.
fn within(q: anytype, module: Def) !Row {
    if (q.effect_limits.get(module)) |known| {
        if (reads.from(q)) |r| {
            var at: ?Def = module;
            while (at) |m| : (at = q.parent(m)) r.fact(m, .shell);
        }
        return known;
    }
    const attrs = try read(q, module);
    const here: Row = if (q.kind(module) == .module) attrs.limits else 0;
    const legacy: Row = if (attrs.marks.contains(.sans_io)) effect.bit(.io) else 0;
    const result = here | legacy | if (q.parent(module)) |p| try within(q, p) else 0;
    try q.effect_limits.put(q.a, module, result);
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
