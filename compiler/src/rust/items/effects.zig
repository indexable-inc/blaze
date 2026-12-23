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
    return (try marks(q, d)).set;
}

const Marks = struct { set: std.EnumSet(Mark) = .empty, trusted: Row = 0 };

fn marks(q: anytype, d: Def) !Marks {
    var result: Marks = .{};
    for (q.attrs(d)) |place| {
        const tree = &q.src(d, place).tree;
        if (tree.tag(place.node) != .attr) continue;
        const attr = tree.as(.attr, place.node);
        const segments = tree.list(tree.as(.path, attr.path).segments);
        if (segments.len != 2) continue;
        const words = q.src(d, place).tokens.text;
        if (!std.mem.eql(u8, q.text(words.at(@backingInt(tree.token(segments[0])))), "blaze")) continue;
        const m = effect.mark(q.text(words.at(@backingInt(tree.token(segments[1]))))) orelse continue;

        if (attr.args.start != attr.args.end) {
            switch (m) {
                .pure, .noalloc, .nopanic, .nonblocking => {},
                else => return error.GapEffectArguments,
            }
            const i = @backingInt(attr.args.start);
            const tags = q.src(d, place).tokens.tags[i..@backingInt(attr.args.end)];
            if ((tags.len != 5 and !(tags.len == 6 and tags[4] == .comma)) or tags[0] != .l_paren or
                tags[1] != .ident or !std.mem.eql(u8, q.text(words.at(i + 1)), "trusted") or tags[2] != .eq or
                (tags[3] != .str_lit and tags[3] != .raw_str_lit) or tags[tags.len - 1] != .r_paren) return error.GapEffectArguments;
            const reason = @import("../syntax/lexer.zig").unescapeStringLit(q.a, q.text(words.at(i + 3)), @fromBackingInt(@backingInt(tags[3]))) catch |err| switch (err) {
                error.OutOfMemory => return err,
                else => return error.GapEffectArguments,
            };
            defer q.a.free(reason);
            var at: usize = 0;
            while (at < reason.len) {
                if (std.ascii.isWhitespace(reason[at])) {
                    at += 1;
                } else at += @import("../syntax/lex_scan.zig").isUnicodeWhitespace(reason, at) orelse break;
            } else return error.GapEffectArguments;
            result.trusted |= ~effect.limit(m);
        }
        result.set.insert(m);
    }
    return result;
}

pub fn declared(q: anytype, d: Def, foreign: bool) !Row {
    return (try contract(q, d, foreign)).allowed;
}

pub fn contract(q: anytype, d: Def, foreign: bool) !struct { allowed: Row, trusted: Row } {
    var allowed: Row = effect.all;
    const written = try marks(q, d);
    var iter = written.set.iterator();
    while (iter.next()) |m| allowed &= effect.limit(m);
    const node = q.node(d);
    if (node == .item_fn) {
        const range = node.item_fn.effects;
        if (range.start != range.end) {
            const v = q.db.crates[d.crate].view(q.column(d, .place).buffer);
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
            allowed &= row;
        } else allowed &= unwritten(q, d);
    }
    if (!foreign) if (q.parent(d)) |p| if (try within(q, p)) {
        allowed &= effect.limit(.sans_io);
    };
    return .{ .allowed = allowed, .trusted = written.trusted };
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
    if (q.db.crates[d.crate].options.edition != .blaze or tested(q, d)) return effect.all;
    return effect.all & ~effect.bit(.panic);
}

/// `#[test]`, or below `#[cfg(test)]`.
fn tested(q: anytype, d: Def) bool {
    if (data.hasAttribute(q, d, .@"test")) return true;
    var at: ?Def = d;
    while (at) |x| : (at = q.parent(x)) if (data.underTest(q, x)) return true;
    return false;
}
