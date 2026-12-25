//! The effects a declaration allows: its `#[blaze::*]` attributes, its written row, or what its edition implies.
const std = @import("std");
const effect = @import("../effect.zig");
const Def = @import("../ids.zig").Def;
const Row = effect.Row;
const Mark = effect.Mark;
const data = @import("data.zig");
const reads = @import("../types/reads.zig");
const Place = @import("../names/defs.zig").Place;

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
    origin: ?Place = null,

    /// What `#[blaze::limit(..)]` and `never`, or `#[blaze::may(..)]` and `may`, say.
    fn add(a: *Attributes, m: enum { limit, may }, bits: Row, checked: bool, sought: Row, place: Place) void {
        a.marks.insert(switch (m) {
            .limit => .limit,
            .may => .may,
        });
        if (m == .may) {
            a.exceptions |= bits;
            return;
        }
        a.denied |= bits;
        a.limits |= bits;
        if (!checked) return;
        a.checked |= bits;
        if (bits & sought != 0) a.origin = place;
    }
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
        const attrs = try parse(q, owner, bit);
        if (owner == d and attrs.exceptions & bit != 0 and attrs.checked & bit == 0) return;
        const place = attrs.origin orelse continue;
        if (try q.db.crates.forReport(owner.crate).find(place, null)) |spot|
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
        if (tree.tag(place.node) == .clause) {
            const clause = tree.as(.clause, place.node);
            const bits = effect.clause(q.db.symbols, q.src(d, place).tokens, clause.words) catch
                return error.GapEffectArguments;
            result.add(switch (clause.kind) {
                .never => .limit,
                .may => .may,
            }, bits, true, sought, place);
            continue;
        }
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
                const list = effect.arguments(q.db.symbols, q.src(d, place).tokens, attr.args, m) catch
                    return error.GapEffectArguments;
                const bits = list.bits;
                if (list.trust) |at| {
                    if (q.kind(d) == .module) return error.GapEffectArguments;
                    try trustReason(q, words, at, tags[at - i ..]);
                }
                if (m == .may) {
                    if (q.kind(d) != .fn_ and q.kind(d) != .assoc_fn) return error.GapEffectArguments;
                }
                result.add(if (m == .may) .may else .limit, bits, list.trust == null, sought, place);
            },
            .nopanic, .pure, .noalloc, .nonblocking => try trustReason(q, words, i + 1, tags[1..]),
            .footprint => {
                if (result.footprint != null or tags.len < 3 or tags[1] != .ident or tags[2] != .comma)
                    return error.GapEffectArguments;
                result.footprint = std.meta.stringToEnum(effect.Footprint, q.text(words.at(i + 1))) orelse
                    return error.GapEffectArguments;
                try trustReason(q, words, i + 3, tags[3..]);
            },
            .sans_io,
            .linear,
            .consumes,
            .must_handle,
            .drop_with,
            .reflect,
            .module,
            => return error.GapEffectArguments,
        }
    }
    return result;
}

fn trustReason(q: anytype, words: anytype, i: usize, tags: anytype) !void {
    if (tags.len != 4 or tags[0] != .ident or
        !std.mem.eql(u8, q.text(words.at(i)), "trusted") or tags[1] != .eq or
        (tags[2] != .str_lit and tags[2] != .raw_str_lit) or tags[3] != .r_paren)
        return error.GapEffectArguments;
    const reason = @import("../syntax/lexer.zig").unescapeStringLit(
        q.a,
        q.text(words.at(i + 2)),
        @fromBackingInt(@backingInt(tags[2])),
    ) catch |err| switch (err) {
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
        try effect.addWord(&row, v.word(i));
    }
    return row;
}

pub fn contract(q: anytype, d: Def, foreign: bool) !Contract {
    // The `main` that runs a crate's tests is not in its text, so no rule of the crate is about it: it reads arguments,
    // prints and may panic. Each test it calls still keeps every rule.
    if (d == q.db.crates.inReuseKey()[d.crate].harness) return .{ .allowed = effect.all, .trusted = 0 };
    const attrs = try read(q, d);
    var allowed = ~attrs.denied;
    // An independent, checked mark still requires proof, even where limits overlap.
    var trusted = attrs.denied & ~attrs.checked;
    const node = q.node(d);
    if (node == .item_fn) {
        if (node.item_fn.flags.pure) allowed = 0;
        const range = node.item_fn.effects;
        // A row is a promise. Without one the effects are inferred, and `blaze sig` prints them.
        if (range.start != range.end) allowed &= try written(q, d, range);
    }
    const crate = q.db.crates.inReuseKey()[d.crate];
    if (!foreign) {
        if (q.parent(d)) |p| {
            // Tests may report what they saw. Other inherited limits still cover migrated promises.
            const reporting: Row = if ((node == .item_fn and node.item_fn.flags.runner) or tested(q, d))
                effect.bit(.io)
            else
                0;
            const inherited = (try within(q, p) | crate.options.limit.bits) & ~(attrs.exceptions | reporting);
            allowed &= ~inherited;
            trusted &= ~inherited;
        }
    }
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

/// `#[test]`, or below `#[cfg(test)]`.
fn tested(q: anytype, d: Def) bool {
    if (data.hasAttribute(q, d, .@"test")) return true;
    var at: ?Def = d;
    while (at) |x| : (at = q.parent(x)) if (data.underTest(q, x)) return true;
    return false;
}
