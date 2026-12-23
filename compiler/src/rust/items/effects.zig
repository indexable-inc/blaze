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

const Attributes = struct { marks: std.EnumSet(Mark) = .empty, trusted: Row = 0 };

pub fn validatePure(q: anytype, d: Def) !void {
    if (q.kind(d) != .fn_) return q.fail(d, "only a free function can be declared `pure fn`");
    if ((try read(q, d)).trusted != 0) return q.fail(d, "a `pure fn` cannot use a trusted effect exemption");
}

fn read(q: anytype, d: Def) !Attributes {
    var result: Attributes = .{};
    for (q.attrs(d)) |place| {
        const tree = &q.src(d, place).tree;
        if (tree.tag(place.node) != .attr) continue;
        const attr = tree.as(.attr, place.node);
        const segments = tree.list(tree.as(.path, attr.path).segments);
        if (segments.len != 2) continue;
        const tokens = q.src(d, place).tokens;
        const words = tokens.text;
        if (!std.mem.eql(u8, q.text(words.at(@backingInt(tree.token(segments[0])))), "blaze")) continue;
        const m = effect.mark(q.text(words.at(@backingInt(tree.token(segments[1]))))) orelse continue;

        if (attr.args.start != attr.args.end) {
            switch (m) {
                .pure, .nopanic, .noalloc, .nonblocking => {},
                .sans_io, .linear, .consumes, .must_handle, .drop_with, .reflect => return error.GapEffectArguments,
            }
            const start = @backingInt(attr.args.start);
            const tags = tokens.tags[start..@backingInt(attr.args.end)];
            if ((tags.len != 5 and tags.len != 6) or tags[0] != .l_paren or tags[1] != .ident or
                !std.mem.eql(u8, q.text(words.at(start + 1)), "trusted") or tags[2] != .eq or
                (tags[3] != .str_lit and tags[3] != .raw_str_lit) or
                (tags.len == 6 and tags[4] != .comma) or tags[tags.len - 1] != .r_paren)
                return error.InvalidEffectArguments;
            if (!validReason(q.text(words.at(start + 3)), tags[3] == .raw_str_lit)) return error.InvalidEffectArguments;
            result.trusted |= ~effect.limit(m);
        }
        result.marks.insert(m);
    }
    return result;
}

/// A malformed escape must never grant trust. The ordinary literal decoder
/// recovers from unknown escapes, so check the token before accepting it.
fn validReason(token: []const u8, raw: bool) bool {
    const first = std.mem.indexOfScalar(u8, token, '"') orelse return false;
    const last = std.mem.lastIndexOfScalar(u8, token, '"') orelse return false;
    if (first >= last or (raw and first > 256) or token.len - last - 1 != std.mem.countScalar(u8, token[0..first], '#')) return false;
    const view = std.unicode.Utf8View.init(token[first + 1 .. last]) catch return false;
    var it = view.iterator();
    var nonblank = false;
    while (it.nextCodepoint()) |ch| {
        if (ch == '\r' and it.peekCodepoint() != '\n') return false;
        const cp: u21 = if (!raw and ch == '\\') switch (it.nextCodepoint() orelse return false) {
            '\\', '\'', '"', '0' => |escaped| escaped,
            '\n', 'n', 'r', 't' => continue,
            '\r' => if (it.nextCodepoint() == '\n') continue else return false,
            'x' => blk: {
                const hi = hex(&it) orelse return false;
                if (hi > 7) return false;
                break :blk hi * 16 + (hex(&it) orelse return false);
            },
            'u' => blk: {
                if (it.nextCodepoint() != '{') return false;
                var value: u32 = hex(&it) orelse return false;
                var digits: usize = 1;
                while (it.peekCodepoint() != '}') {
                    if (it.peekCodepoint() == '_') {
                        _ = it.nextCodepoint();
                        continue;
                    }
                    if (digits == 6) return false;
                    value = value * 16 + (hex(&it) orelse return false);
                    digits += 1;
                }
                _ = it.nextCodepoint();
                if (value > 0x10ffff or (value >= 0xd800 and value <= 0xdfff)) return false;
                break :blk @intCast(value);
            },
            else => return false,
        } else ch;
        switch (cp) {
            9...13, 32, 0x85, 0xa0, 0x1680, 0x2000...0x200a, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000 => {},
            else => nonblank = true,
        }
    }
    return nonblank;
}

fn hex(it: *std.unicode.Utf8Iterator) ?u8 {
    const cp = it.nextCodepoint() orelse return null;
    if (cp > 127) return null;
    return std.fmt.charToDigit(@intCast(cp), 16) catch null;
}

/// Checks in a trusted body still run. Only the promised effects stop at its boundary.
pub fn declared(q: anytype, d: Def, foreign: bool) !Row {
    const c = try contract(q, d, foreign);
    return c.allowed | c.trusted;
}

pub const Contract = struct { allowed: Row, trusted: Row };
pub fn contract(q: anytype, d: Def, foreign: bool) !Contract {
    // The compiler generates the runner inside the crate, but reporting test
    // results is outside its effect boundary. The tests keep their own checks.
    if (q.db.crates[d.crate].harness == d) return .{ .allowed = effect.all, .trusted = 0 };
    const attrs = try read(q, d);
    var allowed: Row = effect.all;
    var iter = attrs.marks.iterator();
    while (iter.next()) |m| allowed &= effect.limit(m);
    const node = q.node(d);
    if (node == .item_fn) {
        // Unlike #[blaze::pure], the function type promises an empty row.
        if (node.item_fn.flags.is_pure) {
            if (foreign) return q.fail(d, "a foreign function cannot be declared `pure fn`");
            return .{ .allowed = 0, .trusted = 0 };
        }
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
    return .{ .allowed = allowed, .trusted = attrs.trusted };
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
