//! Whether a number that its type cannot hold is wrong, or wraps. In our language it is wrong. In Rust it is wrong too,
//! by the lint `overflowing_literals`: the code can allow it, and no lint speaks of a package that somebody else
//! maintains.
const std = @import("std");
const ids = @import("../ids.zig");
const hir = @import("hir.zig");
const written = @import("written.zig");
pub const Level = @import("../package/model.zig").Overflowing;
const Tokens = @import("../syntax/tokens.zig").Tokens;
const tree = @import("../syntax/tree.zig");
const Symbols = @import("../symbols.zig").Symbols;

/// The level set by the attributes, or null if none names the lint.
pub fn said(symbols: *const Symbols, tokens: *const Tokens, t: *const tree.Tree, attrs: []const tree.Index) ?Level {
    var out: ?Level = null;
    for (attrs) |n| {
        if (t.tag(n) != .attr) continue;
        const attr = t.as(.attr, n);
        const path = t.as(.path, attr.path);
        if (path.segments.len != 1 or path.global != .no) continue;
        const name = symbols.get(tokens.text.at(@backingInt(t.token(t.list(path.segments)[0]))));
        const level: Level = switch (std.meta.stringToEnum(enum { allow, warn, expect, deny, forbid }, name) orelse
            continue) {
            .allow, .warn, .expect => .allowed,
            .deny => .wrong,
            .forbid => .forbidden,
        };
        for (@backingInt(attr.args.start)..@backingInt(attr.args.end)) |i| {
            if (std.mem.eql(u8, symbols.get(tokens.text.at(i)), @import("../package/model.zig").overflowing_lint)) {
                out = Level.scoped(out, level);
            }
        }
    }
    return out;
}

/// Whether the literal at `o` in the body of `owner` wraps. `inner` is what the attributes inside the body say.
pub fn wraps(q: anytype, owner: ids.Def, o: hir.Origin, inner: ?Level) bool {
    if (comptime !written.known(@TypeOf(q))) return false;
    if (written.blaze(q, owner, o)) return false;
    const c = q.fact(owner, .body);
    const level: Level = c.options.overflowing;
    if (level == .capped) return true;
    // Only the crate that has the macro can change the number.
    var context = c.view(o.place.buffer).tokens.context(@backingInt(o.token));
    // Each mark is older than the one that is written over it.
    while (context != .root) {
        const mark = c.contexts.items[@backingInt(context) - 1];
        if (mark.macro.crate != owner.crate) return true;
        std.debug.assert(@backingInt(mark.written) < @backingInt(context));
        context = mark.written;
    }
    var effective = inner;
    // A definition lies in one with a lower number, up to the root of the crate.
    var d: ?ids.Def = owner;
    while (d) |at| : (d = q.parent(at)) {
        // One of a type parameter sets no level for its default.
        if (q.kind(at) == .param_type) continue;
        // Of two on one definition the last counts.
        var attrs = std.mem.reverseIterator(q.attrs(at));
        while (attrs.next()) |p| {
            const src = q.src(at, p);
            const outer = said(c.view(p.buffer).symbols, &src.tokens, &src.tree, &.{p.node});
            effective = Level.scoped(outer, effective);
        }
    }
    return Level.scoped(level, effective) == .allowed;
}
