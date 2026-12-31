//! Whether a number that its type cannot hold is wrong, or wraps. In our language it is wrong. In Rust it is wrong too,
//! by the lint `overflowing_literals`: the code can allow it, and no lint speaks of a package that somebody else
//! maintains.
const std = @import("std");
const ids = @import("../ids.zig");
const hir = @import("hir.zig");
const written = @import("written.zig");
pub const Level = @import("../package/model.zig").Overflowing;
const attributes = @import("../names/attrs.zig");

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
        // The last attribute wins unless an outer `forbid` prevents the change.
        var attrs = std.mem.reverseIterator(q.attrs(at));
        while (attrs.next()) |p| {
            effective = Level.scoped(attributes.overflowing(c, p), effective);
        }
    }
    return Level.scoped(level, effective) == .allowed;
}
