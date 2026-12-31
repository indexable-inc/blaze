//! The edition of the crate in which a token was written, and whether the arithmetic of a body is checked.
const std = @import("std");
const ids = @import("../ids.zig");
const hir = @import("hir.zig");

/// Whether `Q` asks about crates with tokens. The small tests' crates have none.
pub fn known(comptime Q: type) bool {
    if (@typeInfo(Q) != .pointer or !@hasField(std.meta.Child(Q), "db")) return false;
    const Db = std.meta.Child(@FieldType(std.meta.Child(Q), "db"));
    return @import("../names/crate.zig").hasTokens(@FieldType(Db, "crates").Crate);
}

/// The edition in which the source at `o` was written. A macro of an older crate
/// keeps the rules of that crate. Null for the crates of small tests.
pub fn edition(q: anytype, owner: ids.Def, o: hir.Origin) ?ids.Edition {
    if (comptime !known(@TypeOf(q))) return null;
    return q.fact(owner, .body).view(o.place.buffer).tokens.editionAt(@backingInt(o.token));
}

pub fn blaze(q: anytype, owner: ids.Def, o: hir.Origin) bool {
    const e = edition(q, owner, o) orelse return false;
    return e.isBlaze();
}

/// Whether `+` and the like stop the program in every build where the result does not fit: the rule of the blaze
/// edition.
pub fn stops(q: anytype, d: ids.Def) bool {
    return q.db.crates.inReuseKey()[d.crate].options.edition.isBlaze();
}

/// Whether `d` inherits arithmetic overflow checks from the program that instantiates it.
pub fn inherits(q: anytype, d: ids.Def) bool {
    if (comptime !known(@TypeOf(q))) return false;
    if (d.isMade()) return false;
    const data = @import("../items/data.zig");
    const nesting = @import("../nesting.zig");
    var at = d;
    var depth: u32 = 0;
    while (depth < nesting.limit) : (depth += 1) {
        if (data.hasAttribute(q, at, .rustc_inherit_overflow_checks)) return true;
        const kind = q.kind(at);
        if (kind != .closure and kind != .anon_const) return false;
        at = q.parent(at) orelse return false;
    }
    return false;
}

/// Whether the crate of `d` preserves undefined-behavior checks for the program that instantiates it.
pub fn preservesUb(q: anytype, d: ids.Def) bool {
    if (comptime !known(@TypeOf(q))) return false;
    if (d.isMade()) return false;
    const root = q.db.crates.inReuseKey()[d.crate].table.root;
    return @import("../items/data.zig").hasAttribute(q, root, .rustc_preserve_ub_checks);
}

/// Whether the crate of `d` itself checks `+` and the like in this build.
pub fn overflows(q: anytype, d: ids.Def) bool {
    if (comptime !known(@TypeOf(q))) return false;
    return stops(q, d) or q.db.crates.inReuseKey()[d.crate].options.overflow;
}
