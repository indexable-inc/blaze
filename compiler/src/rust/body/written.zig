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

/// Whether they do so in this build. A function of the library can take this from the program it is in.
pub fn overflows(q: anytype, d: ids.Def) bool {
    if (comptime !known(@TypeOf(q))) return false;
    return stops(q, d) or
        q.db.crates.inReuseKey()[d.crate].options.overflow or
        @import("../items/data.zig").hasAttribute(q, d, .rustc_inherit_overflow_checks);
}
