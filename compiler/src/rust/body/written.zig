//! The edition of the crate in which a token was written.
const std = @import("std");
const ids = @import("../ids.zig");
const hir = @import("hir.zig");

/// Whether `Q` asks about crates with tokens. The small tests' crates have none.
pub fn known(comptime Q: type) bool {
    if (@typeInfo(Q) != .pointer or !@hasField(std.meta.Child(Q), "db")) return false;
    const Db = std.meta.Child(@FieldType(std.meta.Child(Q), "db"));
    return @hasDecl(std.meta.Child(std.meta.Elem(@FieldType(Db, "crates"))), "view");
}

/// Whether the source at `o` was written in the blaze edition. A macro of an
/// older crate keeps the rules of that crate.
pub fn blaze(q: anytype, owner: ids.Def, o: hir.Origin) bool {
    if (comptime !known(@TypeOf(q))) return false;
    return q.db.crates[owner.crate].view(o.place.buffer).tokens.editionAt(@backingInt(o.token)) == .blaze;
}
