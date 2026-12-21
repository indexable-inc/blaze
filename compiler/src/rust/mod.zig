//! See README.md.
pub const ids = @import("ids.zig");
pub const tokens = @import("syntax/tokens.zig");
pub const tree = @import("syntax/tree.zig");
pub const entry = @import("syntax/entry.zig");
pub const intern = @import("intern.zig");
pub const ty = @import("types/ty.zig");
pub const defs = @import("names/defs.zig");
pub const query = @import("items/query.zig");
pub const package = @import("package/mod.zig");

test {
    _ = ids;
    _ = package;
    _ = tokens;
    _ = tree;
    _ = &entry.Parsed;
    _ = intern;
    _ = ty;
    _ = &defs.Row;
    _ = &query.SelfKey.of;
}
