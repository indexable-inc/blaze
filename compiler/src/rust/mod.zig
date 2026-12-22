//! See README.md.
const std = @import("std");
pub const ids = @import("ids.zig");
pub const syntax = @import("syntax/parse.zig");
pub const tokens = @import("syntax/tokens.zig");
pub const tree = @import("syntax/tree.zig");
pub const entry = @import("syntax/entry.zig");
pub const intern = @import("intern.zig");
pub const ty = @import("types/ty.zig");
pub const types = @import("types/mod.zig");
pub const defs = @import("names/defs.zig");
pub const query = @import("items/query.zig");
pub const package = @import("package/mod.zig");
pub const hir = @import("body/hir.zig");
pub const typed = @import("body/typed.zig");
pub const graph = @import("flow/graph.zig");

test {
    _ = ids;
    _ = package;
    _ = syntax;
    _ = tokens;
    _ = tree;
    _ = &entry.Parsed;
    _ = intern;
    _ = ty;
    _ = types;
    _ = &defs.Row;
    _ = &query.SelfKey.of;
    // Contracts without users yet: resolve every field type.
    inline for (.{ hir.Node, hir.PatNode, hir.Stmt, hir.Body, hir.Closure, hir.Format, hir.Asm, typed.Typed, typed.Adjust, typed.Closure, typed.Fault, graph.Body, graph.Statement, graph.Terminator, graph.BlockInfo, graph.Projection }) |T| _ = @sizeOf(T);
}
pub const names = @import("names/crate.zig");
test {
    _ = names;
}
