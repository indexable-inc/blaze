//! How a parameter of the 2027 edition travels. Its type's syntax and what its path names decide it, never a query about
//! the type, so that a signature and the body below it agree and neither waits for the other.
const std = @import("std");
const t = @import("../syntax/tree.zig");
const defs = @import("defs.zig");

/// Whether the parameter is a reference that its name looks through. `at.path(node)` gives what a `path` names.
/// Never ask it for a function with a foreign ABI: that one takes its parameters as C does.
pub fn through(mode: t.Mode, tree: *const t.Tree, ty: t.Index, at: anytype) bool {
    return switch (mode) {
        .rust, .keep => false,
        .change => true,
        .look => !direct(tree, ty, at),
    };
}

/// A number, `bool`, `char`, `()`, `!`, a reference and a pointer: a copy of it costs no more than its address.
/// An alias is not looked into.
fn direct(tree: *const t.Tree, ty: t.Index, at: anytype) bool {
    var n = ty;
    while (true) switch (tree.get(n)) {
        .ty_paren => |x| n = x.ty,
        .ty_pattern => |x| n = x.ty,
        .ty_ref, .ty_ptr, .ty_fn, .ty_never => return true,
        .ty_tuple => |x| return x.elems.len == 0,
        .ty_path => |x| {
            const found: defs.Partial = at.path(x.path) orelse return false;
            if (found.unresolved != 0) return false;
            return switch (found.res) {
                .prim => |p| p != .str,
                .arbitrary_int => true,
                else => false,
            };
        },
        else => return false,
    };
}
