//! The parser's one interface, fixed so expansion and parsing can grow apart.
//!
//!   parse.zig: pub fn parse(a: Allocator, tokens: *const Tokens, entry: Entry, start: u32) Allocator.Error!Parsed
//!
//! Faults are in `tree.errors`; the parser always ends and never skips silently.
const tree = @import("tree.zig");
const Tag = @import("tokens.zig").Tag;

/// The first group reads all tokens. The second stops after one fragment, for
/// macro matching and builtin macros, and leaves the rest to the caller.
pub const Entry = enum {
    /// The root is `root`. The others return their node in `Parsed.node`.
    file,
    items,
    trait_items,
    impl_items,
    foreign_items,
    /// A `block` holding the statements a macro produced.
    stmts,
    whole_expr,
    /// What a macro called as an expression gives. rustc only warns about a `;` after it.
    called_expr,
    whole_ty,
    whole_pat,

    item,
    expr,
    /// Before edition 2024, `$e:expr` refuses `_` and const blocks.
    expr_2021,
    /// An arm's expression and, unless it ends with a block, nothing but a comma or the end after it.
    arm_expr,
    ty,
    pat,
    pat_no_top_alt,
    stmt,
    block,
    /// A path in a type position.
    path,
    /// An attribute's path and arguments.
    meta,
    vis,
    literal,
};

/// The two halves of a joint token, as `>` and `=` of `>=`.
pub const Split = struct { taken: Tag, left: Tag };

pub const Parsed = struct {
    tree: tree.Tree,
    node: tree.Index,
    /// The first token not fully consumed.
    end: u32,
    /// Set where the fragment took only the first half of the token at `end`.
    split: ?Split = null,
};

test {
    _ = @import("modes_test.zig");
}
