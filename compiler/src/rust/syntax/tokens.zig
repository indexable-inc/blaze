//! The one input of the parser: a source file or a macro expansion.
//! Doc comments are tokens. Macro fragments that were already parsed
//! (`$e:expr`, `$t:ty`) sit between `open_none` and `close_none`.
const std = @import("std");
const ids = @import("../ids.zig");
const lexer = @import("lexer.zig");

// Preserve the lexer prefix for bulk conversion.
pub const Tag = blk: {
    const base = std.meta.fieldNames(lexer.TokenTag);
    const names = base[0..base.len].* ++ [_][:0]const u8{ "doc_outer", "doc_inner", "open_none", "close_none" };
    break :blk @Enum(u8, .exhaustive, &names, &std.simd.iota(u8, names.len));
};

pub fn isIdentLike(tag: Tag) bool {
    return @backingInt(tag) <= @backingInt(Tag.kw_gen) and @as(lexer.TokenTag, @fromBackingInt(@backingInt(tag))).isIdentLike();
}

/// Parallel columns, ended by one `eof`.
pub const Tokens = struct {
    tags: []const Tag,
    /// Identifiers, lifetimes and literals: their exact text. Others: `.empty`.
    /// A raw identifier drops `r#` and keeps the tag `raw_ident`.
    text: []const ids.Symbol,
    /// Null for a source file, whose tokens all have the root context.
    origin: ?[]const Origin = null,
    /// For a source file, the byte offset of each token.
    starts: ?[]const u32 = null,
    edition: ids.Edition,
    /// Rust macro matchers must leave extension syntax for later arms.
    extensions: bool = true,

    /// A macro's body forgets how its own tokens were spaced, except around delimiters.
    pub const Spacing = enum(u2) {
        alone,
        /// None was written.
        joined,
        /// `alone`, after an identifier that a macro was given as `$i:ident`.
        captured,
    };

    pub const Wrap = enum(u2) {
        /// It holds an operand together: the parser reads it.
        syntax,
        /// Only a matcher needs it. Syntax outside of a macro's arguments never has it.
        forward,
        /// It ends a statement, after which no `;` has to follow. A matcher sees through it as through `forward`.
        statement,
    };

    pub const Origin = struct {
        context: ids.Context,
        span: ids.Span,
        /// Decides keywords and the meaning of paths, per token.
        edition: ids.Edition,
        /// No space before the next punctuation token.
        joint: bool = false,
        /// What `stringify!` knows of the space before the next token, of any kind.
        spacing: Spacing = .alone,
        /// What an `open_none` or `close_none` is for.
        wrap: Wrap = .syntax,
        /// A `$crate`. A matcher does not take a written `crate` for it.
        dollar: bool = false,
        /// A `<` in a captured path or type, which starts arguments without a `::` before it, in an expression too.
        arguments: bool = false,
    };

    pub fn context(self: *const Tokens, token: u32) ids.Context {
        return if (self.origin) |o| o[token].context else .root;
    }

    pub fn editionAt(self: *const Tokens, token: u32) ids.Edition {
        return if (self.origin) |o| o[token].edition else self.edition;
    }
};
