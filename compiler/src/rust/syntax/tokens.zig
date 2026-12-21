//! The one input of the parser: a source file or a macro expansion.
//! Doc comments are tokens. Macro fragments that were already parsed
//! (`$e:expr`, `$t:ty`) sit between `open_none` and `close_none`.
const std = @import("std");
const ids = @import("../ids.zig");
const lexer = @import("../../front/lexer.zig");

pub const Tag = lexer.TokenTag;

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

    pub const Origin = struct {
        context: ids.Context,
        span: ids.Span,
        /// Decides keywords and the meaning of paths, per token.
        edition: ids.Edition,
        /// No space before the next punctuation token.
        joint: bool = false,
    };

    pub fn context(self: *const Tokens, token: u32) ids.Context {
        return if (self.origin) |o| o[token].context else .root;
    }

    pub fn editionAt(self: *const Tokens, token: u32) ids.Edition {
        return if (self.origin) |o| o[token].edition else self.edition;
    }
};
