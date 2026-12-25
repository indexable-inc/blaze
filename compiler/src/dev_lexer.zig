// Keep the syntax tools and their accelerated scanner in the same module.
pub const lexer = @import("rust/syntax/lexer.zig");
pub const Symbols = @import("rust/symbols.zig").Symbols;
pub const tree = @import("rust/syntax/tree.zig");
pub const Tokens = @import("rust/syntax/tokens.zig").Tokens;
pub const lex = @import("rust/syntax/source.zig").lex;
pub const parse = @import("rust/syntax/parse.zig").parse;
pub const parseFull = @import("rust/syntax/parse.zig").parseFull;
