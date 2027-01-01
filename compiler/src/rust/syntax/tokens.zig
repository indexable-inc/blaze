//! The one input of the parser: a source file or a macro expansion.
//! Doc comments are tokens. Macro fragments that were already parsed
//! (`$e:expr`, `$t:ty`) sit between `open_none` and `close_none`.
const std = @import("std");
const ids = @import("../ids.zig");
const paths = @import("../paths.zig");
const lexer = @import("lexer.zig");
const Near = @import("../../store/near.zig").Near;
const Sparse = @import("../../store/sparse.zig").Sparse;
const A = std.mem.Allocator;

// Preserve the lexer prefix for bulk conversion.
pub const Tag = blk: {
    const base = std.meta.fieldNames(lexer.TokenTag);
    const names = base[0..base.len].* ++ [_][:0]const u8{ "doc_outer", "doc_inner", "open_none", "close_none" };
    break :blk @Enum(u8, .exhaustive, &names, &std.simd.iota(u8, names.len));
};

pub fn isIdentLike(tag: Tag) bool {
    return @backingInt(tag) <= @backingInt(Tag.kw_gen) and
        @as(lexer.TokenTag, @fromBackingInt(@backingInt(tag))).isIdentLike();
}

/// Parallel columns, ended by one `eof`.
pub const Tokens = struct {
    tags: []const Tag,
    /// Set by source lexing and token-tree indexing for spelling-dependent syntax.
    symbols: ?*const @import("../symbols.zig").Symbols = null,
    /// Identifiers, lifetimes and literals: their exact text. Others: `.empty`.
    /// A raw identifier drops `r#` and keeps the tag `raw_ident`.
    text: Words,
    origin: Origins,
    /// Only of a source file, which few buffers are: the byte offset of each token.
    starts: ?*const Near = null,
    edition: ids.Edition,
    /// Rust macro matchers must leave extension syntax for later arms.
    extensions: bool = true,

    pub const Words = union(enum) {
        /// While something makes or parses them.
        all: []const ids.Symbol,
        /// Without those that are `.empty`.
        few: struct { len: u32, words: Sparse(ids.Symbol) },

        pub fn len(w: Words) usize {
            return switch (w) {
                .all => |x| x.len,
                .few => |x| x.len,
            };
        }

        pub inline fn at(w: Words, i: usize) ids.Symbol {
            return switch (w) {
                .all => |x| x[i],
                .few => |x| x.words.get(@intCast(i)) orelse .empty,
            };
        }

        /// Whether a token here is written so.
        pub fn has(w: Words, s: ids.Symbol) bool {
            return std.mem.findScalar(ids.Symbol, switch (w) {
                .all => |x| x,
                .few => |x| x.words.present(),
            }, s) != null;
        }

        /// Those from `start`, as many as `out` has.
        pub fn copy(w: Words, out: []ids.Symbol, start: usize) void {
            for (out, start..) |*x, i| x.* = w.at(i);
        }

        /// As small as they get. `a` holds them.
        fn keep(w: Words, a: A) A.Error!Words {
            const all = switch (w) {
                .all => |x| x,
                .few => return w,
            };
            return .{ .few = .{ .len = @intCast(all.len), .words = try .of(a, all, .empty) } };
        }
    };

    /// The tokens of a buffer: a copy in `a`, as small as it gets.
    pub fn keep(self: Tokens, a: A) A.Error!Tokens {
        if (self.text == .few) return self;
        var out = self;
        out.tags = try a.dupe(Tag, self.tags);
        out.text = try self.text.keep(a);
        out.origin = try self.origin.keep(a);
        // A long list stays as it is, and `self` does not outlive its maker.
        if (out.origin == .loose) out.origin = .{ .loose = try a.dupe(Origin, out.origin.loose) };
        return out;
    }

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
        /// On the first token of a captured path or name: the macro that puts it is older than edition 2021, where
        /// a path to a trait is a type. rustc gives the type the edition of the `$x` and not of what it stands for.
        bare,
    };

    /// What a span names, independently of the context used to resolve names.
    pub const Provenance = enum(u8) {
        /// A written token, including an argument forwarded through any number of macros.
        source,
        /// A local template. Navigation follows the definition, diagnostics use the call.
        definition,
        /// A token in the buffer of the expansion that made it.
        expansion,
        /// A generated span that names the invocation directly.
        invocation,
    };

    pub const Origin = struct {
        context: ids.Context,
        span: ids.Span,
        /// Decides keywords and the meaning of paths, per token.
        edition: ids.Edition,
        /// Written in a `.bl` file, by the caller or by a macro of any crate.
        blaze_file: bool,
        provenance: Provenance = .source,
        /// No space before the next punctuation token.
        joint: bool = false,
        /// What `stringify!` knows of the space before the next token, of any kind.
        spacing: Spacing = .alone,
        /// What an `open_none` or `close_none` is for. Other tokens are only `syntax` or `bare`.
        wrap: Wrap = .syntax,
        /// A `$crate`. A matcher does not take a written `crate` for it.
        dollar: bool = false,
        /// A `<` in a captured path or type, which starts arguments without a `::` before it, in an expression too.
        arguments: bool = false,

        /// Whether to follow the span for a location or stand at the macro call.
        pub fn followsSpan(o: Origin) bool {
            return o.provenance != .definition;
        }
    };

    pub const Origins = union(enum) {
        /// All its tokens have the root context. A .bl file can still use a Rust edition.
        file: struct { blaze_file: bool },
        /// While a macro makes them, and where `Kept` has no room.
        loose: []const Origin,
        kept: Kept,

        pub fn len(o: Origins) ?usize {
            return switch (o) {
                .file => null,
                .loose => |x| x.len,
                .kept => |k| k.words.len,
            };
        }

        /// Not for a source file.
        pub fn at(o: Origins, i: usize) Origin {
            return switch (o) {
                .file => unreachable,
                .loose => |x| x[i],
                .kept => |k| k.at(i),
            };
        }

        /// As small as they get. `a` keeps them.
        fn keep(o: Origins, a: A) A.Error!Origins {
            const from = switch (o) {
                .loose => |x| x,
                else => return o,
            };
            const stack_runs = 256;
            var stack: [stack_runs * @sizeOf(Run)]u8 align(@alignOf(Run)) = undefined;
            var fixed = std.heap.FixedBufferAllocator.init(&stack);
            const words = try a.alloc(Word, from.len);
            errdefer a.free(words);
            var runs: std.ArrayList(Run) = try .initCapacity(fixed.allocator(), stack_runs);
            var spilled = false;
            defer if (spilled) runs.deinit(a);
            var last: usize = 0;
            for (from, words) |x, *w| {
                const n = runs.items.len;
                if (n == 0 or !runs.items[last].holds(x)) {
                    // A macro's own tokens and those of its arguments take turns.
                    last = n;
                    while (last > n -| 8) {
                        last -= 1;
                        if (runs.items[last].holds(x)) break;
                    } else {
                        last = n;
                        if (n == Kept.most) {
                            a.free(words);
                            return o;
                        }
                        if (n == runs.capacity) {
                            var more: std.ArrayList(Run) = try .initCapacity(a, 2 * n);
                            more.appendSliceAssumeCapacity(runs.items);
                            if (spilled) runs.deinit(a);
                            runs = more;
                            spilled = true;
                        }
                        // Some later tokens come from before this one.
                        runs.appendAssumeCapacity(.{
                            .context = x.context,
                            .buffer = x.span.buffer,
                            .first = x.span.token -| (1 << 12),
                            .edition = x.edition,
                            .blaze_file = x.blaze_file,
                            .provenance = x.provenance,
                        });
                    }
                }
                w.* = .{
                    .run = @intCast(last),
                    .past = @intCast(x.span.token - runs.items[last].first),
                    .joint = x.joint,
                    .spacing = x.spacing,
                    .wrap = x.wrap,
                    .dollar = x.dollar,
                    .arguments = x.arguments,
                };
            }
            return .{ .kept = .{ .words = words, .runs = try a.dupe(Run, runs.items) } };
        }
    };

    /// Tokens that lie near each other, of one buffer and context.
    const Run = extern struct {
        context: ids.Context,
        buffer: ids.Buffer,
        first: u32,
        edition: ids.Edition,
        blaze_file: bool,
        provenance: Provenance,
        zero: u8 = 0,

        fn holds(r: Run, x: Origin) bool {
            return r.context == x.context and
                r.buffer == x.span.buffer and
                r.edition == x.edition and
                r.blaze_file == x.blaze_file and
                r.provenance == x.provenance and
                x.span.token >= r.first and
                x.span.token - r.first <= std.math.maxInt(@FieldType(Word, "past"));
        }
    };
    const Word = packed struct(u32) {
        run: u12,
        past: u13,
        joint: bool,
        spacing: Spacing,
        wrap: Wrap,
        dollar: bool,
        arguments: bool,
    };
    comptime {
        std.debug.assert(@sizeOf(Origin) == 20);
        std.debug.assert(@sizeOf(Run) == 16);
    }

    pub const Kept = struct {
        const most = 1 << 12;
        words: []const Word,
        runs: []const Run,

        fn at(k: Kept, i: usize) Origin {
            const w = k.words[i];
            const run = k.runs[w.run];
            return .{
                .context = run.context,
                .span = .{ .buffer = run.buffer, .token = run.first + w.past },
                .edition = run.edition,
                .blaze_file = run.blaze_file,
                .provenance = run.provenance,
                .joint = w.joint,
                .spacing = w.spacing,
                .wrap = w.wrap,
                .dollar = w.dollar,
                .arguments = w.arguments,
            };
        }
    };

    pub fn context(self: *const Tokens, token: u32) ids.Context {
        return switch (self.origin) {
            .file => .root,
            .loose => |o| o[token].context,
            .kept => |k| k.runs[k.words[token].run].context,
        };
    }

    /// For the one-byte markers `?` and `f` with a following token.
    /// Macro templates retain punctuation joints even when spacing is lost.
    pub fn touchesNext(self: *const Tokens, pos: u32) bool {
        if (self.origin != .file) {
            const o = self.origin.at(pos);
            return o.spacing == .joined or (self.tags[pos] == .question and o.joint);
        }
        const offsets = self.starts orelse return false;
        return offsets.at(pos + 1) -% offsets.at(pos) == 1;
    }

    /// Whether one blank separates the token from the next one, in a file. A macro's output keeps no spacing.
    pub fn blankAfter(self: *const Tokens, pos: u32) bool {
        if (self.origin != .file) return false;
        const offsets = self.starts orelse return false;
        const symbols = self.symbols orelse return false;
        return offsets.at(pos + 1) -% offsets.at(pos) == symbols.get(self.text.at(pos)).len + 1;
    }

    pub fn editionAt(self: *const Tokens, token: u32) ids.Edition {
        return if (self.origin == .file) self.edition else self.origin.at(token).edition;
    }

    pub fn blazeFileAt(self: *const Tokens, token: u32) bool {
        return if (self.origin == .file) self.origin.file.blaze_file else self.origin.at(token).blaze_file;
    }

    pub fn matchesNamedFile(self: Tokens, file: []const u8) bool {
        return self.origin == .file and self.origin.file.blaze_file == paths.isBlazeFile(file);
    }
};

test "rust.syntax kept origins are the ones that were made" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var random = std.Random.DefaultPrng.init(3);
    const r = random.random();
    // The last one has more runs than fit.
    for ([_]struct { n: u32, buffers: u32, tokens: u32, kept: bool }{
        .{ .n = 0, .buffers = 1, .tokens = 1, .kept = true },
        .{ .n = 900, .buffers = 2, .tokens = 1 << 14, .kept = true },
        .{ .n = 1500, .buffers = 300, .tokens = std.math.maxInt(u32), .kept = true },
        .{ .n = 1 << 13, .buffers = 9, .tokens = std.math.maxInt(u32), .kept = false },
    }) |case| {
        const list = try a.alloc(Tokens.Origin, case.n);
        for (list) |*x| x.* = .{
            .context = @fromBackingInt(r.uintLessThan(u32, 3)),
            .span = .{
                .buffer = @fromBackingInt(r.uintLessThan(u32, case.buffers)),
                .token = r.uintLessThan(u32, case.tokens),
            },
            .edition = r.enumValue(ids.Edition),
            .joint = r.boolean(),
            .spacing = r.enumValue(Tokens.Spacing),
            .wrap = r.enumValue(Tokens.Wrap),
            .dollar = r.boolean(),
            .arguments = r.boolean(),
            .blaze_file = r.boolean(),
            .provenance = r.enumValue(Tokens.Provenance),
        };
        const tokens: Tokens = .{
            .tags = &.{},
            .text = .{ .all = &.{} },
            .edition = .rust2015,
            .origin = try (Tokens.Origins{ .loose = list }).keep(a),
        };
        try t.expectEqual(case.kept, tokens.origin == .kept);
        try t.expectEqual(list.len, tokens.origin.len());
        for (list, 0..) |x, i| {
            try t.expectEqual(x, tokens.origin.at(i));
            try t.expectEqual(x.context, tokens.context(@intCast(i)));
            try t.expectEqual(x.edition, tokens.editionAt(@intCast(i)));
            try t.expectEqual(x.blaze_file, tokens.blazeFileAt(@intCast(i)));
        }
    }
    const file: Tokens = .{
        .tags = &.{},
        .text = .{ .all = &.{} },
        .edition = .rust2021,
        .origin = .{ .file = .{ .blaze_file = true } },
    };
    try t.expectEqual(.rust2021, file.editionAt(0));
    try t.expect(file.blazeFileAt(0));
}
