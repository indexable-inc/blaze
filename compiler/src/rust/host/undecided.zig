//! What a crate asks that only its build script can answer. A script that ran without a system library says nothing
//! about that library, so a crate that asks is not checked over its output.
const std = @import("std");
const lexer = @import("../syntax/lexer.zig");
const Io = std.Io;
const S = []const u8;
const A = std.mem.Allocator;
const mem = std.mem;

/// The cfg names that rustc and Cargo set themselves, besides those that begin with `target_`.
const known = std.StaticStringMap(void).initComptime(.{
    .{"clippy"},  .{"debug_assertions"}, .{"doc"},  .{"docsrs"},           .{"doctest"}, .{"false"},
    .{"feature"}, .{"fmt_debug"},        .{"miri"}, .{"overflow_checks"},  .{"panic"},   .{"proc_macro"},
    .{"rustfmt"}, .{"sanitize"},         .{"test"}, .{"relocation_model"}, .{"true"},    .{"ub_checks"},
    .{"unix"},    .{"windows"},
});

/// The first cfg name that a source below `dir` reads and that is not one of those. It counts wherever it stands: a
/// name in a macro that nothing calls refuses too much, and never too little.
pub fn cfgOf(a: A, io: Io, dir: S) !?S {
    var from = try Io.Dir.cwd().openDir(io, dir, .{ .iterate = true });
    defer from.close(io);
    var walk = try from.walk(a);
    defer walk.deinit();
    while (try walk.next(io)) |entry| {
        if (entry.kind != .file or !@import("../paths.zig").isSource(entry.basename)) continue;
        if (try inSource(a, try from.readFileAlloc(io, entry.path, a, .limited(64 << 20)))) |name| return name;
    }
    return null;
}

fn inSource(a: A, source: S) !?S {
    const lexed = try lexer.lex(a, source);
    const tags = lexed.tokens.items(.tag);
    const starts = lexed.tokens.items(.start);
    const lens = lexed.tokens.items(.len);
    var i: usize = 0;
    while (i < tags.len) : (i += 1) {
        const word = source[starts[i]..][0..lens[i]];
        const attribute = mem.eql(u8, word, "cfg_attr");
        if (!attribute and !mem.eql(u8, word, "cfg")) continue;
        var at = i + 1;
        if (at < tags.len and tags[at] == .bang) at += 1;
        if (at >= tags.len or tags[at] != .l_paren) continue;
        var depth: usize = 1;
        while (depth != 0) {
            at += 1;
            if (at >= tags.len) return error.InvalidToken;
            switch (tags[at]) {
                .l_paren => depth += 1,
                .r_paren => depth -= 1,
                // The attributes follow the condition.
                .comma => if (attribute and depth == 1) break,
                else => {
                    const name = source[starts[at]..][0..lens[at]];
                    if (name.len == 0 or
                        !(std.ascii.isAlphabetic(name[0]) or name[0] == '_') or
                        mem.findAny(u8, name, "\"'") != null)
                    {
                        continue;
                    }
                    if (at + 1 < tags.len and tags[at + 1] == .l_paren) continue;
                    if (!known.has(name) and !mem.startsWith(u8, name, "target_")) return name;
                },
            }
        }
        i = at;
    }
    return null;
}

test "rust.host a cfg that only a build script sets is found in any form" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    for ([_]struct { S, ?S }{
        .{ "#[cfg(any(feature = \"v2_66\", docsrs))] #[cfg_attr(docsrs, doc(cfg(feature = \"v2\")))] fn f() {}", null },
        .{
            "// cfg(comment)\nconst S: &str = \"cfg(text)\"; #[cfg(all(unix, not(target_os = \"ios\")))] fn cfg() {}",
            null,
        },
        .{ "fn f() -> bool { cfg!(not(have_x)) }", "have_x" },
        .{ "#[cfg_attr(all(unix, have_y = \"1\"), link(name = \"y\"))] extern \"C\" {}", "have_y" },
        .{ "macro_rules! m { () => { #[cfg(have_z)] fn f() {} } }", "have_z" },
    }) |case| {
        const found = try inSource(arena.allocator(), case[0]);
        try std.testing.expectEqualDeep(case[1], found);
    }
}
