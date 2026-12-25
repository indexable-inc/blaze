//! Only flag file-level private Rust functions with exactly one spelling in the
//! selected sources. Unrelated names can hide dead code. Expansion can add uses.
const std = @import("std");
const r = @import("run.zig");
const lexer = @import("rust_lexer").lexer;
const S = []const u8;
const A = std.mem.Allocator;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;
const Site = struct { path: S, line: usize, name: S };

// Require a known item boundary before the qualifiers. Skip attributes,
// restricted visibility and foreign functions even if their names are unique.
fn private(tags: []const lexer.TokenTag, index: usize) bool {
    if (index == 0 or tags[index - 1] != .kw_fn) return false;
    var i = index - 1;
    while (i > 0) {
        const tag = tags[i - 1];
        if (tag == .semi or tag == .r_brace) return true;
        if (tag != .kw_const and tag != .kw_async and tag != .kw_unsafe) return false;
        i -= 1;
    }
    return true;
}

const Index = struct {
    repeated: std.StringHashMapUnmanaged(bool) = .empty,
    sites: std.ArrayList(Site) = .empty,

    fn add(self: *Index, a: A, path: S, source: S) !void {
        if (source.len >= std.math.maxInt(u32)) return error.SourceTooLarge;
        const tmp = heap.page_allocator;
        var lexed = try lexer.lex(tmp, source);
        defer lexed.deinit(tmp);
        if (lexed.invalid_count != 0) return error.InvalidRust;
        const tags = lexed.tokens.items(.tag);
        var depth: usize = 0;
        var offset: usize = 0;
        var line: usize = 1;
        for (tags, 0..) |tag, i| {
            if (tag == .l_brace or tag == .l_paren or tag == .l_bracket) depth += 1;
            if (tag == .r_brace or tag == .r_paren or tag == .r_bracket) {
                if (depth == 0) return error.InvalidRust;
                depth -= 1;
            }
            if (!tag.isAnyKeywordOrIdent()) continue;
            const token = lexed.slice(source, i);
            const name = if (mem.startsWith(u8, token, "r#")) token[2..] else token;
            const entry = try self.repeated.getOrPut(a, name);
            entry.value_ptr.* = entry.found_existing;
            if (entry.found_existing) continue;
            entry.key_ptr.* = try a.dupe(u8, name);
            if (depth != 0 or !private(tags, i) or r.eql(name, "main")) continue;
            const start = lexed.tokens.items(.start)[i];
            line += mem.countScalar(u8, source[offset..start], '\n');
            offset = start;
            try self.sites.append(a, .{ .path = path, .line = line, .name = entry.key_ptr.* });
        }
        if (depth != 0) return error.InvalidRust;
    }

    fn candidates(self: *Index) []const Site {
        var n: usize = 0;
        for (self.sites.items) |site| {
            if (self.repeated.get(site.name).?) continue;
            self.sites.items[n] = site;
            n += 1;
        }
        return self.sites.items[0..n];
    }
};

pub fn report(d: *r.Dev, files: []const S, limit: usize) !void {
    var arena = heap.ArenaAllocator.init(heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var index: Index = .{};
    var count: usize = 0;
    for (files) |path| {
        if (!mem.endsWith(u8, path, ".rs") and !mem.endsWith(u8, path, ".bl")) continue;
        const text = try std.Io.Dir.cwd().readFileAlloc(
            d.io,
            try d.path(&.{ d.root, path }),
            heap.page_allocator,
            .unlimited,
        );
        defer heap.page_allocator.free(text);
        index.add(a, path, text) catch |err| {
            try d.note("jank: {s}: {t}\n", .{ path, err });
            return err;
        };
        count += 1;
    }
    if (count == 0) return;
    const sites = index.candidates();
    try d.say("Rust: {d} private functions named only at declaration in {d} files (before macro expansion)\n", .{
        sites.len,
        count,
    });
    for (sites[0..@min(sites.len, limit)]) |site|
        try d.say("unused? {s}:{d} {s}\n", .{ site.path, site.line, site.name });
}

test "private Rust functions exclude exports, attributes, methods, traits and nested declarations" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var index: Index = .{};
    try index.add(arena.allocator(), "a.rs",
        \\fn main() { fn local() {} }
        \\pub(crate) fn internal() {}
        \\pub async fn exported() {}
        \\extern "C" fn callback() {}
        \\#[test] fn check() {}
        \\#[no_mangle] unsafe fn hook() {}
        \\trait T { fn required(); fn defaulted() {} }
        \\impl X { fn method() {} }
        \\quote! { fn generated() {} }
        \\const fn forgotten() {}
    );
    const sites = index.candidates();
    try testing.expectEqual(1, sites.len);
    try testing.expectEqualStrings("forgotten", sites[0].name);
    try testing.expectEqual(10, sites[0].line);
}

test "Rust test bodies, raw identifiers and macro inputs count as references across files" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var index: Index = .{};
    try index.add(a, "a.rs",
        \\fn before() { later(); }
        \\fn wrapped() {}
        \\fn r#used() {}
        \\fn duplicate() {}
        \\fn hidden() {}
    );
    try index.add(a, "b.rs",
        \\fn later() {}
        \\fn duplicate() {}
        \\#[test] fn test_it() { before(); used(); run!(wrapped); print!("hidden"); /* hidden */ }
    );
    const sites = index.candidates();
    try testing.expectEqual(1, sites.len);
    try testing.expectEqualStrings("hidden", sites[0].name);
}
