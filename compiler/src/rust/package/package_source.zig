//! Where a locked package comes from. The one reader of Cargo's `source`
//! strings: ask this type, never compare prefixes.
const std = @import("std");
const S = []const u8;
const mem = std.mem;

pub const Source = union(enum) {
    /// `url` as written, without `registry+` or `sparse+`.
    registry: struct { url: S, crates_io: bool },
    /// The commit names the content, so it is also the checksum.
    git: struct { url: S, commit: S },

    /// Null for a package without a source: it lives in the workspace.
    pub fn parse(raw: ?S) error{InvalidPackageSource}!?Source {
        const text = raw orelse return null;
        const plus = mem.findScalar(u8, text, '+') orelse return error.InvalidPackageSource;
        const url = text[plus + 1 ..];
        switch (std.meta.stringToEnum(enum { registry, sparse, git }, text[0..plus]) orelse
            return error.InvalidPackageSource) {
            .registry => return .{ .registry = .{
                .url = url,
                .crates_io = mem.eql(u8, url, "https://github.com/rust-lang/crates.io-index"),
            } },
            .sparse => return .{ .registry = .{
                .url = url,
                .crates_io = mem.eql(u8, url, "https://index.crates.io/"),
            } },
            .git => {
                const hash = mem.findScalarLast(u8, url, '#') orelse return error.InvalidPackageSource;
                const commit = url[hash + 1 ..];
                if (commit.len != 40 and commit.len != 64) return error.InvalidPackageSource;
                for (commit) |c| if (!std.ascii.isHex(c)) return error.InvalidPackageSource;
                // The query is Cargo's (`?tag=`, `?rev=`), not the server's.
                const end = mem.findScalar(u8, url[0..hash], '?') orelse hash;
                // A scheme also keeps the URL from reading as a git option.
                const scheme = mem.find(u8, url[0..end], "://") orelse return error.InvalidPackageSource;
                if (scheme == 0 or !std.ascii.isAlphabetic(url[0])) return error.InvalidPackageSource;
                return .{ .git = .{ .url = url[0..end], .commit = commit } };
            },
        }
    }

    pub fn isRegistry(raw: ?S) error{InvalidPackageSource}!bool {
        const source = try parse(raw) orelse return false;
        return source == .registry;
    }

    /// `ref` is the `(source)` of a lock edge, which leaves out the commit.
    pub fn named(raw: ?S, ref: S) bool {
        const text = raw orelse return false;
        if (ref.len < 2 or ref[0] != '(' or ref[ref.len - 1] != ')') return false;
        const want = ref[1 .. ref.len - 1];
        return mem.startsWith(u8, text, want) and (text.len == want.len or text[want.len] == '#');
    }
};

test "manifest: package sources" {
    const t = std.testing;
    const commit = "dc0f6a23a3fb6ae34ef117133ec43650450c4b32";
    try t.expect(try Source.parse(null) == null);
    try t.expect((try Source.parse("sparse+https://index.crates.io/")).?.registry.crates_io);
    try t.expect(!(try Source.parse("registry+https://example.org")).?.registry.crates_io);
    const git = (try Source.parse("git+https://example.org/a?tag=1#" ++ commit)).?.git;
    try t.expectEqualStrings("https://example.org/a", git.url);
    try t.expectEqualStrings(commit, git.commit);
    for ([_]S{
        "",                      "https://x",          "svn+https://x",
        "git+https://x",         "git+https://x#main", "git+--upload-pack=x#" ++ commit,
        "git+-x://y#" ++ commit,
    }) |bad|
        try t.expectError(error.InvalidPackageSource, Source.parse(bad));
    try t.expect(Source.named("git+https://x?tag=1#" ++ commit, "(git+https://x?tag=1)"));
    try t.expect(!Source.named("git+https://x?tag=10#" ++ commit, "(git+https://x?tag=1)"));
}
