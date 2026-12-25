//! Where a locked package comes from. The one reader of Cargo's `source`
//! strings: ask this type, never compare prefixes.
const std = @import("std");
const S = []const u8;

const A = std.mem.Allocator;
const ascii = std.ascii;
const mem = std.mem;

/// True for a lowercase SHA-1 (40-digit) or SHA-256 (64-digit) Git commit object ID.
pub fn isGitCommit(ref: S) bool {
    if (ref.len != 40 and ref.len != 64) return false;
    for (ref) |c| if (!ascii.isDigit(c) and (c < 'a' or c > 'f')) return false;
    return true;
}

fn isValidHost(host: S) bool {
    if (host.len == 0) return false;
    if (host[0] == '[') {
        if (host.len < 3 or host[host.len - 1] != ']') return false;
        for (host[1 .. host.len - 1]) |c| if (!ascii.isHex(c) and c != ':' and c != '.') return false;
        return true;
    }
    if (host[0] == '-') return false;
    for (host) |c| if (c == '/' or c == '@' or c == ':') return false;
    return true;
}

fn isValidPort(port: S) bool {
    if (port.len == 0 or port.len > 5) return false;
    for (port) |c| if (!ascii.isDigit(c)) return false;
    const n = std.fmt.parseInt(u32, port, 10) catch return false;
    return n >= 1 and n <= 65535;
}

fn isValidAuthority(authority: S, allow_user: bool) bool {
    if (authority.len == 0) return false;
    const hostport = if (mem.findScalar(u8, authority, '@')) |at| blk: {
        if (!allow_user) return false;
        const user = authority[0..at];
        if (user.len == 0 or user[0] == '-' or mem.findAny(u8, user, "/:@") != null) return false;
        break :blk authority[at + 1 ..];
    } else authority;
    if (hostport.len == 0) return false;
    if (hostport[0] == '[') {
        const close = mem.findScalar(u8, hostport, ']') orelse return false;
        if (!isValidHost(hostport[0 .. close + 1])) return false;
        if (close + 1 == hostport.len) return true;
        if (hostport[close + 1] != ':') return false;
        return isValidPort(hostport[close + 2 ..]);
    }
    if (mem.findScalar(u8, hostport, ':')) |colon| {
        return isValidHost(hostport[0..colon]) and isValidPort(hostport[colon + 1 ..]);
    }
    return isValidHost(hostport);
}

fn supportedScheme(scheme: S) bool {
    for ([_]S{ "https", "http", "ssh", "git", "file" }) |allowed| {
        if (ascii.eqlIgnoreCase(scheme, allowed)) return true;
    }
    return false;
}

/// True for a Git remote URL: a supported scheme URL (`https://`, `http://`, `ssh://`, `git://`, `file:///`)
/// or SCP-style `user@host:path`. Rejects leading `-`, whitespace, control chars, quotes, backslashes, `?` and `#`.
pub fn isGitUrl(raw: S) bool {
    if (raw.len == 0 or raw[0] == '-') return false;
    for (raw) |c| {
        if (c <= 0x20 or c == 0x7f or c == '?' or c == '#' or c == '"' or c == '\'' or c == '\\') return false;
    }
    if (mem.find(u8, raw, "://")) |sep| {
        const scheme = raw[0..sep];
        if (!supportedScheme(scheme)) return false;
        const rest = raw[sep + 3 ..];
        if (ascii.eqlIgnoreCase(scheme, "file")) {
            return rest.len > 1 and rest[0] == '/';
        }
        const slash = mem.findScalar(u8, rest, '/') orelse return false;
        if (slash + 1 >= rest.len) return false;
        return isValidAuthority(rest[0..slash], ascii.eqlIgnoreCase(scheme, "ssh"));
    }
    const at = mem.findScalar(u8, raw, '@') orelse return false;
    const user = raw[0..at];
    if (user.len == 0 or mem.findAny(u8, user, "/:") != null) return false;
    const after_at = raw[at + 1 ..];
    const colon = if (after_at.len != 0 and after_at[0] == '[') blk: {
        const close = mem.findScalar(u8, after_at, ']') orelse return false;
        if (close + 1 >= after_at.len or after_at[close + 1] != ':') return false;
        break :blk close + 1;
    } else mem.findScalar(u8, after_at, ':') orelse return false;
    const host = after_at[0..colon];
    const repo = after_at[colon + 1 ..];
    if (!isValidHost(host) or repo.len == 0 or repo[0] == '-') return false;
    return true;
}

/// Canonical Git URL used identically by lock matching and checkout cache keying.
/// Preserves case of SSH usernames; lowercases scheme, host, and GitHub paths; trims trailing `/` and `.git`.
pub fn canonicalGitUrl(a: A, raw: S) !S {
    var url = mem.cutPrefix(u8, raw, "git+") orelse raw;
    std.debug.assert(isGitUrl(url));
    url = mem.trimEnd(u8, url, "/");
    if (mem.endsWith(u8, url, ".git") and url.len > 4) url = url[0 .. url.len - 4];
    const out = try a.dupe(u8, url);
    if (mem.find(u8, out, "://")) |sep| {
        for (out[0..sep]) |*c| c.* = ascii.toLower(c.*);
        if (mem.eql(u8, out[0..sep], "file")) return out;
        const rest = out[sep + 3 ..];
        const slash = mem.findScalar(u8, rest, '/') orelse rest.len;
        const authority = rest[0..slash];
        const host_start: usize = if (mem.findScalar(u8, authority, '@')) |at| at + 1 else 0;
        for (authority[host_start..]) |*c| c.* = ascii.toLower(c.*);
        if (mem.eql(u8, authority[host_start..], "github.com")) {
            for (rest[slash..]) |*c| c.* = ascii.toLower(c.*);
        }
        return out;
    }
    const at = mem.findScalar(u8, out, '@') orelse return out;
    const after_at = out[at + 1 ..];
    const colon = if (after_at.len != 0 and after_at[0] == '[')
        (mem.findScalar(u8, after_at, ']') orelse return out) + 1
    else
        mem.findScalar(u8, after_at, ':') orelse return out;
    for (after_at[0..colon]) |*c| c.* = ascii.toLower(c.*);
    if (mem.eql(u8, after_at[0..colon], "github.com")) {
        for (after_at[colon + 1 ..]) |*c| c.* = ascii.toLower(c.*);
    }
    return out;
}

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
                if (!isGitCommit(commit)) return error.InvalidPackageSource;
                // The query is Cargo's (`?tag=`, `?rev=`), not the server's.
                const end = mem.findScalar(u8, url[0..hash], '?') orelse hash;
                if (!isGitUrl(url[0..end])) return error.InvalidPackageSource;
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
    inline for ([_]S{
        "ssh://git@example.org/org/repo.git",
        "ssh://git@example.org:2222/org/repo.git",
        "ssh://git@[::1]:2222/org/repo.git",
        "git@example.org:org/repo.git",
        "git@[::1]:org/repo.git",
        "file:///tmp/example-repo",
    }) |url| {
        try t.expect(isGitUrl(url));
        const parsed = (try Source.parse("git+" ++ url ++ "#" ++ commit)).?.git;
        try t.expectEqualStrings(url, parsed.url);
        try t.expectEqualStrings(commit, parsed.commit);
    }
    for ([_]S{
        "",
        "-x",
        "https://",
        "https:///repo",
        "https://example.org",
        "https://example.org/",
        "ssh://:22/repo",
        "https://example.org:badport/repo",
        "file://host",
        "ftp://example.org/repo",
        "git@example.org:",
        "@example.org:org/repo",
        "git@-example.org:org/repo",
        "git@example.org:-repo",
        "https://example.org/a b",
        "https://example.org/a\"b",
        "https://example.org/a\\b",
        "https://token@example.org/org/repo.git",
        "http://user@example.org/org/repo.git",
    }) |bad|
        try t.expect(!isGitUrl(bad));
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try t.expectEqualStrings("https://github.com/org/repo", try canonicalGitUrl(a, "HTTPS://GitHub.COM/Org/Repo.git/"));
    try t.expectEqualStrings(
        "ssh://Alice@example.org/Team/Repo",
        try canonicalGitUrl(a, "SSH://Alice@Example.ORG/Team/Repo.git"),
    );
    try t.expectError(
        error.InvalidPackageSource,
        Source.parse("git+https://example.org/a#DC0F6A23A3FB6AE34EF117133EC43650450C4B32"),
    );
    for ([_]S{
        "",                      "https://x",          "svn+https://x",
        "git+https://x",         "git+https://x#main", "git+--upload-pack=x#" ++ commit,
        "git+-x://y#" ++ commit,
    }) |bad|
        try t.expectError(error.InvalidPackageSource, Source.parse(bad));
    try t.expect(Source.named("git+https://x?tag=1#" ++ commit, "(git+https://x?tag=1)"));
    try t.expect(!Source.named("git+https://x?tag=10#" ++ commit, "(git+https://x?tag=1)"));
}
