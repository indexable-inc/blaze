//! A package of GitHub, named as `github:OWNER/REPO[@REF][/PATH]`, and the folders that downloads are made in.
const std = @import("std");
const Io = std.Io;
const cwd = Io.Dir.cwd;
const A = std.mem.Allocator;
const fmt = std.fmt.allocPrint;
const S = []const u8;
const ascii = std.ascii;
const assert = std.debug.assert;
const mem = std.mem;
const process = std.process;

const head_ref = "HEAD";
const name_marks = "._-";
pub const RemoteSpec = struct { owner: S, repo: S, ref: S, subpath: S };

fn prefix(raw: S) ?S {
    for ([_]S{ "gh:", "github:", "https://github.com/" }) |p| if (mem.startsWith(u8, raw, p)) return p;
    return null;
}

pub fn isRemoteSpec(raw: S) bool {
    return prefix(raw) != null;
}

fn eq(a: S, b: S) bool {
    return mem.eql(u8, a, b);
}

fn valid(s: S, extra: S) bool {
    if (s.len == 0 or eq(s, ".") or eq(s, "..")) return false;
    for (s) |c| if (!ascii.isAlphanumeric(c) and mem.indexOfScalar(u8, extra, c) == null) return false;
    return true;
}

pub fn parseRemoteSpec(raw: S) error{InvalidRemoteSpec}!?RemoteSpec {
    const p = prefix(raw) orelse return null;
    var body = raw[p.len..];
    if (p[0] == 'h' and mem.endsWith(u8, body, "/")) body = body[0 .. body.len - 1];
    var parts = mem.splitScalar(u8, body, '/');
    const owner = parts.first();
    var pair = mem.splitScalar(u8, parts.next() orelse return error.InvalidRemoteSpec, '@');
    var repo = pair.first();
    if (p[0] == 'h' and mem.endsWith(u8, repo, ".git")) repo = repo[0 .. repo.len - 4];
    const ref = pair.next() orelse head_ref;
    if (pair.next() != null or
        !valid(owner, name_marks) or
        !valid(repo, name_marks) or
        !valid(ref, name_marks) or
        owner[0] == '-' or
        repo[0] == '-' or
        ref[0] == '-' or
        mem.indexOf(u8, ref, "..") != null)
    {
        return error.InvalidRemoteSpec;
    }
    const subpath = parts.rest();
    while (parts.next()) |part| if (!valid(part, name_marks)) return error.InvalidRemoteSpec;
    return .{ .owner = owner, .repo = repo, .ref = ref, .subpath = subpath };
}

fn exists(io: Io, path: S) !bool {
    cwd().access(io, path, .{}) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return true;
}

/// What git says. What it complains of goes to the person.
fn git(a: A, io: Io, env: *const process.Environ.Map, w: *Io.Writer, args: []const S) !S {
    const said = process.run(a, io, .{
        .argv = try mem.concat(a, S, &.{ &.{ "git", "-c", "core.hooksPath=/dev/null" }, args }),
        .environ_map = env,
    }) catch |err| {
        if (err == error.FileNotFound) {
            try w.writeAll("git is not installed, and packages of GitHub are fetched with it\n");
            return error.NotFetched;
        }
        return err;
    };
    if (said.term != .exited or said.term.exited != 0) {
        try w.writeAll(said.stderr);
        return error.NotFetched;
    }
    return said.stdout;
}

const ps = @import("package_source.zig");

pub fn isCommit(ref: S) bool {
    if (ref.len != 40) return false;
    for (ref) |c| if (!ascii.isDigit(c) and (c < 'a' or c > 'f')) return false;
    return true;
}

pub const isGitCommit = ps.isGitCommit;

/// Parses a canonical `https://github.com/OWNER/REPO[.git]` URL paired with a 40-digit commit.
pub fn githubSpec(url: S, commit: S) ?RemoteSpec {
    if (!mem.startsWith(u8, url, "https://github.com/") or
        mem.indexOfScalar(u8, url, '@') != null or
        !isCommit(commit))
    {
        return null;
    }
    const spec = (parseRemoteSpec(url) catch return null) orelse return null;
    if (spec.subpath.len != 0) return null;
    return spec;
}

/// The commit that `ref` names in what `git ls-remote` lists. A tag with a note has a line of its own for its commit.
fn named(a: A, list: S, ref: S) !?S {
    const forms: []const S = if (eq(ref, head_ref))
        &.{head_ref}
    else
        &.{
            try fmt(a, "refs/tags/{s}^{{}}", .{ref}), try fmt(a, "refs/tags/{s}", .{ref}),
            try fmt(a, "refs/heads/{s}", .{ref}),
        };
    for (forms) |form| {
        var lines = mem.tokenizeScalar(u8, list, '\n');
        while (lines.next()) |line| {
            const tab = mem.indexOfScalar(u8, line, '\t') orelse return error.UnexpectedGitAnswer;
            if (!eq(line[tab + 1 ..], form)) continue;
            return if (isCommit(line[0..tab])) line[0..tab] else error.UnexpectedGitAnswer;
        }
    }
    return null;
}

pub const Checkout = struct { path: S, commit: S };

fn destination(a: A, home: S, s: RemoteSpec, commit: S) !S {
    const root = try ascii.allocLowerString(a, try fmt(a, "/{s}/{s}/{s}", .{ s.owner, s.repo, commit }));
    return fmt(a, "{s}/.blaze/gh{s}", .{ home, root });
}

fn gitDestination(a: A, home: S, url: S, commit: S) !S {
    assert(ps.isGitUrl(url));
    assert(isGitCommit(commit));
    const canon = try ps.canonicalGitUrl(a, url);
    if (githubSpec(canon, commit)) |spec| return destination(a, home, spec, commit);
    var digest: [32]u8 = undefined;
    std.crypto.hash.Blake3.hash(canon, &digest, .{});
    return fmt(a, "{s}/.blaze/git/{s}/{s}", .{ home, std.fmt.bytesToHex(digest, .lower), commit });
}

fn containsIgnoreCase(haystack: S, needle: S) bool {
    if (needle.len == 0 or haystack.len < needle.len) return false;
    for (0..haystack.len - needle.len + 1) |i| {
        if (ascii.eqlIgnoreCase(haystack[i .. i + needle.len], needle)) return true;
    }
    return false;
}

fn shouldFallbackFetch(stderr: S) bool {
    if (stderr.len == 0) return false;
    if (containsIgnoreCase(stderr, "upload-pack") and containsIgnoreCase(stderr, "not valid")) return true;
    for ([_]S{
        "not our ref",
        "unadvertised",
        "couldn't find remote ref",
        "cannot be fetched",
    }) |needle| {
        if (containsIgnoreCase(stderr, needle)) return true;
    }
    return false;
}

fn fetchCommitInto(a: A, io: Io, env: *const process.Environ.Map, url: S, commit: S, dest: S, w: *Io.Writer) !void {
    assert(ps.isGitUrl(url));
    assert(isGitCommit(commit));
    const marker = try fmt(a, "{s}" ++ sentinel, .{dest});
    if (try exists(io, marker)) return;
    const tmp = try stage(a, io, dest);
    errdefer cwd().deleteTree(io, tmp) catch |err| std.debug.print("blaze: {s} is left over: {t}\n", .{ tmp, err });
    const format_flag: S = if (commit.len == 64) "--object-format=sha256" else "--object-format=sha1";
    _ = try git(a, io, env, w, &.{ "init", "--quiet", format_flag, "--", tmp });
    var direct_err: Io.Writer.Allocating = .init(a);
    if (git(
        a,
        io,
        env,
        &direct_err.writer,
        &.{ "-C", tmp, "fetch", "--quiet", "--depth", "1", "--", url, commit },
    )) |_| {
        _ = try git(a, io, env, w, &.{ "-C", tmp, "checkout", "--quiet", "--detach", "FETCH_HEAD" });
    } else |err| {
        if (err != error.NotFetched or !shouldFallbackFetch(direct_err.written())) {
            try w.writeAll(direct_err.written());
            return err;
        }
        // Servers without SHA-in-want need refs fetched before detaching at an older commit.
        _ = git(
            a,
            io,
            env,
            w,
            &.{
                "-C",                                  tmp,
                "fetch",                               "--quiet",
                "--",                                  url,
                "+refs/heads/*:refs/remotes/origin/*", "+refs/tags/*:refs/tags/*",
            },
        ) catch |fallback_err| {
            if (direct_err.written().len != 0) try w.writeAll(direct_err.written());
            return fallback_err;
        };
        _ = git(a, io, env, w, &.{ "-C", tmp, "checkout", "--quiet", "--detach", commit }) catch |checkout_err| {
            if (direct_err.written().len != 0) try w.writeAll(direct_err.written());
            return checkout_err;
        };
    }
    const head = try git(a, io, env, w, &.{ "-C", tmp, "rev-parse", "--verify", head_ref });
    if (!eq(mem.trimEnd(u8, head, "\r\n"), commit)) {
        try w.print("checkout of {s} did not match commit {s}\n", .{ url, commit });
        return error.NotFetched;
    }
    try cwd().deleteTree(io, try fmt(a, "{s}/.git", .{tmp}));
    try cwd().writeFile(io, .{
        .sub_path = try fmt(a, "{s}" ++ sentinel, .{tmp}),
        .data = "",
        .flags = .{ .exclusive = true },
    });
    try publish(io, tmp, dest, marker);
}

/// The package as it is now: a branch is asked for its commit each time, and a commit is fetched once.
/// Everything lives in `a`. The reason of a refusal is written. In `env`, GIT_TERMINAL_PROMPT=0 keeps git from asking.
pub fn checkout(a: A, io: Io, env: *const process.Environ.Map, home: S, s: RemoteSpec, w: *Io.Writer) !Checkout {
    const url = try fmt(a, "https://github.com/{s}/{s}", .{ s.owner, s.repo });
    const commit = if (isCommit(s.ref))
        s.ref
    else
        try named(
            a,
            try git(a, io, env, w, &.{ "ls-remote", "--", url, s.ref, try fmt(a, "{s}^{{}}", .{s.ref}) }),
            s.ref,
        ) orelse {
            try w.print("{s} has no branch or tag {s}. A commit needs all of its 40 digits\n", .{ url, s.ref });
            return error.NotFetched;
        };
    const dest = try destination(a, home, s, commit);
    try fetchCommitInto(a, io, env, url, commit, dest, w);
    const path = if (s.subpath.len == 0) dest else try fmt(a, "{s}/{s}", .{ dest, s.subpath });
    if (!try exists(io, path)) {
        try w.print("{s} has no {s}\n", .{ url, s.subpath });
        return error.NotFetched;
    }
    return .{ .path = path, .commit = commit };
}

pub fn cachedUrl(a: A, io: Io, home: S, url: S, commit: S) !?S {
    if (!ps.isGitUrl(url) or !isGitCommit(commit)) return error.InvalidRemoteSpec;
    const dest = try gitDestination(a, home, url, commit);
    return if (try exists(io, try fmt(a, "{s}" ++ sentinel, .{dest}))) dest else null;
}

pub fn checkoutUrl(a: A, io: Io, env: *const process.Environ.Map, home: S, url: S, commit: S, w: *Io.Writer) !S {
    if (!ps.isGitUrl(url) or !isGitCommit(commit)) return error.InvalidRemoteSpec;
    const dest = try gitDestination(a, home, url, commit);
    try fetchCommitInto(a, io, env, url, commit, dest, w);
    return dest;
}

const sentinel = "/.blaze-fetched-ok";

pub fn cached(a: A, io: Io, home: S, spec: RemoteSpec) !?S {
    if (!isCommit(spec.ref) or spec.subpath.len != 0) return error.InvalidRemoteSpec;
    const dest = try destination(a, home, spec, spec.ref);
    return if (try exists(io, try fmt(a, "{s}" ++ sentinel, .{dest}))) dest else null;
}

var stage_seq: std.atomic.Value(u64) = .init(0);

pub fn stage(a: A, io: Io, dest: S) !S {
    try cwd().createDirPath(io, std.fs.path.dirname(dest).?);
    const id = stage_seq.fetchAdd(1, .monotonic);
    const tmp = try fmt(a, "{s}.tmp.{d}.{d}", .{ dest, Io.Clock.Timestamp.now(io, .boot).raw.nanoseconds, id });
    try cwd().createDir(io, tmp, .default_dir);
    return tmp;
}

pub fn publish(io: Io, tmp: S, dest: S, marker: S) !void {
    cwd().rename(tmp, cwd(), dest, io) catch |err| {
        if (!try exists(io, marker)) return err;
        try cwd().deleteTree(io, tmp);
    };
}

const t = std.testing;

test "a fetched commit is not fetched again, and a branch, a tag or a note on one names its commit" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const one: [40]u8 = @splat('1');
    const two: [40]u8 = @splat('2');
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const place = ".blaze/gh/a/b/" ++ one;
    try tmp.dir.createDirPath(t.io, place ++ "/sub");
    try tmp.dir.writeFile(t.io, .{ .sub_path = place ++ sentinel, .data = "" });
    var out = Io.Writer.Allocating.init(a);
    const found = try checkout(
        a,
        t.io,
        &.init(a),
        home,
        (try parseRemoteSpec("gh:A/b@" ++ one ++ "/sub")).?,
        &out.writer,
    );
    try t.expectEqualStrings(try fmt(a, "{s}/" ++ place ++ "/sub", .{home}), found.path);
    try t.expectError(
        error.NotFetched,
        checkout(a, t.io, &.init(a), home, (try parseRemoteSpec("gh:a/b@" ++ one ++ "/missing")).?, &out.writer),
    );
    try t.expectEqualStrings("https://github.com/a/b has no missing\n", out.written());
    const list = one ++
        "\tHEAD\n" ++
        one ++
        "\trefs/heads/v1\n" ++
        one ++
        "\trefs/tags/v2\n" ++
        two ++
        "\trefs/tags/v2^{}\n";
    try t.expectEqualStrings(&one, (try named(a, list, "HEAD")).?);
    try t.expectEqualStrings(&one, (try named(a, list, "v1")).?);
    try t.expectEqualStrings(&two, (try named(a, list, "v2")).?);
    try t.expectEqual(null, try named(a, list, "v3"));
    try t.expectError(error.UnexpectedGitAnswer, named(a, "no\tHEAD\n", "HEAD"));
}

test "remote spellings" {
    for ([_][3]S{
        .{ "gh:a/b", "HEAD", "" },
        .{ "gh:a/b@v1", "v1", "" },
        .{ "gh:a/b/c/d", "HEAD", "c/d" },
        .{ "gh:a/b@v1/c/d", "v1", "c/d" },
        .{ "github:a/b", "HEAD", "" },
        .{ "https://github.com/a/b.git", "HEAD", "" },
        .{ "https://github.com/a/b.git@v1/c/", "v1", "c" },
    }) |case| {
        const spec = (try parseRemoteSpec(case[0])).?;
        try t.expectEqualStrings("a", spec.owner);
        try t.expectEqualStrings("b", spec.repo);
        try t.expectEqualStrings(case[1], spec.ref);
        try t.expectEqualStrings(case[2], spec.subpath);
    }
    try t.expect(try parseRemoteSpec("./a") == null);
}

test "reject unsafe specs" {
    for ([_]S{
        "gh:",        "gh:/b",     "gh:a/",    "gh:a/b@",   "gh:a/b@.",   "gh:a/b@-x",   "gh:-a/b",    "gh:a/-b",
        "gh:../b",    "gh:a/b/..", "gh:a/b/.", "gh:a/b//x", "gh:a/b/",    "gh:a/b@a..b", "gh:a/b@a@b", "gh:a/b/x\\y",
        "gh:a/b/x;y", "gh:a/b|",   "gh:a/b&",  "gh:a/b$",   "gh:a/b\x60", "gh:a/b'",     "gh:a/b\"",   "gh:a/b c",
    }) |raw| try t.expectError(error.InvalidRemoteSpec, parseRemoteSpec(raw));
}

test "checkoutUrl fetches and caches distinct commits from a local file repository" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var env = try t.environ.createMap(a);
    try env.put("GIT_TERMINAL_PROMPT", "0");
    try env.put("GIT_CONFIG_NOSYSTEM", "1");
    try env.put("GIT_CONFIG_GLOBAL", "/dev/null");
    try env.put("LC_ALL", "C");
    var log: Io.Writer.Allocating = .init(a);
    try tmp.dir.createDirPath(t.io, "repo");
    try tmp.dir.createDirPath(t.io, "home");
    const repo = try tmp.dir.realPathFileAlloc(t.io, "repo", a);
    const home = try tmp.dir.realPathFileAlloc(t.io, "home", a);
    _ = try git(a, t.io, &env, &log.writer, &.{ "init", "--quiet", "--", repo });
    _ = try git(a, t.io, &env, &log.writer, &.{ "-C", repo, "config", "user.email", "test@example.invalid" });
    _ = try git(a, t.io, &env, &log.writer, &.{ "-C", repo, "config", "user.name", "Test" });
    _ = try git(a, t.io, &env, &log.writer, &.{ "-C", repo, "config", "uploadpack.allowAnySHA1InWant", "false" });
    _ = try git(a, t.io, &env, &log.writer, &.{ "-C", repo, "config", "uploadpack.allowReachableSHA1InWant", "false" });
    _ = try git(a, t.io, &env, &log.writer, &.{ "-C", repo, "config", "uploadpack.allowTipSHA1InWant", "false" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "repo/version.txt", .data = "first" });
    _ = try git(a, t.io, &env, &log.writer, &.{ "-C", repo, "add", "." });
    _ = try git(
        a,
        t.io,
        &env,
        &log.writer,
        &.{ "-C", repo, "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", "first" },
    );
    const c1 = mem.trimEnd(u8, try git(a, t.io, &env, &log.writer, &.{ "-C", repo, "rev-parse", "HEAD" }), "\r\n");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "repo/version.txt", .data = "second" });
    _ = try git(a, t.io, &env, &log.writer, &.{ "-C", repo, "add", "." });
    _ = try git(
        a,
        t.io,
        &env,
        &log.writer,
        &.{ "-C", repo, "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", "second" },
    );
    const c2 = mem.trimEnd(u8, try git(a, t.io, &env, &log.writer, &.{ "-C", repo, "rev-parse", "HEAD" }), "\r\n");
    const url = try fmt(a, "file://{s}", .{repo});
    try t.expect(try cachedUrl(a, t.io, home, url, c1) == null);
    // Force protocol v0 so direct shallow fetch of unadvertised commit c1 fails and proves the fallback runs.
    try env.put("GIT_CONFIG_COUNT", "1");
    try env.put("GIT_CONFIG_KEY_0", "protocol.version");
    try env.put("GIT_CONFIG_VALUE_0", "0");
    const probe_dir = try fmt(a, "{s}/probe", .{home});
    _ = try git(a, t.io, &env, &log.writer, &.{ "init", "--quiet", "--", probe_dir });
    var probe_err: Io.Writer.Allocating = .init(a);
    try t.expectError(
        error.NotFetched,
        git(a, t.io, &env, &probe_err.writer, &.{ "-C", probe_dir, "fetch", "--quiet", "--depth", "1", "--", url, c1 }),
    );
    try t.expect(shouldFallbackFetch(probe_err.written()));
    // Now checkoutUrl must succeed via the ref-fetch fallback.
    const dir1 = try checkoutUrl(a, t.io, &env, home, url, c1, &log.writer);
    try t.expectEqualStrings(
        "first",
        try cwd().readFileAlloc(t.io, try fmt(a, "{s}/version.txt", .{dir1}), a, .limited(64)),
    );
    try t.expectError(error.FileNotFound, cwd().access(t.io, try fmt(a, "{s}/.git", .{dir1}), .{}));
    try t.expectEqualStrings(dir1, (try cachedUrl(a, t.io, home, url, c1)).?);
    const dir2 = try checkoutUrl(a, t.io, &env, home, url, c2, &log.writer);
    try t.expectEqualStrings(
        "second",
        try cwd().readFileAlloc(t.io, try fmt(a, "{s}/version.txt", .{dir2}), a, .limited(64)),
    );
    // Uppercase scheme/host on GitHub maps to the exact same cache directory as lowercase.
    try t.expectEqualStrings(
        try gitDestination(a, home, "https://github.com/org/repo", c1),
        try gitDestination(a, home, "HTTPS://GitHub.COM/Org/Repo.git/", c1),
    );
    try t.expect(!shouldFallbackFetch(""));
    try t.expect(!shouldFallbackFetch("fatal: Authentication failed for 'https://example.org/repo'"));
    try t.expect(shouldFallbackFetch("fatal: remote error: upload-pack: not our ref 0123"));
}
