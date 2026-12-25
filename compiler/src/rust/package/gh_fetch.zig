//! A package of GitHub, named as `github:OWNER/REPO[@REF][/PATH]`, and the folders that downloads are made in.
const std = @import("std");
const Io = std.Io;
const cwd = Io.Dir.cwd;
const A = std.mem.Allocator;
const fmt = std.fmt.allocPrint;
const S = []const u8;
const mem = std.mem;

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
    for (s) |c| if (!std.ascii.isAlphanumeric(c) and mem.indexOfScalar(u8, extra, c) == null) return false;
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
fn git(a: A, io: Io, env: *const std.process.Environ.Map, w: *Io.Writer, args: []const S) !S {
    const said = std.process.run(a, io, .{
        .argv = try mem.concat(a, S, &.{ &.{ "git", "-c", "core.hooksPath=/dev/null" }, args }),
        .environ_map = env,
    }) catch |err| {
        if (err == error.FileNotFound) {
            try w.writeAll("git is not installed, and packages of GitHub are fetched with it\n");
        }
        return err;
    };
    if (said.term != .exited or said.term.exited != 0) {
        try w.writeAll(said.stderr);
        return error.NotFetched;
    }
    return said.stdout;
}

pub fn isCommit(ref: S) bool {
    if (ref.len != 40) return false;
    for (ref) |c| if (!std.ascii.isDigit(c) and (c < 'a' or c > 'f')) return false;
    return true;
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
    const root = try std.ascii.allocLowerString(a, try fmt(a, "/{s}/{s}/{s}", .{ s.owner, s.repo, commit }));
    return fmt(a, "{s}/.blaze/gh{s}", .{ home, root });
}

/// The package as it is now: a branch is asked for its commit each time, and a commit is fetched once.
/// Everything lives in `a`. The reason of a refusal is written. In `env`, GIT_TERMINAL_PROMPT=0 keeps git from asking.
pub fn checkout(a: A, io: Io, env: *const std.process.Environ.Map, home: S, s: RemoteSpec, w: *Io.Writer) !Checkout {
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
    const marker = try fmt(a, "{s}" ++ sentinel, .{dest});
    if (!try exists(io, marker)) {
        const tmp = try stage(a, io, dest);
        errdefer cwd().deleteTree(io, tmp) catch {};
        _ = try git(a, io, env, w, &.{ "init", "--quiet", "--", tmp });
        _ = try git(a, io, env, w, &.{ "-C", tmp, "fetch", "--quiet", "--depth", "1", "--", url, commit });
        _ = try git(a, io, env, w, &.{ "-C", tmp, "checkout", "--quiet", "--detach", "FETCH_HEAD" });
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
    const path = if (s.subpath.len == 0) dest else try fmt(a, "{s}/{s}", .{ dest, s.subpath });
    if (!try exists(io, path)) {
        try w.print("{s} has no {s}\n", .{ url, s.subpath });
        return error.NotFetched;
    }
    return .{ .path = path, .commit = commit };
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
