//! What `zig build check` refuses in the tracked files: a Python or shell script, as neither runs the same on every
//! system and a shell loses the exit code of a step, a link that climbs with `..`, as it breaks when its page moves,
//! and in this program an error that nobody sees.
const std = @import("std");
const r = @import("run.zig");
const Dev = r.Dev;
const S = []const u8;
const mem = std.mem;

pub const usage =
    \\dev rules                     no Python or shell file outside a short list, no `..` in a Markdown link, no ignored error in compiler/tools/dev; part of `zig build check`
    \\
;

/// Shorten it. A new tool is a command here, or a step in compiler/build.zig.
const allowed = [_]S{
    // A person pipes these into a shell before there is a blaze.
    "packages/site-web/install.sh",
    "packages/site-web/install.ps1",
    "compiler/tools/ci/install-test.sh",
    "compiler/tools/ci/stamp-install.sh",
    // Of the harness application: both start a program that they first build.
    "packages/harness/scripts/",
};

const suffixes = [_]S{
    ".py",  ".pyw", ".sh", ".bash",    ".zsh", ".fish", ".nu", ".ps1", ".bat",
    ".cmd", ".pl",  ".rb", ".command",
};

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len != 0) return error.Usage;
    const listed = try d.text(.{ .argv = &.{ "git", "ls-files" }, .cwd = d.root });
    var found: usize = 0;
    var count: usize = 0;
    var it = r.lines(listed);
    while (it.next()) |path| {
        count += 1;
        const own = r.starts(path, "compiler/tools/dev/") and mem.endsWith(u8, path, ".zig");
        const bare = mem.findScalar(u8, std.fs.path.basenamePosix(path), '.') == null;
        const page = mem.endsWith(u8, path, ".md");
        if (isAllowed(path) or !(own or bare or page or hasSuffix(path))) continue;
        const full = try d.path(&.{ d.root, path });
        // Deleted, and not yet in the index.
        if (!try d.exists(full)) continue;
        if (own) {
            if (mem.find(u8, try d.read(full), "catch " ++ "{}") == null) continue;
            try d.note("rules: {s} ignores an error\n", .{path});
        } else if (page) {
            const link = climbs(try d.read(full)) orelse continue;
            try d.note("rules: {s} links to {s}: start at the root of the repository, as in /compiler/AGENTS.md\n", .{
                path,
                link,
            });
        } else {
            if (!hasSuffix(path) and !isScript(try start(d, full))) continue;
            try d.note(
                "rules: {s} is a script: make it a command of compiler/tools/dev or a step of compiler/build.zig\n",
                .{path},
            );
        }
        found += 1;
    }
    // An empty list would pass without having looked.
    if (count < 1000) return error.ListOfFilesTooShort;
    return if (found == 0) .ok else .fail;
}

fn isAllowed(path: S) bool {
    return for (allowed) |name| {
        if (if (name[name.len - 1] == '/') r.starts(path, name) else r.eql(path, name)) break true;
    } else false;
}

fn hasSuffix(path: S) bool {
    return for (suffixes) |suffix| {
        if (mem.endsWith(u8, path, suffix)) break true;
    } else false;
}

/// The first link of a page that has a `..` part.
fn climbs(text: S) ?S {
    var rest = text;
    while (mem.find(u8, rest, "](")) |at| {
        rest = rest[at + 2 ..];
        const link = rest[0 .. mem.findAny(u8, rest, ")#? \n") orelse rest.len];
        if (mem.find(u8, link, "://") != null) continue;
        var parts = mem.splitScalar(u8, link, '/');
        while (parts.next()) |part| if (r.eql(part, "..")) return link;
    }
    return null;
}

fn isScript(first: S) bool {
    return r.starts(first, "#!");
}

/// The first bytes. A link to a folder has none.
fn start(d: *Dev, path: S) !S {
    const file = std.Io.Dir.cwd().openFile(d.io, path, .{}) catch |err| return if (err == error.IsDir) "" else err;
    defer file.close(d.io);
    if ((try file.stat(d.io)).kind != .file) return "";
    const bytes = try d.a.alloc(u8, 2);
    return bytes[0..try file.readPositionalAll(d.io, bytes, 0)];
}

test "the list allows a folder by its slash and a file by its whole name" {
    const t = std.testing;
    for ([_]S{
        "packages/harness/scripts/x.py",      "packages/site-web/install.sh",
        "compiler/tools/ci/stamp-install.sh",
    }) |path| {
        try t.expect(isAllowed(path));
    }
    for ([_]S{
        "Formula/blaze.rb", "library.py",            "packages/site-web/install.sh.sh",
        "tools/round.sh",   "compiler/library/x.py",
    }) |path| {
        try t.expect(!isAllowed(path));
    }
    try t.expect(hasSuffix("a/b.py") and !hasSuffix("a/py") and isScript("#!") and !isScript(""));
}

test "a link climbs only by a part that is two dots" {
    const t = std.testing;
    try t.expectEqualStrings("../a.md", climbs("see [a](/a.md) and [b](../a.md#x)").?);
    try t.expectEqualStrings("a/../b.md", climbs("[b](a/../b.md)").?);
    for ([_]S{
        "",                        "[a](/a.md)", "[a](b/c.md)", "[a](a..b/c.md)",
        "[a](https://x.org/../y)", "`../a`",     "[a](",
    }) |page| {
        try t.expect(climbs(page) == null);
    }
}
