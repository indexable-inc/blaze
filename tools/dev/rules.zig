//! What `zig build check` refuses in the tracked files: a Python or shell script, as neither runs the same on every
//! system and a shell loses the exit code of a step, and in this program an error that nobody sees.
const std = @import("std");
const r = @import("run.zig");
const ambient = @import("ambient.zig");
const Dev = r.Dev;
const S = []const u8;

pub const usage =
    \\dev rules [--write]           check scripts, ignored dev errors and Rust ambient authority
    \\  --write lowers std and reach limits. Add --adopt only to initialize pending columns.
    \\
;

/// Shorten it. A new tool is a command here, or a step in compiler/build.zig.
const allowed = [_]S{
    // The Rust project's files. compiler/library.digest covers them.
    "library/",
    // A person pipes these into a shell before there is a blaze.
    "site/install.sh",
    "site/install.ps1",
    "ci/install-test.sh",
    "ci/stamp-install.sh",
    // Of the harness application: both start a program that they first build.
    "crates/harness/scripts/",
};

const suffixes = [_]S{ ".py", ".pyw", ".sh", ".bash", ".zsh", ".fish", ".nu", ".ps1", ".bat", ".cmd", ".pl", ".rb", ".command" };

pub fn run(d: *Dev, args: []const S) !r.Exit {
    const write = args.len > 0 and r.eql(args[0], "--write");
    const adopt = args.len == 2 and r.eql(args[1], "--adopt");
    if (args.len != @as(usize, @intFromBool(write)) + @intFromBool(adopt)) return error.Usage;
    const listed = try d.text(.{ .argv = &.{ "git", "ls-files", "-z" }, .cwd = d.root });
    var found: usize = 0;
    var count: usize = 0;
    var it = std.mem.tokenizeScalar(u8, listed, 0);
    while (it.next()) |path| {
        count += 1;
        const own = r.starts(path, "tools/dev/") and std.mem.endsWith(u8, path, ".zig");
        const bare = std.mem.findScalar(u8, std.fs.path.basenamePosix(path), '.') == null;
        if (isAllowed(path) or !(own or bare or hasSuffix(path))) continue;
        const full = try d.path(&.{ d.root, path });
        // Deleted, and not yet in the index.
        if (!try d.exists(full)) continue;
        if (own) {
            if (std.mem.find(u8, try d.read(full), "catch " ++ "{}") == null) continue;
            try d.note("rules: {s} ignores an error\n", .{path});
        } else {
            if (!hasSuffix(path) and !isScript(try start(d, full))) continue;
            try d.note("rules: {s} is a script: make it a command of tools/dev or a step of compiler/build.zig\n", .{path});
        }
        found += 1;
    }
    // An empty list would pass without having looked.
    if (count < 1000) return error.ListOfFilesTooShort;
    if (!try ambient.check(d, listed, write, adopt)) return .fail;
    return if (found == 0) .ok else .fail;
}

fn isAllowed(path: S) bool {
    return for (allowed) |name| {
        if (if (name[name.len - 1] == '/') r.starts(path, name) else r.eql(path, name)) break true;
    } else false;
}

fn hasSuffix(path: S) bool {
    return for (suffixes) |suffix| {
        if (std.mem.endsWith(u8, path, suffix)) break true;
    } else false;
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
    for ([_]S{ "library/std/x.py", "site/install.sh", "ci/stamp-install.sh" }) |path| try t.expect(isAllowed(path));
    for ([_]S{ "library.py", "site/install.sh.sh", "tools/round.sh", "compiler/library/x.py" }) |path| try t.expect(!isAllowed(path));
    try t.expect(hasSuffix("a/b.py") and !hasSuffix("a/py") and isScript("#!") and !isScript(""));
}

test {
    _ = ambient;
}
