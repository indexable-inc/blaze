//! Search the working tree, including new pages before they are staged.
const std = @import("std");
const r = @import("run.zig");
const S = []const u8;
const mem = std.mem;

pub const usage =
    \\dev docs [--summary] [WORD ...]
    \\  Find all words in a path, Markdown page or //! comments, ignoring ASCII case.
    \\  Add --summary to show the first matching line.
    \\
;

fn excerpt(path: S, text: S, words: []const S, matched: []bool) ?S {
    const markdown = mem.endsWith(u8, path, ".md");
    if (!markdown and (!r.has(text, "//!") or r.has(text, "\x00"))) return null;
    for (words, matched) |word, *seen| seen.* = std.ascii.findIgnoreCase(path, word) != null;
    var first: ?S = null;
    var hit: ?S = null;
    var rows = r.lines(text);
    while (rows.next()) |raw| {
        const line = mem.trim(u8, raw, " \t\r");
        const body = if (markdown) line else mem.cutPrefix(u8, line, "//!") orelse continue;
        const content = mem.trim(u8, body, " \t");
        if (content.len == 0) continue;
        if (first == null and !r.eql(content, "---")) first = content;
        for (words, matched) |word, *seen| {
            if (!seen.* and std.ascii.findIgnoreCase(content, word) != null) {
                seen.* = true;
                if (hit == null) hit = content;
            }
        }
        if (first != null and mem.findScalar(bool, matched, false) == null) break;
    }
    if (!markdown and first == null and hit == null) return null;
    if (mem.findScalar(bool, matched, false) != null) return null;
    return hit orelse first orelse "";
}

pub fn run(d: *r.Dev, args: []const S) !r.Exit {
    const summary = args.len != 0 and r.eql(args[0], "--summary");
    const words = args[@intFromBool(summary)..];
    const matched = try d.a.alloc(bool, words.len);
    const listed = try d.text(.{
        .argv = &.{ "git", "ls-files", "-z", "--cached", "--others", "--exclude-standard" },
        .cwd = d.root,
    });
    var files: std.ArrayList(S) = .empty;
    var paths = mem.splitScalar(u8, listed, 0);
    while (paths.next()) |path| {
        if (path.len != 0) {
            try files.append(d.a, path);
        }
    }
    var found = false;
    for (r.sorted(files.items)) |path| {
        const name = try d.path(&.{ d.root, path });
        // Git also lists unstaged deletions, symlinks and submodules.
        const stat = std.Io.Dir.cwd().statFile(d.io, name, .{ .follow_symlinks = false }) catch |err| {
            if (err == error.FileNotFound) continue;
            return err;
        };
        if (stat.kind != .file) continue;
        const text = try d.read(name);
        defer d.a.free(text);
        const line = excerpt(path, text, words, matched) orelse continue;
        if (summary) try d.say("{s}  {s}\n", .{ path, line }) else try d.say("{s}\n", .{path});
        found = true;
    }
    if (found) return .ok;
    try d.note("No matching docs. Try fewer words or blaze know.\n", .{});
    return .fail;
}

test "docs finds words across lines and paths but excludes source code" {
    const t = std.testing;
    var matched: [3]bool = undefined;
    const source = "#![no_std]\r\n//! Read files\r\n  //! in batches\r\nfn write() {}";
    try t.expectEqualStrings("Read files", excerpt("lib.rs", source, &.{ "LIB", "files", "batches" }, &matched).?);
    try t.expect(excerpt("lib.rs", source, &.{"write"}, matched[0..1]) == null);
    try t.expect(excerpt("lib.rs", "fn read() {}", &.{"lib"}, matched[0..1]) == null);
    try t.expectEqualStrings(
        "Write changes",
        excerpt("README.md", "# Intro\nWrite changes", &.{"write"}, matched[0..1]).?,
    );
}
