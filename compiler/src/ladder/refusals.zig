//! `--rung=syntax --oracle`: what rustc's parser says of each file that ours refuses. It parses the one file and
//! expands nothing. The output is `src/rust/syntax/corpus.txt`; a file that rustc accepts is our defect.
const std = @import("std");
const rustc = @import("../rust/rustc.zig");
const S = []const u8;
const A = std.mem.Allocator;
const Io = std.Io;
const mem = std.mem;

pub const Refused = struct {
    path: S,
    /// Of the package. The path in the output begins below it.
    root: S,
    edition: S,
};

pub fn run(a: A, io: Io, refused: []Refused, w: *Io.Writer) !u8 {
    const cwd = Io.Dir.cwd();
    const top = try rustc.scratchDir(a, io);
    defer cwd.deleteTree(io, top) catch |err| std.log.err("remove {s}: {t}", .{ top, err });
    const none: rustc.Confined = try .init(a, io, top, &.{});
    try w.writeAll((try none.run(a, io, try rustc.command(a, .unwind, &.{"--version"}, &.{}))).stdout);
    try w.writeAll(
        \\rustc -Zparse-crate-root-only --edition=<edition> --crate-name=probe --error-format=short <path>
        \\First error per rejected standalone root. No files excluded from scoring.
        \\
        \\
    );
    mem.sort(Refused, refused, {}, struct {
        fn before(_: void, x: Refused, y: Refused) bool {
            return mem.lessThan(u8, x.path, y.path);
        }
    }.before);
    var wrong: usize = 0;
    for (refused) |r| {
        const root = try cwd.realPathFileAlloc(io, r.root, a);
        const path = try cwd.realPathFileAlloc(io, r.path, a);
        const confined: rustc.Confined = try .init(a, io, top, &.{root});
        const done = try confined.run(a, io, try rustc.command(a, .unwind, &.{
            "-Zparse-crate-root-only",
            try std.fmt.allocPrint(a, "--edition={s}", .{r.edition}),
            "--crate-name=probe",
            "--error-format=short",
            path,
        }, &.{}));
        const parent = std.fs.path.dirname(root) orelse return error.PackageIsARoot;
        const name = path[parent.len + 1 ..];
        if (done.term.success()) {
            wrong += 1;
            try w.print("{s} ({s}) ACCEPTED\n", .{ name, r.edition });
            continue;
        }
        const place, const text = first(done.stderr, path) orelse {
            // A bad toolchain is no answer about the file.
            std.log.err("rustc {f}: {s}", .{ done.term, done.stderr });
            return error.NoAnswer;
        };
        try w.print("{s} ({s}) {s} {s}\n", .{ name, r.edition, place, text });
    }
    if (wrong != 0) try w.print("{d} files that rustc accepts\n", .{wrong});
    return @intFromBool(wrong != 0);
}

/// Line and column, and the message, of the first error in the file.
fn first(said: S, path: S) ?struct { S, S } {
    var lines = mem.splitScalar(u8, said, '\n');
    while (lines.next()) |line| {
        const rest = mem.cutPrefix(u8, mem.cutPrefix(u8, line, path) orelse continue, ":") orelse continue;
        const place, const kind = mem.cut(u8, rest, ": ") orelse continue;
        if (!mem.startsWith(u8, kind, "error")) continue;
        _, const text = mem.cut(u8, kind, ": ") orelse continue;
        return .{ place, text };
    }
    return null;
}

test "rust.ladder the first error of a file, past those of others" {
    const t = std.testing;
    const place, const text = first(
        "/b.rs:1:1: error: other\n/a.rs:2:3: warning: w\n/a.rs:58:11: error[E0001]: expected `x`: found y\n",
        "/a.rs",
    ).?;
    try t.expectEqualStrings("58:11", place);
    try t.expectEqualStrings("expected `x`: found y", text);
    try t.expect(first("error: no toolchain\n", "/a.rs") == null);
}
