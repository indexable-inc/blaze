//! From the Blaze root with this revision's blaze on PATH:
//! zig run compiler/tools/merge_replay.zig -- REPOSITORY
//! Use a trusted, full clone. Git writes unreachable objects but leaves refs,
//! the index and the checkout alone. Replay covers merges reachable from all refs.
const std = @import("std");
const S = []const u8;
const Git = struct {
    a: std.mem.Allocator,
    io: std.Io,
    repo: S,
    attributes: S,

    fn run(g: Git, argv: []const S, allow_conflict: bool) !std.process.RunResult {
        const result = try std.process.run(g.a, g.io, .{ .argv = argv, .cwd = .{ .path = g.repo } });
        if (result.stderr.len != 0) try std.Io.File.stderr().writeStreamingAll(g.io, result.stderr);
        if (result.term != .exited) return error.GitInterrupted;
        if (result.term.exited != 0 and !(allow_conflict and result.term.exited == 1)) return error.GitFailed;
        return result;
    }

    fn read(g: Git, argv: []const S) !S {
        return std.mem.trimEnd(u8, (try g.run(argv, false)).stdout, "\n");
    }

    fn replay(g: Git, out: *std.Io.Writer, row: S) !enum { same, conflict, different } {
        var ids = std.mem.tokenizeScalar(u8, row, ' ');
        const commit = ids.next() orelse return error.MissingCommit;
        const expected = ids.next() orelse return error.MissingTree;
        var left = ids.next() orelse return error.MissingParent;
        while (ids.next()) |right| {
            const result = try g.run(&.{
                "git",        "-c",           g.attributes,                  "-c", "merge.blaze.driver=blaze merge-driver %O %A %B %P",
                "merge-tree", "--write-tree", "--allow-unrelated-histories", left, right,
            }, true);
            var lines = std.mem.tokenizeScalar(u8, result.stdout, '\n');
            const tree = lines.next() orelse return error.MissingMergeTree;
            const conflict = result.term.exited == 1;
            if (!conflict and ids.peek() != null) {
                // Preserve both parents for merge-base selection on the next
                // leg of an octopus. Stop at the first unresolved leg.
                left = try g.read(&.{
                    "git",         "-c", "user.name=Replay",   "-c", "user.email=replay@localhost",
                    "commit-tree", tree, "-p",                 left, "-p",
                    right,         "-m", "Intermediate merge",
                });
                continue;
            }
            if (!conflict and std.mem.eql(u8, tree, expected)) return .same;
            try out.print("{s} {s}\n", .{ commit, if (conflict) "conflict" else "different" });
            const paths = try g.read(&.{
                "git", "diff-tree", "--no-commit-id", "--name-only", "--no-renames", "-r", expected, tree,
            });
            if (paths.len != 0) try out.print("{s}\n", .{paths});
            try out.flush();
            return if (conflict) .conflict else .different;
        }
        return error.MissingParent;
    }
};

pub fn main(init: std.process.Init) !void {
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    if (args.len != 2) {
        try std.Io.File.stderr().writeStreamingAll(init.io, "usage: merge_replay REPOSITORY\n");
        return error.ExpectedRepository;
    }
    const path = try std.Io.Dir.cwd().realPathFileAlloc(init.io, ".gitattributes", a);
    var git: Git = .{
        .a = a,
        .io = init.io,
        .repo = args[1],
        .attributes = try std.mem.concat(a, u8, &.{ "core.attributesFile=", path }),
    };
    const history = try git.read(&.{
        "git", "log", "--all", "--merges", "--no-show-signature", "--format=%H %T %P",
    });
    var buffer: [4096]u8 = undefined;
    var stdout = std.Io.File.stdout().writerStreaming(init.io, &buffer);
    const out = &stdout.interface;
    var rows = std.mem.tokenizeScalar(u8, history, '\n');
    var same: usize = 0;
    var conflict: usize = 0;
    var different: usize = 0;
    while (rows.next()) |row| {
        var arena = std.heap.ArenaAllocator.init(init.gpa);
        defer arena.deinit();
        git.a = arena.allocator();
        switch (try git.replay(out, row)) {
            .same => same += 1,
            .conflict => conflict += 1,
            .different => different += 1,
        }
    }
    try out.print("same as committed {d}\nconflict {d}\ndifferent {d}\n", .{ same, conflict, different });
    try out.flush();
}
