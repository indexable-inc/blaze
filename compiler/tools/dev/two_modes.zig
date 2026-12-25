//! A compiler built in one mode reads what one built in another mode wrote, in both orders. No test in one program can
//! find bytes that differ between two: a stored body once began with a number that Zig gives anew in each build.
const std = @import("std");
const builtin = @import("builtin");
const r = @import("run.zig");
const Dev = r.Dev;
const S = []const u8;
const mem = std.mem;

const home_folder = ".blaze";

pub const usage =
    \\dev two-modes LADDER LADDER   each reads what the other wrote: the ones of `zig build ladder-dev` and `ladder-score`
    \\
;

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len != 2) return error.Usage;
    const one = try d.real(args[0]);
    const two = try d.real(args[1]);
    const library = try d.libraryDigest();
    const tmp = try d.scratch();
    defer d.discard(tmp);
    for ([_][2]S{ .{ one, two }, .{ two, one } }) |order| {
        const writer = std.fs.path.basename(order[0]);
        const reader = std.fs.path.basename(order[1]);
        // A store of its own, so that nothing is there yet. A compiler reads only below its home, so links do not do.
        const home = try d.path(&.{ tmp, writer });
        for ([_][2]S{ .{ "library", library }, .{ "corpus/src", "hex-0.4.3" }, .{ "corpus/index", "hex" } }) |part| {
            const to = try d.makeDir(try d.path(&.{ home, home_folder, part[0] }));
            const clone: S = if (builtin.os.tag == .macos) "-cR" else "-R";
            try d.run(.{ .argv = &.{ "cp", clone, try d.path(&.{ d.home, home_folder, part[0], part[1] }), to } });
        }
        try std.Io.Dir.cwd().createDirPath(d.io, try d.path(&.{ home, home_folder, "store" }));
        const wrote = try score(d, tmp, home, order[0]);
        const read = try score(d, tmp, home, order[1]);
        const again = try score(d, tmp, home, order[0]);
        try d.say("{s} wrote with {d} G instructions, {s} read with {d} G, {s} again with {d} G\n", .{
            writer,
            wrote,
            reader,
            read,
            writer,
            again,
        });
        // The modes share a store, so the writer finds nothing left to do, whatever the reader added.
        if (again * 3 >= wrote) return bad(d, "nothing was read back");
        if (try images(d, try d.path(&.{ home, home_folder, "store", "images-1" })) != 1) {
            return bad(d, "each has an image of its own");
        }
    }
    return .ok;
}

fn bad(d: *Dev, why: S) !r.Exit {
    try d.note("FAIL two modes: {s}\n", .{why});
    return .fail;
}

/// The G instructions that it took to build and run one crate.
fn score(d: *Dev, tmp: S, home: S, ladder: S) !u64 {
    const log = try d.path(&.{ tmp, "out" });
    try d.run(.{
        .argv = &.{ ladder, "src/rust/mono", "--rung=run", "--only=hex", "--jobs=2" },
        .cwd = d.compiler,
        .env = &.{.{ "HOME", home }},
        .log = log,
        .tail = 1000,
    });
    const out = try d.read(log);
    var count: ?u64 = null;
    var lines = r.lines(out);
    while (lines.next()) |line| {
        for ([_]S{ "refused", "does not fit", "not written" }) |word| {
            if (std.ascii.findIgnoreCase(line, word) != null) {
                try d.note("{s}\n", .{line});
                return error.StoreRefused;
            }
        }
        if (!r.starts(line, "run: 1/1 programs match rustc, ")) continue;
        const end = mem.trimEnd(u8, line, " ");
        const words = " G instructions";
        if (!mem.endsWith(u8, end, words)) continue;
        const before = end[0 .. end.len - words.len];
        count = try std.fmt.parseInt(
            u64,
            before[(mem.findScalarLast(u8, before, ' ') orelse return error.NoCount) + 1 ..],
            10,
        );
    }
    return count orelse {
        try d.note("{s}\n", .{r.tail(out, 5)});
        return error.ProgramDoesNotMatchRustc;
    };
}

fn images(d: *Dev, name: S) !usize {
    var dir = try std.Io.Dir.cwd().openDir(d.io, name, .{ .iterate = true });
    defer dir.close(d.io);
    var walk = try dir.walk(d.a);
    var count: usize = 0;
    while (try walk.next(d.io)) |entry| count += @intFromBool(mem.endsWith(u8, entry.basename, ".names"));
    return count;
}
