//! Who fixes which cause, across all checkouts of this repo on this machine, so that no two workers fix the same one.
//! A claim is a file of its name in .git/claims: `BRANCH TIME NOTE`. A claim whose branch is gone is free.
const std = @import("std");
const r = @import("run.zig");
const Dev = r.Dev;
const S = []const u8;
const Io = std.Io;
const mem = std.mem;

pub const usage =
    \\dev claim                     every claim, oldest first
    \\dev claim CAUSE [NOTE]        take it, before the first edit; exit 1 names the branch that has it
    \\dev claim --plan PLAN         a round's plan, each cause with who holds it or FREE: pick a FREE one
    \\dev claim --done CAUSE        give it back: fixed and merged, or dropped
    \\  CAUSE is spelled as in the score (GapOutlives, argument_count). Two errors often share one bug: once you know the
    \\  function to change, claim that too (paths.zig.path), before the edit, and look for both.
    \\
;

const Claim = struct { cause: S, text: S, time: Io.Timestamp };

fn holder(text: S) S {
    return text[0 .. mem.findScalar(u8, text, ' ') orelse text.len];
}

pub fn run(d: *Dev, args: []const S) !r.Exit {
    const git = try d.text(.{ .argv = &.{ "git", "rev-parse", "--path-format=absolute", "--git-common-dir" } });
    const name = try d.makeDir(try d.path(&.{ git, "claims" }));
    var dir = try Io.Dir.cwd().openDir(d.io, name, .{ .iterate = true });
    defer dir.close(d.io);
    if (args.len == 0) {
        for (try all(d, dir)) |claim| try d.say("{s}  {s}\n", .{ claim.cause, claim.text });
        return .ok;
    }
    if (args.len > 2) return error.Usage;
    if (r.eql(args[0], "--plan")) {
        if (args.len != 2) return error.Usage;
        const text = d.read(args[1]) catch |err| {
            try d.note("claim: no plan at '{s}': {t}\n", .{ args[1], err });
            return .usage;
        };
        try d.say("{s}", .{try plan(d.a, try all(d, dir), text)});
        return .ok;
    }
    const done = r.eql(args[0], "--done");
    if (done and args.len != 2) return error.Usage;
    const cause = if (done) args[1] else args[0];
    for (cause, 0..) |c, i| {
        if (!std.ascii.isAlphanumeric(c) and (mem.findScalar(u8, "_.-", c) == null or i == 0 and c != '_')) {
            try d.note("claim: a cause is one word: {s}\n", .{cause});
            return .usage;
        }
    }
    if (cause.len == 0) return error.Usage;
    // A claim is freed with its branch, so a checkout without one cannot hold any.
    const branch = try d.textFor(.{ .argv = &.{ "git", "symbolic-ref", "-q", "--short", "HEAD" } }, &.{ 0, 1 });
    if (branch[0] == 1) {
        try d.note("claim: this checkout is on no branch\n", .{});
        return .usage;
    }
    const me = branch[1];
    if (dir.readFileAlloc(d.io, cause, d.a, .unlimited)) |text| {
        const who = holder(mem.trimEnd(u8, text, "\n"));
        if (r.eql(who, me)) {
            if (done) try dir.deleteFile(d.io, cause);
            return .ok;
        }
        if (who.len == 0 or
            try d.runFor(
                .{ .argv = &.{ "git", "show-ref", "-q", "--verify", try d.fmt("refs/heads/{s}", .{who}) } },
                &.{ 0, 1 },
            ) == 0)
        {
            return held(d, cause, text);
        }
        try dir.deleteFile(d.io, cause);
    } else |err| if (err != error.FileNotFound) return err;
    if (done) return .ok;
    // Creates the file or fails, so two that ask at once cannot both have it.
    const file = dir.createFile(d.io, cause, .{ .exclusive = true }) catch |err| {
        if (err != error.PathAlreadyExists) return err;
        return held(d, cause, try dir.readFileAlloc(d.io, cause, d.a, .unlimited));
    };
    defer file.close(d.io);
    const time = std.time.epoch.EpochSeconds{ .secs = @intCast(d.now().toSeconds()) };
    const day = time.getDaySeconds();
    try file.writeStreamingAll(
        d.io,
        try d.fmt("{s} {d:0>2}:{d:0>2}Z {s}\n", .{
            me,                                 day.getHoursIntoDay(), day.getMinutesIntoHour(),
            if (args.len == 2) args[1] else "",
        }),
    );
    return .ok;
}

fn held(d: *Dev, cause: S, text: S) !r.Exit {
    try d.note("claim: {s} is held: {s}\n", .{ cause, mem.trimEnd(u8, text, "\n") });
    return .fail;
}

fn all(d: *Dev, dir: Io.Dir) ![]Claim {
    var list: std.ArrayList(Claim) = .empty;
    var it = dir.iterate();
    while (try it.next(d.io)) |entry| {
        if (entry.kind == .file) {
            // Given back meanwhile.
            const stat = dir.statFile(d.io, entry.name, .{}) catch |err|
                if (err == error.FileNotFound) continue else return err;
            const text = dir.readFileAlloc(d.io, entry.name, d.a, .unlimited) catch |err|
                if (err == error.FileNotFound) continue else return err;
            try list.append(d.a, .{
                .cause = try d.a.dupe(u8, entry.name),
                .text = mem.trimEnd(u8, text, "\n"),
                .time = stat.mtime,
            });
        }
    }
    mem.sort(Claim, list.items, {}, struct {
        fn less(_: void, x: Claim, y: Claim) bool {
            return x.time.nanoseconds < y.time.nanoseconds;
        }
    }.less);
    return list.items;
}

/// Its lines `    KIND CAUSE: N crates..`, each with the holder. A claim may name one shape of a cause
/// (no_method.opaque_deref_clone): that is told, and the rest is free.
fn plan(a: mem.Allocator, claims: []const Claim, text: S) !S {
    var out: Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    var lines = r.lines(text);
    while (lines.next()) |line| {
        const cause = causeOf(line) orelse continue;
        try w.print("{s}  ", .{line});
        for (claims) |claim| {
            if (r.eql(claim.cause, cause)) break try w.writeAll(holder(claim.text));
        } else try w.writeAll("FREE");
        var parts = false;
        for (claims) |claim| {
            if (r.starts(claim.cause, cause) and claim.cause.len > cause.len and claim.cause[cause.len] == '.') {
                if (!parts) try w.writeAll(" parts:");
                parts = true;
                try w.print(" {s}={s}", .{ claim.cause[cause.len + 1 ..], holder(claim.text) });
            }
        }
        try w.writeByte('\n');
    }
    return out.written();
}

fn causeOf(line: S) ?S {
    if (!r.starts(line, "    ")) return null;
    const kind = line[4 .. mem.findScalarPos(u8, line, 4, ' ') orelse return null];
    if (kind.len == 0) return null;
    for (kind) |c| if (!std.ascii.isLower(c)) return null;
    const rest = line[4 + kind.len + 1 ..];
    const end = mem.find(u8, rest, ": ") orelse return null;
    for (rest[0..end]) |c| if (!std.ascii.isAlphanumeric(c) and c != '_') return null;
    const count = mem.trimStart(u8, rest[end + 2 ..], "0123456789");
    if (end == 0 or count.len == rest.len - end - 2 or !r.starts(count, " crates")) return null;
    return rest[0..end];
}

test "a plan names who holds a cause, and the parts of one" {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const none: Io.Timestamp = .{ .nanoseconds = 0 };
    try std.testing.expectEqualStrings(
        \\    gap GapOutlives: 3 crates, 9 functions  rust/a
        \\    wrong no_method: 2 crates  FREE parts: deref=rust/b
        \\
    , try plan(arena.allocator(), &.{
        .{ .cause = "GapOutlives", .text = "rust/a 10:00 x", .time = none },
        .{ .cause = "no_method.deref", .text = "rust/b", .time = none },
    },
        \\1. a cause
        \\    gap GapOutlives: 3 crates, 9 functions
        \\      not this: 1 crates
        \\    wrong no_method: 2 crates
        \\    wrong thing: x crates
    ));
}
