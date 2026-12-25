//! What our compiler answers a build script that tries a small source, beside what rustc says of the same source. A
//! wrong answer selects the wrong flag without a message.
const std = @import("std");
const rustc = @import("../rust/rustc.zig");
const probes = @import("../rust/host/probes.zig");
const pool = @import("../fast/work_pool.zig");
const S = []const u8;
const A = std.mem.Allocator;
const Io = std.Io;
const join = std.fs.path.join;
const target = @import("mod.zig").here;
const mem = std.mem;

/// `unasked`: the pinned toolchain has no std for the target of the question.
const Verdict = enum { same, gap, wrong, unasked };
const Case = struct {
    name: S,
    q: probes.Question,
    ours: probes.Answer,
    theirs: anyerror!?rustc.Result = error.NotAsked,
};

/// Each block of probes.rs whose name has `word` in it.
pub fn sources(a: A, io: Io, word: S, w: *Io.Writer) !u8 {
    var libraries: @import("../project/prober.zig").Stored = .{ .a = a, .io = io };
    const prober = try libraries.prober();
    const c = prober.compiler();
    var cases: std.ArrayList(Case) = .empty;
    var blocks = mem.splitSequence(u8, @embedFile("../rust/host/probes.rs"), "//# ");
    _ = blocks.next();
    while (blocks.next()) |block| {
        const name, const text = mem.cutScalar(u8, block, '\n') orelse return error.ProbeWithoutSource;
        if (mem.find(u8, name, word) == null) continue;
        const q: probes.Question = .{
            .host = target,
            .target = target,
            .args = &.{ "--edition=2021", "--crate-type=lib", "--emit=metadata", "--cap-lints=allow", "-" },
            .files = try a.dupe(probes.File, &.{.{ .name = "-", .text = text }}),
        };
        try cases.append(a, .{ .name = name, .q = q, .ours = try c.answer(c.context, a, q) });
    }
    return compare(io, cases.items, w);
}

/// Everything that build scripts asked, with the newest answer that `dir` keeps for it.
pub fn stored(a: A, io: Io, dir: S, w: *Io.Writer) !u8 {
    var folder = try Io.Dir.cwd().openDir(io, dir, .{ .iterate = true });
    defer folder.close(io);
    const Newest = struct { file: S, time: i96 };
    var newest: std.StringArrayHashMapUnmanaged(Newest) = .empty;
    var it = folder.iterate();
    while (try it.next(io)) |entry| {
        const question, _ = mem.cutScalar(u8, entry.name, '-') orelse continue;
        const time = (try folder.statFile(io, entry.name, .{})).mtime.nanoseconds;
        const slot = try newest.getOrPut(a, question);
        if (!slot.found_existing) {
            slot.key_ptr.* = try a.dupe(u8, question);
        } else if (slot.value_ptr.time >= time) {
            continue;
        }
        slot.value_ptr.* = .{ .file = try a.dupe(u8, entry.name), .time = time };
    }
    const cases = try a.alloc(Case, newest.count());
    for (cases, newest.keys(), newest.values()) |*case, question, answer| {
        const asked = try folder.readFileAlloc(
            io,
            try mem.concat(a, u8, &.{ question, ".json" }),
            a,
            .limited(32 << 20),
        );
        const given = try folder.readFileAlloc(io, answer.file, a, .limited(32 << 20));
        case.* = .{
            .name = question[0..@min(12, question.len)],
            .q = try std.json.parseFromSliceLeaky(probes.Question, a, asked, .{}),
            .ours = try std.json.parseFromSliceLeaky(probes.Answer, a, given, .{}),
        };
    }
    return compare(io, cases, w);
}

fn compare(io: Io, cases: []Case, w: *Io.Writer) !u8 {
    if (cases.len == 0) return error.NoProbes;
    const lease = try pool.acquirePool(io, 4);
    defer lease.release();
    const all: Asking = .{ .io = io, .cases = cases };
    lease.pool.parallelForSteal(cases.len, &all, Asking.one);
    var count: std.EnumArray(Verdict, usize) = .initFill(0);
    for (cases) |case| {
        const theirs = try case.theirs orelse {
            count.getPtr(.unasked).* += 1;
            continue;
        };
        const verdict = judge(case.ours, theirs);
        count.getPtr(verdict).* += 1;
        if (verdict == .same) continue;
        try w.print("{s} {s}", .{ if (verdict == .gap) "gap" else "WRONG", case.name });
        for (case.q.args) |arg| try w.print(" {s}", .{arg});
        const ours = switch (case.ours) {
            inline else => |text| text,
        };
        const first = if (theirs.term.success()) theirs.stdout else first: {
            var lines = mem.splitScalar(u8, theirs.stderr, '\n');
            while (lines.next()) |line| if (mem.startsWith(u8, line, "error")) break :first line;
            break :first "refused";
        };
        try w.print("\n  blaze: {s}\n  rustc: {s}\n", .{
            if (ours.len == 0) "accepted" else ours[0..@min(200, ours.len)],
            if (first.len == 0) "accepted" else first[0..@min(200, first.len)],
        });
    }
    try w.print("{d} same, {d} gap, {d} WRONG, {d} not asked (no std for their target here)\n", .{
        count.get(.same),
        count.get(.gap),
        count.get(.wrong),
        count.get(.unasked),
    });
    return @intFromBool(count.get(.wrong) != 0);
}

fn judge(ours: probes.Answer, theirs: rustc.Result) Verdict {
    return switch (ours) {
        .gap => .gap,
        .rejected => if (theirs.term.success()) .wrong else .same,
        .stdout => |text| if (theirs.term.success() and (text.len == 0 or mem.eql(u8, text, theirs.stdout)))
            .same
        else
            .wrong,
    };
}

const Asking = struct {
    io: Io,
    cases: []Case,

    fn one(all: *const Asking, i: usize, _: *pool.WorkerCtx) void {
        // Lives as long as the process, like the text in the result.
        all.cases[i].theirs = ask(std.heap.smp_allocator, all.io, all.cases[i].q);
    }
};

/// The question can be a stranger's, so rustc reads and writes one new folder.
fn ask(a: A, io: Io, q: probes.Question) !?rustc.Result {
    const cwd = Io.Dir.cwd();
    cwd.access(io, try join(a, &.{ try rustc.toolchain(a, io), "lib", "rustlib", q.target, "lib" }), .{}) catch |err|
        return if (err == error.FileNotFound) null else err;
    const top = try rustc.scratchDir(a, io);
    defer cwd.deleteTree(io, top) catch |err| std.log.err("remove {s}: {t}", .{ top, err });
    for ([_]S{ "out/probe", "source" }) |dir| try cwd.createDirPath(io, try join(a, &.{ top, dir }));
    for (q.files) |f| {
        const path = try placed(a, top, if (mem.eql(u8, f.name, "-")) input else f.name);
        try cwd.createDirPath(io, std.fs.path.dirname(path).?);
        try cwd.writeFile(io, .{ .sub_path = path, .data = f.text });
    }
    var args: std.ArrayList(S) = .empty;
    const says = for (q.args) |arg| {
        if (mem.startsWith(u8, arg, "--out-dir")) break true;
    } else false;
    if (!says) try args.appendSlice(a, &.{ "--out-dir", try join(a, &.{ top, "out" }) });
    for (q.args, 0..) |arg, i| {
        const file = for (q.files) |f| {
            if (mem.eql(u8, f.name, arg)) break true;
        } else false;
        const at = if (mem.findScalarLast(u8, arg, '=')) |eq| eq + 1 else 0;
        const path = arg[at..];
        try args.append(a, if (mem.eql(u8, arg, "-") and (i == 0 or !mem.eql(u8, q.args[i - 1], "-o")))
            try placed(a, top, input)
        else if (file and !mem.eql(u8, arg, "-"))
            try placed(a, top, arg)
        else if (within(path, "/out") or within(path, "/source"))
            try mem.concat(a, u8, &.{ arg[0..at], try placed(a, top, path) })
        else
            arg);
    }
    const confined: rustc.Confined = try .init(a, io, top, &.{});
    return try confined.run(a, io, try rustc.command(a, .unwind, args.items, &.{}));
}

/// The file that stands for standard input.
const input = "/source/standard_input.rs";

fn within(path: S, dir: S) bool {
    return mem.startsWith(u8, path, dir) and (path.len == dir.len or path[dir.len] == '/');
}

/// Below `top`, for a name in the terms of a question.
fn placed(a: A, top: S, name: S) !S {
    var parts = mem.splitScalar(u8, name, '/');
    while (parts.next()) |part| if (mem.eql(u8, part, "..")) return error.ProbeOutsideItsFolder;
    if (within(name, "/out") or within(name, "/source")) return mem.concat(a, u8, &.{ top, name });
    if (std.fs.path.isAbsolute(name)) return error.ProbeOutsideItsFolder;
    return mem.concat(a, u8, &.{ top, "/source/", name });
}

test "rust.ladder a probe's files stay in its folder, and a rejection is no match for an acceptance" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try t.expectEqualStrings("/t/out/a.rs", try placed(a, "/t", "/out/a.rs"));
    try t.expectEqualStrings("/t/source/src/a.rs", try placed(a, "/t", "src/a.rs"));
    for ([_]S{ "../a.rs", "/out/../../a.rs", "/outside/a.rs", "/etc/hosts" }) |name| {
        try t.expectError(error.ProbeOutsideItsFolder, placed(a, "/t", name));
    }
    const yes: rustc.Result = .{ .term = .{ .exited = 0 }, .stdout = @constCast("x\n"), .stderr = "" };
    const no: rustc.Result = .{ .term = .{ .exited = 1 }, .stdout = "", .stderr = "" };
    try t.expectEqual(Verdict.same, judge(.{ .stdout = "" }, yes));
    try t.expectEqual(Verdict.wrong, judge(.{ .stdout = "y\n" }, yes));
    try t.expectEqual(Verdict.wrong, judge(.{ .stdout = "" }, no));
    try t.expectEqual(Verdict.wrong, judge(.{ .rejected = "E0658" }, yes));
    try t.expectEqual(Verdict.gap, judge(.{ .gap = "x" }, no));
}
