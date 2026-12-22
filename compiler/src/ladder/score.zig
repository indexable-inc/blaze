//! Every rung over the pinned library and the most downloaded crates, saved as a ledger.
//! Times are summed worker durations. File coverage uses the source buffers loaded by names.
const std = @import("std");
const builtin = @import("builtin");
const ledger = @import("ledger.zig");
const Rung = @import("mod.zig").Rung;
const now = @import("../accel/platform.zig").now;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const rungs = [_]Rung{ .graph, .lex, .syntax, .names, .items, .bodies, .flow, .code };
const units = std.EnumArray(Rung, S).init(.{ .graph = "roots", .lex = "files", .syntax = "files", .names = "paths", .items = "defs", .bodies = "bodies", .flow = "bodies", .code = "instances", .run = "programs", .reject = "errors" });

const Blocker = struct {
    rung: Rung,
    mark: ledger.Mark,
    text: S,
    hits: usize = 0,
    sole: usize = 0,

    fn less(_: void, l: Blocker, r: Blocker) bool {
        if (l.sole != r.sole) return l.sole > r.sole;
        if (l.hits != r.hits) return l.hits > r.hits;
        if (l.rung != r.rung) return @backingInt(l.rung) < @backingInt(r.rung);
        return std.mem.lessThan(u8, l.text, r.text);
    }
};

pub const Report = struct {
    a: A,
    table: ledger.Table = .initFill(.empty),

    /// Copies everything, since the caller's arenas end with the run.
    pub fn record(report: *Report, group: ledger.Group, root: *const ledger.Root) !void {
        const a = report.a;
        const name = std.fs.path.basename(root.dir);
        if (name.len == 0) return error.InvalidRoot;
        for (name) |ch| if (ch < 32 or ch == 127) return error.InvalidRoot;
        for (root.cells.values) |c| if (c.done > c.total) return error.InvalidRungCount;
        const slot = try report.table.getPtr(group).getOrPut(a, name);
        if (slot.found_existing) return error.DuplicateScore;
        const dir = try a.dupe(u8, root.dir);
        slot.key_ptr.* = std.fs.path.basename(dir);
        slot.value_ptr.* = .{ .dir = dir, .cells = root.cells };
        try slot.value_ptr.rows.copy(a, &root.rows);
        try slot.value_ptr.rows.settle(std.heap.smp_allocator);
    }

    fn summarize(report: *Report, w: *Io.Writer, previous: ?*const ledger.Table) !void {
        try w.writeAll("Every crate here compiles with rustc, so each `wrong` is a bug of ours. blocked: something before it failed.\n");
        try w.print("{s:<8}{s:<10}{s:<8}{s:>9}{s:>8}{s:>8}{s:>9}{s:>10}{s:>9}{s:>11}{s:>9}  clean roots before\n", .{ "rung", "units", "group", "ok", "gap", "wrong", "blocked", "total", "clean", "worker ms", "G instr" });
        var blockers: std.StringArrayHashMapUnmanaged(Blocker) = .empty;
        for (rungs) |rung| for (std.enums.values(ledger.Group)) |group| {
            const roots = report.table.getPtr(group);
            const measured = for (roots.values()) |*root| {
                if (root.cells.getPtrConst(rung).measured) break true;
            } else false;
            if (!measured) continue;
            var sum: ledger.Cell = .{};
            var marks: std.EnumArray(ledger.Mark, u64) = .initFill(0);
            var ok: u64 = 0;
            var clean: usize = 0;
            var clean_before: usize = 0;
            for (roots.keys(), roots.values()) |name, *root| {
                const cell = root.cells.get(rung);
                sum.total += cell.total;
                sum.done += cell.done;
                sum.ns += cell.ns;
                sum.instructions += cell.instructions;
                ok += root.rows.ok.getPtrConst(rung).items.len;
                clean += @intFromBool(root.clean(rung));
                if (previous) |old| if (old.getPtrConst(group).getPtr(name)) |before| {
                    clean_before += @intFromBool(before.clean(rung));
                };
                var reasons: std.StringArrayHashMapUnmanaged(ledger.Mark) = .empty;
                for (root.rows.bad.items) |row| if (row.rung == rung) {
                    marks.getPtr(row.mark).* += row.n;
                    if (row.mark != .blocked) try reasons.put(report.a, row.reason, row.mark);
                };
                for (reasons.keys(), reasons.values()) |reason, mark| {
                    const e = try blockers.getOrPut(report.a, try std.fmt.allocPrint(report.a, "{t} {s}", .{ rung, reason }));
                    if (!e.found_existing) e.value_ptr.* = .{ .rung = rung, .text = reason, .mark = mark };
                    e.value_ptr.hits += 1;
                    e.value_ptr.sole += @intFromBool(reasons.count() == 1);
                }
            }
            // An item can be answered and still break a rule, so its rows decide, not the answers.
            const good = switch (rung) {
                .items, .bodies, .flow => ok,
                .lex, .syntax, .graph, .names, .code, .run, .reject => sum.done,
            };
            const known = good + marks.get(.gap) + marks.get(.wrong);
            const blocked = switch (rung) {
                .items, .bodies, .flow, .code => sum.total -| known,
                .lex, .syntax, .graph, .names, .run, .reject => marks.get(.blocked),
            };
            try w.print("{t:<8}{s:<10}{t:<8}{d:>9}{d:>8}{d:>8}{d:>9}{d:>10}{d:>5}/{d:<3}{d:>11}", .{ rung, units.get(rung), group, good, marks.get(.gap), marks.get(.wrong), blocked, sum.total, clean, roots.count(), sum.ns / std.time.ns_per_ms });
            if (sum.instructions != 0) try w.print("{d:>9.1}  ", .{@as(f64, @floatFromInt(sum.instructions)) / 1e9}) else try w.print("{s:>9}  ", .{"-"});
            if (previous != null) try w.print("{d}\n", .{clean_before}) else try w.writeAll("-\n");
        };
        std.mem.sortUnstable(Blocker, blockers.values(), {}, Blocker.less);
        try w.writeAll("Top blockers by roots unlocked on that rung (sole / affected)\n");
        for (blockers.values()[0..@min(5, blockers.count())]) |b| {
            try w.print("  {d}/{d} {t} {t} ", .{ b.sole, b.hits, b.mark, b.rung });
            for (b.text[0..@min(100, b.text.len)]) |ch| try w.writeByte(if (ch < 32 or ch == 127) '?' else ch);
            try w.writeByte('\n');
        }
    }
};

/// Without `output` the ledger lies in ~/.blaze, and the one it replaces stays beside it.
/// With a stage other than `.score` only that stage and what it needs run, into a ledger of its own.
pub fn run(a: A, io: Io, limit: usize, jobs: u32, stage: @import("names.zig").Stage, output: ?S, w: *Io.Writer) !u8 {
    const corpus = try @import("../project/files.zig").corpus(a);
    const home = std.fs.path.dirname(corpus) orelse return error.MissingHome;
    const file = output orelse try std.fmt.allocPrint(a, "{s}/ladder-{d}{s}{s}.ledger", .{ home, limit, if (stage == .score) "" else ".", if (stage == .score) "" else @tagName(stage) });
    const old = try std.fmt.allocPrint(a, "{s}.before", .{file});
    var report: Report = .{ .a = a };
    const start = now();
    try @import("names.zig").score(a, io, corpus, limit, jobs, stage, &report);
    const wall = now() - start;
    const roots = report.table.getPtr(.corpus).count();
    const libs = report.table.getPtr(.sysroot).count();
    if (roots != limit or libs == 0) return error.IncompleteScore;
    try w.print("{t}  {d} sysroot units  {d} roots  {d:.2} s wall", .{ builtin.mode, libs, roots, @as(f64, @floatFromInt(wall)) / std.time.ns_per_s });
    if (builtin.os.tag == .macos or builtin.os.tag == .linux) {
        const rss = std.posix.getrusage(std.posix.rusage.SELF).maxrss;
        try w.print("  {d} MiB peak RSS", .{@divTrunc(rss, if (builtin.os.tag == .macos) 1048576 else 1024)});
    } else try w.writeAll("  peak RSS unavailable");
    try w.writeByte('\n');
    const cwd = Io.Dir.cwd();
    const previous: ?ledger.Table = if (try @import("../project/files.zig").hasFile(io, file)) blk: {
        const table = try ledger.load(a, io, file);
        try cwd.rename(file, cwd, old, io);
        break :blk table;
    } else null;
    try report.summarize(w, if (previous) |*p| p else null);
    try ledger.save(a, io, file, &report.table);
    if (previous) |*p| {
        _ = try @import("compare.zig").print(a, w, p, &report.table);
        try w.print("saved {s}; the previous score is {s}\n", .{ file, old });
    } else try w.print("saved {s}\n", .{file});
    return 0;
}

test "rust.session score counts gaps apart from errors and ranks single blockers" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var report: Report = .{ .a = a };
    for ([_]S{ "/x/a", "/x/b", "/x/c" }, 0..) |dir, i| {
        var root: ledger.Root = .{ .dir = dir };
        root.cells.getPtr(.bodies).* = .{ .measured = true, .done = 1, .total = 4 };
        try root.rows.ok.getPtr(.bodies).append(a, 1);
        try root.rows.bad.append(a, .{ .key = 2, .rung = .bodies, .mark = .wrong, .path = "f", .reason = "one" });
        if (i == 0) try root.rows.bad.append(a, .{ .key = 3, .rung = .bodies, .mark = .gap, .path = "g", .reason = "two" });
        try report.record(.corpus, &root);
        try t.expectError(error.DuplicateScore, report.record(.corpus, &root));
    }
    var out = Io.Writer.Allocating.init(a);
    try report.summarize(&out.writer, null);
    errdefer std.debug.print("{s}", .{out.written()});
    try t.expect(std.mem.indexOf(u8, out.written(), "2/3 wrong bodies one") != null);
    var fields = std.mem.tokenizeScalar(u8, out.written()[std.mem.indexOf(u8, out.written(), "bodies  bodies    corpus").?..], ' ');
    for ([_]S{ "bodies", "bodies", "corpus", "3", "1", "3", "5", "12", "0/3", "0", "-" }) |want| try t.expectEqualStrings(want, fields.next().?);
    try t.expectError(error.AllRequiresScore, @import("mod.zig").command(a, t.io, &.{"--all"}, &out.writer));
    try t.expectError(error.RungHasNoScore, @import("mod.zig").command(a, t.io, &.{ "--score", "--rung=lex" }, &out.writer));
}
