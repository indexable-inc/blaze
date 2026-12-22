//! Per-root snapshots survive arena resets between plans. Times are summed
//! worker durations. File coverage uses the source buffers loaded by names.
const std = @import("std");
const builtin = @import("builtin");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const Rung = @import("mod.zig").Rung;
const now = @import("../accel/platform.zig").now;
pub const Group = enum { sysroot, corpus };
const rungs = [_]Rung{ .graph, .lex, .syntax, .names, .items, .bodies, .flow, .code };
const units = std.EnumArray(Rung, S).init(.{ .graph = "roots", .lex = "files", .syntax = "files", .names = "paths", .items = "defs", .bodies = "bodies", .flow = "bodies", .code = "instances", .run = "programs" });

const Cell = struct {
    measured: bool = false,
    done: usize = 0,
    total: usize = 0,
    blocked: bool = false,
    ns: u64 = 0,

    fn add(c: *Cell, x: Cell) void {
        c.measured = true;
        c.done += x.done;
        c.total += x.total;
        c.blocked = c.blocked or x.blocked;
        c.ns += x.ns;
    }

    fn complete(c: Cell) bool {
        return c.measured and !c.blocked and c.done == c.total;
    }

    fn worse(c: Cell, old: Cell) bool {
        if (!old.measured) return false;
        if (!c.measured or (old.complete() and !c.complete())) return true;
        if (c.complete()) return false;
        // An earlier rung that accepts more hands on more work; failing at new work is not a loss.
        if (c.done >= old.done) return false;
        if (c.total == 0 or old.total == 0) return true;
        return @as(u128, c.done) * old.total < @as(u128, old.done) * c.total;
    }
};

const Root = std.EnumArray(Rung, Cell);
const Roots = std.StringArrayHashMapUnmanaged(Root);
const Table = std.EnumArray(Group, Roots);

const Blocker = struct {
    rung: Rung,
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
    lock: @import("../fast/sync.zig").Lock = .{},
    table: Table = .initFill(.empty),
    blockers: std.EnumArray(Rung, std.StringHashMapUnmanaged(Blocker)) = .initFill(.empty),

    pub fn record(report: *Report, group: Group, root: S, rung: Rung, done: usize, total: usize, ns: u64, reasons: []const S) !void {
        if (done > total) return error.InvalidRungCount;
        report.lock.lock();
        defer report.lock.unlock();
        const a = report.a;
        const entry = try report.table.getPtr(group).getOrPut(a, root);
        if (!entry.found_existing) {
            if (root.len == 0) return error.InvalidRoot;
            for (root) |ch| if (ch < 32 or ch == 127) return error.InvalidRoot;
            entry.key_ptr.* = try a.dupe(u8, root);
            entry.value_ptr.* = .initFill(.{});
        }
        const cell = entry.value_ptr.getPtr(rung);
        if (cell.measured) return error.DuplicateScore;
        cell.* = .{ .measured = true, .done = done, .total = total, .ns = ns, .blocked = reasons.len > 0 };
        for (reasons) |reason| {
            const e = try report.blockers.getPtr(rung).getOrPut(a, reason);
            if (!e.found_existing) {
                e.key_ptr.* = try a.dupe(u8, reason);
                e.value_ptr.* = .{ .rung = rung, .text = e.key_ptr.* };
            }
            e.value_ptr.hits += 1;
            if (reasons.len == 1) e.value_ptr.sole += 1;
        }
    }

    pub fn source(report: *Report, group: Group, root: S, cr: *const @import("../rust/names/crate.zig").Crate) !void {
        var files: usize = 0;
        var lex: usize = 0;
        var parsed: usize = 0;
        for (cr.sources()) |src| {
            if (src.from != .file) continue;
            files += 1;
            if (std.mem.indexOfScalar(@import("../rust/syntax/tokens.zig").Tag, src.tokens.tags, .invalid) != null) continue;
            lex += 1;
            if (src.tree.errors.items.len == 0) parsed += 1;
        }
        try report.record(group, root, .lex, lex, files, 0, if (lex == files) &.{} else &.{"invalid token"});
        try report.record(group, root, .syntax, parsed, files, 0, if (parsed == files) &.{} else &.{"file syntax"});
    }

    fn summarize(report: *Report, w: *Io.Writer, previous: *const Table) !void {
        try w.writeAll("rung    units     sysroot          corpus             clean roots  worker ms  change\n");
        for (rungs) |rung| {
            try w.print("{s:<8}{s:<10}", .{ @tagName(rung), units.get(rung) });
            var clean: i64 = 0;
            var ns: u64 = 0;
            var delta: i64 = 0;
            var compared: usize = 0;
            var count: usize = 0;
            for (std.meta.tags(Group)) |group| {
                const roots = report.table.getPtr(group);
                count += roots.count();
                var sum = Cell{};
                for (roots.keys(), roots.values()) |key, *row| {
                    const current = row.get(rung);
                    if (current.measured) sum.add(current);
                    clean += @intFromBool(current.complete());
                    if (previous.getPtrConst(group).get(key)) |old| {
                        const before = old.get(rung);
                        compared += 1;
                        delta += @as(i64, @intFromBool(current.complete())) - @as(i64, @intFromBool(before.complete()));
                    }
                }
                ns += sum.ns;
                var buf: [48]u8 = undefined;
                const totals = if (sum.measured) try std.fmt.bufPrint(&buf, "{d}/{d}", .{ sum.done, sum.total }) else "unmeasured";
                try w.print("{s:<16} ", .{totals});
            }
            var clean_buf: [48]u8 = undefined;
            const clean_text = try std.fmt.bufPrint(&clean_buf, "{d}/{d}", .{ clean, count });
            try w.print("{s:>12} ", .{clean_text});
            if (ns != 0) try w.print("{d:>9}  ", .{ns / std.time.ns_per_ms}) else try w.writeAll("        -  ");
            if (compared != 0) try w.print("{d} roots\n", .{delta}) else try w.writeAll("-\n");
        }
        var list: std.ArrayList(Blocker) = .empty;
        for (rungs) |rung| {
            var it = report.blockers.getPtr(rung).valueIterator();
            while (it.next()) |blocker| try list.append(report.a, blocker.*);
        }
        std.mem.sortUnstable(Blocker, list.items, {}, Blocker.less);
        try w.writeAll("Top blockers by roots unlocked on that rung (sole / affected)\n");
        for (list.items[0..@min(5, list.items.len)]) |b| {
            try w.print("  {d}/{d} {t} ", .{ b.sole, b.hits, b.rung });
            for (b.text[0..@min(100, b.text.len)]) |ch| try w.writeByte(if (ch < 32 or ch == 127) '?' else ch);
            try w.writeByte('\n');
        }
        var worse: usize = 0;
        for (std.meta.tags(Group)) |group| {
            const roots = report.table.getPtr(group);
            const keys = try report.a.dupe(S, roots.keys());
            std.mem.sortUnstable(S, keys, {}, struct {
                fn less(_: void, x: S, y: S) bool {
                    return std.mem.lessThan(u8, x, y);
                }
            }.less);
            for (keys) |key| {
                const old = previous.getPtrConst(group).get(key) orelse continue;
                const current = roots.get(key).?;
                var printed = false;
                for (rungs) |rung| {
                    if (!current.get(rung).worse(old.get(rung))) continue;
                    if (!printed) {
                        try w.print("WORSE {t} {s}", .{ group, key });
                        printed = true;
                        worse += 1;
                    }
                    try w.print(" {t}", .{rung});
                }
                if (printed) try w.writeByte('\n');
            }
        }
        if (worse == 0) try w.writeAll(if (previous.getPtrConst(.corpus).count() == 0) "First score\n" else "No worse roots\n");
    }
};

fn load(a: A, io: Io, file: S) !Table {
    var table: Table = .initFill(.empty);
    const bytes = Io.Dir.cwd().readFileAlloc(io, file, a, .limited(16 << 20)) catch |err| switch (err) {
        error.FileNotFound => return table,
        else => return err,
    };
    var lines = std.mem.tokenizeScalar(u8, bytes, '\n');
    while (lines.next()) |line| {
        var fields = std.mem.splitScalar(u8, line, '\t');
        const group = std.meta.stringToEnum(Group, fields.next() orelse return error.InvalidScore) orelse return error.InvalidScore;
        const root = fields.next() orelse return error.InvalidScore;
        const rung = std.meta.stringToEnum(Rung, fields.next() orelse return error.InvalidScore) orelse return error.InvalidScore;
        const entry = try table.getPtr(group).getOrPut(a, root);
        if (!entry.found_existing) entry.value_ptr.* = .initFill(.{});
        const cell = entry.value_ptr.getPtr(rung);
        if (cell.measured) return error.InvalidScore;
        cell.* = .{
            .measured = true,
            .done = try std.fmt.parseInt(usize, fields.next() orelse return error.InvalidScore, 10),
            .total = try std.fmt.parseInt(usize, fields.next() orelse return error.InvalidScore, 10),
            .blocked = try std.fmt.parseInt(u1, fields.next() orelse return error.InvalidScore, 10) != 0,
        };
        if (cell.done > cell.total or fields.next() != null) return error.InvalidScore;
    }
    return table;
}

fn save(io: Io, file: S, table: *const Table) !void {
    var output = try Io.Dir.cwd().createFileAtomic(io, file, .{ .replace = true });
    defer output.deinit(io);
    var buf: [8192]u8 = undefined;
    var writer = output.file.writer(io, &buf);
    for (std.meta.tags(Group)) |group| {
        const roots = table.getPtrConst(group);
        for (roots.keys(), roots.values()) |key, *row| {
            for (rungs) |rung| {
                const cell = row.get(rung);
                if (!cell.measured) continue;
                try writer.interface.print("{t}\t{s}\t{t}\t{d}\t{d}\t{d}\n", .{ group, key, rung, cell.done, cell.total, @intFromBool(cell.blocked) });
            }
        }
    }
    try writer.interface.flush();
    try output.replace(io);
}

pub fn run(a: A, io: Io, limit: usize, jobs: u32, w: *Io.Writer) !u8 {
    const corpus = try @import("graph.zig").defaultHome(a);
    const home = std.fs.path.dirname(corpus) orelse return error.MissingHome;
    const file = try std.fs.path.join(a, &.{ home, if (limit == 300) "ladder-300.tsv" else "ladder-5000.tsv" });
    var report: Report = .{ .a = a };
    const start = now();
    try @import("names.zig").score(a, io, corpus, limit, jobs, &report);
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
    const previous = try load(a, io, file);
    try report.summarize(w, &previous);
    try save(io, file, &report.table);
    try w.print("Files loaded by names. Change counts clean roots in common. Saved to {s}\n", .{file});
    return 0;
}

test "rust.session score ranks single blockers and lists regressed roots across snapshots" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const file = try std.fs.path.join(a, &.{ try tmp.dir.realPathFileAlloc(t.io, ".", a), "scores" });
    var report: Report = .{ .a = a };
    try report.record(.corpus, "a", .names, 1, 2, 0, &.{"one"});
    try report.record(.corpus, "b", .names, 2, 2, 0, &.{});
    try report.record(.corpus, "c", .names, 1, 2, 0, &.{"one"});
    try save(t.io, file, &report.table);
    const previous = try load(a, t.io, file);
    report = .{ .a = a };
    try report.record(.corpus, "a", .names, 3, 4, 0, &.{"one"});
    try report.record(.corpus, "b", .names, 1, 2, 0, &.{ "two", "one" });
    // More work reached, and all of the new part fails.
    try report.record(.corpus, "c", .names, 1, 9, 0, &.{"one"});
    var out = Io.Writer.Allocating.init(a);
    try report.summarize(&out.writer, &previous);
    try t.expect(std.mem.indexOf(u8, out.written(), "2/3 names one") != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "WORSE corpus b names") != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "WORSE corpus a") == null);
    try t.expect(std.mem.indexOf(u8, out.written(), "WORSE corpus c") == null);
    try save(t.io, file, &report.table);
}

test "rust.session score keeps coverage and clean-root regressions distinct" {
    const t = std.testing;
    const full: Cell = .{ .measured = true, .done = 9, .total = 9 };
    const failed: Cell = .{ .measured = true, .done = 9, .total = 9, .blocked = true };
    const missing: Cell = .{};
    const zero: Cell = .{ .measured = true };
    const fewer: Cell = .{ .measured = true, .done = 2, .total = 3 };
    const more: Cell = .{ .measured = true, .done = 3, .total = 4 };
    for ([_]struct { Cell, Cell, bool }{
        .{ full, failed, true },
        .{ failed, full, false },
        .{ zero, missing, true },
        .{ missing, zero, false },
        .{ more, fewer, true },
        .{ fewer, more, false },
        .{ full, full, false },
    }) |case| try t.expectEqual(case[2], case[1].worse(case[0]));
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out = Io.Writer.Allocating.init(a);
    try t.expectError(error.AllRequiresScore, @import("mod.zig").command(a, t.io, &.{"--all"}, &out.writer));
    try t.expectError(error.ScoreUsesPinnedInputs, @import("mod.zig").command(a, t.io, &.{ "--score", "--rung=items" }, &out.writer));
}
