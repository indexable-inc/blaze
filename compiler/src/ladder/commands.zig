//! Whether `blaze check` and `blaze build`, as a person runs them, say what the score says.
//! Each package is copied, checked twice, checked after one line was added, and built twice when it has a program.
//! Nothing that is built runs. A copy has no Cargo.lock, since the score takes the newest dependencies too.
const std = @import("std");
const ledger = @import("ledger.zig");
const names = @import("names.zig");
const Ranks = @import("score.zig").Ranks;
const Rung = @import("mod.zig").Rung;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const path = std.fs.path;

const seconds = "60";
const added = "\n#[allow(dead_code)] fn blaze_added_line() -> u32 { 1 }\n";

const Cost = struct { ms: u64 = 0, instructions: u64 = 0 };
const Ran = struct { status: ?u8, text: S, cost: Cost };

/// Where a command or a ledger says that something is wrong. `package` is a name of the ledger.
const Place = struct { package: S, file: S, line: u32, cause: S };
const Said = struct { places: []const Place = &.{}, whole: ?S = null };

const Package = struct {
    name: S,
    status: ?u8,
    /// Its own build script never ran at the copy's place, and `blaze check` runs none, so nothing can be compared.
    script: bool,
    /// Empty when the ledger has the same places.
    differs: []const S,
    cold: Cost,
    warm: Cost,
    /// Null without a root file at a usual place.
    edit: ?Cost,
    build: ?struct { status: ?u8, cold: Cost, warm: Cost, why: S },
};

pub fn run(a: A, io: Io, blaze: S, file: S, out: S, corpus: S, ranks: Ranks, w: *Io.Writer) !u8 {
    if (@import("builtin").os.tag != .macos) return error.CommandsNeedMacOS;
    const table = try ledger.load(a, io, file);
    var packages: std.ArrayList(names.Package) = .empty;
    if (!try names.ranked(a, io, corpus, ranks.last, &packages) or packages.items.len != ranks.last) return error.IncompleteCorpus;
    const src = try path.join(a, &.{ out, "src" });
    try Io.Dir.cwd().createDirPath(io, src);
    const base = try Io.Dir.cwd().realPathFileAlloc(io, src, a);
    var all: std.ArrayList(Package) = .empty;
    for (packages.items[ranks.first - 1 ..]) |p| {
        const name = path.basename(p.root);
        const dir = try path.join(a, &.{ base, name });
        try Io.Dir.cwd().deleteTree(io, dir);
        const copied = try std.process.run(a, io, .{ .argv = &.{ "/bin/cp", "-cR", p.root, dir } });
        if (!copied.term.success()) return error.PackageNotCopied;
        Io.Dir.cwd().deleteFile(io, try path.join(a, &.{ dir, "Cargo.lock" })) catch |err| if (err != error.FileNotFound) return err;
        const one = try judge(a, io, blaze, dir, name, &table);
        try all.append(a, one);
        if (one.differs.len == 0) continue;
        try w.print("differs {s}\n", .{name});
        for (one.differs[0..@min(4, one.differs.len)]) |line| try w.print("    {s}\n", .{line});
        if (one.differs.len > 4) try w.print("    and {d} more\n", .{one.differs.len - 4});
        try w.flush();
    }
    return summary(a, all.items, w);
}

fn judge(a: A, io: Io, blaze: S, dir: S, name: S, table: *const ledger.Table) !Package {
    const cold = try timed(a, io, &.{ blaze, "check", dir });
    const warm = try timed(a, io, &.{ blaze, "check", dir });
    var differs: std.ArrayList(S) = .empty;
    if (cold.status != warm.status or !std.mem.eql(u8, cold.text, warm.text)) try differs.append(a, "the second check says something else than the first");
    const says = try said(a, name, warm);
    const script = for (says.places) |p| {
        if (std.mem.eql(u8, p.package, name) and std.mem.indexOf(u8, p.cause, "needs the output of its build script") != null) break true;
    } else false;
    if (!script) try compare(a, name, says, table, &differs);
    var p: Package = .{ .name = name, .status = warm.status, .script = script, .differs = &.{}, .cold = cold.cost, .warm = warm.cost, .edit = null, .build = null };
    if (warm.status == 0) {
        const first = try timed(a, io, &.{ blaze, "build", dir });
        if (std.mem.indexOf(u8, first.text, "has no program to build") == null) {
            const again = try timed(a, io, &.{ blaze, "build", dir });
            p.build = .{ .status = again.status, .cold = first.cost, .warm = again.cost, .why = if (again.status == 0) "" else firstLine(again) };
        }
    }
    for ([_]S{ "src/lib.rs", "src/main.rs" }) |root| {
        const at = try path.join(a, &.{ dir, root });
        const text = Io.Dir.cwd().readFileAlloc(io, at, a, .limited(64 << 20)) catch |err| switch (err) {
            error.FileNotFound => continue,
            else => return err,
        };
        // The copy shares its blocks with the corpus and its mode can forbid writing.
        try Io.Dir.cwd().deleteFile(io, at);
        try Io.Dir.cwd().writeFile(io, .{ .sub_path = at, .data = try std.mem.concat(a, u8, &.{ text, added }) });
        const edited = try timed(a, io, &.{ blaze, "check", dir });
        if (edited.status != warm.status) try differs.append(a, try std.fmt.allocPrint(a, "after one more function: {s}", .{firstLine(edited)}));
        p.edit = edited.cost;
        break;
    }
    p.differs = differs.items;
    return p;
}

/// `time` counts the instructions of its own child, so the alarm is set before that child becomes the command.
fn timed(a: A, io: Io, argv: []const S) !Ran {
    const front = [_]S{ "/usr/bin/time", "-l", "/usr/bin/perl", "-e", "alarm shift; exec @ARGV", seconds };
    const got = try std.process.run(a, io, .{ .argv = try std.mem.concat(a, S, &.{ &front, argv }), .stdout_limit = .limited(1 << 20), .stderr_limit = .limited(256 << 20) });
    return measured(got.stderr, if (got.term == .exited) got.term.exited else null);
}

fn measured(text: S, status: ?u8) !Ran {
    const mark = std.mem.lastIndexOf(u8, text, " real ") orelse return error.MissingTimes;
    const line = if (std.mem.lastIndexOfScalar(u8, text[0..mark], '\n')) |i| i + 1 else 0;
    const s = try std.fmt.parseFloat(f64, std.mem.trim(u8, text[line..mark], " "));
    const label = std.mem.indexOfPos(u8, text, mark, "  instructions retired") orelse return error.MissingInstructions;
    const from = std.mem.lastIndexOfScalar(u8, text[0..label], '\n').? + 1;
    return .{
        .status = status,
        .text = text[0..line],
        .cost = .{ .ms = @intFromFloat(@round(s * 1000)), .instructions = try std.fmt.parseInt(u64, std.mem.trim(u8, text[from..label], " "), 10) },
    };
}

fn firstLine(r: Ran) S {
    if (r.status == null) return "it did not end in " ++ seconds ++ " s, or it crashed";
    const end = std.mem.indexOfScalar(u8, r.text, '\n') orelse r.text.len;
    return r.text[0..end];
}

/// What a check printed. A place in another package has its whole path.
fn said(a: A, name: S, r: Ran) !Said {
    if (r.status == null) return .{ .whole = firstLine(r) };
    var places: std.ArrayList(Place) = .empty;
    var cause: S = "";
    var lines = std.mem.splitScalar(u8, r.text, '\n');
    while (lines.next()) |line| {
        if (std.mem.startsWith(u8, line, "error") or std.mem.startsWith(u8, line, "not checked: ")) {
            cause = line;
            continue;
        }
        const trimmed = std.mem.trimStart(u8, line, " ");
        if (cause.len == 0 or !std.mem.startsWith(u8, trimmed, "--> ")) continue;
        var parts = std.mem.splitBackwardsScalar(u8, trimmed[4..], ':');
        const column = parts.first();
        const number = parts.next();
        const at: struct { S, u32 } = if (number != null and std.fmt.parseInt(u32, column, 10) catch null != null)
            .{ parts.rest(), try std.fmt.parseInt(u32, number.?, 10) }
        else
            .{ trimmed[4..], 0 };
        const home = package(name, at[0]);
        try places.append(a, .{ .package = home[0], .file = home[1], .line = at[1], .cause = cause });
        cause = "";
    }
    // Only a check that stopped before any body has a cause and no place.
    return .{ .places = places.items, .whole = if (r.status != 0 and places.items.len == 0) firstLine(r) else null };
}

/// `…/corpus/src/NAME/FILE` lies in the package NAME.
fn package(name: S, file: S) struct { S, S } {
    const mark = "/corpus/src/";
    const i = std.mem.indexOf(u8, file, mark) orelse return .{ name, file };
    const rest = file[i + mark.len ..];
    const slash = std.mem.indexOfScalar(u8, rest, '/') orelse return .{ name, file };
    return .{ rest[0..slash], rest[slash + 1 ..] };
}

/// The rungs whose answers `check` gives.
fn covered(rung: Rung) bool {
    return switch (rung) {
        .lex, .syntax, .graph, .names, .items, .bodies, .flow => true,
        .code, .run, .reject => false,
    };
}

/// Lines of differences: a place that only one of the two names, and one side that stopped early.
fn compare(a: A, name: S, s: Said, table: *const ledger.Table, out: *std.ArrayList(S)) !void {
    const own = table.getPtrConst(.corpus).getPtr(name) orelse return out.append(a, "the ledger does not have it");
    var stopped: ?ledger.Row = null;
    for (own.rows.bad.items) |row| if (covered(row.rung) and row.mark != .blocked and row.path.len == 0 and row.file.len == 0) {
        stopped = row;
        break;
    };
    if (s.whole) |why| {
        if (stopped == null) try out.append(a, try std.fmt.allocPrint(a, "only check: {s}", .{why}));
        return;
    }
    if (stopped) |row| return out.append(a, try std.fmt.allocPrint(a, "only the score: {t} {s}", .{ row.rung, row.reason }));
    for (s.places) |p| {
        // The library is not in the corpus group, and other packages can lie outside of it.
        const root = table.getPtrConst(.corpus).getPtr(p.package) orelse table.getPtrConst(.sysroot).getPtr(p.package);
        if (root) |r| if (has(r, p)) continue;
        try out.append(a, try std.fmt.allocPrint(a, "only check: {s}  {s} {s}:{d}", .{ p.cause, p.package, p.file, p.line }));
    }
    for (own.rows.bad.items) |row| {
        if (!covered(row.rung) or row.mark == .blocked) continue;
        const found = for (s.places) |p| {
            if (std.mem.eql(u8, p.package, name) and std.mem.eql(u8, p.file, row.file) and p.line == row.line) break true;
        } else false;
        if (!found) try out.append(a, try std.fmt.allocPrint(a, "only the score: {t} {s}  {s}:{d}", .{ row.rung, row.reason, row.file, row.line }));
    }
}

fn has(root: *const ledger.Root, p: Place) bool {
    for (root.rows.bad.items) |row| if (covered(row.rung) and row.mark != .blocked and std.mem.eql(u8, row.file, p.file) and row.line == p.line) return true;
    return false;
}

fn summary(a: A, all: []const Package, w: *Io.Writer) !u8 {
    var scripts: usize = 0;
    var differ: usize = 0;
    var checked: usize = 0;
    var programs: usize = 0;
    var built: usize = 0;
    for (all) |p| {
        scripts += @intFromBool(p.script);
        differ += @intFromBool(p.differs.len != 0);
        checked += @intFromBool(p.status == 0);
        if (p.build) |b| {
            programs += 1;
            built += @intFromBool(b.status == 0);
            if (b.status != 0) try w.print("not built {s}: {s}\n", .{ p.name, b.why });
        }
    }
    try w.print("{d} packages: {d} differ from the score, {d} have a build script that no command runs; {d} checked in full\n", .{ all.len, differ, scripts, checked });
    try w.print("{d} have a program and are checked in full: {d} built\n", .{ programs, built });
    const Column = enum { cold, warm, edit, build, rebuild };
    for (std.enums.values(Column)) |column| {
        const Dear = struct { name: S, cost: Cost };
        var list: std.ArrayList(Dear) = .empty;
        for (all) |p| {
            const cost: ?Cost = switch (column) {
                .cold => p.cold,
                .warm => p.warm,
                .edit => p.edit,
                .build => if (p.build) |b| b.cold else null,
                .rebuild => if (p.build) |b| b.warm else null,
            };
            if (cost) |c| try list.append(a, .{ .name = p.name, .cost = c });
        }
        if (list.items.len == 0) continue;
        std.mem.sortUnstable(Dear, list.items, {}, struct {
            fn before(_: void, x: Dear, y: Dear) bool {
                return x.cost.instructions > y.cost.instructions;
            }
        }.before);
        const middle = list.items[list.items.len / 2].cost;
        try w.print("{t}: middle {d} ms, {d} M instructions; most:", .{ column, middle.ms, middle.instructions / 1_000_000 });
        for (list.items[0..@min(5, list.items.len)]) |d| try w.print(" {s} {d} ms {d} M", .{ d.name, d.cost.ms, d.cost.instructions / 1_000_000 });
        try w.writeByte('\n');
    }
    return @intFromBool(differ != 0);
}

test "rust.session commands and a ledger agree when they name the same places" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var table: ledger.Table = .initFill(.empty);
    const row = struct {
        fn of(rung: Rung, file: S, line: u32) ledger.Row {
            return .{ .key = line, .rung = rung, .mark = .wrong, .reason = "r", .file = file, .line = line };
        }
    }.of;
    var x: ledger.Root = .{ .dir = "x" };
    try x.rows.bad.appendSlice(a, &.{ row(.bodies, "src/lib.rs", 3), row(.code, "src/lib.rs", 9) });
    var y: ledger.Root = .{ .dir = "y" };
    try y.rows.bad.append(a, row(.flow, "src/y.rs", 7));
    var z: ledger.Root = .{ .dir = "z" };
    try z.rows.bad.append(a, row(.graph, "", 0));
    for ([_]S{ "x-1", "y-1", "z-1" }, [_]ledger.Root{ x, y, z }) |name, root| try table.getPtr(.corpus).put(a, name, root);
    const times = "        0.04 real         0.01 user         0.03 sys\n             5  page faults\n           399362781  instructions retired\n";
    const one = "error[E0308]: this\n --> src/lib.rs:3:5\n  |\n3 | x\n\n";
    const dep = "not checked: that\n --> /home/corpus/src/y-1/src/y.rs:7:1\n\n";
    for ([_]struct { S, S, u8, ?S }{
        .{ "x-1", one, 1, null },
        .{ "x-1", one ++ dep, 1, null },
        .{ "x-1", "", 0, "only the score: bodies r  src/lib.rs:3" },
        .{ "x-1", one ++ "error: other\n --> src/bin/b.rs:1:1\n\n", 1, "only check: error: other  x-1 src/bin/b.rs:1" },
        .{ "x-1", "not checked: x: MissingThing\n", 2, "only check: not checked: x: MissingThing" },
        .{ "z-1", "not checked: z: MissingThing\n", 2, null },
        .{ "z-1", "", 0, "only the score: graph r" },
        .{ "w-1", "", 0, "the ledger does not have it" },
    }) |case| {
        const ran = try measured(try std.mem.concat(a, u8, &.{ case[1], times }), case[2]);
        try t.expectEqual(Cost{ .ms = 40, .instructions = 399362781 }, ran.cost);
        try t.expectEqualStrings(case[1], ran.text);
        var out: std.ArrayList(S) = .empty;
        try compare(a, case[0], try said(a, case[0], ran), &table, &out);
        try t.expectEqual(@intFromBool(case[3] != null), out.items.len);
        if (case[3]) |want| try t.expectEqualStrings(want, out.items[0]);
    }
}
