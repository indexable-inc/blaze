//! Whether `blaze check` and `blaze build`, as a person runs them, say what the score says. Each package is copied,
//! checked twice, checked after one line was added, and built twice when it has a program. Only --edit-output runs a
//! program, a fixed source with no dependencies. Scripts run confined. A copy has no Cargo.lock, since the score takes
//! the newest dependencies too.
const std = @import("std");
const ledger = @import("ledger.zig");
const names = @import("names.zig");
const Ranks = @import("score.zig").Ranks;
const Rung = @import("mod.zig").Rung;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const path = std.fs.path;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const mem = std.mem;
const process = std.process;

const added = "\n#[allow(dead_code)] fn blaze_added_line() -> u32 { 1 }\n";
const check_command = "check";

const Cost = struct { ms: u64 = 0, instructions: u64 = 0 };
const Ran = struct { status: u8, text: S, cost: Cost };

/// Where a command or a ledger says that something is wrong. `package` is a name of the ledger.
const Place = struct { package: S, file: S, line: u32, cause: S };
const Said = struct { places: []const Place = &.{}, whole: ?S = null };

const Package = struct {
    name: S,
    status: u8,
    /// Empty when the ledger has the same places.
    differs: []const S,
    /// Its own `compile_error!` refuses its default features. The score then takes those of docs.rs, which nobody asked
    /// the command for, so there is nothing to compare.
    refuses_defaults: bool,
    cold: Cost,
    warm: Cost,
    /// Null without a root file at a usual place.
    edit: ?Cost,
    build: ?struct { status: u8, cold: Cost, warm: Cost, why: S },
};

pub fn run(a: A, io: Io, blaze: S, file: S, out: S, corpus: S, ranks: Ranks, w: *Io.Writer) !u8 {
    if (@import("builtin").os.tag != .macos) return error.CommandsNeedMacOS;
    const table = try ledger.load(a, io, file);
    var packages: ArrayList(names.Package) = .empty;
    if (!try names.ranked(a, io, corpus, ranks.last, &packages) or packages.items.len != ranks.last) {
        return error.IncompleteCorpus;
    }
    const src = try path.join(a, &.{ out, "src" });
    try Io.Dir.cwd().createDirPath(io, src);
    const base = try Io.Dir.cwd().realPathFileAlloc(io, src, a);
    if (try ownPackages(a, io, blaze, base, w) != 0) return 1;
    var all: ArrayList(Package) = .empty;
    for (packages.items[ranks.first - 1 ..]) |p| {
        const name = path.basename(p.root);
        const dir = try path.join(a, &.{ base, name });
        try Io.Dir.cwd().deleteTree(io, dir);
        const copied = try process.run(a, io, .{ .argv = &.{ "/bin/cp", "-cR", p.root, dir } });
        if (!copied.term.success()) return error.PackageNotCopied;
        Io.Dir.cwd().deleteFile(io, try path.join(a, &.{ dir, "Cargo.lock" })) catch |err|
            if (err != error.FileNotFound) return err;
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
    const cold = try timed(a, io, &.{ blaze, check_command, dir });
    const warm = try timed(a, io, &.{ blaze, check_command, dir });
    var differs: ArrayList(S) = .empty;
    if (cold.status != warm.status or !mem.eql(u8, verdict(cold.text), verdict(warm.text))) {
        try differs.append(a, "the second check says something else than the first");
    }
    const says = try said(a, name, warm);
    const refuses_defaults = try refusesItself(a, io, dir, name, says);
    if (!refuses_defaults) try compare(a, name, says, table, &differs);
    var p: Package = .{
        .name = name,
        .status = warm.status,
        .differs = &.{},
        .refuses_defaults = refuses_defaults,
        .cold = cold.cost,
        .warm = warm.cost,
        .edit = null,
        .build = null,
    };
    if (warm.status == 0) {
        const first = try timed(a, io, &.{ blaze, "build", dir });
        if (mem.indexOf(u8, first.text, "has no program to build") == null) {
            const again = try timed(a, io, &.{ blaze, "build", dir });
            p.build = .{
                .status = again.status,
                .cold = first.cost,
                .warm = again.cost,
                .why = if (again.status == 0) "" else firstLine(again),
            };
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
        try Io.Dir.cwd().writeFile(io, .{ .sub_path = at, .data = try mem.concat(a, u8, &.{ text, added }) });
        const edited = try timed(a, io, &.{ blaze, check_command, dir });
        if (edited.status != warm.status) {
            try differs.append(a, try fmt.allocPrint(a, "after one more function: {s}", .{firstLine(edited)}));
        }
        p.edit = edited.cost;
        break;
    }
    p.differs = differs.items;
    return p;
}

/// Elapsed time is benchmark data only. A signal cannot supply a compiler verdict.
pub fn timed(a: A, io: Io, argv: []const S) !Ran {
    const front = [_]S{ "/usr/bin/time", "-l" };
    const got = try process.run(a, io, .{
        .argv = try mem.concat(a, S, &.{ &front, argv }),
        .stdout_limit = .limited(1 << 20),
        .stderr_limit = .limited(256 << 20),
    });
    return measured(got.stderr, try commandStatus(got.term));
}

fn commandStatus(term: process.Child.Term) !u8 {
    if (term != .exited) return error.CommandInterrupted;
    if (term.exited > 2) return error.CommandAbnormalExit;
    return term.exited;
}

test "rust.session interrupted commands have no comparable verdict" {
    const t = std.testing;
    for ([_]u8{ 0, 1, 2 }) |status| try t.expectEqual(status, try commandStatus(.{ .exited = status }));
    try t.expectError(error.CommandInterrupted, commandStatus(.{ .signal = .ABRT }));
    try t.expectError(error.CommandAbnormalExit, commandStatus(.{ .exited = 137 }));
}

fn measured(text: S, status: u8) !Ran {
    const mark = mem.lastIndexOf(u8, text, " real ") orelse return error.MissingTimes;
    const line = if (mem.lastIndexOfScalar(u8, text[0..mark], '\n')) |i| i + 1 else 0;
    const s = try fmt.parseFloat(f64, mem.trim(u8, text[line..mark], " "));
    const label = mem.indexOfPos(u8, text, mark, "  instructions retired") orelse return error.MissingInstructions;
    const from = mem.lastIndexOfScalar(u8, text[0..label], '\n').? + 1;
    return .{
        .status = status,
        .text = text[0..line],
        .cost = .{
            .ms = @intFromFloat(@round(s * 1000)),
            .instructions = try fmt.parseInt(u64, mem.trim(u8, text[from..label], " "), 10),
        },
    };
}

/// Without the lines, all of them first, that tell what was compiled and run on the way.
pub fn verdict(text: S) S {
    var rest = text;
    while (mem.startsWith(u8, rest, "  ")) rest = rest[(mem.indexOfScalar(u8, rest, '\n') orelse return "") + 1 ..];
    return rest;
}

/// Packages of a person, with a script and macros that no store has. `N` is another number each time.
const owned = [_]struct { name: S, files: []const [2]S, program: bool, first: []const S, status: u8, says: S = "" }{
    .{
        .name = "own-script",
        .program = true,
        .first = &.{ "own-script-1.0.0 in ", "ran 1 build script\n" },
        .status = 0,
        .files = &.{
            .{ "Cargo.toml", "[package]\nname = 'own-script'\nversion = '1.0.0'\nedition = '2021'\n" },
            .{
                "build.rs",
                \\fn main() {
                \\    println!("cargo:rustc-check-cfg=cfg(from_script)");
                \\    println!("cargo:rustc-cfg=from_script");
                \\    println!("cargo:rerun-if-changed=build.rs");
                \\    let out = std::env::var("OUT_DIR").unwrap();
                \\    std::fs::write(std::path::Path::new(&out).join("made.rs"), "pub const MADE: u64 = N;").unwrap();
                \\}
            },
            .{
                "src/main.rs",
                \\include!(concat!(env!("OUT_DIR"), "/made.rs"));
                \\#[cfg(from_script)]
                \\fn flagged() -> u64 { 1 }
                \\fn main() { println!("{}", MADE + flagged()); }
            },
        },
    },
    .{
        .name = "own-macro",
        .program = true,
        .first = &.{"the macros of own-macro-maker-1.0.0 in "},
        .status = 0,
        .files = &.{
            .{
                "Cargo.toml",
                "[package]\nname = 'own-macro'\nversion = '1.0.0'\nedition = '2021'\n[dependencies]\nown-macro-maker = { path = 'maker' }\n",
            },
            .{
                "maker/Cargo.toml",
                "[package]\nname = 'own-macro-maker'\nversion = '1.0.0'\nedition = '2021'\n[lib]\nproc-macro = true\n",
            },
            .{
                "maker/src/lib.rs",
                "#[proc_macro] pub fn made(_: proc_macro::TokenStream) -> proc_macro::TokenStream { \"N\".parse().unwrap() }\n",
            },
            .{ "src/main.rs", "fn main() { let n: u64 = own_macro_maker::made!(); println!(\"{}\", n); }\n" },
        },
    },
    .{
        .name = "own-refused",
        .program = false,
        .first = &.{"own-refused-1.0.0 in "},
        .status = 2,
        .says = "own-refused-1.0.0: ",
        .files = &.{
            .{ "Cargo.toml", "[package]\nname = 'own-refused'\nversion = '1.0.0'\nedition = '2021'\n" },
            .{ "build.rs", "fn main() { std::fs::read(\"/etc/passwd\").expect(\"no passwords N\"); }\n" },
            .{ "src/lib.rs", "pub fn f() {}\n" },
        },
    },
};

/// The number of `owned` packages that a first or a second command got wrong.
fn ownPackages(a: A, io: Io, blaze: S, base: S, w: *Io.Writer) !usize {
    const nonce = try fmt.allocPrint(a, "{d}", .{Io.Clock.real.now(io).toMilliseconds()});
    var wrong: usize = 0;
    for (owned) |p| {
        const dir = try path.join(a, &.{ base, p.name });
        try Io.Dir.cwd().deleteTree(io, dir);
        for (p.files) |f| {
            const to = try path.join(a, &.{ dir, f[0] });
            try Io.Dir.cwd().createDirPath(io, path.dirname(to).?);
            try Io.Dir.cwd().writeFile(io, .{ .sub_path = to, .data = try mem.replaceOwned(u8, a, f[1], "N", nonce) });
        }
        const cold = try timed(a, io, &.{ blaze, check_command, dir });
        var good = cold.status == p.status and mem.indexOf(u8, cold.text, p.says) != null;
        for (p.first) |text| good = good and mem.indexOf(u8, cold.text, text) != null;
        const commands = [_]S{ check_command, "build", check_command, "edit", check_command };
        var last = cold;
        for (commands[0..if (p.program) commands.len else 1]) |command| {
            if (!good) break;
            if (mem.eql(u8, command, "edit")) {
                const at = try path.join(a, &.{ dir, "src", "main.rs" });
                const text = try Io.Dir.cwd().readFileAlloc(io, at, a, .limited(1 << 20));
                try Io.Dir.cwd().writeFile(io, .{ .sub_path = at, .data = try mem.concat(a, u8, &.{ text, added }) });
                continue;
            }
            last = try timed(a, io, &.{ blaze, command, dir });
            good = last.status == p.status and mem.indexOf(u8, last.text, p.says) != null;
            // What was made is not made again, and what ran does not run again.
            for (p.first) |text| good = good and mem.indexOf(u8, last.text, text) == null;
        }
        if (good) continue;
        wrong += 1;
        try w.print("wrong {s}: status {d}\n{s}", .{ p.name, last.status, last.text });
    }
    try w.print("{d} packages of a person's own with a script or macros: {d} wrong\n", .{ owned.len, wrong });
    try w.flush();
    return wrong;
}

fn firstLine(r: Ran) S {
    const end = mem.indexOfScalar(u8, r.text, '\n') orelse r.text.len;
    return r.text[0..end];
}

/// What a check printed. A place in another package has its whole path.
fn said(a: A, name: S, r: Ran) !Said {
    var places: ArrayList(Place) = .empty;
    var cause: S = "";
    var lines = mem.splitScalar(u8, r.text, '\n');
    while (lines.next()) |line| {
        if (mem.startsWith(u8, line, "error") or mem.startsWith(u8, line, "not checked: ")) {
            cause = line;
            continue;
        }
        const trimmed = mem.trimStart(u8, line, " ");
        if (cause.len == 0 or !mem.startsWith(u8, trimmed, "--> ")) continue;
        var parts = mem.splitBackwardsScalar(u8, trimmed[4..], ':');
        const column = parts.first();
        const number = parts.next();
        const at: struct { S, u32 } = if (number != null and fmt.parseInt(u32, column, 10) catch null != null)
            .{ parts.rest(), try fmt.parseInt(u32, number.?, 10) }
        else
            .{ trimmed[4..], 0 };
        const home = package(name, at[0]);
        try places.append(a, .{ .package = home[0], .file = home[1], .line = at[1], .cause = cause });
        cause = "";
    }
    // Only a check that stopped before any body has a cause and no place.
    return .{ .places = places.items, .whole = if (r.status != 0 and places.items.len == 0) firstLine(r) else null };
}

/// Whether an error of the package in `dir` is a `compile_error!` of its own.
fn refusesItself(a: A, io: Io, dir: S, name: S, s: Said) !bool {
    for (s.places) |p| {
        if (!mem.startsWith(u8, p.cause, "error: ") or !mem.eql(u8, p.package, name)) continue;
        const text = Io.Dir.cwd().readFileAlloc(
            io,
            try path.resolve(a, &.{ dir, p.file }),
            a,
            .limited(64 << 20),
        ) catch |err| switch (err) {
            // A generated file, which the copy does not have.
            error.FileNotFound => continue,
            else => return err,
        };
        var lines = mem.splitScalar(u8, text, '\n');
        for (1..@max(p.line, 1)) |_| _ = lines.next();
        const line = mem.trimStart(u8, lines.next() orelse continue, " \t");
        for ([_]S{ "", "::", "core::", "std::", "::core::", "::std::" }) |by| {
            if (mem.startsWith(u8, line, by) and mem.startsWith(u8, line[by.len..], "compile_error!")) return true;
        }
    }
    return false;
}

/// `…/corpus/src/NAME/FILE` lies in the package NAME.
fn package(name: S, file: S) struct { S, S } {
    const mark = "/corpus/src/";
    const i = mem.indexOf(u8, file, mark) orelse return .{ name, file };
    const rest = file[i + mark.len ..];
    const slash = mem.indexOfScalar(u8, rest, '/') orelse return .{ name, file };
    return .{ rest[0..slash], rest[slash + 1 ..] };
}

/// The rungs whose answers `check` gives.
fn covered(rung: Rung) bool {
    return switch (rung) {
        .lex, .syntax, .graph, .names, .items, .bodies, .flow => true,
        .code, .run, .reject, .tests => false,
    };
}

/// Lines of differences: a place that only one of the two names, and one side that stopped early.
fn compare(a: A, name: S, s: Said, table: *const ledger.Table, out: *ArrayList(S)) !void {
    const own = table.getPtrConst(.corpus).getPtr(name) orelse return out.append(a, "the ledger does not have it");
    var stopped: ?ledger.Row = null;
    for (own.rows.bad.items) |row| {
        if (covered(row.rung) and row.mark != .blocked and row.path.len == 0 and row.file.len == 0) {
            stopped = row;
            break;
        }
    }
    if (s.whole) |why| {
        if (stopped == null) try out.append(a, try fmt.allocPrint(a, "only check: {s}", .{why}));
        return;
    }
    if (stopped) |row| {
        return out.append(a, try fmt.allocPrint(a, "only the score: {t} {s}", .{ row.rung, row.reason }));
    }
    for (s.places) |p| {
        // The library is not in the corpus group, and other packages can lie outside of it.
        const root = table.getPtrConst(.corpus).getPtr(p.package) orelse table.getPtrConst(.sysroot).getPtr(p.package);
        if (root) |r| if (has(r, p)) continue;
        try out.append(
            a,
            try fmt.allocPrint(a, "only check: {s}  {s} {s}:{d}", .{ p.cause, p.package, p.file, p.line }),
        );
    }
    for (own.rows.bad.items) |row| {
        if (!covered(row.rung) or row.mark == .blocked) continue;
        const found = for (s.places) |p| {
            if (mem.eql(u8, p.package, name) and mem.eql(u8, p.file, row.file) and p.line == row.line) break true;
        } else false;
        if (!found) {
            try out.append(
                a,
                try fmt.allocPrint(a, "only the score: {t} {s}  {s}:{d}", .{
                    row.rung,
                    row.reason,
                    row.file,
                    row.line,
                }),
            );
        }
    }
}

fn has(root: *const ledger.Root, p: Place) bool {
    for (root.rows.bad.items) |row| {
        if (covered(row.rung) and row.mark != .blocked and mem.eql(u8, row.file, p.file) and row.line == p.line) {
            return true;
        }
    }
    return false;
}

fn summary(a: A, all: []const Package, w: *Io.Writer) !u8 {
    var differ: usize = 0;
    var checked: usize = 0;
    var programs: usize = 0;
    var built: usize = 0;
    for (all) |p| {
        differ += @intFromBool(p.differs.len != 0);
        checked += @intFromBool(p.status == 0);
        if (p.refuses_defaults) {
            try w.print(
                "not compared {s}: its own compile_error refuses its default features, and the score takes those of docs.rs\n",
                .{p.name},
            );
        }
        if (p.build) |b| {
            programs += 1;
            built += @intFromBool(b.status == 0);
            if (b.status != 0) try w.print("not built {s}: {s}\n", .{ p.name, b.why });
        }
    }
    try w.print("{d} packages: {d} differ from the score, {d} are checked in full\n", .{ all.len, differ, checked });
    try w.print("{d} have a program and are checked in full: {d} built\n", .{ programs, built });
    const Column = enum { cold, warm, edit, build, rebuild };
    for (std.enums.values(Column)) |column| {
        const Dear = struct { name: S, cost: Cost };
        var list: ArrayList(Dear) = .empty;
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
        mem.sortUnstable(Dear, list.items, {}, struct {
            fn before(_: void, x: Dear, y: Dear) bool {
                return x.cost.instructions > y.cost.instructions;
            }
        }.before);
        const middle = list.items[list.items.len / 2].cost;
        try w.print("{t}: middle {d} ms, {d} M instructions; most:", .{
            column,
            middle.ms,
            middle.instructions / 1_000_000,
        });
        for (list.items[0..@min(5, list.items.len)]) |d| {
            try w.print(" {s} {d} ms {d} M", .{ d.name, d.cost.ms, d.cost.instructions / 1_000_000 });
        }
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
    for ([_]S{ "x-1", "y-1", "z-1" }, [_]ledger.Root{ x, y, z }) |name, root| {
        try table.getPtr(.corpus).put(a, name, root);
    }
    const times =
        "        0.04 real         0.01 user         0.03 sys\n             5  page faults\n           399362781  instructions retired\n";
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
        const ran = try measured(try mem.concat(a, u8, &.{ case[1], times }), case[2]);
        try t.expectEqual(Cost{ .ms = 40, .instructions = 399362781 }, ran.cost);
        try t.expectEqualStrings(case[1], ran.text);
        var out: ArrayList(S) = .empty;
        try compare(a, case[0], try said(a, case[0], ran), &table, &out);
        try t.expectEqual(@intFromBool(case[3] != null), out.items.len);
        if (case[3]) |want| try t.expectEqualStrings(want, out.items[0]);
    }
}

test "rust.session a package that refuses its default features is told from one that is wrong" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "lib.rs",
        .data = "#[cfg(not(x))]\n  core::compile_error!(\"x\");\nfn f() -> u8 { 'a' }\n",
    });
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]struct { S, S, u32, bool }{
        .{ "error: x", "p", 2, true },  .{ "error: x", "p", 3, false },
        .{ "error: x", "q", 2, false }, .{ "error[E0308]: x", "p", 2, false },
        .{ "error: x", "p", 9, false },
    }) |case| {
        const s: Said = .{ .places = &.{.{ .cause = case[0], .package = case[1], .file = "lib.rs", .line = case[2] }} };
        try t.expectEqual(case[3], try refusesItself(a, t.io, dir, "p", s));
    }
}

test "ladder commands what is fetched on the way is no part of a verdict" {
    const t = std.testing;
    var out: Io.Writer.Allocating = .init(t.allocator);
    defer out.deinit();
    try @import("../project/inputs.zig").begin(&out.writer, @import("../store/pins.zig").zigs[0].input);
    try out.writer.writeAll("  ran 1 build script\nerror: found\n");
    try t.expectEqualStrings("error: found\n", verdict(out.written()));
}

const Samples = [11]u64;

fn distribution(w: *Io.Writer, label: S, samples: Samples) !void {
    var sorted = samples;
    mem.sort(u64, &sorted, {}, std.sort.asc(u64));
    try w.print("{s} us: min {d} median {d} max {d} samples", .{
        label,
        sorted[0],
        sorted[sorted.len / 2],
        sorted[sorted.len - 1],
    });
    for (samples) |us| try w.print(" {d}", .{us});
    try w.writeByte('\n');
}

fn verifyOutput(term: process.Child.Term, output: S, expected: S) !void {
    if (try commandStatus(term) != 0) return error.FixtureFailed;
    if (!mem.eql(u8, output, expected)) return error.WrongFixtureOutput;
}

fn sample(a: A, io: Io, blaze: S, file: S, value: u32, edit: bool, w: *Io.Writer) !u64 {
    const expected = try fmt.allocPrint(a, "{d}\n", .{value});
    const source = try fmt.allocPrint(a,
        \\fn answer() -> u32 {{ {d} }}
        \\fn main() {{ println!("{{}}", answer()); }}
        \\
    , .{value});
    const start = Io.Clock.awake.now(io);
    if (edit) try Io.Dir.cwd().writeFile(io, .{ .sub_path = file, .data = source });
    const got = try process.run(a, io, .{
        .argv = &.{ blaze, "run", file },
        .stdout_limit = .limited(1024),
        .stderr_limit = .limited(1 << 20),
    });
    const elapsed_ns = start.durationTo(Io.Clock.awake.now(io)).nanoseconds;
    verifyOutput(got.term, got.stdout, expected) catch |err| {
        try w.print("answer.rs: expected {s}got {any}, stdout {s}\n{s}\n", .{
            expected,
            got.term,
            got.stdout,
            got.stderr,
        });
        try w.flush();
        return err;
    };
    return std.math.cast(u64, @divTrunc(elapsed_ns, std.time.ns_per_us)) orelse error.InvalidMeasurement;
}

/// Separate from --commands: never run a corpus program. A new directory excludes old
/// project artifacts, but the normal compiler store may already contain these inputs.
pub fn editOutput(a: A, io: Io, args: []const S, w: *Io.Writer) !u8 {
    if (args.len != 2) return error.ExpectedBlazeAndNewDirectory;
    const jobs = try @import("../fast/work_pool.zig").requestedJobs() orelse return error.SetBlazeJobs;
    const blaze = args[0];
    const version = try process.run(a, io, .{
        .argv = &.{ blaze, "--version" },
        .stdout_limit = .limited(4096),
        .stderr_limit = .limited(4096),
    });
    if (!version.term.success()) return error.CannotReadBlazeVersion;
    const cwd = Io.Dir.cwd();
    try cwd.createDir(io, args[1], if (@import("builtin").os.tag == .windows) .default_dir else .fromMode(0o700));
    const file = try path.join(a, &.{ try cwd.realPathFileAlloc(io, args[1], a), "answer.rs" });
    const initial = try sample(a, io, blaze, file, 1000, true, w);
    var unchanged: Samples = undefined;
    var changed: Samples = undefined;
    for (&unchanged, &changed, 1000..) |*same, *edit, i| {
        same.* = try sample(a, io, blaze, file, @intCast(i), false, w);
        edit.* = try sample(a, io, blaze, file, @intCast(i + 1), true, w);
    }
    const host = @import("builtin");
    try w.print("{s} {t}/{t} BLAZE_JOBS={d} new directory, existing store, initial {d} us\n", .{
        mem.trimEnd(u8, version.stdout, "\r\n"), host.os.tag, host.cpu.arch, jobs, initial,
    });
    try distribution(w, "unchanged", unchanged);
    try distribution(w, "edit through changed output", changed);
    return 0;
}

test "rust.session edit output rejects a failed run and a stale or partial result" {
    const t = std.testing;
    try verifyOutput(.{ .exited = 0 }, "1001\n", "1001\n");
    try t.expectError(error.WrongFixtureOutput, verifyOutput(.{ .exited = 0 }, "1000\n", "1001\n"));
    try t.expectError(error.WrongFixtureOutput, verifyOutput(.{ .exited = 0 }, "1001", "1001\n"));
    try t.expectError(error.FixtureFailed, verifyOutput(.{ .exited = 1 }, "1001\n", "1001\n"));
    try t.expectError(error.CommandInterrupted, verifyOutput(.{ .signal = .ABRT }, "1001\n", "1001\n"));
}

test "rust.session edit output median does not reorder the recorded samples" {
    var out: Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    try distribution(&out.writer, "edit", .{ 7, 1, 8, 2, 9, 3, 10, 4, 11, 5, 6 });
    try std.testing.expectEqualStrings(
        "edit us: min 1 median 6 max 11 samples 7 1 8 2 9 3 10 4 11 5 6\n",
        out.written(),
    );
}
