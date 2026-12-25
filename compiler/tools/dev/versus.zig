//! Blaze against the other languages, with whole programs: what each side is given, how it is measured, who wins.
//! Which programs run is in versus_rows.zig, and compiler/tools/dev/bench/README.md says what the numbers mean.
const std = @import("std");
const builtin = @import("builtin");
const r = @import("run.zig");
const table = @import("versus_rows.zig");
const input_files = @import("versus_inputs.zig");
const Code = @import("versus_code.zig").Index;
const Dev = r.Dev;
const S = []const u8;
const ArrayList = std.ArrayList;
const Io = std.Io;
const fmt = std.fmt;
const mem = std.mem;
const testing = std.testing;

const src = "src";

pub const usage =
    \\dev versus [SUITE[/ROW]...] [--blood DIR] [--blaze EXE] [--runs N] [--tsv FILE] [--artifacts DIR]
    \\  Builds Blaze's and each rival's program of every workload, requires the same output, measures both and
    \\  prints one table, the worst loss first. Without SUITE all of them; packages/cbor is one row. Apple Silicon only.
    \\  For a new compiler: dev versus --blaze EXE --runs 1 >TABLE
    \\  --blood DIR   holds x/ (the unpacked release) and src/ (the source at its tag). Default: ~/.blaze/versus/blood,
    \\                fetched once. Either way the checksums in versus.zig must match.
    \\  --blaze EXE   default compiler/zig-out/bin/blaze
    \\  --runs N      timed runs for each side, alternating. Default 5. With fewer nothing counts as won.
    \\  --tsv FILE    every number behind the table, including the measured scale
    \\  --artifacts DIR   save binaries, inputs, listings, ARM64 mnemonic counts and row reports
    \\                    in a new directory
    \\  Exit 0: every workload was measured and Blaze won each. Otherwise 1.
    \\
;

/// The release that the table names. A newer one is a new row in the README, not a silent change.
const pin = .{
    .version = "0.0.20",
    .archive = "https://github.com/anomalyco/blood/releases/download/v0.0.20/blood-0.0.20-macos-arm64.tar.gz",
    .archive_sha256 = "37dc883a2d77a5331526331da3afc10ed796ebaae739c5d676e05614f3cd4d92",
    .compiler_sha256 = "40abda3d5caecf111f5f0d1917ef623d84f7a951be7afb3427709fbb148144b1",
    .source = "https://github.com/anomalyco/blood",
    .commit = "aca318dd3399d2e5fd63f1c4ac201eb34419c615",
};

/// A median of fewer says too little to call a win.
const enough_runs = 5;
/// The work must be this many times what starting the program costs.
const least_work = 20;
/// Twice the input must give at least this many times the instructions.
const least_growth = 1.8;
/// More than this is said beside the row: the program does more for each byte of a longer input.
const most_growth = 2.5;

const Metric = enum { cycles, instructions, memory, size, wall, start };
const Numbers = std.enums.EnumArray(Metric, f64);

const Sample = struct { cycles: u64, instructions: u64, memory: u64, wall: u64, code: u8 };

/// What one program did with one workload.
const Side = struct { numbers: Numbers, start: Sample, once: Sample, twice: Sample };

const Fault = enum {
    missing,
    build,
    crash,
    output,
    exit,
    short,
    flat,

    fn text(fault: Fault) S {
        return switch (fault) {
            .missing => "missing",
            .build => "does not build",
            .crash => "does not run",
            .output => "wrong output",
            .exit => "wrong exit code",
            .short => "too little work to measure",
            .flat => "twice the input is not twice the work",
        };
    }
};

const Outcome = union(enum) { fault: Fault, sides: [2]Side };

const Result = struct {
    row: table.Row,
    outcome: Outcome,
    note: S = "",

    /// Blaze's number divided by the rival's. More than 1 is a loss.
    fn ratio(result: Result, metric: Metric) ?f64 {
        const sides = switch (result.outcome) {
            .sides => |sides| sides,
            .fault => return null,
        };
        return sides[0].numbers.get(metric) / sides[1].numbers.get(metric);
    }

    /// Wall time is not asked: on a machine with other work it says who waited.
    fn wins(result: Result) bool {
        if (!result.row.same_work) return false;
        for ([_]Metric{ .cycles, .instructions, .memory, .size }) |metric| {
            if ((result.ratio(metric) orelse return false) >= 1) return false;
        }
        return true;
    }

    fn worse(_: void, a: Result, b: Result) bool {
        // What gives a wrong answer or cannot be measured comes first, what nobody has written yet last.
        const order = [_]f64{ rank(a), rank(b) };
        if (order[0] != order[1]) return order[0] > order[1];
        return mem.lessThan(u8, a.row.name, b.row.name);
    }

    fn rank(result: Result) f64 {
        if (result.ratio(.cycles)) |x| return x;
        return if (result.outcome.fault == .missing) -1 else std.math.inf(f64);
    }
};

const Options = struct {
    suites: []const S,
    blood: ?S = null,
    blaze: ?S = null,
    runs: usize = 5,
    tsv: ?S = null,
    artifacts: ?S = null,
};

/// `packages` is a whole suite, `packages/cbor` one row of it.
fn named(arg: S, row: table.Row) bool {
    if (!r.starts(arg, row.suite)) return false;
    const rest = arg[row.suite.len..];
    return rest.len == 0 or (rest[0] == '/' and r.eql(rest[1..], row.name));
}

fn options(d: *Dev, argv: []const S) !Options {
    var found: Options = .{ .suites = &.{} };
    var suites: ArrayList(S) = .empty;
    var i: usize = 0;
    while (i < argv.len) : (i += 1) {
        const arg = argv[i];
        if (!r.starts(arg, "--")) {
            for (table.rows) |row| {
                if (named(arg, row)) break;
            } else {
                try d.note("no suite and no row is called {s}\n", .{arg});
                return error.Refused;
            }
            try suites.append(d.a, arg);
            continue;
        }
        i += 1;
        if (i == argv.len) return error.Usage;
        if (r.eql(arg, "--blood")) {
            found.blood = argv[i];
        } else if (r.eql(arg, "--blaze")) {
            found.blaze = argv[i];
        } else if (r.eql(arg, "--tsv")) {
            found.tsv = argv[i];
        } else if (r.eql(arg, "--artifacts")) {
            found.artifacts = argv[i];
        } else if (r.eql(arg, "--runs")) {
            found.runs = fmt.parseUnsigned(usize, argv[i], 10) catch return error.Usage;
            if (found.runs == 0) return error.Usage;
        } else return error.Usage;
    }
    found.suites = suites.items;
    return found;
}

pub fn run(d: *Dev, argv: []const S) !r.Exit {
    const asked = try options(d, argv);
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.RequiresAppleSilicon;
    const home = try d.makeDir(try d.path(&.{ d.home, ".blaze", "versus" }));
    var bench: Bench = .{
        .d = d,
        .runs = asked.runs,
        .fixtures = try d.path(&.{ d.compiler, "tools", "dev", "bench" }),
        .blaze = try d.real(asked.blaze orelse try d.path(&.{ d.compiler, "zig-out", "bin", "blaze" })),
        .blood = try blood(d, home, asked.blood),
        .home = home,
        .work = try d.scratch(),
        .built = .empty,
    };
    defer d.discard(bench.work);
    defer if (bench.space) |dir| d.discard(dir);
    const compiler = try digest(d, &.{try d.read(bench.blaze)});
    if (asked.artifacts) |dir| {
        try Io.Dir.cwd().createDir(d.io, dir, .default_dir);
        bench.artifacts = try d.real(dir);
        const run_info = .{
            .blaze_sha256 = @as(S, &compiler),
            .blood = pin.version,
            .blood_sha256 = pin.compiler_sha256,
            .runs = bench.runs,
        };
        try d.write(try d.path(&.{ dir, "run.json" }), try std.json.Stringify.valueAlloc(d.a, run_info, .{}));
    }
    var results: ArrayList(Result) = .empty;
    var code: Code = .{};
    for (table.rows, 1..) |row, ordinal| {
        for (asked.suites) |suite| {
            if (named(suite, row)) break;
        } else if (asked.suites.len != 0) continue;
        try d.note("{s} {s}\n", .{ row.suite, row.name });
        const result = try bench.compare(row);
        try results.append(d.a, result);
        if (bench.artifacts) |dir| {
            try saveResult(&bench, dir, ordinal, result, &code);
            try bench.keepInputs(dir, result.row);
        }
    }
    mem.sort(Result, results.items, {}, Result.worse);
    const score = standings(results.items);
    try print(d, results.items, score, asked.runs, compiler[0..12]);
    if (asked.tsv) |name| try d.write(name, try numbers(d, results.items));
    return if (score.allWon(asked.runs)) .ok else .fail;
}

/// The directory with x/ and src/, whose compiler and commit are the pinned ones.
fn blood(d: *Dev, home: S, given: ?S) !S {
    const dir = given orelse dir: {
        const own = try d.path(&.{ home, "blood-" ++ pin.version });
        if (!try d.exists(own)) try fetch(d, own);
        break :dir own;
    };
    const compiler = try d.path(&.{ dir, "x", "blood" });
    try checksum(d, compiler, pin.compiler_sha256);
    const commit = try d.text(.{ .argv = &.{ "git", "-C", try d.path(&.{ dir, src }), "rev-parse", "HEAD" } });
    if (!r.eql(commit, pin.commit)) {
        try d.note("{s}/src is at {s}, not at {s}\n", .{ dir, commit, pin.commit });
        return error.Refused;
    }
    return d.real(dir);
}

fn fetch(d: *Dev, dir: S) !void {
    const part = try d.fmt("{s}.part", .{dir});
    try d.remove(part);
    const x = try d.makeDir(try d.path(&.{ part, "x" }));
    const archive = try d.path(&.{ part, "blood.tar.gz" });
    try d.run(.{ .argv = &.{ "curl", "-fsSL", "-o", archive, pin.archive } });
    try checksum(d, archive, pin.archive_sha256);
    try d.run(.{ .argv = &.{ "tar", "-xzf", archive, "-C", x } });
    try d.run(.{ .argv = &.{
        "git",              "clone",    "-q",
        "--depth",          "1",        "--branch",
        "v" ++ pin.version, pin.source, try d.path(&.{ part, src }),
    } });
    try Io.Dir.cwd().rename(part, Io.Dir.cwd(), dir, d.io);
}

fn checksum(d: *Dev, file: S, expected: S) !void {
    const got = try digest(d, &.{try d.read(file)});
    if (r.eql(&got, expected)) return;
    try d.note("{s} has the SHA-256 {s}, not {s}\n", .{ file, got, expected });
    return error.Refused;
}

fn digest(_: *Dev, parts: []const S) ![64]u8 {
    var hash: std.crypto.hash.sha2.Sha256 = .init(.{});
    for (parts) |part| hash.update(part);
    return fmt.bytesToHex(hash.finalResult(), .lower);
}

/// Reads anything and writes only what it is told to. A rival's code is somebody else's, and ours is under test.
pub const profile =
    "(version 1)(deny default)(allow file-read* process* sysctl-read mach-lookup)(allow file-write* (subpath (param \"MAY\")) (literal \"/dev/null\"))";

const Bench = struct {
    d: *Dev,
    runs: usize,
    fixtures: S,
    blaze: S,
    blood: S,
    home: S,
    work: S,
    space: ?S = null,
    generator: ?S = null,
    artifacts: ?S = null,
    inputs: input_files.Index = .{},
    /// By the text that `key` gives a program. Null: it did not build, and has said why.
    built: std.StringHashMapUnmanaged(?S),

    fn inputGenerator(b: *Bench) !S {
        if (b.generator) |exe| return exe;
        const d = b.d;
        const maker = try d.path(&.{ b.work, "bench-inputs" });
        d.run(.{
            .argv = &.{ b.blaze, "build", try d.path(&.{ b.fixtures, "bench-inputs" }), "--opt", "speed", "-o", maker },
            .log = try d.path(&.{ b.work, "inputs.log" }),
            .tail = 60,
        }) catch |err| return if (err == error.StepFailed) error.InputBuildFailed else err;
        b.generator = maker;
        return maker;
    }

    // Concurrent runs may have different manifests. Share only finished
    // executables. Build beside the cache so publication is a single rename.
    fn workspace(b: *Bench) !S {
        if (b.space) |dir| return dir;
        const d = b.d;
        const space = try d.path(&.{ b.home, std.fs.path.basename(b.work) });
        try Io.Dir.cwd().createDir(d.io, space, .default_dir);
        errdefer d.discard(space);
        for ([_]S{ "std", "pkg", "apps", "bench" }) |part| {
            const to = try d.path(&.{ space, part });
            try d.run(.{ .argv = &.{ "/bin/cp", "-c", "-R", try d.path(&.{ b.blood, src, part }), to } });
        }
        var members: S = "Workspace { members: [\"std\", \"pkg/**\", \"apps/*\", \"jobs/*\"";
        for (table.members) |member| {
            if (member.manifest) |text| try d.write(try d.path(&.{ space, member.dir, "package.blood" }), text);
            members = try d.fmt("{s}, \"{s}\"", .{ members, member.dir });
        }
        try d.write(try d.path(&.{ space, "workspace.blood" }), try d.fmt("{s}] }}\n", .{members}));
        b.space = space;
        return space;
    }

    test "versus isolates mutable workspace members between runs" {
        if (builtin.os.tag != .macos) return error.SkipZigTest;
        const io = testing.io;
        var tmp = testing.tmpDir(.{});
        defer tmp.cleanup();
        var arena: std.heap.ArenaAllocator = .init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var env: std.process.Environ.Map = .init(a);
        const root = try tmp.dir.realPathFileAlloc(io, ".", a);
        var d: Dev = .{ .a = a, .io = io, .env = &env, .root = root, .compiler = "", .home = "" };
        for ([_]S{ "std", "apps", "pkg", "bench" }) |part| _ = try d.makeDir(try d.path(&.{ root, "src", part }));
        for (table.members) |member| _ = try d.makeDir(try d.path(&.{ root, "src", member.dir }));
        var first: Bench = .{
            .d = &d,
            .home = root,
            .work = "first",
            .blood = root,
            .blaze = "",
            .fixtures = "",
            .runs = 1,
            .built = .empty,
        };
        var second = first;
        second.work = "second";
        const dir = try first.workspace();
        const manifest = try d.path(&.{ dir, "workspace.blood" });
        try d.write(manifest, "other checkout");
        const other = try second.workspace();
        try testing.expectEqualStrings(dir, try first.workspace());
        try testing.expectEqualStrings("other checkout", try d.read(manifest));
        try testing.expect(!r.eql("other checkout", try d.read(try d.path(&.{ other, "workspace.blood" }))));
    }

    test "versus builds the input generator once at the first missing generated file" {
        if (builtin.os.tag != .macos) return error.SkipZigTest;
        const io = testing.io;
        var tmp = testing.tmpDir(.{});
        defer tmp.cleanup();
        var arena: std.heap.ArenaAllocator = .init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var env: std.process.Environ.Map = .init(a);
        const root = try tmp.dir.realPathFileAlloc(io, ".", a);
        var d: Dev = .{ .a = a, .io = io, .env = &env, .root = root, .compiler = "", .home = "" };
        // The compiler writes its arguments into the build log. The generator just exits.
        var b: Bench = .{
            .d = &d,
            .home = root,
            .work = root,
            .blood = "",
            .blaze = "/bin/echo",
            .fixtures = root,
            .runs = 1,
            .built = .empty,
        };
        try tmp.dir.symLink(io, "/usr/bin/true", "bench-inputs", .{});
        const log = try d.path(&.{ root, "inputs.log" });
        const dir = try b.input(0, &.{});
        try d.write(try d.path(&.{ dir, "ready" }), "existing");
        _ = try b.input(0, &.{"ready"});
        try testing.expect(!try d.exists(log));
        _ = try b.input(1, &.{"generated"});
        try testing.expect(mem.startsWith(u8, try d.read(log), "build "));
        try d.write(log, "first build");
        _ = try b.input(2, &.{"generated"});
        try testing.expectEqualStrings("first build", try d.read(log));
    }

    fn fetched(name: S) ?table.Fetched {
        for (table.fetched) |one| {
            if (r.eql(one.name, name)) return one;
        }
        return null;
    }

    test "versus checks every pinned input before falling back to the generator" {
        for (table.fetched) |one| {
            const input_file = fetched(one.name) orelse return error.MissingFixture;
            try testing.expectEqualStrings(one.sha256, input_file.sha256);
        }
        try testing.expectEqual(null, fetched("generated"));
    }

    /// Blood's tui-stack cycles the paths of its git tree to 100,000 records. Its shallow
    /// release checkout uses the release commit for the corpus (the older tree is absent).
    fn cyclePaths(a: mem.Allocator, paths: S, count: u64) !S {
        if (paths.len == 0) return error.EmptyTree;
        var bytes: ArrayList(u8) = .empty;
        var lines = mem.splitScalar(u8, paths, '\n');
        for (0..count) |_| {
            const line = lines.next() orelse first: {
                lines.reset();
                break :first lines.next().?;
            };
            try bytes.appendSlice(a, line);
            try bytes.append(a, '\n');
        }
        return bytes.toOwnedSlice(a);
    }

    test "versus path corpus wraps to the first path and ends on a complete line" {
        const a = testing.allocator;
        const data = try cyclePaths(a, "a\nb c", 3);
        defer a.free(data);
        try testing.expectEqualStrings("a\nb c\na\n", data);
        try testing.expectEqualStrings("", try cyclePaths(a, "a", 0));
    }

    /// One directory for each scale, with the same names in it: both sides get the same arguments at every scale.
    fn input(b: *Bench, scale: u64, names: []const S) !S {
        const d = b.d;
        const dir = try d.makeDir(try input_files.directory(d, b.work, scale));
        for (names) |name| {
            const file = try d.path(&.{ dir, name });
            if (try d.exists(file)) continue;
            if (fetched(name)) |one| {
                try d.run(.{ .argv = &.{ "curl", "-fsSL", "-o", file, one.url } });
                try checksum(d, file, one.sha256);
            } else if (r.eql(name, "paths100k.txt")) {
                const paths = try d.text(.{ .argv = &.{
                    "git",                          "-C",
                    try d.path(&.{ b.blood, src }), "ls-tree",
                    "-r",                           "--name-only",
                    pin.commit,
                } });
                const corpus = try cyclePaths(d.a, paths, 100_000);
                const out = try Io.Dir.cwd().createFile(d.io, file, .{});
                defer out.close(d.io);
                for (0..scale) |_| try out.writeStreamingAll(d.io, corpus);
            } else try d.run(.{ .argv = &.{ try b.inputGenerator(), name, try d.fmt("{d}", .{scale}), file } });
            for (table.generated) |one| {
                if (r.eql(name, one.name)) try checksum(d, file, one.sha256);
            }
        }
        return dir;
    }

    /// `DIR/x7/NAME`, so that a saved row can run again.
    fn keepInputs(b: *Bench, dir: S, row: table.Row) !void {
        const d = b.d;
        const scaled = try d.fmt("x{d}", .{row.scale});
        const kept = try d.makeDir(try d.path(&.{ dir, scaled }));
        for (row.inputs) |name| {
            const to = try d.path(&.{ kept, name });
            const from = try d.path(&.{ b.work, scaled, name });
            // A row that stopped early has none, and rows share theirs.
            if (try d.exists(to) or !try d.exists(from)) continue;
            try d.copy(from, to);
        }
    }

    fn compare(b: *Bench, requested: table.Row) !Result {
        var row = requested;
        const programs = [2]?S{
            if (row.ours) |ours| try b.program(ours) else null,
            if (row.rival) |rival| try b.program(rival) else null,
        };
        const ours = programs[0] orelse
            return .{
                .row = row,
                .outcome = .{ .fault = if (row.ours != null and try b.has(row.ours.?)) .build else .missing },
                .note = row.note,
            };
        const theirs = programs[1] orelse
            return .{
                .row = row,
                .outcome = .{ .fault = if (row.rival == null) .missing else .build },
                .note = row.note,
            };
        var trial = try b.samplePair(row, .{ ours, theirs });
        var retry: S = "";
        if (trial == .sides) {
            if (retryScale(row, trial.sides)) |scale| {
                retry = try b.d.fmt("Too short at scale {d}. Retried both at scale {d}. ", .{ row.scale, scale });
                try b.d.note("{s}\n", .{retry});
                row.scale = scale;
                trial = try b.samplePair(row, .{ ours, theirs });
            }
        }
        if (trial == .fault) {
            return .{ .row = row, .outcome = trial, .note = try b.d.fmt("{s}{s}", .{ retry, row.note }) };
        }
        for (trial.sides, [_]S{ "Blaze", row.who }) |side, who| {
            if (judge(side)) |fault| {
                const work = @as(
                    f64,
                    @floatFromInt(side.once.cycles -| side.start.cycles),
                ) / @as(f64, @floatFromInt(side.start.cycles));
                const note = try b.d.fmt(
                    "{s}{s}: {d:.1} times its start, {d:.2} times the instructions for twice the input",
                    .{ retry, who, work, grown(side) },
                );
                return .{ .row = row, .outcome = .{ .fault = fault }, .note = note };
            }
        }
        const growth = grown(trial.sides[0]);
        const note = if (growth > most_growth)
            try b.d.fmt("twice the input costs Blaze {d:.1} times the instructions. {s}", .{ growth, row.note })
        else
            row.note;
        return .{ .row = row, .outcome = trial, .note = try b.d.fmt("{s}{s}", .{ retry, note }) };
    }

    fn samplePair(b: *Bench, row: table.Row, programs: [2]S) !Outcome {
        const sides = b.measure(row, programs) catch |err| {
            const fault: Fault = switch (err) {
                // A failed build of the shared generator stops the run with the compiler's exit code.
                error.InputBuildFailed => return error.StepFailed,
                error.StepFailed => .crash,
                error.WrongOutput => .output,
                error.WrongExit => .exit,
                else => return err,
            };
            return .{ .fault = fault };
        };
        return .{ .sides = sides };
    }

    fn has(b: *Bench, program_: table.Program) !bool {
        return switch (program_) {
            .package => |name| b.d.exists(try b.d.path(&.{ b.d.root, "packages", name, src, "main.bl" })),
            else => true,
        };
    }

    fn program(b: *Bench, which: table.Program) !?S {
        const d = b.d;
        const key = try which.key(d.a);
        if (b.built.get(key)) |exe| return exe;
        const exe: ?S = if (!try b.has(which)) null else b.build(which, key) catch |err| switch (err) {
            error.StepFailed => null,
            else => return err,
        };
        // One copy per executable. The scratch area and the rival's cache are both disposable.
        if (b.artifacts) |dir| {
            if (exe) |source| {
                const copy = try d.path(&.{ dir, key });
                try d.copy(source, copy);
                if (mem.endsWith(u8, copy, ".wasm")) {
                    try d.run(.{ .argv = &.{ "wasm-tools", "print", copy }, .log = try d.fmt("{s}.wat", .{copy}) });
                } else try d.run(.{ .argv = &.{ "/usr/bin/otool", "-tvV", copy }, .log = try d.fmt("{s}.s", .{copy}) });
            }
        }
        try b.built.put(d.a, key, exe);
        return exe;
    }

    fn build(b: *Bench, which: table.Program, key: S) !S {
        const d = b.d;
        const log = try d.path(&.{ b.work, try d.fmt("{s}.log", .{key}) });
        switch (which) {
            .package, .job, .wasm_job => |name| {
                const dir = if (which != .package)
                    try d.path(&.{ b.fixtures, try d.fmt("{s}-job", .{name}) })
                else
                    try d.path(&.{ d.root, "packages", name });
                const exe = try d.path(&.{ b.work, key });
                const target: []const S = if (which == .wasm_job) &.{ "--target", "wasm32-unknown-unknown" } else &.{};
                try d.run(.{
                    .argv = try mem.concat(
                        d.a,
                        S,
                        &.{ &.{ b.blaze, "build", dir, "--opt", "speed", "-o", exe }, target },
                    ),
                    .log = log,
                    .tail = 40,
                });
                return exe;
            },
            .blood_app => |entry| return b.buildBlood(entry, key, log, null),
            .blood_job, .blood_wasm_job => |name| {
                const from = try d.path(&.{ b.fixtures, try d.fmt("{s}-job", .{name}) });
                const source = try d.read(try d.path(&.{ from, "main.blood" }));
                const manifest = try d.read(try d.path(&.{ from, "package.blood" }));
                const hash = try digest(d, &.{ source, manifest });
                const cache = if (which == .blood_wasm_job)
                    try d.fmt("{s}-{s}", .{ hash[0..12], key })
                else
                    try d.fmt("{s}-{s}", .{ key, hash[0..12] });
                return b.buildBlood(try d.fmt("{s}_job.main", .{name}), cache, log, .{
                    .name = name,
                    .source = source,
                    .manifest = manifest,
                });
            },
        }
    }

    /// The release and the source do not change, so a program that was built once stays.
    fn buildBlood(b: *Bench, entry: S, key: S, log: S, job: ?struct { name: S, source: S, manifest: S }) !S {
        const d = b.d;
        const cache = try d.path(&.{ b.home, "space-" ++ pin.version, "out" });
        const exe = try d.path(&.{ cache, key });
        if (try d.exists(exe)) return exe;
        const space = try b.workspace();
        if (job) |driver| {
            const to = try d.makeDir(try d.path(&.{ space, "jobs", driver.name }));
            try d.write(try d.path(&.{ to, "main.blood" }), driver.source);
            try d.write(try d.path(&.{ to, "package.blood" }), driver.manifest);
        }
        _ = try d.makeDir(cache);
        const part = try d.path(&.{ space, try d.fmt("{s}.part", .{key}) });
        // Blood only supports ThinLTO on its Wasm target.
        const target: []const S = if (mem.endsWith(u8, exe, ".wasm"))
            &.{ "thin", "--cdylib", "--target", "wasm32-unknown-unknown" }
        else
            &.{"full"};
        const command = [_]S{
            "/usr/bin/sandbox-exec",        "-D",
            try d.fmt("MAY={s}", .{space}), "-p",
            profile,                        try d.path(&.{ b.blood, "x", "blood" }),
            "--db",                         try d.path(&.{ space, "db" }),
            "build",                        entry,
            "--release",                    "--opt",
            "3",                            "--lto",
        };
        try d.run(.{
            .cwd = space,
            .env = &.{.{ "TMPDIR", space }},
            .argv = try mem.concat(d.a, S, &.{ &command, target, &.{ "-o", part } }),
            .log = log,
            .tail = 40,
        });
        try Io.Dir.cwd().rename(part, Io.Dir.cwd(), exe, d.io);
        return exe;
    }

    fn measure(b: *Bench, row: table.Row, programs: [2]S) ![2]Side {
        const d = b.d;
        const scales = input_files.scales(row.scale);
        var args: [3][2][]const S = undefined;
        for (scales, &args) |scale, *of| {
            of.* = .{ try b.given(row.our_args orelse row.args, scale), try b.given(row.args, scale) };
        }
        // The empty input can have a different answer from the measured inputs.
        var verified: [scales.len]u8 = undefined;
        for (scales, args, &verified) |scale, both, *exit| {
            const dir = try b.input(scale, row.inputs);
            var outputs: [2]S = undefined;
            var codes: [2]u8 = undefined;
            for (programs, both, &outputs, &codes, 0..) |exe, list, *output, *code, side| {
                const file = try d.path(&.{ b.work, try d.fmt("out{d}", .{side}) });
                code.* = (try b.sample(exe, list, row, dir, file)).code;
                output.* = file;
            }
            if (codes[0] != codes[1] or (scale >= row.scale and codes[0] != row.exit)) {
                try d.note("{s} at {d}: exit {d}, the rival {d}\n", .{ row.name, scale, codes[0], codes[1] });
                return error.WrongExit;
            }
            exit.* = codes[0];
            if (!try b.same(outputs, if (row.any_order) .lines else .bytes)) {
                try d.note("{s} at {d}: another output than the rival\n", .{ row.name, scale });
                return error.WrongOutput;
            }
            if (row.check_args) |check| {
                const list = try b.given(check, scale);
                for (programs, outputs) |exe, file| {
                    if ((try b.sample(exe, list, row, dir, file)).code != 0) {
                        try d.note("{s} at {d}: {s} could not emit its answer\n", .{ row.name, scale, exe });
                        return error.WrongExit;
                    }
                }
                if (!try b.same(outputs, .nonempty)) {
                    try d.note("{s} at {d}: missing or different full output\n", .{ row.name, scale });
                    return error.WrongOutput;
                }
            }
        }
        var sides: [2]Side = undefined;
        var samples: [2][3][]Sample = undefined;
        for (&samples) |*of| {
            for (of) |*list| {
                list.* = try d.a.alloc(Sample, b.runs);
            }
        }
        for (0..b.runs) |round| {
            for (scales, 0..) |scale, at| {
                const dir = try input_files.directory(d, b.work, scale);
                for (0..2) |slot| {
                    const side = slot ^ (round % 2);
                    const timed = try b.sample(programs[side], args[at][side], row, dir, "/dev/null");
                    recordSample(&samples[side][at][round], timed, verified[at]) catch |err| {
                        try d.note("{s} at {d}: {s} exited {d} during timing, verified {d}\n", .{
                            row.name, scale, programs[side], timed.code, verified[at],
                        });
                        return err;
                    };
                }
            }
        }
        for (&sides, samples, programs) |*side, of, exe| {
            side.* = .{
                .numbers = .initFill(0),
                .start = median(of[0]),
                .once = median(of[1]),
                .twice = median(of[2]),
            };
            const stat = try Io.Dir.cwd().statFile(d.io, exe, .{});
            for ([_]struct { Metric, u64 }{
                .{ .cycles, side.once.cycles },
                .{ .instructions, side.once.instructions },
                .{ .memory, side.once.memory },
                .{ .wall, side.once.wall },
                .{ .size, stat.size },
                .{ .start, side.start.cycles },
            }) |pair| side.numbers.set(pair[0], @floatFromInt(@max(pair[1], 1)));
        }
        return sides;
    }

    fn given(b: *Bench, args: []const S, scale: u64) ![]const S {
        const out = try b.d.a.dupe(S, args);
        for (out) |*arg| {
            if (r.eql(arg.*, "{scale}")) arg.* = try b.d.fmt("{d}", .{scale});
            if (r.eql(arg.*, "{scale+1}")) arg.* = try b.d.fmt("{d}", .{scale + 1});
        }
        return out;
    }

    /// The counters are read inside the sandbox, so its own start is not in them.
    fn sample(b: *Bench, exe: S, args: []const S, row: table.Row, dir: S, output: S) !Sample {
        const d = b.d;
        const log = try d.path(&.{ b.work, "may", "time" });
        const may = try d.makeDir(try d.path(&.{ b.work, "may" }));
        const head = [_]S{
            "/usr/bin/sandbox-exec", "-D",    try d.fmt("MAY={s}", .{may}),
            "-p",                    profile, "/usr/bin/time",
            "-l",                    "-o",    log,
        };
        const host: []const S = if (mem.endsWith(u8, exe, ".wasm"))
            &.{ "node", try d.path(&.{ b.fixtures, "wasm-job", "run.mjs" }) }
        else
            &.{};
        // Compare the whole answer. Diagnostics such as compressed size belong to each program's log.
        const timed = r.eql(output, "/dev/null");
        const diagnostics = if (timed) output else try d.fmt("{s}.stderr", .{output});
        const step: r.Step = .{
            .cwd = dir,
            .env = &.{ .{ "LC_ALL", row.locale }, .{ "TMPDIR", may } },
            .reads = if (row.stdin) try d.path(&.{ dir, row.inputs[0] }) else null,
            .argv = try mem.concat(d.a, S, &.{ &head, host, &.{exe}, args }),
            .log = diagnostics,
            .answer = if (timed) null else output,
            .quiet = true,
        };
        // 0 and 1 are answers of grep and diff, as they are of the others.
        const code = (if (host.len == 0) d.runFor(step, &.{ 0, 1 }) else d.runFor(step, &.{0})) catch |err| {
            try d.note("{s} {s}: exit {d}: {s}\n", .{
                exe,
                try mem.join(d.a, " ", args),
                d.code,
                if (timed) "" else r.tail(try d.read(diagnostics), 4),
            });
            return err;
        };
        const counters = try d.read(log);
        return .{
            .cycles = try counter(counters, "cycles elapsed"),
            .instructions = try counter(counters, "instructions retired"),
            .memory = try counter(counters, "peak memory footprint"),
            .wall = try hundredths(counters),
            .code = code,
        };
    }

    const Output = enum { bytes, lines, nonempty };

    fn same(b: *Bench, files: [2]S, mode: Output) !bool {
        const d = b.d;
        const texts = [2]S{ try d.read(files[0]), try d.read(files[1]) };
        defer for (texts) |text| d.a.free(text);
        if (mode == .nonempty and texts[0].len == 0) return false;
        if (mode != .lines) return r.eql(texts[0], texts[1]);
        var sorted: [2][]S = undefined;
        for (texts, &sorted) |text, *list| {
            var all: ArrayList(S) = .empty;
            var it = r.lines(text);
            while (it.next()) |line| try all.append(d.a, line);
            mem.sort(S, all.items, {}, struct {
                fn less(_: void, x: S, y: S) bool {
                    return mem.lessThan(u8, x, y);
                }
            }.less);
            list.* = all.items;
        }
        if (sorted[0].len != sorted[1].len) return false;
        for (sorted[0], sorted[1]) |x, y| if (!r.eql(x, y)) return false;
        return true;
    }
};

/// A short run can justify one larger trial, never a verdict. Both sides must already do
/// enough work at twice the scale. A constant or a different workload cannot qualify.
fn retryScale(row: table.Row, sides: [2]Side) ?u64 {
    if (!row.same_work) return null;
    var short = false;
    for (sides) |side| {
        if (grown(side) < least_growth or !enoughWork(side.start, side.twice)) return null;
        short = short or !enoughWork(side.start, side.once);
    }
    return if (short) 2 * row.scale else null;
}

fn enoughWork(start: Sample, sample: Sample) bool {
    return sample.cycles -| start.cycles >= least_work * start.cycles;
}

/// Null: the run measured its work. A program whose loop was computed while it was built, or that only starts, does
/// not.
fn judge(side: Side) ?Fault {
    if (!enoughWork(side.start, side.once)) return .short;
    if (grown(side) < least_growth) return .flat;
    return null;
}

fn grown(side: Side) f64 {
    const base: f64 = @floatFromInt(side.start.instructions);
    const once = @as(f64, @floatFromInt(side.once.instructions)) - base;
    const twice = @as(f64, @floatFromInt(side.twice.instructions)) - base;
    return if (once <= 0) 0 else twice / once;
}

fn recordSample(slot: *Sample, timed: Sample, verified: u8) error{WrongExit}!void {
    if (timed.code != verified) return error.WrongExit;
    slot.* = timed;
}

/// Of each counter by itself. Alternating sides share what else the machine does.
fn median(samples: []const Sample) Sample {
    var middle = samples[0];
    inline for (.{ "cycles", "instructions", "memory", "wall" }) |field| {
        var values: [64]u64 = undefined;
        const n = @min(samples.len, values.len);
        for (samples[0..n], values[0..n]) |one, *value| value.* = @field(one, field);
        mem.sort(u64, values[0..n], {}, std.sort.asc(u64));
        @field(middle, field) = values[n / 2];
    }
    return middle;
}

pub fn counter(log: S, label: S) !u64 {
    var lines = r.lines(log);
    var found: ?u64 = null;
    while (lines.next()) |line| {
        const text = mem.trim(u8, line, " \t\r");
        if (!mem.endsWith(u8, text, label)) continue;
        const prefix = text[0 .. text.len - label.len];
        const digits = mem.trimEnd(u8, prefix, " \t");
        if (digits.len == prefix.len or found != null) return error.InvalidCounter;
        const value = fmt.parseInt(u64, digits, 10) catch return error.InvalidCounter;
        if (value == 0) return error.InvalidCounter;
        found = value;
    }
    return found orelse error.MissingCounter;
}

/// `        1.25 real         1.20 user         0.05 sys`: 125.
pub fn hundredths(log: S) !u64 {
    const at = mem.find(u8, log, " real") orelse return error.MissingCounter;
    const line = log[if (mem.findScalarLast(u8, log[0..at], '\n')) |start| start + 1 else 0..at];
    var it = mem.splitScalar(u8, mem.trim(u8, line, " \t"), '.');
    const whole = fmt.parseInt(u64, it.first(), 10) catch return error.InvalidCounter;
    const part = fmt.parseInt(u64, it.next() orelse return error.InvalidCounter, 10) catch return error.InvalidCounter;
    return whole * 100 + part;
}

const Standings = struct {
    total: usize,
    measured: usize = 0,
    missing: usize = 0,
    comparable: usize = 0,
    fewer_instructions: usize = 0,
    equal_instructions: usize = 0,
    fewer_cycles: usize = 0,
    won: usize = 0,

    fn allWon(s: Standings, runs: usize) bool {
        return runs >= enough_runs and s.total != 0 and s.won == s.total;
    }
};

fn standings(results: []const Result) Standings {
    var s: Standings = .{ .total = results.len };
    for (results) |result| {
        if (result.outcome == .fault) {
            s.missing += @intFromBool(result.outcome.fault == .missing);
            continue;
        }
        s.measured += 1;
        if (!result.row.same_work) continue;
        s.comparable += 1;
        const sides = result.outcome.sides;
        const a = sides[0].once;
        const b = sides[1].once;
        s.fewer_instructions += @intFromBool(a.instructions < b.instructions);
        s.equal_instructions += @intFromBool(a.instructions == b.instructions);
        s.fewer_cycles += @intFromBool(a.cycles < b.cycles);
        s.won += @intFromBool(result.wins());
    }
    return s;
}

fn print(d: *Dev, results: []const Result, s: Standings, runs: usize, compiler: S) !void {
    try d.say("{d} of {d} workloads are measured with equal output, {d} have no program of ours yet, {d} failed.\n", .{
        s.measured,                       s.total, s.missing,
        s.total - s.measured - s.missing,
    });
    if (s.measured != s.comparable) {
        try d.say("{d} measured workloads do different work and are excluded.\n", .{s.measured - s.comparable});
    }
    try d.say(
        "Across {d} comparable workloads Blaze uses fewer instructions in {d}, the same in {d} and more in {d}.\n",
        .{
            s.comparable,
            s.fewer_instructions,
            s.equal_instructions,
            s.comparable - s.fewer_instructions - s.equal_instructions,
        },
    );
    try d.say("Blaze needs fewer cycles in {d} of them. ", .{s.fewer_cycles});
    if (runs < enough_runs) {
        try d.say("Nothing counts as won: {d} is too few runs.\n", .{runs});
    } else try d.say(
        "It wins {d}, with fewer cycles and instructions, lower peak memory and a smaller program.\n",
        .{s.won},
    );
    try d.say(
        "The median of {d} runs for each side, alternating. The compiler's SHA-256 starts with {s}. Ratios above 1 are losses.\n\n",
        .{ runs, compiler },
    );
    try d.say(
        "| suite | program | cycles, M: Blaze | rival | behind (cycles) | instructions | memory, MB | program, MB | start | wall | |\n|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|\n",
        .{},
    );
    for (results) |result| {
        const row = result.row;
        try d.say("| {s} | {s} |", .{ row.suite, row.name });
        switch (result.outcome) {
            .fault => |fault| try d.say(" | | | | | | | | **{s}** {s} |\n", .{ fault.text(), result.note }),
            .sides => |sides| {
                const million = 1e6;
                try d.say(" {d:.0} | {s} {d:.0} | **{d:.2}x** | {d:.2}x |", .{
                    sides[0].numbers.get(.cycles) / million, row.who,
                    sides[1].numbers.get(.cycles) / million, result.ratio(.cycles).?,
                    result.ratio(.instructions).?,
                });
                for ([_]Metric{ .memory, .size }) |metric| {
                    try d.say(" {d:.1} / {d:.1} |", .{
                        sides[0].numbers.get(metric) / million,
                        sides[1].numbers.get(metric) / million,
                    });
                }
                try d.say(" {d:.2}x | {d:.2}x | {s}{s} |\n", .{
                    result.ratio(.start).?,
                    result.ratio(.wall).?,
                    if (!row.same_work)
                        "not the same work. "
                    else if (runs >= enough_runs and result.wins())
                        "win. "
                    else
                        "",
                    result.note,
                });
            },
        }
    }
}

/// Save finished rows even when the run stops before the final table. The same executable
/// often answers several questions, so record both the workload and the two program keys.
fn saveResult(bench: *Bench, dir: S, ordinal: usize, result: Result, code: *Code) !void {
    const d = bench.d;
    const row = result.row;
    const label = try d.fmt("row-{d:0>3}", .{ordinal});
    const base = try d.path(&.{ dir, label });
    const record = .{
        .suite = row.suite,
        .workload = row.name,
        .scale = row.scale,
        .same_work = row.same_work,
        .fault = if (result.outcome == .fault) result.outcome.fault.text() else null,
        .note = result.note,
        .ours = if (row.ours) |prog| try prog.key(d.a) else null,
        .theirs = if (row.rival) |prog| try prog.key(d.a) else null,
        .args = row.our_args orelse row.args,
        .check_args = row.check_args,
        .rival_args = row.args,
        .inputs = row.inputs,
        .inputs_sha256 = if (result.outcome == .sides)
            try bench.inputs.digest(d, bench.work, row.scale, row.inputs)
        else
            null,
        .stdin = if (row.stdin) row.inputs[0] else null,
        .locale = row.locale,
    };
    if (result.outcome == .sides) try d.write(try d.fmt("{s}.tsv", .{base}), try numbers(d, &.{result}));
    if (row.same_work and result.outcome == .sides)
        try code.write(d, dir, base, record.ours.?, record.theirs.?);
    try d.write(try d.fmt("{s}.json", .{base}), try std.json.Stringify.valueAlloc(d.a, record, .{}));
}

fn numbers(d: *Dev, results: []const Result) !S {
    var text: ArrayList(u8) = .empty;
    try text.appendSlice(
        d.a,
        "suite\tworkload\tside\tcycles\tinstructions\tpeak_bytes\tprogram_bytes\twall_hundredths\tstart_cycles\tstart_instructions\tinstructions_for_twice\tscale\n",
    );
    for (results) |result| {
        if (result.outcome == .sides) {
            for (result.outcome.sides, [_]S{ "Blaze", result.row.who }) |side, who| {
                try text.appendSlice(d.a, try d.fmt("{s}\t{s}\t{s}\t{d}\t{d}\t{d}\t{d}\t{d}\t{d}\t{d}\t{d}\t{d}\n", .{
                    result.row.suite,       result.row.name,         who,                     side.once.cycles,
                    side.once.instructions, side.once.memory,        side.numbers.get(.size), side.once.wall,
                    side.start.cycles,      side.start.instructions, side.twice.instructions, result.row.scale,
                }));
            }
        }
    }
    return text.items;
}

fn example(start: u64, once: u64, twice: u64) Side {
    const of = struct {
        fn of(n: u64) Sample {
            return .{ .cycles = n, .instructions = n, .memory = n, .wall = 1, .code = 0 };
        }
    }.of;
    return .{ .numbers = .initFill(@floatFromInt(once)), .start = of(start), .once = of(once), .twice = of(twice) };
}

test {
    _ = Bench;
    _ = input_files;
}

test "versus rejects a timed exit that differs from the answer at that scale" {
    const zero = example(10, 200, 400).start;
    var one = example(10, 200, 400).once;
    one.code = 1;
    var saved: Sample = undefined;
    try recordSample(&saved, zero, 0);
    try testing.expectError(error.WrongExit, recordSample(&saved, one, 0));
    try testing.expectEqual(zero, saved);
    try recordSample(&saved, one, 1);
    try testing.expectError(error.WrongExit, recordSample(&saved, zero, 1));
    try testing.expectEqual(one, saved);
}

test "versus refuses a run that measures the start of a program or a constant" {
    try testing.expectEqual(null, judge(example(10, 210, 410)));
    try testing.expectEqual(.short, judge(example(10, 209, 410)));
    try testing.expectEqual(.flat, judge(example(10, 210, 210)));
    try testing.expectEqual(.short, judge(example(10, 9, 9)));
}

test "versus doubles a short comparison only when the larger input already clears both starts" {
    const row: table.Row = .{ .suite = "suite", .name = "case", .scale = 7 };
    const short = example(10, 209, 408);
    const enough = example(10, 210, 410);
    const expect = testing.expectEqual;
    try expect(@as(?u64, 14), retryScale(row, .{ short, enough }));
    try expect(@as(?u64, 14), retryScale(row, .{ enough, short }));
    try expect(@as(?u64, 14), retryScale(row, .{ short, example(10, 110, 210) }));
    try expect(null, retryScale(row, .{ enough, enough }));
    try expect(null, retryScale(row, .{ short, example(10, 110, 209) }));
    try expect(null, retryScale(row, .{ short, example(10, 210, 210) }));
    try expect(null, retryScale(row, .{ example(10, 209, 211), enough }));
    var other = row;
    other.same_work = false;
    try expect(null, retryScale(other, .{ short, enough }));
}

test "versus records the measured scale on both sides of a comparison" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var env: std.process.Environ.Map = .init(a);
    var d: Dev = .{ .a = a, .io = testing.io, .env = &env, .root = "", .compiler = "", .home = "" };
    const row: table.Row = .{ .suite = "suite", .name = "case", .scale = 14 };
    const result: Result = .{ .row = row, .outcome = .{ .sides = .{ example(10, 408, 806), example(10, 410, 810) } } };
    var lines = r.lines(try numbers(&d, &.{result}));
    try testing.expect(mem.endsWith(u8, lines.next().?, "\tscale"));
    for (0..2) |_| try testing.expect(mem.endsWith(u8, lines.next().?, "\t14"));
    try testing.expect(lines.next() == null);
}

test "versus wins only with less of everything and never with a missing side" {
    const row: table.Row = table.rows[0];
    const less: Result = .{ .row = row, .outcome = .{ .sides = .{ example(1, 99, 200), example(1, 100, 200) } } };
    const equal: Result = .{ .row = row, .outcome = .{ .sides = .{ example(1, 100, 200), example(1, 100, 200) } } };
    var larger = less;
    larger.outcome.sides[0].numbers.set(.size, 101);
    const absent: Result = .{ .row = row, .outcome = .{ .fault = .missing } };
    const wrong: Result = .{ .row = row, .outcome = .{ .fault = .output } };
    try testing.expect(less.wins());
    for ([_]Result{ equal, larger, absent, wrong }) |result| try testing.expect(!result.wins());
    var order = [_]Result{ absent, less, equal, wrong };
    mem.sort(Result, &order, {}, Result.worse);
    try testing.expectEqual(.output, order[0].outcome.fault);
    try testing.expectEqual(1, order[1].ratio(.cycles).?);
    try testing.expectEqual(.missing, order[3].outcome.fault);
}

test "standings compare only the same work and require the whole selection to win" {
    const row = table.rows[0];
    const less: Result = .{ .row = row, .outcome = .{ .sides = .{ example(1, 99, 200), example(1, 100, 200) } } };
    const more: Result = .{ .row = row, .outcome = .{ .sides = .{ less.outcome.sides[1], less.outcome.sides[0] } } };
    var other = less;
    other.row.same_work = false;
    const tied: Result = .{ .row = row, .outcome = .{ .sides = @splat(less.outcome.sides[0]) } };
    const absent: Result = .{ .row = row, .outcome = .{ .fault = .missing } };
    const short: Result = .{ .row = row, .outcome = .{ .fault = .short } };
    const score = standings(&.{ less, tied, more, other, absent, short });
    try testing.expectEqual(4, score.measured);
    try testing.expectEqual(1, score.missing);
    try testing.expectEqual(3, score.comparable);
    try testing.expectEqual(1, score.fewer_instructions);
    try testing.expectEqual(1, score.equal_instructions);
    try testing.expectEqual(1, score.fewer_cycles);
    try testing.expectEqual(1, score.won);
    try testing.expect(!score.allWon(enough_runs));
    try testing.expect(!standings(&.{ less, other }).allWon(enough_runs));
    try testing.expect(!standings(&.{}).allWon(enough_runs));
    try testing.expect(!standings(&.{less}).allWon(enough_runs - 1));
    try testing.expect(standings(&.{less}).allWon(enough_runs));
}

test "versus reads the counters and the time" {
    try testing.expectEqual(20, try counter("  20  cycles elapsed\n", "cycles elapsed"));
    try testing.expectError(error.MissingCounter, counter("12 cycles elapsed other", "cycles elapsed"));
    try testing.expectError(error.InvalidCounter, counter("0 cycles elapsed", "cycles elapsed"));
    try testing.expectError(error.InvalidCounter, counter("4 cycles elapsed\n2 cycles elapsed", "cycles elapsed"));
    try testing.expectEqual(125, try hundredths("        1.25 real         1.20 user         0.05 sys\n"));
    var samples: [5]Sample = @splat(.{ .cycles = 1, .instructions = 1, .memory = 1, .wall = 1, .code = 0 });
    for (&samples, [_]u64{ 9, 1, 5, 7, 3 }) |*one, cycles| one.cycles = cycles;
    try testing.expectEqual(5, median(&samples).cycles);
}
