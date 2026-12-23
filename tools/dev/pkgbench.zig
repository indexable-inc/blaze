const std = @import("std");
const r = @import("run.zig");
const Dev = r.Dev;
const S = []const u8;

pub const usage =
    \\dev pkgbench [--strict] PKG [BLOOD BLAZE [NAME]]   inventory Blood's pkg/ or compare isolated kernels on Apple Silicon
    \\  --strict requires fewer median cycles on every selected fixture and full coverage when NAME is absent.
    \\  Local pkg directory and trusted compiler paths. No downloads. BSTD_CRATES overrides this checkout's crates/.
    \\  Six timed processes per side after warmup, mirrored order. Medians include sandbox launch. Check every answer.
    \\  ANSI controls, dense bitmap, Vec3 cross product, varint length, GCRA, UTC conversion. See tools/dev/bench/.
    \\
;

const Package = enum { ansi, bitmap, math, proto, ratelimit, time };
const Case = struct { package: Package, answer: S };
const cases = [_]Case{
    .{ .package = .ansi, .answer = "2102000000" },
    .{ .package = .bitmap, .answer = "2457650000" },
    .{ .package = .math, .answer = "238751353382153728" },
    .{ .package = .proto, .answer = "331878421" },
    .{ .package = .time, .answer = "19739056139210" },
    .{ .package = .ratelimit, .answer = "6500031 90852601217" },
};

pub fn run(d: *Dev, argv: []const S) !r.Exit {
    const strict = argv.len != 0 and r.eql(argv[0], "--strict");
    const args = argv[@intFromBool(strict)..];
    if (strict and args.len == 1) return error.Usage;
    if (args.len != 1 and args.len != 3 and args.len != 4) return error.Usage;
    const pkg = try d.real(args[0]);
    var dir = try std.Io.Dir.cwd().openDir(d.io, pkg, .{ .iterate = true });
    defer dir.close(d.io);
    var it = dir.iterate();
    var names: std.ArrayList(S) = .empty;
    while (try it.next(d.io)) |entry| if (entry.kind == .directory) {
        try names.append(d.a, try d.a.dupe(u8, entry.name));
    };
    var ready: usize = 0;
    for (r.sorted(names.items)) |name| {
        const paired = for (cases) |c| {
            if (r.eql(@tagName(c.package), name)) break true;
        } else false;
        ready += @intFromBool(paired);
        if (args.len == 1) try d.say("{s}\t{s}\n", .{ name, if (paired) "fixture" else "unmeasured" });
    }
    try d.say("{d} packages, {d} with a fixture\n", .{ names.items.len, ready });
    if (args.len == 1) return .ok;
    if (@import("builtin").os.tag != .macos or @import("builtin").cpu.arch != .aarch64) return error.RequiresAppleSilicon;
    const blood = try d.real(args[1]);
    const blaze = try d.real(args[2]);
    const crates = if (d.env.get("BSTD_CRATES")) |path| try d.real(path) else try d.path(&.{ d.root, "crates" });
    try d.say("package\tside\tcycles\tinstructions\tpeak_bytes\tanswer\n", .{});
    var ran: usize = 0;
    var wins: usize = 0;
    for (cases) |c| {
        if (args.len == 4 and !r.eql(args[3], @tagName(c.package))) continue;
        wins += @intFromBool(try compare(d, c, pkg, crates, blood, blaze));
        ran += 1;
    }
    if (ran == 0) return error.NoFixture;
    const missing = if (args.len == 4) 0 else names.items.len - ready;
    try d.note("Blaze used fewer median cycles on {d}/{d} workloads, {d} selected packages unmeasured\n", .{ wins, ran, missing });
    return if (strict and (wins != ran or missing != 0)) .fail else .ok;
}

const profile = "(version 1)(deny default)(allow file-read* process* sysctl-read mach-lookup)";

fn section(source: S, first: S, last: S) !S {
    const start = std.mem.find(u8, source, first) orelse return error.MissingSection;
    const end = std.mem.findPos(u8, source, start, last) orelse return error.MissingSection;
    return source[start .. end + last.len];
}

fn compare(d: *Dev, c: Case, pkg: S, crates: S, blood: S, blaze: S) !bool {
    const work = try d.scratch();
    defer d.discard(work);
    const fixture = try d.path(&.{ d.root, "tools", "dev", "bench", @tagName(c.package) });
    const app = try d.makeDir(try d.path(&.{ work, "app", "src" }));
    const deps = try d.makeDir(try d.path(&.{ work, "pkg" }));
    try d.run(.{ .argv = &.{ "/bin/cp", "-R", try d.path(&.{ pkg, @tagName(c.package) }), deps } });
    try d.write(try d.path(&.{ work, "workspace.blood" }), "Workspace { members: [\"app\", \"pkg/*\"] }\n");
    try d.write(try d.path(&.{ work, "app", "package.blood" }), if (c.package == .time) "Package { name: \"app\", entry: \"app.main\", caps: [.Fs, .Stdio], deps: [Dep { name: \"time\", caps: [.Fs] }] }\n" else try d.fmt("Package {{ name: \"app\", entry: \"app.main\", deps: [Dep {{ name: \"{s}\" }}] }}\n", .{@tagName(c.package)}));
    try d.copy(try d.fmt("{s}.blood", .{fixture}), try d.path(&.{ app, "main.blood" }));
    const db = try d.path(&.{ work, "db" });
    const programs = [_]S{ try d.path(&.{ work, "blood-run" }), try d.path(&.{ work, "blaze-run" }) };
    const tmp = try d.fmt("WORK={s}", .{work});
    try d.run(.{ .cwd = work, .env = &.{.{ "TMPDIR", work }}, .argv = &.{ "/usr/bin/sandbox-exec", "-D", tmp, "-p", profile ++ "(allow file-write* (subpath (param \"WORK\")) (literal \"/dev/null\"))", blood, "--db", db, "build", "app.main", "--release", "--opt", "3", "--lto", "full", "-o", programs[0] }, .log = try d.path(&.{ work, "blood.log" }), .tail = 1200 });
    const main = try d.path(&.{ work, "main.rs" });
    const source = try d.read(try d.fmt("{s}.rs", .{fixture}));
    switch (c.package) {
        .time => {
            const time = try d.read(try d.path(&.{ crates, "blaze-std", "src", "time.rs" }));
            const req = "pub mod req;";
            const start = std.mem.find(u8, time, req) orelse return error.MissingTimeModule;
            try d.write(main, try std.mem.concat(d.a, u8, &.{ time[0..start], time[start + req.len ..], "\n", source }));
        },
        .proto => {
            const int = try d.read(try d.path(&.{ crates, "blaze-int", "src", "lib.rs" }));
            const widen = try d.read(try d.path(&.{ crates, "blaze-int", "src", "widen.rs" }));
            const leb = try d.read(try d.path(&.{ crates, "blaze-leb128", "src", "lib.rs" }));
            try d.write(main, try std.mem.concat(d.a, u8, &.{
                "use core::marker::PhantomData;\n",
                try section(int, "pub struct Cast<", ";\n"),
                try section(int, "#[inline(always)]\nconst fn resize_le<", "\n}\n"),
                try section(widen, "impl Cast<u32, usize> {", "\n}\n"),
                try section(leb, "#[inline]\n#[must_use]\npub const fn len_u64(", "\n}\n"),
                source,
            }));
        },
        .ansi => {
            const ansi = try d.read(try d.path(&.{ crates, "blaze-std", "src", "ansi.rs" }));
            const start = std.mem.find(u8, ansi, "#[derive(Clone, Copy, PartialEq, Eq)]\npub(crate) enum EscapeMode") orelse return error.MissingAnsiScanner;
            const end = std.mem.findPos(u8, ansi, start, "/// Return `true` if `input` contains any ANSI") orelse return error.MissingAnsiScanner;
            try d.write(main, try std.mem.concat(d.a, u8, &.{ ansi[start..end], source }));
        },
        .math => {
            const vec = try d.read(try d.path(&.{ crates, "gpu", "src", "vec.rs" }));
            const start = std.mem.find(u8, vec, "impl Vec3 {\n    /// Cross product") orelse return error.MissingCross;
            const end = std.mem.findPos(u8, vec, start, "\n    }\n") orelse return error.MissingCross;
            try d.write(main, try std.mem.concat(d.a, u8, &.{ source, vec[start..end], "\n    }\n}\n" }));
        },
        .bitmap, .ratelimit => {
            const bits = c.package == .bitmap;
            const file: S = if (bits) "bit_col.rs" else "rate.rs";
            try d.copy(try d.path(&.{ crates, if (bits) "blaze-own" else "blaze-std", "src", file }), try d.path(&.{ work, file }));
            try d.write(main, source);
        },
    }
    try d.run(.{ .cwd = work, .argv = &.{ blaze, "build", main, "-o", programs[1] }, .log = try d.path(&.{ work, "blaze.log" }), .tail = 1200 });
    return measure(d, c, work, programs);
}

fn measure(d: *Dev, c: Case, work: S, programs: [2]S) !bool {
    const log = try d.path(&.{ work, "time" });
    var stats: [2][3][6]u64 = undefined;
    const labels = [_]S{ "Blood", "Blaze" };
    for (0..7) |round| {
        for (0..2) |slot| {
            const side = slot ^ (round % 2);
            const result = try d.text(.{ .cwd = work, .argv = &.{ "/usr/bin/time", "-l", "-o", log, "/usr/bin/sandbox-exec", "-p", profile, programs[side] } });
            if (!r.eql(result, c.answer)) {
                try d.note("{s} {s}: expected {s}, got {s}\n", .{ @tagName(c.package), labels[side], c.answer, result });
                return error.WrongAnswer;
            }
            if (round == 0) continue;
            const logtext = try d.read(log);
            for ([_]S{ "cycles elapsed", "instructions retired", "peak memory footprint" }, 0..) |field, i| stats[side][i][round - 1] = try counter(logtext, field);
        }
    }
    for (&stats, labels) |*side, label| try d.say("{s}\t{s}\t{d}\t{d}\t{d}\t{s}\n", .{ @tagName(c.package), label, median(side[0]), median(side[1]), median(side[2]), c.answer });
    return median(stats[1][0]) < median(stats[0][0]);
}

fn median(values: [6]u64) u64 {
    var sorted = values;
    std.mem.sort(u64, &sorted, {}, std.sort.asc(u64));
    return sorted[2] + (sorted[3] - sorted[2]) / 2;
}

fn counter(log: S, label: S) !u64 {
    var lines = r.lines(log);
    while (lines.next()) |line| {
        const pos = std.mem.find(u8, line, label) orelse continue;
        return std.fmt.parseInt(u64, std.mem.trim(u8, line[0..pos], " \t"), 10);
    }
    return error.MissingCounter;
}

test "pkgbench requires measured counters and an overflow-safe median" {
    try std.testing.expectEqual(20, try counter("  20  cycles elapsed\n", "cycles elapsed"));
    try std.testing.expectError(error.MissingCounter, counter("", "cycles elapsed"));
    try std.testing.expectEqual(5, median(.{ 12, 6, 0, 3, 4, 100 }));
    try std.testing.expectEqual(std.math.maxInt(u64), median(@splat(std.math.maxInt(u64))));
}
