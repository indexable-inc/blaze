const std = @import("std");
const r = @import("run.zig");
const Dev = r.Dev;
const S = []const u8;

pub const usage =
    \\dev pkgbench [--strict] PKG [BLOOD BLAZE [NAME]]   inventory Blood's pkg/ or compare isolated kernels on Apple Silicon
    \\  --strict requires fewer median cycles on every selected fixture and full coverage when NAME is absent.
    \\  Local pkg directory and trusted compiler paths. No downloads. BSTD_CRATES overrides this checkout's crates/.
    \\  One build per side. Wall microseconds include compiler launch and linking, exclude fixture setup. Caches uncontrolled.
    \\  exe_bytes is the full executable size on disk. Build time and size do not affect --strict.
    \\  Six timed processes per side after warmup, mirrored order. Medians include sandbox launch. Check every answer.
    \\  ANSI controls, dense bitmap, Vec3 cross product, varint length, GCRA, UTC conversion. See tools/dev/bench/.
    \\
;

const Package = enum {
    ansi,
    bitmap,
    math,
    proto,
    time,
    ratelimit,

    fn answer(pkg: Package) S {
        return switch (pkg) {
            .ansi => "2102000000",
            .bitmap => "2457650000",
            .math => "238751353382153728",
            .proto => "331878421",
            .time => "19739056139210",
            .ratelimit => "6500031 90852601217",
        };
    }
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
        const paired = std.meta.stringToEnum(Package, name) != null;
        ready += @intFromBool(paired);
        if (args.len == 1) try d.say("{s}\t{s}\n", .{ name, if (paired) "fixture" else "unmeasured" });
    }
    try d.say("{d} packages, {d} with a fixture\n", .{ names.items.len, ready });
    if (args.len == 1) return .ok;
    if (@import("builtin").os.tag != .macos or @import("builtin").cpu.arch != .aarch64) return error.RequiresAppleSilicon;
    const blood = try d.real(args[1]);
    const blaze = try d.real(args[2]);
    const crates = if (d.env.get("BSTD_CRATES")) |path| try d.real(path) else try d.path(&.{ d.root, "crates" });
    try d.say("package\tside\tcycles\tinstructions\tpeak_bytes\tanswer\tbuild_us_once\texe_bytes\n", .{});
    var ran: usize = 0;
    var wins: usize = 0;
    for (std.enums.values(Package)) |c| {
        if (args.len == 4 and !r.eql(args[3], @tagName(c))) continue;
        wins += @intFromBool(try compare(d, c, pkg, crates, blood, blaze));
        ran += 1;
    }
    if (ran == 0) return error.NoFixture;
    const missing = if (args.len == 4) 0 else names.items.len - ready;
    try d.note("Blaze used fewer median cycles on {d}/{d} workloads, {d} selected packages unmeasured\n", .{ wins, ran, missing });
    return if (strict and (wins != ran or missing != 0)) .fail else .ok;
}

const profile = "(version 1)(deny default)(allow file-read* process* sysctl-read mach-lookup)";

fn section(source: S, first: S, last: S, include: enum { through, before }) !S {
    const start = std.mem.find(u8, source, first) orelse return error.MissingSection;
    const end = std.mem.findPos(u8, source, start, last) orelse return error.MissingSection;
    return source[start..if (include == .through) end + last.len else end];
}

fn compare(d: *Dev, c: Package, pkg: S, crates: S, blood: S, blaze: S) !bool {
    const work = try d.scratch();
    defer d.discard(work);
    const fixture = try d.path(&.{ d.root, "tools", "dev", "bench", @tagName(c) });
    const a = try buildBlood(d, c, work, fixture, pkg, blood);
    const b = try buildBlaze(d, c, work, fixture, crates, blaze);
    return measure(d, c, work, .{ a, b });
}

const Program = struct { exe: S, build_us: i64, bytes: u64 };

fn compile(d: *Dev, exe: S, step: r.Step) !Program {
    const start = std.Io.Clock.awake.now(d.io);
    try d.run(step);
    const elapsed = start.durationTo(std.Io.Clock.awake.now(d.io));
    const stat = try std.Io.Dir.cwd().statFile(d.io, exe, .{});
    return .{ .exe = exe, .build_us = elapsed.toMicroseconds(), .bytes = stat.size };
}

fn buildBlood(d: *Dev, c: Package, work: S, fixture: S, pkg: S, blood: S) !Program {
    const exe = try d.path(&.{ work, "blood-run" });
    const app = try d.makeDir(try d.path(&.{ work, "app", "src" }));
    const deps = try d.makeDir(try d.path(&.{ work, "pkg" }));
    try d.run(.{ .argv = &.{ "/bin/cp", "-R", try d.path(&.{ pkg, @tagName(c) }), deps } });
    try d.write(try d.path(&.{ work, "workspace.blood" }), "Workspace { members: [\"app\", \"pkg/*\"] }\n");
    // The time package declares filesystem access for its zone loader, even for UTC.
    const caps: S = if (c == .time) "caps: [.Fs, .Stdio], " else "";
    const dep: S = if (c == .time) ", caps: [.Fs]" else "";
    const manifest = try d.fmt("Package {{ name: \"app\", entry: \"app.main\", {s}deps: [Dep {{ name: \"{s}\"{s} }}] }}\n", .{ caps, @tagName(c), dep });
    try d.write(try d.path(&.{ work, "app", "package.blood" }), manifest);
    try d.copy(try d.fmt("{s}.blood", .{fixture}), try d.path(&.{ app, "main.blood" }));
    const db = try d.path(&.{ work, "db" });
    const tmp = try d.fmt("WORK={s}", .{work});
    return compile(d, exe, .{
        .cwd = work,
        .env = &.{.{ "TMPDIR", work }},
        .argv = &.{ "/usr/bin/sandbox-exec", "-D", tmp, "-p", profile ++ "(allow file-write* (subpath (param \"WORK\")) (literal \"/dev/null\"))", blood, "--db", db, "build", "app.main", "--release", "--opt", "3", "--lto", "full", "-o", exe },
        .log = try d.path(&.{ work, "blood.log" }),
        .tail = 1200,
    });
}

fn buildBlaze(d: *Dev, c: Package, work: S, fixture: S, crates: S, blaze: S) !Program {
    const exe = try d.path(&.{ work, "blaze-run" });
    const main = try d.path(&.{ work, "main.rs" });
    const source = try d.read(try d.fmt("{s}.rs", .{fixture}));
    try d.write(main, try rustSource(d, c, work, crates, source));
    return compile(d, exe, .{ .cwd = work, .argv = &.{ blaze, "build", main, "-o", exe }, .log = try d.path(&.{ work, "blaze.log" }), .tail = 1200 });
}

fn rustSource(d: *Dev, c: Package, work: S, crates: S, source: S) !S {
    switch (c) {
        .time => {
            const time = try d.read(try d.path(&.{ crates, "blaze-std/src/time.rs" }));
            const req = "pub mod req;";
            const start = std.mem.find(u8, time, req) orelse return error.MissingTimeModule;
            return std.mem.concat(d.a, u8, &.{ time[0..start], time[start + req.len ..], "\n", source });
        },
        .proto => {
            const int = try d.read(try d.path(&.{ crates, "blaze-int/src/lib.rs" }));
            const widen = try d.read(try d.path(&.{ crates, "blaze-int/src/widen.rs" }));
            const leb = try d.read(try d.path(&.{ crates, "blaze-leb128/src/lib.rs" }));
            return std.mem.concat(d.a, u8, &.{
                "use core::marker::PhantomData;\n",
                try section(int, "pub struct Cast<", ";\n", .through),
                try section(int, "#[inline(always)]\nconst fn resize_le<", "\n}\n", .through),
                try section(widen, "impl Cast<u32, usize> {", "\n}\n", .through),
                try section(leb, "#[inline]\n#[must_use]\npub const fn len_u64(", "\n}\n", .through),
                source,
            });
        },
        .ansi => {
            const ansi = try d.read(try d.path(&.{ crates, "blaze-std/src/ansi.rs" }));
            const scanner = try section(ansi, "#[derive(Clone, Copy, PartialEq, Eq)]\npub(crate) enum EscapeMode", "/// Return `true` if `input` contains any ANSI", .before);
            return std.mem.concat(d.a, u8, &.{ scanner, source });
        },
        .math => {
            const vec = try d.read(try d.path(&.{ crates, "gpu/src/vec.rs" }));
            const cross = try section(vec, "impl Vec3 {\n    /// Cross product", "\n    }\n", .through);
            return std.mem.concat(d.a, u8, &.{ source, cross, "}\n" });
        },
        .bitmap, .ratelimit => {
            const bits = c == .bitmap;
            const file: S = if (bits) "bit_col.rs" else "rate.rs";
            try d.copy(try d.path(&.{ crates, if (bits) "blaze-own" else "blaze-std", "src", file }), try d.path(&.{ work, file }));
            return source;
        },
    }
}

fn measure(d: *Dev, c: Package, work: S, programs: [2]Program) !bool {
    const log = try d.path(&.{ work, "time" });
    var stats: [2][3][6]u64 = undefined;
    const labels = [_]S{ "Blood", "Blaze" };
    for (0..7) |round| {
        for (0..2) |slot| {
            const side = slot ^ (round % 2);
            const result = try d.text(.{ .cwd = work, .argv = &.{ "/usr/bin/time", "-l", "-o", log, "/usr/bin/sandbox-exec", "-p", profile, programs[side].exe } });
            if (!r.eql(result, c.answer())) {
                try d.note("{s} {s}: expected {s}, got {s}\n", .{ @tagName(c), labels[side], c.answer(), result });
                return error.WrongAnswer;
            }
            if (round == 0) continue;
            const logtext = try d.read(log);
            for ([_]S{ "cycles elapsed", "instructions retired", "peak memory footprint" }, 0..) |field, i| stats[side][i][round - 1] = try counter(logtext, field);
        }
    }
    for (&stats, labels, programs) |*side, label, program| try d.say("{s}\t{s}\t{d}\t{d}\t{d}\t{s}\t{d}\t{d}\n", .{
        @tagName(c), label, median(side[0]), median(side[1]), median(side[2]), c.answer(), program.build_us, program.bytes,
    });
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

test "pkgbench source extraction ends at the first marker after the start" {
    const src = "}ab}cd}";
    try std.testing.expectEqualStrings("ab", try section(src, "ab", "}", .before));
    try std.testing.expectEqualStrings("ab}", try section(src, "ab", "}", .through));
    try std.testing.expectError(error.MissingSection, section(src, "cd", "ab", .through));
}
