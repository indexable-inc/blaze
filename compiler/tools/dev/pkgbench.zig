const std = @import("std");
const r = @import("run.zig");
const Dev = r.Dev;
const S = []const u8;

pub const usage =
    \\dev pkgbench [--strict|--inspect] PKG [BLOOD BLAZE [NAME]]   inventory Blood's pkg/ or compare isolated kernels on Apple Silicon
    \\dev pkgbench --ours BLAZE [NAME]   build and run only the Blaze side and check each answer. Needs no Blood.
    \\  --strict requires fewer median cycles on every selected fixture and full coverage when NAME is absent.
    \\  --inspect requires NAME. Keep both binaries and staged sources, print paths and Blaze/Blood ratios.
    \\  Inventory verifies source extraction only. See compiler/tools/dev/bench/README.md for reproduction.
    \\  Local pkg directory and trusted compiler paths. No downloads. BLAZE_PACKAGES overrides this checkout's packages/.
    \\  Blood --release --opt 3 --lto full, Blaze --opt speed. One build per side.
    \\  Wall microseconds include compiler launch and linking, exclude fixture setup. Caches uncontrolled.
    \\  exe_bytes is the full executable size on disk. Build time and size do not affect --strict.
    \\  Six timed processes per side after warmup, mirrored order. Medians include sandbox launch. Check every answer.
    \\  ANSI, bitmap, hex RGBA, Huffman reversal, XXH32, Vec3 cross, varint length, GCRA, ASCII word,
    \\  Snappy checksum mask, UTC conversion, private-use glyphs, Arrow validity, alignment and CRC-32.
    \\  Also CBOR binary16, Git ref names, QUIC widths, shader line counts and bare TOML keys.
    \\
;

pub const Package = enum {
    ansi,
    arrow,
    binfmt,
    xz,
    bitmap,
    color,
    image,
    lz4,
    math,
    proto,
    time,
    ratelimit,
    regex,
    snappy,
    vt,
    cbor,
    git,
    quic,
    shader,
    toml,

    /// The form of the package that the body comes from, while our `project.bl` still lists it under `older`.
    fn older(pkg: Package) ?S {
        return switch (pkg) {
            .ansi, .arrow, .color, .git, .lz4, .math, .proto, .quic, .ratelimit, .time, .xz => "2024",
            .binfmt, .bitmap, .cbor, .image, .regex, .shader, .snappy, .toml, .vt => null,
        };
    }

    pub fn answer(pkg: Package) S {
        return switch (pkg) {
            .ansi => "2102000000",
            .arrow => "811650000",
            .binfmt => "2336353157120",
            .xz => "4108852373500000",
            .bitmap => "2457650000",
            .color => "9515870008000000",
            .image => "140929676869632",
            .lz4 => "3997987513000000",
            .math => "238751353382153728",
            .proto => "331878421",
            .time => "19739056139210",
            .ratelimit => "6500031 90852601217",
            .regex => "2874146816",
            .snappy => "144114824580694016",
            .vt => "4410305310912",
            .cbor => "34894928605609984",
            .git => "10750000",
            .quic => "3510000000",
            .shader => "19000000",
            .toml => "42500000",
        };
    }
};

pub fn run(d: *Dev, argv: []const S) !r.Exit {
    const strict = argv.len != 0 and r.eql(argv[0], "--strict");
    const inspect = argv.len != 0 and r.eql(argv[0], "--inspect");
    if (argv.len != 0 and r.eql(argv[0], "--ours")) return ours(d, argv[1..]);
    const args = argv[@intFromBool(strict or inspect)..];
    if (inspect and args.len != 4) return error.Usage;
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
    const crates = try packages(d);
    var ready: usize = 0;
    for (r.sorted(names.items)) |name| {
        const candidate = std.meta.stringToEnum(Package, name);
        if (args.len == 1) {
            if (candidate) |c| checkSources(d, c, crates) catch |err| {
                try d.note("{s}: cannot stage fixture from {s}\n", .{ name, crates });
                return err;
            };
        }
        const paired = candidate != null;
        ready += @intFromBool(paired);
        if (args.len == 1) try d.say("{s}\t{s}\n", .{ name, if (paired) "fixture" else "unmeasured" });
    }
    if (args.len == 1) {
        try d.say("{d} packages, {d} with a fixture\n", .{ names.items.len, ready });
        return .ok;
    }
    try d.note("{d} packages, {d} with a fixture. Blood --release --opt 3 --lto full, Blaze --opt speed\n", .{ names.items.len, ready });
    if (@import("builtin").os.tag != .macos or @import("builtin").cpu.arch != .aarch64) return error.RequiresAppleSilicon;
    const blood = try d.real(args[1]);
    const blaze = try d.real(args[2]);
    try d.say("package\tside\tcycles\tinstructions\tpeak_bytes\tanswer\tbuild_us_once\texe_bytes\tcycle_samples\n", .{});
    const selected = if (args.len == 4) args[3] else null;
    var results: Results = .{};
    for (std.enums.values(Package)) |c| {
        if (selected) |name| if (!r.eql(name, @tagName(c))) continue;
        const won = compare(d, c, pkg, crates, blood, blaze, inspect) catch |err| switch (err) {
            error.StepFailed, error.WrongAnswer, error.MissingSection, error.MissingTimeModule, error.InvalidCounter, error.MissingCounter, error.FileNotFound => {
                try d.note("{s} failed: {t}\n", .{ @tagName(c), err });
                results.failed += 1;
                continue;
            },
            else => return err,
        };
        results.wins += @intFromBool(won);
        results.ran += 1;
    }
    if (results.ran == 0 and results.failed == 0) return error.NoFixture;
    results.missing = if (selected != null) 0 else names.items.len - ready;
    try d.note("Blaze used fewer median cycles on {d}/{d} verified workloads, {d} failed, {d} selected packages without fixtures\n", .{ results.wins, results.ran, results.failed, results.missing });
    return results.verdict(strict);
}

fn packages(d: *Dev) !S {
    return if (d.env.get("BLAZE_PACKAGES")) |path| d.real(path) else d.path(&.{ d.root, "packages" });
}

/// The Blaze half alone, so that a driver that no longer builds or answers is found without Blood.
fn ours(d: *Dev, args: []const S) !r.Exit {
    if (args.len != 1 and args.len != 2) return error.Usage;
    const blaze = try d.real(args[0]);
    const crates = try packages(d);
    var ran: usize = 0;
    var failed: usize = 0;
    for (std.enums.values(Package)) |c| {
        if (args.len == 2 and !r.eql(args[1], @tagName(c))) continue;
        ran += 1;
        const work = try d.scratch();
        defer d.discard(work);
        const answer = answerOf(d, c, work, crates, blaze) catch |err| {
            try d.note("{s} failed: {t}\n", .{ @tagName(c), err });
            failed += 1;
            continue;
        };
        const right = r.eql(answer, c.answer());
        failed += @intFromBool(!right);
        try d.say("{s}\t{s}\t{s}\n", .{ @tagName(c), if (right) "ok" else "wrong", answer });
    }
    if (ran == 0) return error.NoFixture;
    return if (failed == 0) .ok else .fail;
}

fn answerOf(d: *Dev, c: Package, work: S, crates: S, blaze: S) !S {
    const program = try buildBlaze(d, c, work, try fixturePath(d, c), crates, blaze);
    return d.text(.{ .cwd = work, .argv = &.{program.exe} });
}

const Results = struct {
    ran: usize = 0,
    wins: usize = 0,
    missing: usize = 0,
    failed: usize = 0,

    fn verdict(self: Results, strict: bool) r.Exit {
        if (self.failed != 0 or self.ran == 0) return .fail;
        return if (strict and (self.wins != self.ran or self.missing != 0)) .fail else .ok;
    }
};

pub const profile = "(version 1)(deny default)(allow file-read* process* sysctl-read mach-lookup)";

fn section(source: S, first: S, last: S, include: enum { through, before }) !S {
    const start = std.mem.find(u8, source, first) orelse return error.MissingSection;
    const end = std.mem.findPos(u8, source, start, last) orelse return error.MissingSection;
    return source[start..if (include == .through) end + last.len else end];
}

pub fn fixturePath(d: *Dev, c: Package) !S {
    return d.path(&.{ d.compiler, "tools", "dev", "bench", @tagName(c) });
}

// Catch package moves and stale extraction markers during inventory, without either compiler.
fn checkSources(d: *Dev, c: Package, crates: S) !void {
    const work = try d.scratch();
    defer d.discard(work);
    const fixture = try fixturePath(d, c);
    _ = try d.read(try d.fmt("{s}.blood", .{fixture}));
    _ = try prepareBlaze(d, c, work, fixture, crates);
}

fn compare(d: *Dev, c: Package, pkg: S, crates: S, blood: S, blaze: S, inspect: bool) !bool {
    const work = try d.scratch();
    defer if (!inspect) d.discard(work);
    if (inspect) try d.note("Retained {s} sources and binaries in {s}\n", .{ @tagName(c), work });
    const fixture = try fixturePath(d, c);
    const a = try buildBlood(d, c, work, fixture, pkg, blood);
    const b = try buildBlaze(d, c, work, fixture, crates, blaze);
    const won = try measure(d, c, work, .{ a, b });
    if (inspect) try d.note("otool -tvV '{s}' '{s}'\n", .{ a.exe, b.exe });
    return won;
}

pub const Program = struct { exe: S, build_us: i64, bytes: u64 };

fn compile(d: *Dev, exe: S, step: r.Step) !Program {
    const start = std.Io.Clock.awake.now(d.io);
    try d.run(step);
    const elapsed = start.durationTo(std.Io.Clock.awake.now(d.io));
    const stat = try std.Io.Dir.cwd().statFile(d.io, exe, .{});
    return .{ .exe = exe, .build_us = elapsed.toMicroseconds(), .bytes = stat.size };
}

// Keep the source namespace and the original body without pulling in the package's
// filesystem, GPU or native transport dependencies.
fn bloodKernel(d: *Dev, pkg: S, deps: S, c: Package, namespace: S, file: S, start: S) !void {
    const dir = try d.makeDir(try d.path(&.{ deps, @tagName(c) }));
    const library = try d.read(try d.path(&.{ pkg, file }));
    const body = try section(library, start, "\n}\n", .through);
    const defs: S = if (c == .quic) blk: {
        const types = try d.read(try d.path(&.{ pkg, "quic/types.blood" }));
        break :blk try std.mem.concat(d.a, u8, &.{
            try section(types, "pub const MAX_VARINT:", "\n", .through),
            try section(types, "@derive(Eq, Show)\npub enum Error", "\n}\n", .through),
        });
    } else "";
    try d.write(try d.path(&.{ dir, "package.blood" }), try d.fmt("Package {{ name: \"{s}\", src: \".\" }}\n", .{@tagName(c)}));
    try d.write(try d.path(&.{ dir, "kernel.blood" }), try d.fmt("namespace {s}\n{s}{s}", .{ namespace, defs, body }));
}

pub fn buildBlood(d: *Dev, c: Package, work: S, fixture: S, pkg: S, blood: S) !Program {
    const exe = try d.path(&.{ work, "blood-run" });
    const app = try d.makeDir(try d.path(&.{ work, "app", "src" }));
    const deps = try d.makeDir(try d.path(&.{ work, "pkg" }));
    if (c == .git) {
        try bloodKernel(d, pkg, deps, c, "git.refs", "git/refs.blood", "pub fn is_safe_ref_name(");
    } else if (c == .shader) {
        try bloodKernel(d, pkg, deps, c, "shader", "shader/shader.blood", "pub fn line_count(");
    } else if (c == .quic) {
        try bloodKernel(d, pkg, deps, c, "quic", "quic/varint.blood", "@inline pub fn varint_len(");
    } else if (c == .arrow) {
        const arrow = try d.makeDir(try d.path(&.{ deps, "arrow" }));
        const bits = try d.read(try d.path(&.{ pkg, "arrow", "bitmap.blood" }));
        const get = try section(bits, "@inline(always)\npub fn get_bit(", "\n}\n", .through);
        try d.write(try d.path(&.{ arrow, "package.blood" }), "Package { name: \"arrow\", src: \".\" }\n");
        try d.write(try d.path(&.{ arrow, "bitmap.blood" }), try std.mem.concat(d.a, u8, &.{ "namespace arrow\n", get }));
    } else if (c == .vt) {
        // The full terminal depends on a newer zstd interface than Blood 0.0.19.
        // Extract both sides' predicates verbatim from their package sources.
        const vt = try d.makeDir(try d.path(&.{ deps, "vt" }));
        const glyph = try d.read(try d.path(&.{ pkg, "vt", "protocol", "glyph.blood" }));
        const predicate = try section(glyph, "pub fn glyph_is_pua(", "\n}\n", .through);
        try d.write(try d.path(&.{ vt, "package.blood" }), "Package { name: \"vt\", src: \".\" }\n");
        try d.write(try d.path(&.{ vt, "glyph.blood" }), try std.mem.concat(d.a, u8, &.{ "namespace vt\n", predicate }));
    } else {
        try d.run(.{ .argv = &.{ "/bin/cp", "-R", try d.path(&.{ pkg, @tagName(c) }), deps } });
    }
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
    const main = try prepareBlaze(d, c, work, fixture, crates);
    return compile(d, exe, .{ .cwd = work, .argv = &.{ blaze, "build", main, "--opt", "speed", "-o", exe }, .log = try d.path(&.{ work, "blaze.log" }), .tail = 1200 });
}

pub fn prepareBlaze(d: *Dev, c: Package, work: S, fixture: S, crates: S) !S {
    const source = try d.read(try d.fmt("{s}.bl", .{fixture}));
    const src = try d.path(&.{ work, "src" });
    try std.Io.Dir.cwd().createDirPath(d.io, src);
    try d.write(try d.path(&.{ src, "main.bl" }), try blazeSource(d, c, src, crates, source));
    const older = if (c.older()) |form| try d.fmt("older: (\"{s}\": [\"bench\"]),\n", .{form}) else "";
    try d.write(try d.path(&.{ work, "project.bl" }), try d.fmt("name: \"bench\",\n{s}", .{older}));
    return work;
}

// Omit crate-root attributes (including no_std) and tests from standalone drivers.
fn standalone(d: *Dev, crates: S, file: S) !S {
    return section(try d.read(try d.path(&.{ crates, file })), "use core::fmt;", "#[cfg(test)]", .before);
}

fn withFunction(d: *Dev, crates: S, file: S, start: S, driver: S) !S {
    const library = try d.read(try d.path(&.{ crates, file }));
    return std.mem.concat(d.a, u8, &.{ try section(library, start, "\n}\n", .through), driver });
}

fn blazeSource(d: *Dev, c: Package, work: S, crates: S, source: S) !S {
    switch (c) {
        .time => {
            const time = try standalone(d, crates, "time/src/lib.bl");
            const req = "pub mod req;";
            const start = std.mem.find(u8, time, req) orelse return error.MissingTimeModule;
            return std.mem.concat(d.a, u8, &.{ time[0..start], time[start + req.len ..], "\n", source });
        },
        .proto => {
            const int = try d.read(try d.path(&.{ crates, "int/src/lib.bl" }));
            const widen = try d.read(try d.path(&.{ crates, "int/src/widen.bl" }));
            const leb = try d.read(try d.path(&.{ crates, "leb128/src/lib.bl" }));
            return std.mem.concat(d.a, u8, &.{
                "use core::marker::PhantomData;\n",
                try section(int, "pub struct Cast<", ";\n", .through),
                try section(widen, "impl Cast<u32, usize> {", "\n}\n", .through),
                try section(leb, "#[inline]\n#[must_use]\npub const fn len_u64(", "\n}\n", .through),
                source,
            });
        },
        .ansi => {
            const ansi = try d.read(try d.path(&.{ crates, "terminal/src/ansi.bl" }));
            const scanner = try section(ansi, "#[derive(Clone, Copy, PartialEq, Eq)]\npub enum EscapeMode", "/// Return `true` if `input` contains any ANSI", .before);
            return std.mem.concat(d.a, u8, &.{ scanner, source });
        },
        .math => {
            const vec = try d.read(try d.path(&.{ crates, "gpu/src/vec.bl" }));
            const cross = try section(vec, "impl Vec3 {\n    /// Cross product", "\n    }\n", .through);
            return std.mem.concat(d.a, u8, &.{ source, cross, "}\n" });
        },
        .color => {
            const hex = try d.read(try d.path(&.{ crates, "hex/src/lib.bl" }));
            const term = try d.read(try d.path(&.{ crates, "term-api/src/lib.bl" }));
            return std.mem.concat(d.a, u8, &.{
                "mod blaze_hex {\nuse core::fmt;\n",
                try section(hex, "#[inline]\n#[must_use]\npub const fn nibble(", "type V16 =", .before),
                try section(hex, "const fn decode_with(", "/// The `N` bytes `text` writes in lowercase", .before),
                "}\n",
                try section(term, "pub fn parse_hex_color(", "\n}\n", .through),
                source,
            });
        },
        .cbor => return withFunction(d, crates, "cbor/src/write.bl", "pub(crate) fn from_half(", source),
        .toml => return withFunction(d, crates, "toml/src/write.bl", "fn bare_key(", source),
        .shader => return withFunction(d, crates, "fmt/src/utils.bl", "pub(crate) fn count_newlines(", source),
        .git => {
            const git = try d.read(try d.path(&.{ crates, "git/src/lib.bl" }));
            const refs = try d.read(try d.path(&.{ crates, "git/src/refs.bl" }));
            return std.mem.concat(d.a, u8, &.{
                try section(git, "pub(crate) const MAX_PATH_BYTES:", "\n\n", .through),
                try section(git, "pub(crate) fn valid_git_component(", "/// Resolve relative components", .before),
                try section(refs, "pub fn ref_name_safe(", "\n}\n", .through),
                source,
            });
        },
        .quic => {
            const vi = try d.read(try d.path(&.{ crates, "quic/src/varint.bl" }));
            return std.mem.concat(d.a, u8, &.{ try section(vi, "use core::fmt;", "    /// Encode into", .before), "}\n", source });
        },
        .arrow => return withFunction(d, crates, "arrow-ipc/src/read.bl", "fn bitmap(", source),
        .binfmt => {
            const mem = try d.read(try d.path(&.{ crates, "mem/src/align.bl" }));
            return std.mem.concat(d.a, u8, &.{
                try section(mem, "#[inline(always)]\npub const fn align_up_u64(", "\n}\n", .through),
                try section(mem, "#[inline(always)]\npub const fn checked_align_up_u64(", "\n}\n", .through),
                source,
            });
        },
        .xz => {
            const lib = try d.read(try d.path(&.{ crates, "deflate/src/checksum.bl" }));
            const start = std.mem.find(u8, lib, "const TABLES:") orelse return error.MissingSection;
            return std.mem.concat(d.a, u8, &.{ lib[start..], "\n", source });
        },
        .image => return withFunction(d, crates, "deflate/src/tables.bl", "pub(crate) const fn reverse(", source),
        .regex => return withFunction(d, crates, "regex/src/nfa.bl", "#[inline]\nfn is_word_byte(", source),
        .snappy => return withFunction(d, crates, "snappy/src/lib.bl", "#[inline]\n#[must_use]\npub const fn mask_crc32c(", source),
        .vt => return withFunction(d, crates, "vt/src/kitty/glyph/glossary.bl", "pub fn is_private_use(", source),
        .lz4 => {
            const digest = try d.read(try d.path(&.{ crates, "digest/src/lib.bl" }));
            const xxh = try section(digest, "const XXH32_P1:", "pub use blaze_zstd::xxh64", .before);
            return std.mem.concat(d.a, u8, &.{ xxh, source });
        },
        .bitmap => {
            try d.copy(try d.path(&.{ crates, "own/src/bit_col.bl" }), try d.path(&.{ work, "bit_col.bl" }));
            return source;
        },
        .ratelimit => {
            try d.write(try d.path(&.{ work, "rate.bl" }), try standalone(d, crates, "rate/src/lib.bl"));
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
    for (&stats, labels, programs) |*side, label, program| {
        try d.say("{s}\t{s}", .{ @tagName(c), label });
        for (side.*) |values| {
            const twice = twiceMedian(values);
            try d.say("\t{d}{s}", .{ twice / 2, if (twice % 2 == 0) "" else ".5" });
        }
        try d.say("\t{s}\t{d}\t{d}\t", .{ c.answer(), program.build_us, program.bytes });
        for (side[0], 0..) |sample, i| try d.say("{s}{d}", .{ if (i == 0) "" else ",", sample });
        try d.say("\n", .{});
    }
    const cycles = [2]u65{ twiceMedian(stats[0][0]), twiceMedian(stats[1][0]) };
    try d.note("{s} Blaze/Blood cycles {d:.2}x, instructions {d:.2}x\n", .{
        @tagName(c), ratio(cycles[1], cycles[0]), ratio(twiceMedian(stats[1][1]), twiceMedian(stats[0][1])),
    });
    return cycles[1] < cycles[0];
}

fn ratio(blaze: u65, blood: u65) f64 {
    return @as(f64, @floatFromInt(blaze)) / @as(f64, @floatFromInt(blood));
}

// A half cycle matters to strict comparisons. Widen before summing the middle pair.
pub fn twiceMedian(values: [6]u64) u65 {
    var sorted = values;
    std.mem.sort(u64, &sorted, {}, std.sort.asc(u64));
    return @as(u65, sorted[2]) + sorted[3];
}

pub fn counter(log: S, label: S) !u64 {
    var lines = r.lines(log);
    var found: ?u64 = null;
    while (lines.next()) |line| {
        const text = std.mem.trim(u8, line, " \t\r");
        if (!std.mem.endsWith(u8, text, label)) continue;
        const prefix = text[0 .. text.len - label.len];
        const digits = std.mem.trimEnd(u8, prefix, " \t");
        if (digits.len == prefix.len or found != null) return error.InvalidCounter;
        const value = std.fmt.parseInt(u64, digits, 10) catch return error.InvalidCounter;
        if (value == 0) return error.InvalidCounter;
        found = value;
    }
    return found orelse error.MissingCounter;
}

test "pkgbench requires a unique nonzero counter and exact median" {
    try std.testing.expectEqual(20, try counter("  20  cycles elapsed\n", "cycles elapsed"));
    try std.testing.expectError(error.MissingCounter, counter("12 cycles elapsed other", "cycles elapsed"));
    try std.testing.expectError(error.InvalidCounter, counter("0 cycles elapsed", "cycles elapsed"));
    try std.testing.expectError(error.InvalidCounter, counter("4 cycles elapsed\n2 cycles elapsed", "cycles elapsed"));
    try std.testing.expectEqual(9, twiceMedian(.{ 12, 5, 0, 3, 4, 100 }));
    try std.testing.expectEqual(2 * std.math.maxInt(u64), twiceMedian(@splat(std.math.maxInt(u64))));
}

test "pkgbench strict requires complete coverage and wins, every mode requires verification" {
    const complete = Results{ .ran = 2, .wins = 2 };
    const tie = Results{ .ran = 2, .wins = 1 };
    const partial = Results{ .ran = 2, .wins = 2, .missing = 1 };
    const broken = Results{ .ran = 2, .wins = 2, .failed = 1 };
    try std.testing.expectEqual(r.Exit.ok, complete.verdict(true));
    try std.testing.expectEqual(r.Exit.fail, tie.verdict(true));
    try std.testing.expectEqual(r.Exit.ok, partial.verdict(false));
    try std.testing.expectEqual(r.Exit.fail, partial.verdict(true));
    try std.testing.expectEqual(r.Exit.fail, broken.verdict(false));
    try std.testing.expectEqual(r.Exit.fail, broken.verdict(true));
}

test "pkgbench source extraction ends at the first marker after the start" {
    const src = "}ab}cd}";
    try std.testing.expectEqualStrings("ab", try section(src, "ab", "}", .before));
    try std.testing.expectEqualStrings("ab}", try section(src, "ab", "}", .through));
    try std.testing.expectError(error.MissingSection, section(src, "cd", "ab", .through));
}

fn checkAnswer(c: Package, sum: u64) !void {
    try std.testing.expectEqual(sum, try std.fmt.parseInt(u64, c.answer(), 10));
}

test "pkgbench answers from one input period and published XXH32 vectors" {
    var images: u64 = 0;
    var masks: u64 = 0;
    for (0..65536) |i| {
        const bits: u16 = @intCast(i / 16);
        const skip: u4 = @intCast(15 - i % 16);
        images += @as(u64, @bitReverse(bits) >> skip) * (bits + 1);
        const word: u32 = @intCast(i);
        masks += (std.math.rotl(u32, word * 65537, 17) +% 0xa282ead8) ^ word;
    }
    try checkAnswer(.image, images * 256);
    try checkAnswer(.snappy, masks * 1024);
    try checkAnswer(.lz4, (0x02cc5d05 + 0x550d7456 + 0x32d153ff + 0x63a14d5f) * 1000000);

    var ascii: u64 = 0;
    for ("0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ_abcdefghijklmnopqrstuvwxyz") |c| ascii += c;
    try checkAnswer(.regex, ascii * 524288);

    var private: u64 = 0;
    for (0xe000..0xf900) |cp| private += cp;
    for (0xf0000..0xffffe) |cp| private += cp;
    for (0x100000..0x10fffe) |cp| private += cp;
    try checkAnswer(.vt, private * 32);
}

test "pkgbench alignment, Arrow validity and CRC-32 reference answers" {
    var aligned: u64 = 0;
    for (0..65536) |i| {
        const a = @as(u64, 1) << @intCast(i % 16);
        aligned += (i + a - 1) / a * a;
    }
    try checkAnswer(.binfmt, aligned * 1024);

    var weighted: u64 = 0;
    for (121..129) |rows| {
        for (0..rows) |row| {
            const byte = "Blaze:Arrow mask"[row / 8];
            if (byte & (@as(u8, 1) << @intCast(row % 8)) != 0) weighted += row + 1;
        }
    }
    try checkAnswer(.arrow, weighted * 25000);
    try checkAnswer(.xz, (0xe8b7be43 + 0x352441c2 + 0xcbf43926) * 500000);
}

test "pkgbench binary16 and weighted format answers" {
    // Binary16 fits exactly in the high half of binary64. The two libraries
    // differ on NaN payloads, outside this fixture.
    var high: u64 = 0;
    for (0..65536) |bits| {
        const half: f16 = @bitCast(@as(u16, @intCast(bits)));
        if (std.math.isNan(half)) continue;
        const wide: f64 = half;
        high += @as(u64, @bitCast(wide)) >> 32;
    }
    try checkAnswer(.cbor, high * 256);
    try checkAnswer(.git, 0b00101011 * 250000);
    try checkAnswer(.toml, 0b01010101 * 500000);
    try checkAnswer(.shader, (0 + 2 * 1 + 4 * 3 + 8 * 3) * 500000);
    try checkAnswer(.quic, (3 * 1 + 12 * 2 + 48 * 4 + 192 * 8) * 2000000);
}
