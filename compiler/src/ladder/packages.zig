//! Small programs over the library and over published crates. The run rung joins them into one package, so
//! that what they share is compiled once: each is a module, and `BLAZE_PROGRAM` names the one that a process runs.
//! The code of `blaze build` builds the package, and rustc builds the same units, called directly.
const std = @import("std");
const commands = @import("../project/commands.zig");
const confined = @import("../project/confined.zig");
const Library = @import("../project/library.zig").Library;
const snapshot = @import("../rust/host/cache.zig").snapshot;
const Where = @import("../project/report.zig").Where;
const paths = @import("../rust/paths.zig");
const rustc = @import("oracle.zig");
const Unit = @import("../rust/package/mod.zig").Unit;
const Plan = @import("../rust/session.zig").Session.Plan;
const Panic = @import("../rust/package/cfg.zig").Panic;
const WorkPool = @import("../fast/work_pool.zig").WorkPool;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const join = std.fs.path.join;

pub const Program = struct {
    name: S,
    /// Its first lines are its dependencies.
    source: S,
    /// `run` returns the status and `main` is a program as a person writes it.
    entry: enum { main, run } = .main,
};

/// The programs of `packages/`.
pub const all = blk: {
    const names = [_]S{ "equivalent", "either", "itoa", "ryu", "memchr", "bitflags", "smallvec", "hashbrown", "indexmap", "once_cell", "aho_corasick", "regex", "base64", "hex", "semver", "sha2", "crc32fast", "regex_syntax", "regex_automata", "bytes", "arrayvec", "fnv", "percent_encoding", "unicode_ident", "rand_core", "serde_json", "async_executor", "tokio", "heck", "itertools", "strsim", "unicode_width", "byteorder", "fastrand", "slab", "scopeguard", "lazy_static", "miniz_oxide", "shlex", "rustc_hash", "foldhash", "tinyvec", "httparse", "nom", "fixedbitset", "unicode_segmentation", "adler2", "form_urlencoded" };
    var out: [names.len]Program = undefined;
    for (&out, names) |*o, name| o.* = .{ .name = name, .source = @embedFile("packages/" ++ name ++ ".rs") };
    break :blk out;
};

/// `starts`: the line of `source` where each program starts.
const Joined = struct { manifest: S, source: S, starts: []const usize };

fn joined(a: A, programs: []const Program) !Joined {
    var wants: std.array_hash_map.String(void) = .empty;
    var modules: std.ArrayList(u8) = .empty;
    var arms: std.ArrayList(u8) = .empty;
    const starts = try a.alloc(usize, programs.len);
    for (programs, starts) |p, *start| {
        start.* = std.mem.countScalar(u8, modules.items, '\n') + 1;
        var rest = p.source;
        while (std.mem.startsWith(u8, rest, "//! ")) {
            const end = std.mem.indexOfScalar(u8, rest, '\n') orelse rest.len;
            try wants.put(a, rest["//! ".len..end], {});
            rest = rest[@min(end + 1, rest.len)..];
        }
        // The name of a crate would hide the crate.
        try modules.print(a, "mod program_{s} {{\n{s}\npub fn start() -> std::process::ExitCode {{ {s} }}\n}}\n", .{ p.name, rest, switch (p.entry) {
            .main => "std::process::Termination::report(main())",
            .run => "std::process::ExitCode::from(run() as u8)",
        } });
        try arms.print(a, "        \"{s}\" => program_{s}::start(),\n", .{ p.name, p.name });
    }
    const front = try std.mem.concat(a, u8, &.{
        "#![feature(termination_trait_lib)]\n",                                                                       @import("../rust/mono/programs.zig").features,
        "fn main() -> std::process::ExitCode {\n    match std::env::var(\"" ++ chosen ++ "\").unwrap().as_str() {\n", arms.items,
        "        name => panic!(\"no program {name}\"),\n    }\n}\n",
    });
    for (starts) |*start| start.* += std.mem.countScalar(u8, front, '\n');
    return .{
        .manifest = try std.mem.concat(a, u8, &.{ "[package]\nname = \"app\"\nversion = \"1.0.0\"\nedition = \"2024\"\n[dependencies]\n", try std.mem.join(a, "\n", wants.keys()), "\n" }),
        .source = try std.mem.concat(a, u8, &.{ front, modules.items }),
        .starts = starts,
    };
}

const chosen = "BLAZE_PROGRAM";

/// Says for each program whether it does what rustc's does, and returns how many do. One that stops the build
/// of all is built alone, for its reasons, and the others are built without it. Where no place in
/// one is named, the set is halved instead.
pub fn run(gpa: A, io: Io, lib: *const Library, oracles: rustc.Oracles, programs: []const Program, panic: Panic, pool: *WorkPool, w: *Io.Writer) !usize {
    if (programs.len == 0) return 0;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var out: Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    const stops = try a.alloc(bool, programs.len);
    @memset(stops, false);
    const why: anyerror = if (together(a, io, lib, oracles, programs, panic, pool, &out.writer, stops)) |found| blk: {
        const n = found orelse break :blk error.NotBuilt;
        try w.writeAll(out.written());
        try w.flush();
        return n;
    } else |err| err;
    if (programs.len == 1) {
        try w.print("{s}run: {s} FAILED {t}\n", .{ out.written(), programs[0].name, why });
        try w.flush();
        return 0;
    }
    var bad: std.ArrayList(Program) = .empty;
    var good: std.ArrayList(Program) = .empty;
    for (programs, stops) |p, stop| try (if (stop) &bad else &good).append(a, p);
    if (bad.items.len == 0 or good.items.len == 0) {
        try w.print("run: {d} programs do not build together ({t}), so each half is built\n", .{ programs.len, why });
        try w.flush();
        const half = programs.len / 2;
        return try run(gpa, io, lib, oracles, programs[0..half], panic, pool, w) + try run(gpa, io, lib, oracles, programs[half..], panic, pool, w);
    }
    var matched = try run(gpa, io, lib, oracles, good.items, panic, pool, w);
    for (bad.items) |p| matched += try run(gpa, io, lib, oracles, &.{p}, panic, pool, w);
    return matched;
}

/// Marks each program that a place is in: in its text, or in a crate that it needs.
fn blame(a: A, plan: Plan, app: S, starts: []const usize, programs: []const Program, places: []const Where, stops: []bool) !void {
    const units = plan.units;
    const reached = try a.alloc(bool, units.len);
    for (programs, starts, 0..) |p, start, i| {
        @memset(reached, false);
        var needs: std.ArrayList(usize) = .empty;
        var lines = std.mem.splitScalar(u8, p.source, '\n');
        while (lines.next()) |line| {
            if (!std.mem.startsWith(u8, line, "//! ")) break;
            const name = std.mem.trimEnd(u8, line["//! ".len .. std.mem.indexOfScalar(u8, line, '=') orelse return error.InvalidDependency], " ");
            // Each version of it, since only one is this program's own but the plan has no names for that.
            for (units, 0..) |u, n| if (std.mem.eql(u8, u.package.name, name)) try needs.append(a, n);
        }
        while (needs.pop()) |n| {
            if (reached[n]) continue;
            reached[n] = true;
            for (units[n].dependencies) |d| try needs.append(a, d.unit);
        }
        const end = if (i + 1 == starts.len) std.math.maxInt(usize) else starts[i + 1];
        for (places) |at| {
            if (paths.below(app, at.file) != null) {
                if (start <= at.line and at.line < end) stops[i] = true;
            } else for (units, reached) |u, yes| {
                if (yes and paths.below(u.package.dir, at.file) != null) stops[i] = true;
            }
        }
    }
}

/// Null after `w` says why the package cannot be built and `stops` the programs that a named place is in.
fn together(a: A, io: Io, lib: *const Library, oracles: rustc.Oracles, programs: []const Program, panic: Panic, pool: *WorkPool, w: *Io.Writer, stops: []bool) !?usize {
    const cwd = Io.Dir.cwd();
    const top = try rustc.scratchDir(a, io);
    defer cwd.deleteTree(io, top) catch |err| std.log.err("remove {s}: {t}", .{ top, err });
    const app = try join(a, &.{ top, "app" });
    try cwd.createDirPath(io, try join(a, &.{ app, "src" }));
    const text = try joined(a, programs);
    try cwd.writeFile(io, .{ .sub_path = try join(a, &.{ app, "Cargo.toml" }), .data = text.manifest });
    try cwd.writeFile(io, .{ .sub_path = try join(a, &.{ app, "src", "main.rs" }), .data = text.source });
    const made = try commands.make(a, io, try commands.userHome(), lib, .{ .dir = app }, pool, w);
    if (made.status != 0) {
        if (made.plan) |plan| try blame(a, plan, app, text.starts, programs, made.stopped, stops);
        return null;
    }
    const t = made.times;
    try w.print("built {d} programs in {d:.2}s: read {d:.2}, check {d:.2} (borrow {d:.2}), lower {d:.2}, native {d:.2}, write {d:.2}\n", .{ programs.len, seconds(t.total()), seconds(t.read), seconds(t.check), seconds(t.borrow), seconds(t.lower), seconds(t.native), seconds(t.write) });
    const theirs = try link(a, made.plan.?, top, app, panic);
    var inputs: std.ArrayList(S) = .empty;
    try inputs.appendSlice(a, &.{ text.manifest, text.source, "" });
    for (made.plan.?.units) |u| if (!std.mem.eql(u8, u.package.dir, app)) try inputs.append(a, try a.dupe(u8, &try snapshot(a, io, u.package.dir)));
    var built = false;
    var matched: usize = 0;
    for (programs) |p| {
        var env: std.process.Environ.Map = .init(a);
        try env.put(chosen, p.name);
        inputs.items[2] = p.name;
        const id = try rustc.digest(a, top, theirs.commands, inputs.items);
        const expected = try oracles.load(a, io, id) orelse blk: {
            if (!built) {
                try cwd.createDir(io, try join(a, &.{ top, "rustc" }), .default_dir);
                for (theirs.commands) |argv| try rustc.build(a, io, argv);
                built = true;
            }
            const said = try confined.capture(a, io, app, theirs.program, &env);
            try oracles.keep(a, io, id, said);
            break :blk said;
        };
        // Silence would match silence, so a program has to say something.
        const silent = p.entry == .main and expected.stdout.len == 0;
        const same = !silent and try rustc.agree(expected, try confined.capture(a, io, app, made.programs[0], &env), w);
        try w.print("run: {s} {s}\n", .{ p.name, if (silent) "says nothing" else if (same) "matches rustc" else "FAILED" });
        matched += @intFromBool(same);
    }
    return matched;
}

fn seconds(ns: u64) f64 {
    return @as(f64, @floatFromInt(ns)) / 1e9;
}

/// How rustc makes the program from the units of our own plan, so that both read the same files with the same cfg.
fn link(a: A, plan: Plan, top: S, app: S, panic: Panic) !struct { commands: []const []const S, program: S } {
    const libs = try a.alloc(?S, plan.units.len);
    @memset(libs, null);
    const path = try join(a, &.{ top, "rustc" });
    var argvs: std.ArrayList([]const S) = .empty;
    var last: ?S = null;
    for (plan.units, 0..) |given, i| {
        // Build scripts ran confined before, and only their stored output is used.
        if (given.host or given.target.kind == .build) continue;
        const u = if (given.build_script) |script| try (plan.scripts[script] orelse return error.MissingBuildScriptOutput).apply(a, given) else given;
        const program = u.target.kind == .bin;
        const out = try join(a, &.{ path, if (program) "app" else try std.fmt.allocPrint(a, "lib{s}-{d}.rlib", .{ u.crate_name, i }) });
        var args: std.ArrayList(S) = .empty;
        try args.appendSlice(a, &.{ "--cap-lints=allow", if (program) "--crate-type=bin" else "--crate-type=rlib", "--crate-name", u.crate_name, "--edition", @tagName(u.edition)["rust".len..], u.root, "-o", out, "-L", path });
        try args.append(a, try std.fmt.allocPrint(a, "--remap-path-prefix={s}/=", .{app}));
        // Two versions of one crate need different symbols.
        try args.append(a, try std.fmt.allocPrint(a, "-Cmetadata={d}", .{i}));
        for (u.cfgs) |cfg| try args.appendSlice(a, &.{ "--cfg", cfg });
        for (u.features) |feature| try args.appendSlice(a, &.{ "--cfg", try std.fmt.allocPrint(a, "feature=\"{s}\"", .{feature}) });
        for (u.dependencies) |dep| {
            // rustc would run a macro unconfined.
            const lib = libs[dep.unit] orelse return error.GapOracleMacro;
            try args.appendSlice(a, &.{ "--extern", try std.fmt.allocPrint(a, "{s}={s}", .{ dep.extern_name, lib }) });
        }
        try argvs.append(a, try rustc.command(a, panic, args.items, u.env));
        if (program) last = out else libs[i] = out;
    }
    return .{ .commands = argvs.items, .program = last orelse return error.NoTargets };
}

test "rust.ladder joined programs are modules, and what one needs the package needs once" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const text = try joined(arena.allocator(), &.{
        .{ .name = "x", .source = "//! a = \"=1.0.0\"\n//! b = \"=2.0.0\"\nfn main() {}\n//! c" },
        .{ .name = "y", .source = "//! b = \"=2.0.0\"\nfn run() -> i32 { 3 }", .entry = .run },
    });
    try std.testing.expect(std.mem.endsWith(u8, text.manifest, "[dependencies]\na = \"=1.0.0\"\nb = \"=2.0.0\"\n"));
    for ([_]S{ "\"x\" => program_x::start(),", "mod program_x {\nfn main() {}\n//! c\n", "from(run() as u8)" }) |part|
        try std.testing.expect(std.mem.indexOf(u8, text.source, part) != null);
    for (text.starts, [_]S{ "mod program_x {", "mod program_y {" }) |start, want| {
        var lines = std.mem.splitScalar(u8, text.source, '\n');
        for (1..start) |_| _ = lines.next();
        try std.testing.expectEqualStrings(want, lines.next().?);
    }
}
