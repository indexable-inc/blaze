//! Small programs over the library and over published crates. The run rung joins them into one package, so
//! that what they share is compiled once: each is a module, and `BLAZE_PROGRAM` names the one that a process runs.
//! The code of `blaze build` builds the package, and rustc builds the same units, called directly.
const std = @import("std");
const commands = @import("../project/commands.zig");
pub const confined = @import("../project/confined.zig");
const Library = @import("../project/library.zig").Library;
const snapshot = @import("../rust/host/cache.zig").snapshot;
const Where = @import("../project/report.zig").Where;
const paths = @import("../rust/paths.zig");
pub const rustc = @import("../rust/rustc.zig");
const Unit = @import("../rust/package/mod.zig").Unit;
const Plan = @import("../rust/session.zig").Plan;
const Panic = @import("../rust/package/cfg.zig").Panic;
const WorkPool = @import("../fast/work_pool.zig").WorkPool;
const WorkerCtx = @import("../fast/work_pool.zig").WorkerCtx;
const now = @import("../accel/platform.zig").now;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const join = std.fs.path.join;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;
const process = std.process;
const testing = std.testing;

pub const Program = struct {
    name: S,
    /// Its first lines are its dependencies.
    source: S,
    /// `run` returns the status and `main` is a program as a person writes it.
    entry: enum { main, run } = .main,
};

/// The programs of `packages/`, by name. They run confined, so what a file says there needs no check.
pub fn all(a: A, io: Io, mono: S) ![]const Program {
    const path = try join(a, &.{ mono, "..", "..", "ladder", "packages" });
    var dir = try Io.Dir.cwd().openDir(io, path, .{ .iterate = true });
    defer dir.close(io);
    var out: ArrayList(Program) = .empty;
    var files = dir.iterate();
    while (try files.next(io)) |f| {
        if (!mem.endsWith(u8, f.name, ".rs")) return error.UnexpectedFile;
        try out.append(a, .{
            .name = try a.dupe(u8, f.name[0 .. f.name.len - ".rs".len]),
            .source = try dir.readFileAlloc(io, f.name, a, .limited(1 << 20)),
        });
    }
    mem.sort(Program, out.items, {}, struct {
        fn before(_: void, x: Program, y: Program) bool {
            return mem.lessThan(u8, x.name, y.name);
        }
    }.before);
    return out.items;
}

/// `modules`: the text of `src/program_NAME.rs` for each program.
const Joined = struct { manifest: S, main: S, modules: []const S };

fn joined(a: A, programs: []const Program) !Joined {
    var wants: std.array_hash_map.String(void) = .empty;
    var names: ArrayList(u8) = .empty;
    var arms: ArrayList(u8) = .empty;
    const modules = try a.alloc(S, programs.len);
    for (programs, modules) |p, *text| {
        var lines = dependencies(p);
        while (lines.next()) |line| try wants.put(a, line, {});
        // The name of a crate would hide the crate. The program comes first, so its lines stay where they are.
        text.* = try fmt.allocPrint(a, "{s}\npub fn start() -> std::process::ExitCode {{ {s} }}\n", .{
            p.source,
            switch (p.entry) {
                .main => "std::process::Termination::report(main())",
                .run => "std::process::ExitCode::from(run() as u8)",
            },
        });
        try names.print(a, "mod program_{s};\n", .{p.name});
        try arms.print(a, "        \"{s}\" => program_{s}::start(),\n", .{ p.name, p.name });
    }
    return .{
        .manifest = try mem.concat(
            a,
            u8,
            &.{
                "[package]\nname = \"app\"\nversion = \"1.0.0\"\nedition = \"2024\"\n[dependencies]\n",
                try mem.join(a, "\n", wants.keys()),
                "\n",
            },
        ),
        .main = try mem.concat(
            a,
            u8,
            &.{
                head,
                names.items,
                "fn main() -> std::process::ExitCode {\n    match std::env::var(\"" ++
                    chosen ++
                    "\").unwrap().as_str() {\n",
                arms.items,
                "        name => panic!(\"no program {name}\"),\n    }\n}\n",
            },
        ),
        .modules = modules,
    };
}

const head = "#![feature(termination_trait_lib)]\n" ++ @import("../rust/mono/programs.zig").features;

/// The lines `NAME = VERSION` of its manifest.
fn dependencies(p: Program) Dependencies {
    return .{ .lines = mem.splitScalar(u8, p.source, '\n') };
}

/// The name in such a line.
fn dependency(line: S) !S {
    return mem.trimEnd(u8, line[0 .. mem.indexOfScalar(u8, line, '=') orelse return error.InvalidDependency], " ");
}

const Dependencies = struct {
    lines: mem.SplitIterator(u8, .scalar),

    fn next(d: *Dependencies) ?S {
        const line = d.lines.next() orelse return null;
        return if (mem.startsWith(u8, line, "//! ")) line["//! ".len..] else null;
    }
};

const chosen = "BLAZE_PROGRAM";
const temporary = "TMPDIR";

/// Says for each program whether it does what rustc's does, and returns how many do. One that did not build
/// in the last run is built alone, so that the others are not built twice. `steady` becomes false when a second build
/// of what builds gives other bytes; null asks for no second build. That takes two minutes, most of them for the
/// library, so a program that is alone among others has none: the next run builds it with the rest.
pub fn run(
    gpa: A,
    io: Io,
    lib: *Library,
    oracles: rustc.Oracles,
    programs: []const Program,
    panic: Panic,
    pool: *WorkPool,
    steady: ?*bool,
    w: *Io.Writer,
) !usize {
    var fine: ArrayList(Program) = .empty;
    defer fine.deinit(gpa);
    var matched: usize = 0;
    for (programs) |p| {
        if (!try oracles.marked(io, p.name)) {
            try fine.append(gpa, p);
        } else {
            matched += try group(gpa, io, lib, oracles, &.{p}, panic, pool, if (programs.len == 1) steady else null, w);
        }
    }
    var arena = heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    // The first has nearly all, so only it is built twice.
    for (try batches(arena.allocator(), fine.items), 0..) |batch, i| {
        matched += try group(gpa, io, lib, oracles, batch, panic, pool, if (i == 0) steady else null, w);
    }
    return matched;
}

/// A manifest has one line for each crate, so programs that write it differently are in two packages. Each goes in the
/// first package that has room for it.
fn batches(a: A, programs: []const Program) ![]const []const Program {
    const Batch = struct { lines: std.array_hash_map.String(S) = .empty, programs: ArrayList(Program) = .empty };
    var out: ArrayList(Batch) = .empty;
    for (programs) |p| {
        const batch = for (out.items) |*b| {
            var lines = dependencies(p);
            while (lines.next()) |line| {
                if (b.lines.get(try dependency(line))) |other| if (!mem.eql(u8, line, other)) break;
            } else break b;
        } else blk: {
            try out.append(a, .{});
            break :blk &out.items[out.items.len - 1];
        };
        try batch.programs.append(a, p);
        var lines = dependencies(p);
        while (lines.next()) |line| try batch.lines.put(a, try dependency(line), line);
    }
    const found = try a.alloc([]const Program, out.items.len);
    for (found, out.items) |*to, b| to.* = b.programs.items;
    return found;
}

/// One that stops the build of all is built alone, for its reasons, and the others are built without it.
/// Where no place in one is named, the set is halved instead.
fn group(
    gpa: A,
    io: Io,
    lib: *Library,
    oracles: rustc.Oracles,
    programs: []const Program,
    panic: Panic,
    pool: *WorkPool,
    steady: ?*bool,
    w: *Io.Writer,
) !usize {
    if (programs.len == 0) return 0;
    var arena = heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var out: Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    const stops = try a.alloc(bool, programs.len);
    @memset(stops, false);
    const why: anyerror = if (together(
        a,
        io,
        lib,
        oracles,
        programs,
        panic,
        pool,
        steady,
        &out.writer,
        stops,
    )) |found| blk: {
        const n = found orelse break :blk error.NotBuilt;
        try w.writeAll(out.written());
        try w.flush();
        if (programs.len == 1) try oracles.mark(io, programs[0].name, false);
        return n;
    } else |err| err;
    if (programs.len == 1) {
        try w.print("{s}run: {s} FAILED {t}\n", .{ out.written(), programs[0].name, why });
        try w.flush();
        try oracles.mark(io, programs[0].name, true);
        return 0;
    }
    var bad: ArrayList(Program) = .empty;
    var good: ArrayList(Program) = .empty;
    for (programs, stops) |p, stop| try (if (stop) &bad else &good).append(a, p);
    if (bad.items.len == 0 or good.items.len == 0) {
        try w.print("{s}run: {d} programs do not build together ({t}), so each half is built\n", .{
            out.written(),
            programs.len,
            why,
        });
        try w.flush();
        const half = programs.len / 2;
        return try group(
            gpa,
            io,
            lib,
            oracles,
            programs[0..half],
            panic,
            pool,
            steady,
            w,
        ) + try group(gpa, io, lib, oracles, programs[half..], panic, pool, steady, w);
    }
    var matched = try group(gpa, io, lib, oracles, good.items, panic, pool, steady, w);
    for (bad.items) |p| matched += try group(gpa, io, lib, oracles, &.{p}, panic, pool, null, w);
    return matched;
}

/// The units that a program is built from, beside the one that all share.
fn needed(a: A, units: []const Unit, p: Program) ![]const bool {
    var needs: ArrayList(usize) = .empty;
    var lines = dependencies(p);
    while (lines.next()) |line| {
        const name = try dependency(line);
        // Each version of it, since only one is this program's own but the plan has no names for that.
        for (units, 0..) |u, n| if (mem.eql(u8, u.package.name, name)) try needs.append(a, n);
    }
    return reach(a, units, needs.items);
}

/// `from` and all that they are built from.
pub fn reach(a: A, units: []const Unit, from: []const usize) ![]const bool {
    const reached = try a.alloc(bool, units.len);
    @memset(reached, false);
    var needs: ArrayList(usize) = .empty;
    try needs.appendSlice(a, from);
    while (needs.pop()) |n| {
        if (reached[n]) continue;
        reached[n] = true;
        for (units[n].dependencies) |d| try needs.append(a, d.unit);
    }
    return reached;
}

/// Marks each program that a place is in: in its text, or in a crate that it needs.
fn blame(a: A, units: []const Unit, app: S, programs: []const Program, places: []const Where, stops: []bool) !void {
    for (programs, stops) |p, *stop| {
        const reached = try needed(a, units, p);
        const own = try module(a, app, p);
        for (places) |at| {
            if (mem.eql(u8, at.file, own)) stop.* = true;
            for (units, reached) |u, yes| {
                if (yes and paths.below(u.package.dir, at.file) != null) stop.* = true;
            }
        }
    }
}

fn module(a: A, app: S, p: Program) !S {
    return fmt.allocPrint(a, "{s}/src/program_{s}.rs", .{ app, p.name });
}

/// Null after `w` says why the package cannot be built and `stops` the programs that a named place is in.
fn together(
    a: A,
    io: Io,
    lib: *Library,
    oracles: rustc.Oracles,
    programs: []const Program,
    panic: Panic,
    pool: *WorkPool,
    steady: ?*bool,
    w: *Io.Writer,
    stops: []bool,
) !?usize {
    const cwd = Io.Dir.cwd();
    const top = try rustc.scratchDir(a, io);
    defer cwd.deleteTree(io, top) catch |err| std.log.err("remove {s}: {t}", .{ top, err });
    const app = try join(a, &.{ top, "app" });
    try cwd.createDirPath(io, try join(a, &.{ app, "src" }));
    const text = try joined(a, programs);
    try cwd.writeFile(io, .{ .sub_path = try join(a, &.{ app, "Cargo.toml" }), .data = text.manifest });
    try cwd.writeFile(io, .{ .sub_path = try join(a, &.{ app, "src", "main.rs" }), .data = text.main });
    for (programs, text.modules) |p, source| {
        try cwd.writeFile(io, .{ .sub_path = try module(a, app, p), .data = source });
    }
    // As after `blaze build`, the next build has what this one found out.
    defer {
        commands.keep(lib, w);
        lib.leave();
    }
    const made = try commands.make(a, io, try commands.userHome(), lib, .{ .dir = app }, pool, w);
    if (made.status != 0) {
        const plan = made.plan orelse return null;
        try blame(a, plan.units, app, programs, made.stopped, stops);
        if (programs.len == 1) try w.print("rustc: {s}\n", .{try verdict(a, io, plan, top, app, panic)});
        return null;
    }
    const t = made.times;
    try w.print(
        "built {d} programs in {d:.2}s: read {d:.2}, check {d:.2} (borrow {d:.2}), lower {d:.2}, native {d:.2}, write {d:.2}\n",
        .{
            programs.len,     seconds(t.total()), seconds(t.read),  seconds(t.check), seconds(t.borrow),
            seconds(t.lower), seconds(t.native),  seconds(t.write),
        },
    );
    const start = now();
    const units = made.plan.?.units;
    const theirs = link(a, made.plan.?, top, app, panic) catch |err| {
        if (err == error.GapOracleMacro) {
            for (programs, stops) |p, *stop| {
                for (units, try needed(a, units, p)) |u, yes| {
                    if (yes and u.target.kind == .proc_macro) {
                        stop.* = true;
                    }
                }
            }
        }
        return err;
    };
    const files = try a.alloc(S, units.len);
    for (units, files) |u, *digest| {
        digest.* = if (mem.eql(u8, u.package.dir, app))
            ""
        else
            try a.dupe(u8, &try snapshot(a, io, u.package.dir, .package, null));
    }
    const runs = try a.alloc(Run, programs.len);
    // Who else is in the package changes no answer, so rustc builds only the programs without one, and their crates.
    var fresh: ArrayList(Program) = .empty;
    const wanted = try a.alloc(bool, units.len);
    for (units, wanted) |u, *yes| yes.* = mem.eql(u8, u.package.dir, app);
    for (programs, text.modules, runs) |p, source, *r| {
        var inputs: ArrayList(S) = .empty;
        var argvs: ArrayList([]const S) = .empty;
        try inputs.appendSlice(a, &.{ head, temporary, p.name, source });
        try argvs.append(a, theirs.shared);
        const needs = try needed(a, units, p);
        for (needs, theirs.commands, files) |yes, argv, digest| {
            if (yes) {
                try inputs.append(a, digest);
                if (argv.len != 0) try argvs.append(a, argv);
            }
        }
        r.* = .{ .program = p, .id = try rustc.digest(a, top, argvs.items, inputs.items), .expected = null };
        r.expected = try oracles.load(a, io, r.id);
        if (r.expected != null) continue;
        try fresh.append(a, p);
        for (wanted, needs) |*all_of, yes| all_of.* = all_of.* or yes;
    }
    if (fresh.items.len != 0) {
        try cwd.createDir(io, try join(a, &.{ top, "rustc" }), .default_dir);
        const main = try join(a, &.{ app, "src", "main.rs" });
        try cwd.writeFile(io, .{ .sub_path = main, .data = (try joined(a, fresh.items)).main });
        defer cwd.writeFile(io, .{ .sub_path = main, .data = text.main }) catch |err|
            std.debug.panic("restore {s}: {t}", .{ main, err });
        const oracle: rustc.Confined = try .of(a, io, top, made.plan.?);
        for (theirs.commands, wanted) |argv, yes| if (yes and argv.len != 0) try oracle.build(a, io, argv);
    }
    const compared = now();
    const all_runs: Runs = .{ .io = io, .app = app, .ours = made.programs[0], .theirs = for (theirs.programs) |p| {
        if (p.len != 0) break p;
    } else return error.NoTargets, .oracles = oracles, .runs = runs };
    pool.parallelForSteal(runs.len, &all_runs, Runs.one);
    var matched: usize = 0;
    for (runs) |r| {
        try w.writeAll(r.text);
        if (r.result) |same| {
            try w.print("run: {s} {s}\n", .{ r.program.name, if (same) "matches rustc" else "FAILED" });
            matched += @intFromBool(same);
        } else |err| try w.print("run: {s} FAILED {t}\n", .{ r.program.name, err });
    }
    try w.print("rustc {d:.2}s for {d} programs without a kept answer, runs {d:.2}s\n", .{
        seconds(compared - start),
        fresh.items.len,
        seconds(now() - compared),
    });
    // The programs are built and compared, so an error here is not one of theirs.
    if (steady) |s| {
        const same = @import("steady.zig").check(
            a,
            io,
            app,
            made.programs[0],
            top,
            @intCast(pool.threadCount()),
            w,
        ) catch |err| blk: {
            try w.print("steady: FAILED {t}\n", .{err});
            break :blk false;
        };
        if (!same) s.* = false;
    }
    return matched;
}

const Run = struct {
    program: Program,
    id: [32]u8,
    expected: ?process.RunResult,
    result: anyerror!bool = error.NotRun,
    text: S = "",
};

/// Each program is a process of its own, so they run at the same time.
const Runs = struct {
    io: Io,
    app: S,
    ours: S,
    theirs: S,
    oracles: rustc.Oracles,
    runs: []Run,

    fn one(all_runs: *const Runs, i: usize, _: *WorkerCtx) void {
        const r = &all_runs.runs[i];
        // Lives as long as the process, like the text that `r` keeps.
        const a = heap.smp_allocator;
        var out: Io.Writer.Allocating = .init(a);
        r.result = all_runs.attempt(a, r.*, &out.writer);
        r.text = out.written();
    }

    fn attempt(all_runs: *const Runs, a: A, r: Run, w: *Io.Writer) !bool {
        var env: process.Environ.Map = .init(a);
        try env.put(chosen, r.program.name);
        const expected = r.expected orelse blk: {
            const said = try all_runs.capture(a, all_runs.theirs, r.program, &env);
            try all_runs.oracles.keep(a, all_runs.io, r.id, said);
            break :blk said;
        };
        // Silence would match silence, so a program has to say something.
        if (r.program.entry == .main and expected.stdout.len == 0) return error.SaysNothing;
        return rustc.agree(expected, try all_runs.capture(a, all_runs.ours, r.program, &env), w);
    }

    /// Both sides find the same empty folder for temporary files, the only place a program may write.
    fn capture(all_runs: *const Runs, a: A, executable: S, p: Program, env: *process.Environ.Map) !process.RunResult {
        const cwd = Io.Dir.cwd();
        const dir = try join(a, &.{ all_runs.app, "tmp", p.name });
        try cwd.createDirPath(all_runs.io, dir);
        defer cwd.deleteTree(all_runs.io, dir) catch |err| std.log.err("remove {s}: {t}", .{ dir, err });
        try env.put(temporary, dir);
        const said = try confined.capture(a, all_runs.io, all_runs.app, executable, &.{}, false, env);
        return .{ .stdout = said.stdout, .stderr = said.stderr, .term = switch (said.end) {
            .term => |term| term,
            .limit => |limit| return switch (limit) {
                .slow => error.Timeout,
                .loud => error.StreamTooLong,
            },
        } };
    }
};

pub fn seconds(ns: u64) f64 {
    return @as(f64, @floatFromInt(ns)) / 1e9;
}

/// What rustc says of a program that ours refuses: a fault of the program is not one of ours.
fn verdict(a: A, io: Io, plan: Plan, top: S, app: S, panic: Panic) !S {
    const theirs = link(a, plan, top, app, panic) catch |err| return @errorName(err);
    try Io.Dir.cwd().createDir(io, try join(a, &.{ top, "rustc" }), .default_dir);
    const oracle: rustc.Confined = try .of(a, io, top, plan);
    for (theirs.commands) |argv| if (argv.len != 0) if (try oracle.refusal(a, io, argv)) |text| return text;
    return "builds it";
}

/// How rustc makes the program from the units of our own plan, so that both read the same files with the same cfg.
/// `commands` has an empty one for a unit that rustc does not build, and `programs` for one that is no program.
/// `shared` is the command of the last program without its crates.
pub fn link(
    a: A,
    plan: Plan,
    top: S,
    app: S,
    panic: Panic,
) !struct { commands: []const []const S, shared: []const S, programs: []const S } {
    const libs = try a.alloc(?S, plan.units.len);
    @memset(libs, null);
    const path = try join(a, &.{ top, "rustc" });
    const argvs = try a.alloc([]const S, plan.units.len);
    @memset(argvs, &.{});
    var shared: []const S = &.{};
    const programs = try a.alloc(S, plan.units.len);
    @memset(programs, "");
    for (plan.units, argvs, libs, programs, 0..) |given, *argv, *built, *made, i| {
        // Build scripts ran confined before, and only their stored output is used.
        if (given.target.kind == .build) continue;
        if (plan.missingOutput(i)) return error.MissingBuildScriptOutput;
        const u = if (given.build_script) |script| try plan.scripts[script].?.apply(a, given) else given;
        const program = u.target.kind == .bin or u.harness;
        const macro = u.target.kind == .proc_macro and !u.harness;
        // A macro and what it needs run in rustc. The program can need the same crate with other features.
        const form: S, const plain = if (u.host)
            .{ if (macro) "proc-macro" else "rlib", try fmt.allocPrint(a, "{s}-host", .{u.package.version}) }
        else
            .{
                if (program) "bin" else "rlib",
                if (u.harness)
                    try fmt.allocPrint(a, "{s}-{t}-tests", .{ u.package.version, u.target.kind })
                else
                    u.package.version,
            };
        // The package under test can stand beside its published copy.
        const again = for (plan.units[0..i]) |x| {
            if (!u.harness and
                !x.harness and
                x.host == u.host and
                x.target.kind == u.target.kind and
                mem.eql(u8, x.crate_name, u.crate_name) and
                mem.eql(u8, x.package.version, u.package.version))
            {
                break true;
            }
        } else false;
        const version = if (again) try fmt.allocPrint(a, "{s}-{d}", .{ plain, i }) else plain;
        const out = try join(
            a,
            &.{
                path,
                if (u.harness)
                    try fmt.allocPrint(a, "{s}-{t}-tests", .{ u.crate_name, u.target.kind })
                else if (program)
                    "app"
                else
                    try fmt.allocPrint(a, "lib{s}-{s}.{s}", .{ u.crate_name, version, if (macro) "dylib" else "rlib" }),
            },
        );
        var args: ArrayList(S) = .empty;
        try args.appendSlice(
            a,
            &.{
                "--cap-lints=allow",
                if (u.harness) "--test" else try fmt.allocPrint(a, "--crate-type={s}", .{form}),
                "--crate-name",
                u.crate_name,
                "--edition",
                @tagName(u.edition)["rust".len..],
                u.root,
                "-o",
                out,
                "-L",
                path,
            },
        );
        try args.append(a, try fmt.allocPrint(a, "--remap-path-prefix={s}/=", .{app}));
        // Two versions of one crate need different symbols.
        try args.append(a, try fmt.allocPrint(a, "-Cmetadata={s}", .{version}));
        // rustc refuses `test` beside its own.
        for (u.cfgs) |cfg| if (!u.harness or !mem.eql(u8, cfg, "test")) try args.appendSlice(a, &.{ "--cfg", cfg });
        for (u.features) |feature| {
            try args.appendSlice(a, &.{ "--cfg", try fmt.allocPrint(a, "feature=\"{s}\"", .{feature}) });
        }
        if (u.target.kind == .proc_macro) try args.appendSlice(a, &.{ "--extern", "proc_macro" });
        if (program) shared = try rustc.command(a, panic, args.items, u.env);
        for (u.dependencies) |dep| {
            const lib = libs[dep.unit] orelse return error.UnitOrder;
            try args.appendSlice(a, &.{ "--extern", try fmt.allocPrint(a, "{s}={s}", .{ dep.extern_name, lib }) });
        }
        argv.* = try rustc.command(a, if (u.host) .unwind else panic, args.items, u.env);
        if (program) made.* = out else built.* = out;
    }
    return .{ .commands = argvs, .shared = shared, .programs = programs };
}

test "rust.ladder joined programs are modules, and what one needs the package needs once" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const text = try joined(arena.allocator(), &.{
        .{ .name = "x", .source = "//! a = \"=1.0.0\"\n//! b = \"=2.0.0\"\nfn main() {}\n//! c" },
        .{ .name = "y", .source = "//! b = \"=2.0.0\"\nfn run() -> i32 { 3 }", .entry = .run },
    });
    try testing.expect(mem.endsWith(u8, text.manifest, "[dependencies]\na = \"=1.0.0\"\nb = \"=2.0.0\"\n"));
    try testing.expect(mem.endsWith(
        u8,
        text.main,
        "mod program_x;\nmod program_y;\nfn main() -> std::process::ExitCode {\n    match std::env::var(\"BLAZE_PROGRAM\").unwrap().as_str() {\n        \"x\" => program_x::start(),\n        \"y\" => program_y::start(),\n        name => panic!(\"no program {name}\"),\n    }\n}\n",
    ));
    try testing.expect(mem.startsWith(
        u8,
        text.modules[0],
        "//! a = \"=1.0.0\"\n//! b = \"=2.0.0\"\nfn main() {}\n//! c\npub fn start",
    ));
    try testing.expect(mem.indexOf(u8, text.modules[1], "from(run() as u8)") != null);
}

test "rust.ladder programs that want a crate in two ways are in two packages" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const programs = [_]Program{
        .{ .name = "a", .source = "//! x = \"=1.0.0\"\nfn main() {}" },
        .{ .name = "b", .source = "//! y = \"=1.0.0\"\n//! x = \"=2.0.0\"\nfn main() {}" },
        // `y` of the program before is not in the first package.
        .{ .name = "c", .source = "//! y = \"=2.0.0\"\n//! x = \"=1.0.0\"\nfn main() {}" },
        .{ .name = "d", .source = "fn main() {}" },
    };
    const found = try batches(arena.allocator(), &programs);
    try testing.expectEqual(2, found.len);
    for (found, [_]S{ "acd", "b" }) |batch, expected| {
        try testing.expectEqual(expected.len, batch.len);
        for (batch, expected) |p, name| try testing.expectEqual(name, p.name[0]);
    }
}
