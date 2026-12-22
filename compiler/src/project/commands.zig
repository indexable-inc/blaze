//! `blaze check`, `blaze build` and `blaze run` for a package or a single source file on disk.
const std = @import("std");
const builtin = @import("builtin");
const project = @import("package.zig");
const files = @import("files.zig");
const report = @import("report.zig");
const Library = @import("library.zig").Library;
const Replay = @import("scripts.zig").Replay;
const checker = @import("../rust/check.zig");
const session = @import("../rust/session.zig");
const names = @import("../rust/names/crate.zig");
const ids = @import("../rust/ids.zig");
const mono = @import("../rust/mono/mod.zig");
const arm = @import("../codegen/aarch64.zig");
const pool = @import("../fast/work_pool.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;

/// A package with every body checked.
const Loaded = struct { dir: S, name: S, alone: bool, package: project.Package, db: *session.Database, report: checker.Report };

fn threads() !u32 {
    if (builtin.is_test) return 2;
    const value = @import("../store/os_fast.zig").envVar("BLAZE_JOBS") orelse return @intCast(try std.Thread.getCpuCount());
    const n = std.fmt.parseInt(u32, value, 10) catch return error.InvalidBlazeJobs;
    if (n == 0 or n > 64) return error.InvalidBlazeJobs;
    return n;
}

fn load(a: A, io: Io, given: S, workers: *pool.WorkPool, w: *Io.Writer) !Loaded {
    const backing = std.heap.smp_allocator;
    const real = try Io.Dir.cwd().realPathFileAlloc(io, given, a);
    const file: ?S = if (std.mem.endsWith(u8, real, ".rs") and try files.hasFile(io, real)) std.fs.path.basename(real) else null;
    const dir = if (file != null) std.fs.path.dirname(real).? else real;
    var cache = try project.registry(a, io);
    errdefer if (cache.last_missing) |name| w.print("not found among the fetched sources: {s}\n", .{name}) catch {};
    // Tests write packages that need no library.
    const lib: ?Library = if (builtin.is_test) null else try Library.load(a, backing, io, workers);
    var replay: ?Replay = if (builtin.is_test) null else try Replay.open(a, io, try files.corpus(a));
    defer if (replay) |*r| r.close();
    var p = try project.Package.open(a, if (lib) |*l| l else null, &cache, if (replay) |*r| r else null, .{ .dir = dir, .file = file, .goal = .targets, .pool = workers });
    const db = try a.create(session.Database);
    db.* = try p.front.queries(@intCast(workers.threadCount()));
    return .{ .dir = dir, .name = std.fs.path.stem(real), .alone = file != null, .package = p, .db = db, .report = try checker.program(a, backing, db, try p.crates(a), .{ .pool = workers }) };
}

/// 0 when every body was checked, 1 for an error, 2 when something was skipped.
pub fn check(io: Io, dir: S, w: *Io.Writer) !u8 {
    var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const lease = try pool.acquirePool(io, try threads());
    defer lease.release();
    const l = load(a, io, dir, lease.pool, w) catch |err| {
        try w.print("not checked: {s}: {t}\n", .{ dir, err });
        return 2;
    };
    try report.write(a, w, l.dir, l.name, l.report);
    return l.report.status();
}

pub const BuildOptions = struct {
    dir: S = ".",
    bin: ?S = null,
    output: ?S = null,

    /// Null when the words do not fit.
    pub fn parse(args: []const S) ?BuildOptions {
        var o: BuildOptions = .{};
        var given = false;
        var i: usize = 0;
        while (i < args.len) : (i += 1) {
            const arg = args[i];
            const value: *?S = if (std.mem.eql(u8, arg, "--bin")) &o.bin else if (std.mem.eql(u8, arg, "-o")) &o.output else {
                if (given or std.mem.startsWith(u8, arg, "-")) return null;
                given = true;
                o.dir = arg;
                continue;
            };
            i += 1;
            if (i == args.len or value.* != null) return null;
            value.* = args[i];
        }
        return o;
    }
};

/// Writes the package's programs, once every body is checked. Statuses are those of `check`.
pub fn build(io: Io, o: BuildOptions, w: *Io.Writer) !u8 {
    var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
    defer arena.deinit();
    const made = try make(arena.allocator(), io, o, w);
    for (made.programs) |file| try w.print("built {s}\n", .{file});
    return made.status;
}

/// Builds one program and runs it. After that the status is the program's own.
pub fn run(io: Io, o: BuildOptions, args: []const S, w: *Io.Writer) !u8 {
    var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const made = try make(a, io, o, w);
    if (made.status != 0) return made.status;
    if (made.programs.len != 1) {
        try w.writeAll("the package has several programs: add --bin NAME\n");
        return 1;
    }
    try w.flush();
    // A file alone has no package. What lies beside it, perhaps a whole home directory, is not its own.
    const program_file = try Io.Dir.cwd().realPathFileAlloc(io, made.programs[0], a);
    return confined(a, io, if (made.alone) program_file else made.dir, program_file, args);
}

const Made = struct { status: u8, dir: S = "", alone: bool = false, programs: []const S = &.{} };

fn make(a: A, io: Io, o: BuildOptions, w: *Io.Writer) !Made {
    const lease = try pool.acquirePool(io, try threads());
    defer lease.release();
    const l = load(a, io, o.dir, lease.pool, w) catch |err| {
        try w.print("not built: {s}: {t}\n", .{ o.dir, err });
        return .{ .status = 2 };
    };
    try report.write(a, w, l.dir, l.name, l.report);
    if (l.report.status() != 0) return .{ .status = l.report.status() };
    var bins: std.ArrayList(usize) = .empty;
    for (l.package.plan.units, 0..) |u, i| {
        if (u.target.kind != .bin or u.harness) continue;
        if (o.bin) |name| if (!std.mem.eql(u8, name, u.target.name)) continue;
        try bins.append(a, i);
    }
    if (bins.items.len == 0) {
        if (o.bin) |name| try w.print("there is no program `{s}` in {s}\n", .{ name, l.dir }) else try w.print("{s} has no program to build\n", .{l.dir});
        return .{ .status = 1 };
    }
    if (o.output != null and bins.items.len != 1) {
        try w.writeAll("-o names one program, but the package has several: add --bin NAME\n");
        return .{ .status = 1 };
    }
    var made: std.ArrayList(S) = .empty;
    var status: u8 = 0;
    for (bins.items) |i| {
        const name = l.package.plan.units[i].target.name;
        const p = try program(a, io, if (builtin.is_test) l.dir else try userHome(), l.db, l.package.plan.built[i].?, lease.pool, w) orelse {
            status = 2;
            continue;
        };
        const out = o.output orelse blk: {
            const dir = try std.fs.path.join(a, &.{ l.dir, "target", "blaze" });
            try Io.Dir.cwd().createDirPath(io, dir);
            break :blk try std.fs.path.join(a, &.{ dir, name });
        };
        try @import("../codegen/macho.zig").writeExecutableFile(a, io, out, &p.image, p.product.entry, name);
        try made.append(a, out);
    }
    return .{ .status = status, .dir = l.dir, .alone = l.alone, .programs = made.items };
}

/// The program reads the system's libraries and its package, writes below its package, and has no network.
const profile =
    \\(version 1)
    \\(deny default)
    \\(allow process-exec (literal (param "PROGRAM")))
    \\(allow file-read-metadata)
    \\(allow file-read* (literal "/") (literal (param "PROGRAM")) (subpath (param "PACKAGE"))
    \\    (subpath "/usr/lib") (subpath "/usr/share") (subpath "/System/Library") (subpath "/dev"))
    \\(allow file-write* (subpath (param "PACKAGE")) (literal "/dev/null") (literal "/dev/tty"))
    \\(allow sysctl-read)
    \\(allow signal (target self))
;

fn confined(a: A, io: Io, dir: S, real: S, args: []const S) !u8 {
    if (builtin.os.tag != .macos) return error.GapConfinedRunner;
    const head = [_]S{ "/usr/bin/sandbox-exec", "-D", try std.fmt.allocPrint(a, "PROGRAM={s}", .{real}), "-D", try std.fmt.allocPrint(a, "PACKAGE={s}", .{dir}), "-p", profile, real };
    var child = try std.process.spawn(io, .{ .argv = try std.mem.concat(a, S, &.{ &head, args }) });
    defer child.kill(io);
    return switch (try child.wait(io)) {
        .exited => |code| code,
        .signal => |sig| std.math.cast(u8, 128 + @as(u32, @intCast(@backingInt(sig)))) orelse error.UnknownSignal,
        .stopped, .unknown => error.AbnormalTermination,
    };
}

/// Its store keeps the machine code of functions from one build to the next.
pub fn userHome() !S {
    return std.mem.span(@import("../store/os_fast.zig").getenv("HOME") orelse return error.MissingHome);
}

pub const Program = struct { image: arm.CompiledModule, product: mono.Product };

/// Machine code of everything that `main` reaches, or null after naming each function that has none.
/// The commands and the ladder's run rung both end here.
pub fn program(a: A, io: Io, home: S, db: *session.Database, root: *const names.Crate, workers: ?*pool.WorkPool, w: *Io.Writer) !?Program {
    if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos) return error.GapNativeTarget;
    var product: mono.Product = .{};
    mono.fromDatabase(a, db, root, workers, &product, null) catch |err| {
        try missing(a, db, root, workers, w, product.fault orelse @errorName(err));
        return null;
    };
    var hits: usize = 0;
    return .{ .image = try mono.native.compile(a, io, home, &product.module, &hits), .product = product };
}

/// One line for each cause, the one that stops most functions first.
fn missing(a: A, db: *session.Database, root: *const names.Crate, workers: ?*pool.WorkPool, w: *Io.Writer, first: S) !void {
    var product: mono.Product = .{};
    var coverage: mono.Coverage = .{ .root = root.options.id };
    mono.fromDatabase(a, db, root, workers, &product, .{ .backing = std.heap.smp_allocator, .coverage = &coverage, .from = .entry }) catch |err| {
        return w.print("not built: `{s}`: {s}\n", .{ root.options.name, product.fault orelse @errorName(err) });
    };
    if (coverage.failures.items.len == 0) return w.print("not built: `{s}`: {s}\n", .{ root.options.name, first });
    const Cause = struct { reason: S, defs: std.AutoArrayHashMapUnmanaged(ids.Def, usize) = .empty, n: usize = 0 };
    var causes: std.StringArrayHashMapUnmanaged(Cause) = .empty;
    for (coverage.failures.items) |f| {
        const reason = try coverage.text(a, f);
        const slot = try causes.getOrPut(a, reason);
        if (!slot.found_existing) slot.value_ptr.* = .{ .reason = reason };
        slot.value_ptr.n += 1;
        const d = try slot.value_ptr.defs.getOrPut(a, f.def);
        if (!d.found_existing) d.value_ptr.* = 0;
        d.value_ptr.* += 1;
    }
    std.mem.sortUnstable(Cause, causes.values(), {}, struct {
        fn before(_: void, x: Cause, y: Cause) bool {
            return if (x.n != y.n) x.n > y.n else std.mem.lessThan(u8, x.reason, y.reason);
        }
    }.before);
    try w.print("not built: `{s}` cannot be built yet. Of the functions found so far, {d} compile and these {d} do not; what those call is not known\n", .{ root.options.name, coverage.done.items.len, coverage.failures.items.len });
    var q = db.worker(a, 0);
    const library = try session.pinned(a);
    for (causes.values()) |c| {
        try w.print("{d} {s}\n", .{ c.n, c.reason });
        for (c.defs.keys()) |d| {
            if (d.crate >= db.crates.len) {
                try w.writeAll("    in a function that the compiler makes\n");
                continue;
            }
            const home = db.crates[d.crate];
            try w.writeAll("    ");
            try path(w, &q, d);
            if (try home.find(home.row(d).place, null)) |at| {
                const inside = std.mem.startsWith(u8, at.file, library);
                try w.print("  {s}:{d}", .{ if (inside) at.file[library.len - "library".len ..] else at.file, at.line() });
            }
            try w.writeByte('\n');
        }
    }
}

fn path(w: *Io.Writer, q: *session.Database.Worker, d: ids.Def) !void {
    const home = q.db.crates[d.crate];
    const row = home.row(d);
    if (d.index == 0) return w.writeAll(home.options.name);
    try path(w, q, row.parent);
    if (row.kind == .impl) return w.print("::<impl {d}>", .{d.index});
    try w.print("::{s}", .{home.text(row.name)});
}

test "rust.check build options name one directory, one program and one output" {
    const t = std.testing;
    const o = BuildOptions.parse(&.{ "app", "--bin", "x", "-o", "y" }).?;
    try t.expectEqualStrings("app", o.dir);
    try t.expectEqualStrings("x", o.bin.?);
    try t.expectEqualStrings("y", o.output.?);
    for ([_][]const S{ &.{ "a", "b" }, &.{"--bin"}, &.{"--release"}, &.{ "-o", "x", "-o", "y" } }) |bad| try t.expect(BuildOptions.parse(bad) == null);
}

test "rust.check workspace checks all targets and dependencies, separating faults from gaps" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data = "[workspace]\nmembers=['app']\nexclude=['dep']\n" });
    inline for (.{ "app", "dep" }) |name| {
        try tmp.dir.createDirPath(t.io, name ++ "/src");
        const deps = if (comptime std.mem.eql(u8, name, "app")) "[dependencies]\ndep={path='../dep'}\n" else "";
        try tmp.dir.writeFile(t.io, .{ .sub_path = name ++ "/Cargo.toml", .data = "[package]\nname='" ++ name ++ "'\nversion='1.0.0'\nedition='2021'\n" ++ deps });
    }
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = "fn main() { dep::f(); }" });
    const Case = struct { src: []const u8, code: u8, text: []const u8 };
    for ([_]Case{
        .{ .src = "pub fn f() {}", .code = 0, .text = "" },
        .{ .src = "pub fn f() -> bool { 1u8 }", .code = 1, .text = "error[E0308]: this has type `u8`, but `bool` is expected here\n --> dep/src/lib.rs:1:22\n" },
        .{ .src = "pub fn f() { let x: u8; let y = x; }", .code = 1, .text = "error[E0381]: " },
        .{ .src = "pub fn f() {}", .code = 2, .text = "needs the output of its build script" },
    }) |case| {
        if (case.code == 2) try tmp.dir.writeFile(t.io, .{ .sub_path = "dep/build.rs", .data = "fn main() {}" });
        try tmp.dir.writeFile(t.io, .{ .sub_path = "dep/src/lib.rs", .data = case.src });
        var out = Io.Writer.Allocating.init(a);
        errdefer std.debug.print("{s}", .{out.written()});
        try t.expectEqual(case.code, try check(t.io, root, &out.writer));
        if (case.code != 0) {
            try t.expect(std.mem.indexOf(u8, out.written(), "lib.rs") != null);
            try t.expect(std.mem.indexOf(u8, out.written(), case.text) != null);
        }
    }
}

test "rust.check a single file is a program" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    // No rule makes the other files of the directory part of it.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data = "not a manifest" });
    for ([_]struct { S, S, u8, S }{
        .{ "one-file.rs", "mod part; fn main() { part::f(); }", 0, "" },
        .{ "wrong.rs", "fn main() { let x: bool = 1u8; }", 1, " --> wrong.rs:1:27\n" },
        .{ "a.b.rs", "fn main() {}", 2, "FileNameIsNoCrateName" },
    }) |case| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "part.rs", .data = "pub fn f() {}" });
        try tmp.dir.writeFile(t.io, .{ .sub_path = case[0], .data = case[1] });
        var out = Io.Writer.Allocating.init(a);
        errdefer std.debug.print("{s}", .{out.written()});
        try t.expectEqual(case[2], try check(t.io, try std.fs.path.join(a, &.{ dir, case[0] }), &out.writer));
        try t.expect(std.mem.indexOf(u8, out.written(), case[3]) != null);
    }
}

test "rust.check run builds a program and confines it" {
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(t.io, "app/src");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/Cargo.toml", .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n" });
    const root = try tmp.dir.realPathFileAlloc(t.io, "app", a);
    const outside = try std.fs.path.join(a, &.{ std.fs.path.dirname(root).?, "outside" });
    const inside = try std.fs.path.join(a, &.{ root, "inside" });
    const beside = try std.fs.path.join(a, &.{ root, "src", "beside" });
    const file = try std.fs.path.join(a, &.{ root, "src", "main.rs" });
    for ([_]S{ inside, outside, beside }, [_]S{ root, root, file }, [_]u8{ 41, 7, 7 }) |path_, given, code| {
        const src = try std.fmt.allocPrint(a,
            \\#![no_main]
            \\unsafe extern "C" {{ fn creat(p: *const u8, mode: u16) -> i32; }}
            \\#[unsafe(no_mangle)] extern "C" fn main() -> i32 {{
            \\    let p: &'static [u8; {d}] = b"{s}\0";
            \\    if unsafe {{ creat(p as *const [u8; {d}] as *const u8, 420) }} == -1 {{ 7 }} else {{ 41 }}
            \\}}
        , .{ path_.len + 1, path_, path_.len + 1 });
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = src });
        var out = Io.Writer.Allocating.init(a);
        errdefer std.debug.print("{s}", .{out.written()});
        try t.expectEqual(code, try run(t.io, .{ .dir = given }, &.{}, &out.writer));
    }
    try t.expectError(error.FileNotFound, tmp.dir.access(t.io, "outside", .{}));
    try t.expectError(error.FileNotFound, tmp.dir.access(t.io, "app/src/beside", .{}));
    try tmp.dir.access(t.io, "app/inside", .{});
}
