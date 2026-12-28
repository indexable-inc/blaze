//! What `blaze lock` pins: the outside crates of every build that a supported machine can ask for, so that the lock of
//! one machine serves all.
//!
//! Each pair of host and target is resolved as its own build does it. The hosts by themselves are not enough. A crate
//! that only Windows uses can have a build script, whose crates differ by host: a build for Windows on Linux then
//! needs a crate that no build of a machine for itself does.
const std = @import("std");
const m = @import("model.zig");
const graph = @import("mod.zig");
const project = @import("project.zig");
const cfg = @import("cfg.zig");
const A = std.mem.Allocator;
const S = m.S;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;
const ArrayList = std.ArrayList;
const StringArrayHashMapUnmanaged = std.StringArrayHashMapUnmanaged;
const fs = std.fs;

fn eq(x: S, y: S) bool {
    return mem.eql(u8, x, y);
}

/// Pins what the project in `dir` uses anywhere. Nothing is written if this machine cannot build it for itself, or if
/// a source is missing. A platform whose crates do not fit together is left out, and `c.note` says why.
pub fn updateLock(a: A, c: *graph.Cache, dir: S) !void {
    const l = try project.locate(a, c, dir) orelse return error.ExpectedProject;
    var shared: graph.Shared = .{ .cache = c, .scans = .{ .a = a } };
    var run: Run = .{ .a = a, .shared = &shared, .l = l };
    // Its errors come first, before anything is fetched for another platform.
    try run.pair(m.machine, m.machine);
    // What the package there pins, its own project checks.
    if (project.generated(try .open(a, c, l.root)) != null) return;
    for (cfg.platforms) |platform| {
        for (m.machines) |host| {
            if (!eq(host, m.machine) or !eq(platform.triple, m.machine)) try run.pair(host, platform.triple);
        }
    }
    try @import("project_lock.zig").sync(a, c.io, l.root, run.pins.values(), true, &c.clash);
    if (run.gaps.count() != 0) c.note = try run.explained();
}

/// Errors that say that crates or packages do not fit together. After any other, asking again can give an answer.
fn unresolvable(err: anyerror) bool {
    return switch (err) {
        error.LinksConflict,
        error.PackageCycle,
        error.PathVersionMismatch,
        error.ResolutionBudget,
        error.UnknownFeature,
        error.VersionConflict,
        => true,
        else => false,
    };
}

const Run = struct {
    /// Holds what outlives one resolve.
    a: A,
    shared: *graph.Shared,
    l: project.Location,
    /// By their three fields. The others of a package are not set.
    pins: StringArrayHashMapUnmanaged(m.Package) = .empty,
    /// By target and reason, the hosts where it holds.
    gaps: StringArrayHashMapUnmanaged(StringArrayHashMapUnmanaged(void)) = .empty,

    fn pair(r: *Run, host: S, target: S) !void {
        for ([_]m.Options{
            .{ .host = host, .target = target },
            .{ .host = host, .target = target, .testing = true },
            .{ .host = host, .target = target, .testing = true, .all_features = true },
        }) |opts| try r.resolve(opts);
    }

    fn resolve(r: *Run, opts: m.Options) !void {
        const c = r.shared.cache;
        const own = eq(opts.host, m.machine) and eq(opts.target, m.machine);
        var scratch: heap.ArenaAllocator = .init(heap.page_allocator);
        defer scratch.deinit();
        var cache: graph.Cache = .forPlatform(scratch.allocator(), r.shared);
        c.clash = "";
        const used = project.outside(scratch.allocator(), &cache, r.l, opts) catch |err| {
            const why = try r.a.dupe(u8, if (cache.clash.len != 0) cache.clash else c.clash);
            // An old index can be the cause. The caller asks again with a new one.
            const old = err == error.VersionConflict and c.download == null and c.headers.count() != 0;
            c.clash = if (own)
                why
            else
                try fmt.allocPrint(r.a, "for {s} on {s}: {s}", .{ opts.target, opts.host, why });
            if (own or old or !unresolvable(err)) return err;
            c.clash = "";
            const gap = try fmt.allocPrint(r.a, "{s}: {t}{s}{s}", .{
                opts.target,
                err,
                if (why.len == 0) "" else ": ",
                why,
            });
            const hosts = try r.gaps.getOrPutValue(r.a, gap, .empty);
            return hosts.value_ptr.put(r.a, opts.host, {});
        };
        if (own) c.note = try r.a.dupe(u8, cache.note);
        for (used) |package| {
            const key = try mem.join(r.a, " ", &.{ package.name, package.version, package.dir });
            const slot = try r.pins.getOrPut(r.a, key);
            if (slot.found_existing) continue;
            slot.value_ptr.* = .{
                .name = try r.a.dupe(u8, package.name),
                .version = try r.a.dupe(u8, package.version),
                .dir = try r.a.dupe(u8, package.dir),
            };
        }
    }

    /// The note of the cache, then what the lock lacks.
    fn explained(r: *const Run) !S {
        var lines: ArrayList(S) = .empty;
        const before = r.shared.cache.note;
        if (before.len != 0) try lines.append(r.a, before);
        try lines.append(r.a, "note: blaze.lock is incomplete where the project cannot be resolved:");
        for (r.gaps.keys(), r.gaps.values()) |gap, hosts| {
            const every = hosts.count() == m.machines.len;
            try lines.append(r.a, try mem.concat(r.a, u8, &.{
                "  ",
                if (every) "" else "on ",
                if (every) "" else try mem.join(r.a, ", ", hosts.keys()),
                if (every) "" else " for ",
                gap,
            }));
        }
        return mem.join(r.a, "\n", lines.items);
    }
};

const t = std.testing;

/// A project on disk with a cache that has only what is in it.
const Fixture = struct {
    tmp: t.TmpDir,
    arena: heap.ArenaAllocator,

    fn init(files: []const [2]S) !Fixture {
        var f: Fixture = .{ .tmp = t.tmpDir(.{}), .arena = .init(t.allocator) };
        errdefer f.deinit();
        for (files) |file| try f.write(file[0], file[1]);
        return f;
    }

    fn deinit(f: *Fixture) void {
        f.arena.deinit();
        f.tmp.cleanup();
    }

    fn write(f: *Fixture, name: S, data: S) !void {
        try f.tmp.dir.createDirPath(t.io, fs.path.dirname(name) orelse ".");
        try f.tmp.dir.writeFile(t.io, .{ .sub_path = name, .data = data });
    }

    fn crate(f: *Fixture, name: S, rest: S) !void {
        const a = f.arena.allocator();
        const dir = try mem.concat(a, u8, &.{ "vendor/", name });
        const manifest = "[package]\nname='{s}'\nversion='1.0.0'\nedition='2021'\n{s}\n";
        try f.write(try mem.concat(a, u8, &.{ dir, "/Cargo.toml" }), try fmt.allocPrint(a, manifest, .{ name, rest }));
        try f.write(try mem.concat(a, u8, &.{ dir, "/src/lib.rs" }), "pub fn run() {}");
        if (mem.find(u8, rest, "[build-dependencies]") != null) {
            try f.write(try mem.concat(a, u8, &.{ dir, "/build.rs" }), "fn main() {}");
        }
    }

    fn root(f: *Fixture) !S {
        return f.tmp.dir.realPathFileAlloc(t.io, ".", f.arena.allocator());
    }

    /// A new one for each command, as each is a process of its own.
    fn cache(f: *Fixture) !graph.Cache {
        return .{ .a = f.arena.allocator(), .io = t.io, .until = null, .src_dir = "", .index_dir = try f.root() };
    }

    fn plan(f: *Fixture, host: S, target: S) ![]const graph.Unit {
        var c = try f.cache();
        errdefer std.debug.print("{s} on {s}: {s}\n", .{ target, host, c.clash });
        return graph.plan(f.arena.allocator(), &c, try f.root(), .{ .host = host, .target = target });
    }

    fn lock(f: *Fixture) !S {
        return f.tmp.dir.readFileAlloc(t.io, "blaze.lock", f.arena.allocator(), .limited(1 << 16));
    }

    fn pinned(f: *Fixture, name: S) !bool {
        var lines = mem.tokenizeScalar(u8, try f.lock(), '\n');
        while (lines.next()) |line| if (eq(mem.sliceTo(line, ' '), name)) return true;
        return false;
    }
};

fn uses(units: []const graph.Unit, name: S) bool {
    for (units) |unit| if (eq(unit.package.name, name)) return true;
    return false;
}

test "rust.package one project lock covers target-specific dependencies" {
    var f: Fixture = try .init(&.{
        .{ "project.bl", "uses: (win: \"1.0.0\", other: \"1.0.0\")" },
        .{ "main.bl", "#[cfg(windows)] use win::run; #[cfg(not(windows))] use other::run; fn main() { run(); }" },
    });
    defer f.deinit();
    for ([_]S{ "win", "other" }) |name| try f.crate(name, "");
    var c = try f.cache();
    try updateLock(f.arena.allocator(), &c, try f.root());
    try t.expectEqualStrings("", c.note);
    const saved = try f.lock();
    const win = "x86_64-pc-windows-msvc";
    const linux = "aarch64-unknown-linux-gnu";
    for ([_]S{ win, linux }, [_]S{ "win", "other" }) |target, name| {
        const units = try f.plan(m.machine, target);
        try t.expectEqual(2, units.len);
        try t.expectEqualStrings(name, units[0].package.name);
    }
    // A changed crate stops only who uses it, and no build repairs the lock.
    try f.write("vendor/win/src/lib.rs", "pub fn run() { }");
    var changed = try f.cache();
    try t.expectError(error.StaleProjectLock, graph.plan(f.arena.allocator(), &changed, try f.root(), .to(win)));
    _ = try f.plan(m.machine, linux);
    // Nor does a build need the crates of another platform.
    try f.tmp.dir.deleteTree(t.io, "vendor/win");
    _ = try f.plan(m.machine, linux);
    try t.expectEqualStrings(saved, try f.lock());
}

test "rust.package a project lock serves every host for every target" {
    const by_host =
        "[target.'cfg(windows)'.dependencies]\n{s}-win='1'\n[target.'cfg(unix)'.dependencies]\n{s}-unix='1'\n";
    var f: Fixture = try .init(&.{
        .{ "project.bl", "uses: (lib: \"1.0.0\", wine: \"1.0.0\")" },
        .{ "main.bl", "#[cfg(windows)] use wine::run; fn main() { lib::run(); }" },
    });
    defer f.deinit();
    const a = f.arena.allocator();
    try f.crate("lib", "[build-dependencies]\ntool='1'\n");
    try f.crate("wine", "[build-dependencies]\nmaker='1'\n");
    for ([_]S{ "tool", "maker" }) |name| {
        try f.crate(name, try fmt.allocPrint(a, by_host, .{ name, name }));
        for ([_]S{ "win", "unix" }) |system| try f.crate(try mem.concat(a, u8, &.{ name, "-", system }), "");
    }
    var c = try f.cache();
    try updateLock(a, &c, try f.root());
    try t.expectEqualStrings("", c.note);
    for (m.machines) |host| {
        const windows = mem.find(u8, host, "windows") != null;
        for (cfg.platforms) |platform| {
            const units = try f.plan(host, platform.triple);
            const for_windows = mem.find(u8, platform.triple, "windows") != null;
            try t.expectEqual(windows, uses(units, "tool-win"));
            try t.expectEqual(!windows, uses(units, "tool-unix"));
            try t.expectEqual(windows and for_windows, uses(units, "maker-win"));
            // No machine needs this one for itself.
            try t.expectEqual(!windows and for_windows, uses(units, "maker-unix"));
        }
    }
}

test "rust.package a project lock pins what a project from Git uses on each platform" {
    var f: Fixture = try .init(&.{
        .{ "repo/project.bl", "name: \"kit\"" },
        .{ "repo/top/lib.bl", "#[cfg(windows)] pub use wine::go; #[cfg(not(windows))] pub use unixy::go;" },
        .{ "repo/wine/lib.bl", "pub fn go() {}" },
        .{ "repo/unixy/lib.bl", "pub fn go() {}" },
        .{ "app/main.bl", "fn main() { top::go(); }" },
        .{ "home/.keep", "" },
    });
    defer f.deinit();
    const a = f.arena.allocator();
    const repo = try fs.path.join(a, &.{ try f.root(), "repo" });
    var env = try t.environ.createMap(a);
    for ([_][2]S{
        .{ "GIT_TERMINAL_PROMPT", "0" },              .{ "GIT_CONFIG_NOSYSTEM", "1" },
        .{ "GIT_CONFIG_GLOBAL", "/dev/null" },        .{ "GIT_AUTHOR_NAME", "Test" },
        .{ "GIT_AUTHOR_EMAIL", "a@test.invalid" },    .{ "GIT_COMMITTER_NAME", "Test" },
        .{ "GIT_COMMITTER_EMAIL", "a@test.invalid" },
    }) |x| try env.put(x[0], x[1]);
    var commit: S = "";
    for ([_][]const S{
        &.{ "init", "--quiet", "-b", "main" },
        &.{ "add", "." },
        &.{ "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", "init" },
        &.{ "rev-parse", "HEAD" },
    }) |args| {
        const argv = try mem.concat(a, S, &.{ &.{ "git", "-c", "core.hooksPath=/dev/null", "-C", repo }, args });
        const done = try std.process.run(a, t.io, .{ .argv = argv, .environ_map = &env });
        try t.expect(done.term == .exited and done.term.exited == 0);
        commit = mem.trimEnd(u8, done.stdout, "\r\n");
    }
    try f.write("app/project.bl", try fmt.allocPrint(a, "uses: (top: \"git+file://{s}#{s}\")", .{ repo, commit }));
    const app = try fs.path.join(a, &.{ try f.root(), "app" });
    const home = try fs.path.join(a, &.{ try f.root(), "home" });
    var log: std.Io.Writer.Allocating = .init(a);
    var online: graph.Cache = .{ .a = a, .io = t.io, .until = null, .home = home, .src_dir = "", .index_dir = "" };
    online.download = .{ .allocator = a, .log = &log.writer, .env = &env };
    try updateLock(a, &online, app);
    for (m.machines) |host| {
        var c: graph.Cache = .{ .a = a, .io = t.io, .until = null, .home = home, .src_dir = "", .index_dir = "" };
        const units = try graph.plan(a, &c, app, .{ .host = host, .target = host });
        const windows = mem.find(u8, host, "windows") != null;
        try t.expectEqual(windows, uses(units, "kit-wine"));
        try t.expectEqual(!windows, uses(units, "kit-unixy"));
    }
}

test "rust.package a platform that cannot be resolved is left out of a project lock, and this machine's is not" {
    const wasm = "cfg(target_arch=\"wasm32\")";
    for ([_]struct { on: S, fails: bool }{
        .{ .on = wasm, .fails = false },
        .{ .on = "cfg(not(target_arch=\"wasm32\"))", .fails = true },
    }) |case| {
        var f: Fixture = try .init(&.{
            .{ "project.bl", "uses: (lib: \"1.0.0\")" },
            .{ "main.bl", "fn main() { lib::run(); }" },
        });
        defer f.deinit();
        const a = f.arena.allocator();
        try f.crate("lib", try fmt.allocPrint(a, "[target.'{s}'.dependencies]\nold='2'\n", .{case.on}));
        try f.crate("old", "");
        var c = try f.cache();
        const locked = updateLock(a, &c, try f.root());
        if (case.fails) {
            try t.expectError(error.VersionConflict, locked);
            try t.expect(mem.startsWith(u8, c.clash, "lib 1.0.0 needs old 2"));
            try t.expectError(error.FileNotFound, f.lock());
            continue;
        }
        try locked;
        try t.expectEqualStrings(
            \\note: blaze.lock is incomplete where the project cannot be resolved:
            \\  wasm32-unknown-unknown: VersionConflict: lib 1.0.0 needs old 2, which no version chosen for another package is:
            \\  wasm32-wasip1: VersionConflict: lib 1.0.0 needs old 2, which no version chosen for another package is:
        , c.note);
        try t.expect(try f.pinned("lib"));
        _ = try f.plan(m.machine, m.machine);
    }
    // Packages of the project itself can also not fit together on one platform only.
    var f: Fixture = try .init(&.{
        .{ "project.bl", "" },
        .{ "one/lib.bl", "#[" ++ wasm ++ "] use two::x; pub fn y() {}" },
        .{ "two/lib.bl", "use one::y; pub fn x() {}" },
    });
    defer f.deinit();
    var c = try f.cache();
    try updateLock(f.arena.allocator(), &c, try f.root());
    try t.expect(mem.find(u8, c.note, "  wasm32-wasip1: PackageCycle: one -> two -> one\n") != null);
    _ = try f.plan(m.machine, m.machine);
}
