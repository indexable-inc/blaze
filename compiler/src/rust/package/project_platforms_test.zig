//! Tests of what `blaze lock` pins and of the builds that read it.
const std = @import("std");
const m = @import("model.zig");
const cfg = @import("cfg.zig");
const graph = @import("mod.zig");
const platforms = @import("project_platforms.zig");
const Build = platforms.Build;
const updateLock = platforms.updateLock;
const updateLockFrom = platforms.updateLockFrom;
const Io = std.Io;
const S = m.S;
const ArrayList = std.ArrayList;
const StringArrayHashMapUnmanaged = std.StringArrayHashMapUnmanaged;
const debug = std.debug;
const fmt = std.fmt;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;
const t = std.testing;
const join = fs.path.join;

fn eq(x: S, y: S) bool {
    return mem.eql(u8, x, y);
}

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

    /// The library `name` in `dir`. `rest` is the end of its manifest.
    fn library(f: *Fixture, dir: S, name: S, number: S, rest: S) !void {
        const a = f.arena.allocator();
        const manifest = "[package]\nname='{s}'\nversion='{s}'\nedition='2021'\n{s}\n";
        try f.write(try join(a, &.{ dir, "Cargo.toml" }), try fmt.allocPrint(a, manifest, .{ name, number, rest }));
        try f.write(try join(a, &.{ dir, "src/lib.rs" }), "pub fn run() {}");
        if (mem.find(u8, rest, "build-dependencies") != null) {
            try f.write(try join(a, &.{ dir, "build.rs" }), "fn main() {}");
        }
    }

    fn crate(f: *Fixture, name: S, rest: S) !void {
        try f.library(try join(f.arena.allocator(), &.{ "vendor", name }), name, "1.0.0", rest);
    }

    fn crateAt(f: *Fixture, name: S, number: S, rest: S) !void {
        const dir = try fmt.allocPrint(f.arena.allocator(), "vendor/{s}-{s}", .{ name, number });
        try f.library(dir, name, number, rest);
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
        errdefer debug.print("{s} on {s}: {s}\n", .{ target, host, c.clash });
        return graph.plan(f.arena.allocator(), &c, try f.root(), .{ .host = host, .target = target });
    }

    fn lock(f: *Fixture) !S {
        return f.tmp.dir.readFileAlloc(t.io, "blaze.lock", f.arena.allocator(), .limited(1 << 16));
    }

    /// The names and versions that are pinned.
    fn pins(f: *Fixture) !StringArrayHashMapUnmanaged(void) {
        const a = f.arena.allocator();
        var out: StringArrayHashMapUnmanaged(void) = .empty;
        var lines = mem.tokenizeScalar(u8, try f.lock(), '\n');
        while (lines.next()) |line| try out.put(a, line[0..mem.lastIndexOfScalar(u8, line, ' ').?], {});
        return out;
    }

    /// Plans every build that the lock is for, of the whole project and of each package in `dirs`, from the lock alone.
    /// Each uses only what is pinned, and those of the whole project together use all of it.
    fn proved(f: *Fixture, dirs: []const S) !void {
        const a = f.arena.allocator();
        const pinned = try f.pins();
        var used: StringArrayHashMapUnmanaged(void) = .empty;
        const all = try mem.concat(a, S, &.{ &.{"."}, dirs });
        for (all) |dir| {
            for (0..Build.count) |i| {
                const opts = Build.at(i).options();
                var scratch: heap.ArenaAllocator = .init(t.allocator);
                defer scratch.deinit();
                var c = try f.cache();
                c.a = scratch.allocator();
                errdefer debug.print("{s} as {any}: {s}\n", .{ dir, Build.at(i), c.clash });
                const place = try fs.path.resolveAlloc(c.a, &.{ try f.root(), dir });
                for (try graph.plan(c.a, &c, place, opts)) |unit| {
                    const p = unit.package;
                    if (mem.find(u8, p.dir, "vendor") == null) continue;
                    const name = try fmt.allocPrint(a, "{s} {s}", .{ p.name, p.version });
                    try t.expect(pinned.contains(name));
                    if (eq(dir, ".")) try used.put(a, name, {});
                }
            }
        }
        try t.expectEqual(pinned.count(), used.count());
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

test "rust.package a project lock is of the whole project, wherever in it the command runs" {
    var f: Fixture = try .init(&.{
        .{ "project.bl", "uses: (one: \"1.0.0\", two: \"1.0.0\")" },
        .{ "packages/a/main.bl", "use one::run; fn main() { run(); }" },
        .{ "packages/b/main.bl", "use two::run; fn main() { run(); }" },
    });
    defer f.deinit();
    for ([_]S{ "one", "two" }) |name| try f.crate(name, "");
    const a = f.arena.allocator();
    var c = try f.cache();
    try updateLock(a, &c, try join(a, &.{ try f.root(), "packages/b" }));
    try f.proved(&.{ "packages/a", "packages/b" });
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
    const made = try @import("test_repo.zig").commit(a, t.io, try join(a, &.{ try f.root(), "repo" }));
    try f.write("app/project.bl", try fmt.allocPrint(a, "uses: (top: \"git+{s}#{s}\")", .{ made.url, made.commit }));
    const app = try join(a, &.{ try f.root(), "app" });
    const home = try join(a, &.{ try f.root(), "home" });
    var log: Io.Writer.Allocating = .init(a);
    var online: graph.Cache = .{ .a = a, .io = t.io, .until = null, .home = home, .src_dir = "", .index_dir = "" };
    online.download = .{ .allocator = a, .log = &log.writer, .env = &made.env };
    try updateLock(a, &online, app);
    for (m.machines) |host| {
        var c: graph.Cache = .{ .a = a, .io = t.io, .until = null, .home = home, .src_dir = "", .index_dir = "" };
        const units = try graph.plan(a, &c, app, .{ .host = host, .target = host });
        const windows = mem.find(u8, host, "windows") != null;
        try t.expectEqual(windows, uses(units, "kit-wine"));
        try t.expectEqual(!windows, uses(units, "kit-unixy"));
    }
}

const wasm = "cfg(target_arch=\"wasm32\")";
const uses_lib = [_][2]S{
    .{ "project.bl", "uses: (lib: \"1.0.0\")" },
    .{ "main.bl", "fn main() { lib::run(); }" },
};

/// A Cargo.lock that has only these names and versions.
fn cargoLock(comptime crates: []const [2]S) S {
    comptime var text: S = "version = 3\n";
    inline for (crates) |x| text = text ++ "\n[[package]]\nname = \"" ++ x[0] ++ "\"\nversion = \"" ++ x[1] ++
        "\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n";
    return text;
}

test "rust.package each build finds its answer among the pins of all platforms" {
    const held_back = [_][2]S{
        .{ "project.bl", "uses: (lib: \"1.0.0\", pinner: \"1.0.0\")" },
        .{ "app/main.bl", "fn main() { lib::run(); }" },
        .{ "tool/main.bl", "#[cfg(unix)] use pinner::run; fn main() {}" },
    };
    const windows_ahead = [_][2]S{
        .{ "project.bl", "uses: (lib: \"1.0.0\", winl: \"1.0.0\")" },
        .{ "app/main.bl", "#[cfg(windows)] use winl::run as w; fn main() { lib::run(); }" },
        .{ "tool/lib.bl", "" },
        .{ "Cargo.lock", cargoLock(&.{.{ "foo", "1.2.0" }}) },
    };
    const windows = "[target.'cfg(windows)'.dependencies]\n";
    const unix = "[target.'cfg(unix)'.dependencies]\n";
    // Where the newest zz does not go with what the last of these needs on unix.
    const any_foo = "[dependencies]\nfoo='1'\n";
    const chain = "[dependencies]\nfirst='1'\nsecond='1'\nthird='1'\n";
    const links = [_][2]S{
        .{ "first", "[dependencies]\nzz='1'\n" },
        .{ "second", any_foo },
        .{ "third", unix ++ "foo='>=1.5'\n" },
    };
    const zz = [_][2]S{ .{ "1.0.0", "" }, .{ "1.1.0", "[dependencies]\nfoo='>=1.2, <1.5'\n" } };
    for ([_]struct {
        files: []const [2]S = &held_back,
        lib: S = any_foo,
        crates: []const [2]S = &.{.{ "pinner", "[dependencies]\nfoo='=1.2.0'\n" }},
        foo: []const [2]S,
        zz: []const [2]S = &.{},
        pinned: []const S = &.{ "foo 1.2.0", "foo 1.5.0" },
        not_pinned: []const S = &.{"nix 1.0.0"},
    }{
        // One package of the project alone does not have what holds foo back.
        .{ .foo = &.{ .{ "1.2.0", "" }, .{ "1.5.0", unix ++ "nix='1'\n" } } },
        // So it is with what the closed version names by its place, and with what it cannot get at all.
        .{ .foo = &.{ .{ "1.2.0", "" }, .{ "1.5.0", unix ++ "nix={path='../nix'}\n" } } },
        .{ .foo = &.{ .{ "1.2.0", "" }, .{ "1.5.0", unix ++ "gone={git='https://test.invalid/gone'}\n" } } },
        // Cargo.lock wants another version than what Windows needs.
        .{
            .files = &windows_ahead,
            .crates = &.{.{ "winl", "[dependencies]\nfoo='1.4'\n" }},
            .foo = &.{ .{ "1.2.0", "" }, .{ "1.5.0", unix ++ "nix='1'\n" } },
        },
        // The same, and the newer version serves all. Then nothing uses the older one.
        .{
            .files = &windows_ahead,
            .crates = &.{.{ "winl", "[dependencies]\nfoo='1.4'\n" }},
            .foo = &.{ .{ "1.2.0", "" }, .{ "1.5.0", "" } },
            .pinned = &.{"foo 1.5.0"},
            .not_pinned = &.{"foo 1.2.0"},
        },
        // Three versions, one for each system. Linux finds two of them closed before it comes to its own.
        .{
            .files = &.{
                .{ "project.bl", "uses: (lib: \"1.0.0\", low: \"1.0.0\", mid: \"1.0.0\")" },
                .{ "app/main.bl", "fn main() { lib::run(); }" },
                .{
                    "tool/main.bl",
                    "#[cfg(target_os=\"linux\")] use low::run; #[cfg(target_os=\"macos\")] use mid::run; fn main() {}",
                },
            },
            .crates = &.{
                .{ "low", "[dependencies]\nfoo='=1.2.0'\n" },
                .{ "mid", "[dependencies]\nfoo='=1.4.0'\n" },
            },
            .foo = &.{
                .{ "1.2.0", windows ++ "win='1'\n" },
                .{ "1.4.0", "[target.'cfg(target_os=\"linux\")'.dependencies]\nnix='1'\n" },
                .{ "1.6.0", unix ++ "nix='1'\n" },
            },
            .pinned = &.{ "foo 1.2.0", "foo 1.4.0", "foo 1.6.0" },
            .not_pinned = &.{ "nix 1.0.0", "win 1.0.0" },
        },
        // The conflict over the older foo is not about zz. That over the newer one was, and it is why foo is older.
        .{
            .lib = chain,
            .crates = &(links ++ .{[2]S{ "pinner", "[dependencies]\nzz='=1.0.0'\n" }}),
            .foo = &.{ .{ "1.2.0", "" }, .{ "1.5.0", "" } },
            .zz = &zz,
            .pinned = &.{ "foo 1.2.0", "foo 1.5.0", "zz 1.0.0", "zz 1.1.0" },
        },
        .{
            .files = &.{
                .{ "project.bl", "uses: (lib: \"1.0.0\", winl: \"1.0.0\")" },
                .{ "app/main.bl", "#[cfg(windows)] use winl::run as w; fn main() { lib::run(); }" },
                .{ "tool/lib.bl", "" },
                .{ "Cargo.lock", cargoLock(&.{ .{ "zz", "1.0.0" }, .{ "foo", "1.5.0" } }) },
            },
            .lib = chain,
            .crates = &(links ++ .{[2]S{ "winl", "[dependencies]\nzz='1.1'\n" }}),
            .foo = &.{ .{ "1.2.0", "" }, .{ "1.5.0", "" } },
            .zz = &zz,
            .pinned = &.{ "foo 1.2.0", "foo 1.5.0", "zz 1.0.0", "zz 1.1.0" },
        },
    }) |case| {
        var f: Fixture = try .init(case.files);
        defer f.deinit();
        try f.crate("lib", case.lib);
        for (case.crates) |x| try f.crate(x[0], x[1]);
        for ([_]S{ "nix", "win" }) |name| try f.crate(name, "");
        for (case.foo) |x| try f.crateAt("foo", x[0], x[1]);
        for (case.zz) |x| try f.crateAt("zz", x[0], x[1]);
        var c = try f.cache();
        errdefer debug.print("foo {s} with {s}, lib with {s}: {s}\n", .{
            case.foo[1][0],
            case.foo[1][1],
            case.lib,
            c.clash,
        });
        try updateLock(f.arena.allocator(), &c, try f.root());
        try t.expectEqualStrings("", c.note);
        const pinned = try f.pins();
        for (case.pinned) |x| try t.expect(pinned.contains(x));
        for (case.not_pinned) |x| try t.expect(!pinned.contains(x));
        try f.proved(&.{ "app", "tool" });
    }
}

test "rust.package a build says what the lock lacks" {
    var f: Fixture = try .init(&uses_lib);
    defer f.deinit();
    const a = f.arena.allocator();
    try f.crate("lib", "");
    var c = try f.cache();
    try updateLock(a, &c, try f.root());
    try f.crate("lib", "[dependencies]\nextra='1'\n");
    try f.crate("extra", "");
    var changed = try f.cache();
    try t.expectError(error.StaleProjectLock, graph.plan(a, &changed, try f.root(), .own));
    try t.expectEqualStrings(try fmt.allocPrint(
        a,
        "lib 1.0.0 needs extra 1, and blaze.lock pins no version that fits\nstale blaze.lock, run blaze lock {s}",
        .{try f.root()},
    ), changed.clash);

    // This crate is not fetched yet either.
    try f.write("project.bl", "uses: (lib: \"1.0.0\", new: \"1.0.0\")");
    try f.write("main.bl", "fn main() { lib::run(); new::run(); }");
    try f.crate("lib", "");
    var added = try f.cache();
    try t.expectError(error.StaleProjectLock, graph.plan(a, &added, try f.root(), .own));
    try t.expect(mem.find(u8, added.clash, "new") != null);

    // What this machine cannot read says nothing about the lock.
    if (!Io.File.Permissions.has_executable_bit) return;
    try f.write("new", "");
    try f.tmp.dir.setFilePermissions(t.io, "new", .fromMode(0), .{});
    if (f.tmp.dir.access(t.io, "new", .{ .read = true })) |_| return else |_| {}
    var closed = try f.cache();
    try t.expectError(error.AccessDenied, graph.plan(a, &closed, try f.root(), .own));
}

test "rust.package a lock is stale if a crate that lies in the project has another version" {
    var f: Fixture = try .init(&uses_lib);
    defer f.deinit();
    const a = f.arena.allocator();
    try f.crate("lib", "[dependencies]\nfoo='1'\n");
    try f.crateAt("foo", "1.5.0", "");
    var c = try f.cache();
    try updateLock(a, &c, try f.root());
    try f.tmp.dir.rename("vendor/foo-1.5.0", f.tmp.dir, "vendor/foo-1.6.0", t.io);
    try f.crateAt("foo", "1.6.0", "");
    var changed = try f.cache();
    try t.expectError(error.StaleProjectLock, graph.plan(a, &changed, try f.root(), .own));
}

test "rust.package a lock is stale also if a version for another platform fails in its own way" {
    var f: Fixture = try .init(&.{
        .{ "project.bl", "uses: (lib: \"1.0.0\", pinner: \"1.0.0\")" },
        .{ "main.bl", "#[cfg(windows)] use pinner::run as x; fn main() { lib::run(); }" },
    });
    defer f.deinit();
    const a = f.arena.allocator();
    try f.crate("lib", "[dependencies]\nfoo='1'\n[features]\nx=['foo/x']\n");
    try f.crate("pinner", "[dependencies]\nfoo='=1.2.0'\n");
    try f.crateAt("foo", "1.2.0", "[features]\nx=[]\n[target.'cfg(unix)'.dependencies]\ngone={path='gone'}\n");
    try f.crateAt("foo", "1.5.0", "[dependencies]\nextra={version='1', optional=true}\n[features]\nx=['dep:extra']\n");
    try f.crate("extra", "");
    var c = try f.cache();
    try updateLock(a, &c, try f.root());
    try f.write("project.bl", "uses: (lib: (version: \"1.0.0\", features: [\"x\"]), pinner: \"1.0.0\")");
    const linux = "x86_64-unknown-linux-gnu";
    var changed = try f.cache();
    const opts: graph.Options = .{ .host = linux, .target = linux };
    try t.expectError(error.StaleProjectLock, graph.plan(a, &changed, try f.root(), opts));
    var again = try f.cache();
    try updateLock(a, &again, try f.root());
    try t.expect(uses(try f.plan(linux, linux), "extra"));
}

test "rust.package an error of the project itself is not a stale lock" {
    var f: Fixture = try .init(&.{
        .{ "project.bl", "uses: (p: \"1.0.0\", q: \"1.0.0\")" },
        .{ "a/main.bl", "fn main() { q::run(); }" },
        .{ "b/main.bl", "fn main() { p::run(); q::run(); }" },
    });
    defer f.deinit();
    const a = f.arena.allocator();
    try f.crate("p", "[dependencies]\nfoo='1'\n");
    try f.crate("q", "[dependencies]\nfoo={version='>=1', features=['y']}\n");
    try f.crateAt("foo", "1.2.0", "");
    try f.crateAt("foo", "2.0.0", "[features]\ny=[]\n");
    var c = try f.cache();
    try updateLock(a, &c, try f.root());
    try t.expectEqualStrings("", c.note);
    // By itself, b takes the foo of p for q as well, with or without a lock.
    var alone = try f.cache();
    const b = try join(a, &.{ try f.root(), "b" });
    try t.expectError(error.UnknownFeature, graph.plan(a, &alone, b, .own));
    try t.expectEqualStrings(
        try fmt.allocPrint(a, "foo 1.2.0 has no feature y\nblaze lock {s} looks for newer versions", .{try f.root()}),
        alone.clash,
    );
    for ([_]struct { uses: S, err: anyerror, why: S }{
        .{
            .uses = "uses: (p: (version: \"1.0.0\", features: [\"nope\"]), q: \"1.0.0\")",
            .err = error.UnknownFeature,
            .why = try fmt.allocPrint(
                a,
                "p 1.0.0 has no feature nope\nblaze lock {s} looks for newer versions",
                .{try f.root()},
            ),
        },
        .{
            .uses = "uses: (p: \"1.0.0\", q: \"1.0.1\")",
            .err = error.VersionConflict,
            .why = try fmt.allocPrint(
                a,
                "a 0.0.0 needs q =1.0.1, and no version fits\nblaze lock {s} looks for newer versions",
                .{try f.root()},
            ),
        },
    }) |case| {
        try f.write("project.bl", case.uses);
        var changed = try f.cache();
        errdefer debug.print("{s}\n", .{changed.clash});
        try t.expectError(case.err, graph.plan(a, &changed, try f.root(), .own));
        try t.expectEqualStrings(case.why, changed.clash);
    }
}

test "rust.package a build without an answer is left out of a project lock, unless this machine makes it for itself" {
    const Case = struct {
        /// Of the manifest of lib, where `{s}` is the condition.
        lib: S,
        /// What lies beside it.
        crates: []const [2]S = &.{},
        err: anyerror,
        why: S,
    };
    const on = "[target.'{s}'.dependencies]\n";
    for ([_]Case{
        .{
            .lib = on ++ "old='2'\n",
            .crates = &.{.{ "old", "" }},
            .err = error.VersionConflict,
            .why = "lib 1.0.0 needs old 2, and no version fits",
        },
        .{
            .lib = "[dependencies]\nold='=1.0.0'\n" ++ on ++ "next='1'\n",
            .crates = &.{ .{ "old", "" }, .{ "next", "[dependencies]\nold='1.1'\n" } },
            .err = error.VersionConflict,
            .why = "next 1.0.0 needs old 1.1, which no version chosen for another package is: 1.0.0",
        },
        .{
            .lib = on ++ "old={version='1', features=['x']}\n",
            .crates = &.{.{ "old", "" }},
            .err = error.UnknownFeature,
            .why = "old 1.0.0 has no feature x",
        },
        .{
            .lib = on ++ "old='1'\nnext='1'\n",
            .crates = &.{ .{ "old", "links='z'\n" }, .{ "next", "links='z'\n" } },
            .err = error.LinksConflict,
            .why = "old 1.0.0 and next 1.0.0 both link z, and only one package may",
        },
        .{
            .lib = on ++ "old={git='https://test.invalid/old'}\n",
            .err = error.MissingGitPin,
            .why = "lib 1.0.0 needs old",
        },
        .{
            .lib = on ++ "old={path='gone'}\n",
            .err = error.FileNotFound,
            .why = "lib 1.0.0 needs old",
        },
        .{
            .lib = on ++ "old='1'\n",
            .crates = &.{.{ "old", "[dependencies]\nx={version='1',registry='corp'}\n" }},
            .err = error.AlternateRegistry,
            .why = "lib 1.0.0 needs old 1",
        },
        .{
            .lib = on ++ "old='1'\n",
            .crates = &.{.{ "old", "[features]\ndefault=['dep:nope']\n" }},
            .err = error.UnknownFeatureDependency,
            .why = "old 1.0.0",
        },
        .{
            .lib = on ++ "old='1'\n",
            .crates = &.{ .{ "old", "[lib]\nname='other'\n[dependencies]\nx='1'\ny='1'\n" }, .{
                "x",
                "[lib]\nname='same'\n",
            }, .{ "y", "[lib]\nname='same'\n" } },
            .err = error.AmbiguousExtern,
            .why = "old 1.0.0 has two crates of the name same",
        },
        .{
            .lib = on ++ "old='1'\n",
            .crates = &.{.{ "old", "[target.'cfg(bogus(x))'.dependencies]\nx='1'\n" }},
            .err = error.UnsupportedTargetPredicate,
            .why = "old 1.0.0 has the condition cfg(bogus(x))",
        },
    }) |case| {
        for ([_]bool{ false, true }) |own| {
            var f: Fixture = try .init(&uses_lib);
            defer f.deinit();
            const a = f.arena.allocator();
            const there = if (own) "cfg(not(target_arch=\"wasm32\"))" else wasm;
            try f.crate("lib", try mem.replaceOwned(u8, a, case.lib, "{s}", there));
            for (case.crates) |x| try f.crate(x[0], x[1]);
            var c = try f.cache();
            errdefer debug.print("{t}: {s}{s}\n", .{ case.err, c.clash, c.note });
            const locked = updateLock(a, &c, try f.root());
            if (own) {
                try t.expectError(case.err, locked);
                try t.expectEqualStrings(case.why, c.clash);
                try t.expectError(error.FileNotFound, f.lock());
                continue;
            }
            try locked;
            try t.expectEqualStrings(try fmt.allocPrint(a,
                \\note: blaze.lock leaves out the builds without an answer:
                \\  {t}: {s}
                \\    wasm32-unknown-unknown, wasm32-wasip1 on every machine: every build
            , .{ case.err, case.why }), c.note);
            try t.expect((try f.pins()).contains("lib 1.0.0"));
            _ = try f.plan(m.machine, m.machine);
        }
    }
}

test "rust.package a library that is only a program is left out by its name" {
    var f: Fixture = try .init(&uses_lib);
    defer f.deinit();
    const a = f.arena.allocator();
    try f.crate("lib", "[target.'" ++ wasm ++ "'.dependencies]\nold='1'\n");
    try f.crate("old", "");
    try f.write("vendor/old/src/main.rs", "fn main() {}");
    try f.tmp.dir.deleteFile(t.io, "vendor/old/src/lib.rs");
    var c = try f.cache();
    try updateLock(a, &c, try f.root());
    try t.expect(mem.find(u8, c.note, "\n  MissingLibraryTarget: old 1.0.0 has no library\n") != null);
}

test "rust.package the note of a project lock says which builds have no answer" {
    // A machine that this one is not.
    const mac = mem.find(u8, m.machine, "apple") == null;
    const other = if (mac) "aarch64-apple-darwin" else "x86_64-pc-windows-msvc";
    var f: Fixture = try .init(&.{
        .{ "project.bl", "uses: (lib: \"1.0.0\", odd: \"1.0.0\")" },
        .{ "one/lib.bl", "#[cfg(target_os=\"wasi\")] use two::x; pub fn y() { lib::run(); }" },
        .{ "two/lib.bl", "use one::y; pub fn x() {} #[cfg(all(test, target_os=\"unknown\"))] use odd::run;" },
    });
    defer f.deinit();
    const system = if (mac) "macos" else "windows";
    try f.crate("lib", try fmt.allocPrint(
        f.arena.allocator(),
        "[target.'cfg(target_os=\"{s}\")'.build-dependencies]\nold='2'\n",
        .{system},
    ));
    try f.crate("odd", "[dependencies]\nold='3'\n");
    try f.crate("old", "");
    var c = try f.cache();
    var online = try f.cache();
    try updateLockFrom(f.arena.allocator(), &c, &online, try f.root());
    errdefer debug.print("{s}\n", .{c.note});
    // Every crate is of the project itself, so the registry has nothing newer and is not asked.
    try t.expectEqualStrings("", online.note);
    var machines: ArrayList(S) = .empty;
    const a = f.arena.allocator();
    for (m.machines) |x| if (!eq(x, other)) try machines.append(a, x);
    const rest = try mem.join(a, ", ", machines.items);
    // The host is asked first, and what it cannot build says nothing of the target.
    const at_host = try fmt.allocPrint(a,
        \\  VersionConflict: lib 1.0.0 needs old 2, and no version fits
        \\    every target on {s}: every build
    , .{other});
    const at_tests = try fmt.allocPrint(a,
        \\  VersionConflict: odd 1.0.0 needs old 3, and no version fits
        \\    wasm32-unknown-unknown on {s}: tests, tests with all features
    , .{rest});
    for ([_]S{ at_host, at_tests }) |part| try t.expect(mem.find(u8, c.note, part) != null);
    // The cycle has a line for each step, and each is under the reason.
    const cycle = mem.find(u8, c.note, "\n  PackageCycle: one -> two -> one\n  one uses two at ").?;
    const after = c.note[cycle..];
    try t.expect(mem.find(u8, after, "\n  two uses one at ") != null);
    try t.expect(mem.find(
        u8,
        after,
        try fmt.allocPrint(a, "\n    wasm32-wasip1 on {s}: every build", .{rest}),
    ) != null);
    _ = try f.plan(m.machine, m.machine);
    _ = try f.plan(m.machine, "wasm32-unknown-unknown");
}

test "rust.package the note of the project stands also where this machine has no answer" {
    var f: Fixture = try .init(&uses_lib);
    defer f.deinit();
    try f.write("Cargo.toml", "");
    try f.crate("lib", "[dependencies]\nold='2'\n");
    try f.crate("old", "");
    var c = try f.cache();
    try t.expectError(error.VersionConflict, updateLock(f.arena.allocator(), &c, try f.root()));
    try t.expect(mem.find(u8, c.note, "project.bl takes precedence") != null);
}

/// What is known of the registry: an index and unpacked sources in `place`.
const Registry = struct {
    f: *Fixture,
    place: S,

    fn publish(r: Registry, name: S, number: S, rest: S) !void {
        const a = r.f.arena.allocator();
        const file = try join(a, &.{ r.place, "index", name });
        const old = r.f.tmp.dir.readFileAlloc(t.io, file, a, .limited(1 << 16)) catch |err|
            if (err == error.FileNotFound) "" else return err;
        const row = "{s}{{\"name\":\"{s}\",\"vers\":\"{s}\",\"deps\":[],\"features\":{{}},\"yanked\":false}}\n";
        try r.f.write(file, try fmt.allocPrint(a, row, .{ old, name, number }));
        const dir = try fmt.allocPrint(a, "{s}/src/{s}-{s}", .{ r.place, name, number });
        try r.f.library(dir, name, number, rest);
    }

    fn cache(r: Registry) !graph.Cache {
        const a = r.f.arena.allocator();
        var c = try r.f.cache();
        c.src_dir = try join(a, &.{ try r.f.root(), r.place, "src" });
        c.index_dir = try join(a, &.{ try r.f.root(), r.place, "index" });
        return c;
    }
};

test "rust.package a project lock asks for newer versions before it leaves a build out, and does without" {
    const Want = struct { dep: S, newer: S = "", err: anyerror };
    for ([_]Want{
        .{ .dep = "old='1.1'\n", .err = error.VersionConflict },
        .{ .dep = "old={version='1', features=['x']}\n", .newer = "[features]\nx=[]\n", .err = error.UnknownFeature },
        .{ .dep = "old='1'\nnext='1'\n", .err = error.LinksConflict },
    }) |case| {
        var f: Fixture = try .init(&uses_lib);
        defer f.deinit();
        const a = f.arena.allocator();
        const old: Registry = .{ .f = &f, .place = "p/vendor/old" };
        const new: Registry = .{ .f = &f, .place = "p/vendor/new" };
        const lib = try mem.concat(a, u8, &.{ "[target.'", wasm, "'.dependencies]\n", case.dep });
        for ([_]Registry{ old, new }) |r| {
            try r.publish("lib", "1.0.0", lib);
            try r.publish("next", "1.0.0", "links='z'\n");
            try r.publish("old", "1.0.0", if (case.err == error.LinksConflict) "links='z'\n" else "");
        }
        try new.publish("old", "1.1.0", case.newer);

        // The registry is out of reach: a file stands where the index has to go.
        var here = try old.cache();
        var env = try t.environ.createMap(a);
        var log: Io.Writer.Allocating = .init(a);
        var unreached = try old.cache();
        unreached.index_dir = try join(a, &.{ try f.root(), "main.bl", "index" });
        unreached.download = .{ .allocator = t.allocator, .log = &log.writer, .env = &env };
        try updateLockFrom(a, &here, &unreached, try f.root());
        try t.expect(mem.find(u8, here.note, try fmt.allocPrint(a, "\n  {t}: ", .{case.err})) != null);
        try t.expect(mem.find(u8, here.note, "\nnote: could not look for newer versions: NotDir: ") != null);
        try t.expectEqual(1, (try f.pins()).count());

        var again = try old.cache();
        var online = try new.cache();
        try updateLockFrom(a, &again, &online, try f.root());
        try t.expectEqualStrings("", again.note);
        try t.expect((try f.pins()).contains("old 1.1.0"));
    }
}

test "rust.package a project lock asks the registry for what this machine lacks, and says both reasons if that fails" {
    for ([_]struct { known: S, why: S }{
        .{ .known = "1.0.0", .why = "lib 1.0.0 needs old 1.1, and no version fits" },
        .{ .known = "", .why = "lib 1.0.0 needs old 1.1" },
    }) |case| {
        var f: Fixture = try .init(&uses_lib);
        defer f.deinit();
        const a = f.arena.allocator();
        const old: Registry = .{ .f = &f, .place = "p/vendor/old" };
        const new: Registry = .{ .f = &f, .place = "p/vendor/new" };
        for ([_]Registry{ old, new }) |r| try r.publish("lib", "1.0.0", "[dependencies]\nold='1.1'\n");
        if (case.known.len != 0) try old.publish("old", case.known, "");
        try new.publish("old", "1.1.0", "");

        // This one lacks another crate.
        const other: Registry = .{ .f = &f, .place = "p/vendor/other" };
        try other.publish("lib", "1.0.0", "[dependencies]\nnext='1'\n");
        var here = try old.cache();
        var worse = try other.cache();
        try t.expectError(error.MissingIndex, updateLockFrom(a, &here, &worse, try f.root()));
        try t.expectEqualStrings(
            try mem.concat(a, u8, &.{ case.why, "\nlib 1.0.0 needs next 1" }),
            here.clash,
        );
        try t.expectError(error.FileNotFound, f.lock());

        var again = try old.cache();
        var online = try new.cache();
        try updateLockFrom(a, &again, &online, try f.root());
        try t.expectEqualStrings("", again.clash);
        try t.expect((try f.pins()).contains("old 1.1.0"));
    }
}

test "rust.package a project that the compiler wrote about a package chooses as the package does" {
    var f: Fixture = try .init(&.{
        .{ "ws/project.bl", "uses: (lib: \"1.0.0\", pinner: \"1.0.0\")" },
        .{ "ws/app/lib.bl", "pub fn go() { lib::run(); }" },
        .{ "ws/tool/main.bl", "#[cfg(unix)] use pinner::run; fn main() {}" },
        .{ "call/main.bl", "fn main() { target::go(); }" },
    });
    defer f.deinit();
    const a = f.arena.allocator();
    const known: Registry = .{ .f = &f, .place = "registry" };
    try known.publish("foo", "1.2.0", "");
    try known.publish("foo", "1.5.0", "[target.'cfg(unix)'.dependencies]\nnix='1'\n");
    try known.publish("lib", "1.0.0", "[dependencies]\nfoo='1'\n");
    try known.publish("nix", "1.0.0", "");
    try known.publish("pinner", "1.0.0", "[dependencies]\nfoo='=1.2.0'\n");
    var c = try known.cache();
    try updateLock(a, &c, try join(a, &.{ try f.root(), "ws" }));
    const app = try join(a, &.{ try f.root(), "ws", "app" });
    const text = try std.json.Stringify.valueAlloc(a, try mem.concat(a, u8, &.{ "path:", app }), .{});
    try f.write("call/project.bl", try fmt.allocPrint(a, "uses: (target: {s})", .{text}));
    const linux = "x86_64-unknown-linux-gnu";
    for ([_]S{ "call", "ws/app" }) |dir| {
        var fresh = try known.cache();
        const place = try fs.path.resolveAlloc(a, &.{ try f.root(), dir });
        const units = try graph.plan(a, &fresh, place, .{ .host = linux, .target = linux });
        try t.expect(uses(units, "foo"));
        try t.expect(!uses(units, "nix"));
    }
    // This machine's index lacks a pinned version: the call says it as the package does.
    const less: Registry = .{ .f = &f, .place = "less" };
    try less.publish("lib", "1.0.0", "[dependencies]\nfoo='1'\n");
    try less.publish("pinner", "1.0.0", "[dependencies]\nfoo='=1.2.0'\n");
    try less.publish("foo", "1.1.0", "");
    for ([_]S{ "call", "ws/app" }) |dir| {
        var lacking = try less.cache();
        const place = try fs.path.resolveAlloc(a, &.{ try f.root(), dir });
        try t.expectError(error.MissingIndex, graph.plan(a, &lacking, place, .{ .host = linux, .target = linux }));
        try t.expectStringEndsWith(lacking.clash, try fmt.allocPrint(a, "\nrun blaze lock {s}/ws", .{try f.root()}));
    }
    // It takes what the package's project has in vendor/, here a crate that no index has.
    try f.write("ws/project.bl", "uses: (lib: \"1.0.0\")");
    try f.write("ws/tool/main.bl", "fn main() {}");
    try f.library("ws/vendor/foo-1.6.0", "foo", "1.6.0", "[dependencies]\nown='1'\n");
    try f.library("ws/vendor/own", "own", "1.0.0", "");
    var vendored = try known.cache();
    try updateLock(a, &vendored, try join(a, &.{ try f.root(), "ws" }));
    var called = try known.cache();
    const units = try graph.plan(a, &called, try join(a, &.{ try f.root(), "call" }), .own);
    try t.expect(uses(units, "own"));
    for (units) |unit| {
        if (eq(unit.package.name, "foo")) try t.expectEqualStrings("1.6.0", unit.package.version);
    }
    // It also uses a project whose crate is not fetched yet. The lock of the first does not hide what helps.
    try f.write("other/project.bl", "uses: (bar: \"1.0.0\")");
    try f.write("other/kit/lib.bl", "pub fn go() { bar::run(); }");
    const kit = try std.json.Stringify.valueAlloc(
        a,
        try mem.concat(a, u8, &.{ "path:", try f.root(), "/other/kit" }),
        .{},
    );
    try f.write("call/project.bl", try fmt.allocPrint(a, "uses: (target: {s}, kit: {s})", .{ text, kit }));
    try f.write("call/main.bl", "fn main() { target::go(); kit::go(); }");
    var both = try known.cache();
    const call = try join(a, &.{ try f.root(), "call" });
    try t.expectError(error.MissingIndex, graph.plan(a, &both, call, .own));
    try t.expect(mem.endsWith(u8, both.clash, try fmt.allocPrint(a, "\nrun blaze lock {s}", .{call})));
}

test "rust.package a project lock is not written while a source is missing" {
    var f: Fixture = try .init(&uses_lib);
    defer f.deinit();
    const a = f.arena.allocator();
    try f.crate("lib", "[target.'" ++ wasm ++ "'.dependencies]\nold='1'\n");
    var c = try f.cache();
    try t.expectError(error.MissingIndex, updateLock(a, &c, try f.root()));
    try t.expectEqualStrings(try fmt.allocPrint(a,
        \\MissingIndex: lib 1.0.0 needs old 1
        \\  wasm32-unknown-unknown on {s}: default features
    , .{m.machines[0]}), c.clash);
    try t.expectError(error.FileNotFound, f.lock());
}

test "rust.package a pin that this machine does not have is no stale lock, and blaze lock asks the registry for it" {
    for ([_]struct { req: S, here: S, pinned: S }{
        .{ .req = "1", .here = "1.2.0", .pinned = "1.5.0" },
        .{ .req = "1.2.0-beta.1", .here = "1.2.0-beta.1", .pinned = "1.2.0-beta.2" },
    }) |case| {
        var f: Fixture = try .init(&uses_lib);
        defer f.deinit();
        const a = f.arena.allocator();
        const old: Registry = .{ .f = &f, .place = "p/vendor/old" };
        const new: Registry = .{ .f = &f, .place = "p/vendor/new" };
        for ([_]Registry{ old, new }) |r| {
            try r.publish("lib", "1.0.0", try fmt.allocPrint(a, "[dependencies]\nfoo='{s}'\n", .{case.req}));
            try r.publish("foo", case.here, "");
        }
        try new.publish("foo", case.pinned, "");
        var other = try new.cache();
        try updateLock(a, &other, try f.root());
        const saved = try f.lock();
        var here = try old.cache();
        try t.expectError(error.MissingIndex, graph.plan(a, &here, try f.root(), .own));
        try t.expectEqualStrings(try fmt.allocPrint(
            a,
            "lib 1.0.0 needs foo {s}, and this machine does not have the {s} that blaze.lock pins\nrun blaze lock {s}",
            .{ case.req, case.pinned, try f.root() },
        ), here.clash);
        var again = try old.cache();
        var online = try new.cache();
        try updateLockFrom(a, &again, &online, try f.root());
        try t.expectEqualStrings(saved, try f.lock());

        // Without the registry it writes what this machine has, and says what it lacks.
        const nothing: Registry = .{ .f = &f, .place = "p/vendor/nothing" };
        var alone = try old.cache();
        var unreached = try nothing.cache();
        try updateLockFrom(a, &alone, &unreached, try f.root());
        try t.expectStringStartsWith(alone.note, try fmt.allocPrint(
            a,
            "note: this machine does not know foo {s}, which blaze.lock had\nnote: could not look for newer versions: ",
            .{case.pinned},
        ));
    }
}

test "rust.package a build does not take the pin of another platform for a newer one that this machine does not have" {
    var f: Fixture = try .init(&.{
        .{ "project.bl", "uses: (lib: \"1.0.0\", pinner: \"1.0.0\")" },
        .{ "main.bl", "#[cfg(windows)] use pinner::run as x; fn main() { lib::run(); }" },
    });
    defer f.deinit();
    const a = f.arena.allocator();
    const old: Registry = .{ .f = &f, .place = "p/vendor/old" };
    const new: Registry = .{ .f = &f, .place = "p/vendor/new" };
    for ([_]Registry{ old, new }) |r| {
        try r.publish("lib", "1.0.0", "[dependencies]\nfoo='1'\n");
        try r.publish("pinner", "1.0.0", "[dependencies]\nfoo='=1.2.0'\n");
        try r.publish("foo", "1.2.0", "");
    }
    try new.publish("foo", "1.4.0", "");
    try new.publish("foo", "1.5.0", "");
    var other = try new.cache();
    try updateLock(a, &other, try f.root());
    try t.expect((try f.pins()).contains("foo 1.2.0"));
    const linux: graph.Options = .{ .host = "x86_64-unknown-linux-gnu", .target = "x86_64-unknown-linux-gnu" };
    var here = try old.cache();
    try t.expectError(error.MissingIndex, graph.plan(a, &here, try f.root(), linux));
    try t.expect(mem.find(u8, here.clash, "does not have the 1.5.0 that blaze.lock pins") != null);
}

test "rust.package a build does not go back to an older crate where a pin that this machine does not have is the answer" {
    var f: Fixture = try .init(&.{
        .{ "project.bl", "uses: (top: \"1.0.0\", win: \"1.0.0\")" },
        .{ "main.bl", "#[cfg(windows)] use win::run as x; fn main() { top::run(); }" },
    });
    defer f.deinit();
    const a = f.arena.allocator();
    const old: Registry = .{ .f = &f, .place = "p/vendor/old" };
    const new: Registry = .{ .f = &f, .place = "p/vendor/new" };
    for ([_]Registry{ old, new }) |r| {
        try r.publish("top", "1.0.0", "[dependencies]\nmid='1'\n");
        try r.publish("mid", "1.1.0", "[dependencies]\nfoo='1'\n");
        try r.publish("mid", "1.0.0", "");
        try r.publish("win", "1.0.0", "[dependencies]\nfoo='=1.4.0'\nmid='=1.0.0'\n");
        // On Unix nothing has the sys that this wants.
        try r.publish("foo", "1.4.0", "[target.'cfg(unix)'.dependencies]\nsys='2'\n");
        try r.publish("sys", "1.0.0", "");
    }
    // Published later than 1.4.0.
    try new.publish("foo", "1.3.1", "");
    var other = try new.cache();
    try updateLock(a, &other, try f.root());
    const linux: graph.Options = .{ .host = "x86_64-unknown-linux-gnu", .target = "x86_64-unknown-linux-gnu" };
    var current = try new.cache();
    const units = try graph.plan(a, &current, try f.root(), linux);
    for (units) |unit| {
        if (eq(unit.package.name, "foo")) try t.expectEqualStrings("1.3.1", unit.package.version);
    }
    try t.expect(uses(units, "foo"));
    var here = try old.cache();
    try t.expectError(error.MissingIndex, graph.plan(a, &here, try f.root(), linux));
    try t.expect(mem.find(u8, here.clash, "does not have the 1.3.1 that blaze.lock pins") != null);
}
