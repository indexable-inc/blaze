//! Target paths are relative to the manifest. A bin's target name keeps hyphens.
const std = @import("std");
const toml = @import("toml.zig");
const m = @import("model.zig");
const extensions = @import("../paths.zig").extensions;
const S = m.S;
const A = std.mem.Allocator;
const Io = std.Io;
const Table = toml.Table;
const fmt = std.fmt;
const mem = std.mem;

const build_name = "build";
const Targets = std.ArrayList(m.Target);

pub fn discover(a: A, io: Io, src: S, p: m.Package) ![]const m.Target {
    return discoverTables(a, io, try toml.parse(a, src), p);
}

pub fn discoverTables(a: A, io: Io, tables: []const Table, p: m.Package) ![]const m.Target {
    var package: ?Table = null;
    var lib: ?Table = null;
    var bin_count: usize = 0;
    var infer_bin_paths = false;
    for (tables) |t| {
        if (t.is("package") or t.is("project")) package = t;
        if (t.is("lib")) {
            if (lib != null) return error.DuplicateLibrary;
            lib = t;
        }
        if (t.is("bin")) {
            bin_count += 1;
            if (t.get("path") == null) infer_bin_paths = true;
        }
    }
    const pkg = package orelse return error.MissingPackage;
    const dir = try Io.Dir.cwd().openDir(io, p.dir, .{});
    defer dir.close(io);
    const source: Source = .{ .a = a, .io = io, .dir = dir, .package = p };
    var out: Targets = .empty;
    if (try source.script(pkg)) |script| try out.append(a, script);
    const first = out.items.len;
    if (try source.library(pkg, lib)) |target| try out.append(a, target);
    const auto = try flag(pkg, "autobins", p.edition != .rust2015 or bin_count == 0);
    if (auto or bin_count > 0) {
        const candidates = if (auto or infer_bin_paths) try source.binaries() else &.{};
        try source.merge(&out, tables, candidates, auto, .bin);
    }
    if (out.items.len == first and !try source.others(pkg, tables)) return error.NoBuildTargets;
    return out.items;
}

/// The programs of `tests/`, and those that the manifest names. Only a root's are ever built, so `discover` leaves them
/// out.
pub fn integration(a: A, io: Io, tables: []const Table, p: m.Package) ![]const m.Target {
    var package: ?Table = null;
    var named: usize = 0;
    for (tables) |t| {
        if (t.is("package") or t.is("project")) package = t;
        named += @intFromBool(t.is("test"));
    }
    const pkg = package orelse return error.MissingPackage;
    const dir = try Io.Dir.cwd().openDir(io, p.dir, .{});
    defer dir.close(io);
    const source: Source = .{ .a = a, .io = io, .dir = dir, .package = p };
    const auto = try flag(pkg, "autotests", p.edition != .rust2015 or named == 0);
    if (!auto and named == 0) return &.{};
    var candidates: Targets = .empty;
    try source.below(&candidates, "tests", .@"test");
    var out: Targets = .empty;
    try source.merge(&out, tables, candidates.items, auto, .@"test");
    return out.items;
}

pub const Layout = struct {
    /// The crate names of the library and of `main`.
    library: S,
    program: S,
    lib: ?S,
    main: ?S,
    /// Programs and tests are built only for the package that a command is about.
    programs: bool,
    tests: bool,
};

/// The targets that the folders of a package say, without a manifest.
pub fn laid(a: A, io: Io, package: S, l: Layout) ![]const m.Target {
    const dir = try Io.Dir.cwd().openDir(io, package, .{});
    defer dir.close(io);
    const source: Source = .{ .a = a, .io = io, .dir = dir, .package = .{ .name = l.library, .version = "" } };
    var out: Targets = .empty;
    if (try source.default(build_name)) |path| {
        try out.append(a, .{ .kind = .build, .name = "build-script-build", .path = path });
    }
    if (l.lib) |path| try out.append(a, .{ .kind = .lib, .name = l.library, .path = path });
    const kinds = [_]struct { bool, S, @FieldType(m.Target, "kind") }{
        .{ l.programs, "src/bin", .bin },
        .{ l.tests, "tests", .@"test" },
    };
    inline for (comptime [_]S{ "src/bin", "tests" }, kinds) |folder, kind| {
        if (kind[0]) {
            const first = out.items.len;
            if (kind[2] == .bin) {
                if (l.main) |path| try out.append(a, .{ .kind = .bin, .name = l.program, .path = path });
            }
            try source.below(&out, folder, kind[2]);
            const made = out.items[first..];
            mem.sort(m.Target, made, {}, Source.less);
            for (made, 0..) |t, i| if (i > 0 and eq(t.name, made[i - 1].name)) return error.AmbiguousBinary;
        }
    }
    return out.items;
}

/// Cargo's `test` and `harness` of a target.
fn testsOf(t: Table) !m.Tests {
    if (!try flag(t, "test", true)) return .none;
    return if (try flag(t, "harness", true)) .harness else .own;
}

fn eq(a: S, b: S) bool {
    return mem.eql(u8, a, b);
}

fn flag(t: Table, key: S, default: bool) !bool {
    const field = t.field(key) orelse return default;
    if (!field.quoted and field.array == null) {
        if (eq(field.value, "true")) return true;
        if (eq(field.value, "false")) return false;
    }
    return error.InvalidTargetFlag;
}

fn edition(t: Table) !?m.Edition {
    const value = t.get("edition") orelse return null;
    return @import("../edition.zig").manifest(value) orelse error.InvalidTargetEdition;
}

fn procMacro(t: Table) !bool {
    const proc = try flag(t, "proc-macro", try flag(t, "proc_macro", false));
    const types = t.list("crate-type") orelse t.list("crate_type") orelse return proc;
    for (types) |kind| {
        if (eq(kind, "proc-macro")) {
            if (types.len != 1) return error.MixedProcMacroTypes;
            return true;
        }
        if (!eq(kind, "lib") and
            !eq(kind, "rlib") and
            !eq(kind, "dylib") and
            !eq(kind, "cdylib") and
            !eq(kind, "staticlib"))
        {
            return error.InvalidLibraryType;
        }
    }
    if (proc and types.len > 0) return error.MixedProcMacroTypes;
    return proc;
}

fn requirements(t: Table) ![]const S {
    if (try flag(t, "proc-macro", try flag(t, "proc_macro", false))) return error.BinaryProcMacro;
    if (t.field("crate-type") orelse t.field("crate_type")) |f| {
        const types = f.array orelse return error.InvalidBinaryType;
        for (types) |kind| {
            if (!eq(kind, "bin")) return error.InvalidBinaryType;
        }
    }
    const required = t.field("required-features") orelse t.field("required_features") orelse return &.{};
    return required.array orelse error.InvalidRequiredFeatures;
}

/// Target paths use `/` on every system, so a written path and a discovered one
/// for the same file are equal.
fn manifestPath(a: A, path: S) !S {
    return std.fs.path.resolvePosix(a, &.{try @import("../paths.zig").slashed(a, path)});
}

const Source = struct {
    a: A,
    dir: Io.Dir,
    io: Io,
    package: m.Package,

    fn file(self: Source, path: S) !bool {
        if (mem.indexOfScalar(u8, path, 0) != null) return error.InvalidTargetPath;
        const stat = self.dir.statFile(self.io, path, .{}) catch |err| switch (err) {
            error.FileNotFound => return false,
            else => return err,
        };
        return stat.kind == .file;
    }

    /// The file that `stem` names with one of the extensions of a source file.
    fn default(self: Source, stem: S) !?S {
        for (extensions) |ext| {
            const path = try mem.concat(self.a, u8, &.{ stem, ext });
            if (try self.file(path)) return path;
        }
        return null;
    }

    fn explicit(self: Source, path: S) !S {
        if (path.len == 0 or !try self.file(path)) return error.MissingTargetFile;
        return manifestPath(self.a, path);
    }

    fn script(self: Source, pkg: Table) !?m.Target {
        const path: S = blk: {
            // Even build=false cannot hide a script in this edition.
            if (self.package.edition == .blaze2027) {
                if (try self.default(build_name)) |found| break :blk found;
            }
            if (pkg.field(build_name)) |field| {
                if (field.quoted) break :blk try self.explicit(field.value);
                if (!try flag(pkg, build_name, true)) return null;
                break :blk try self.explicit("build.rs");
            }
            if (!try self.file("build.rs")) return null;
            break :blk "build.rs";
        };
        const name = try fmt.allocPrint(self.a, "build-script-{s}", .{std.fs.path.stem(path)});
        return .{ .name = name, .kind = .build, .path = path };
    }

    fn library(self: Source, pkg: Table, lib: ?Table) !?m.Target {
        if (lib == null and !try flag(pkg, "autolib", true)) return null;
        const path: S = blk: {
            if (lib) |t| {
                if (t.get("path")) |path| break :blk try self.explicit(path);
            }
            if (try self.default("src/lib")) |path| break :blk path;
            const t = lib orelse return null;
            if (self.package.edition == .rust2015) {
                const legacy = try fmt.allocPrint(self.a, "src/{s}.rs", .{t.get("name") orelse self.package.name});
                if (try self.file(legacy)) break :blk legacy;
            }
            return error.MissingLibraryPath;
        };
        const name: S = blk: {
            if (lib) |t| {
                if (t.get("name")) |name| {
                    if (name.len == 0 or mem.indexOfScalar(u8, name, '-') != null) return error.InvalidLibraryName;
                    break :blk name;
                }
            }
            const name = try self.a.dupe(u8, self.package.name);
            mem.replaceScalar(u8, name, '-', '_');
            break :blk name;
        };
        return .{
            .kind = if (lib != null and try procMacro(lib.?)) .proc_macro else .lib,
            .edition = if (lib) |t| try edition(t) else null,
            .name = name,
            .path = path,
            .tests = if (lib) |t| try testsOf(t) else .harness,
        };
    }

    fn binaries(self: Source) ![]const m.Target {
        var bins: Targets = .empty;
        if (try self.default("src/main")) |path| {
            try bins.append(self.a, .{ .kind = .bin, .name = self.package.name, .path = path });
        }
        try self.below(&bins, "src/bin", .bin);
        return bins.items;
    }

    fn others(self: Source, pkg: Table, tables: []const Table) !bool {
        var found: Targets = .empty;
        inline for (.{ "test", "example", "bench" }, .{ "tests", "examples", "benches" }) |kind, folder| {
            for (tables) |t| if (t.is(kind)) return true;
            if (try flag(pkg, "auto" ++ folder, true)) try self.below(&found, folder, .@"test");
        }
        return found.items.len != 0;
    }

    /// Each file of `folder`, and each folder in it with a `main` in it.
    fn below(self: Source, out: *Targets, comptime folder: S, kind: @FieldType(m.Target, "kind")) !void {
        const dir = self.dir.openDir(self.io, folder, .{ .iterate = true }) catch |err| switch (err) {
            error.FileNotFound => return,
            else => return err,
        };
        defer dir.close(self.io);
        var it = dir.iterate();
        while (try it.next(self.io)) |entry| {
            if (entry.name.len == 0 or entry.name[0] == '.') continue;
            const what = switch (entry.kind) {
                .sym_link, .unknown => (try dir.statFile(self.io, entry.name, .{})).kind,
                else => entry.kind,
            };
            const target: m.Target = switch (what) {
                .file => blk: {
                    for (extensions) |ext| {
                        if (mem.endsWith(u8, entry.name, ext)) break;
                    } else continue;
                    const path = try fmt.allocPrint(self.a, folder ++ "/{s}", .{entry.name});
                    break :blk .{ .kind = kind, .name = std.fs.path.stem(path), .path = path };
                },
                .directory => blk: {
                    const path = try self.default(try fmt.allocPrint(
                        self.a,
                        folder ++ "/{s}/main",
                        .{entry.name},
                    )) orelse continue;
                    break :blk .{ .kind = kind, .name = path[folder.len + 1 ..][0..entry.name.len], .path = path };
                },
                else => continue,
            };
            try out.append(self.a, target);
        }
    }

    fn merge(
        self: Source,
        out: *Targets,
        tables: []const Table,
        candidates: []const m.Target,
        auto: bool,
        comptime kind: @FieldType(m.Target, "kind"),
    ) !void {
        const first = out.items.len;
        var inferred: std.StringHashMapUnmanaged(?S) = .empty;
        for (candidates) |candidate| {
            const entry = try inferred.getOrPut(self.a, candidate.name);
            entry.value_ptr.* = if (entry.found_existing) null else candidate.path;
        }
        var names: std.StringHashMapUnmanaged(void) = .empty;
        var paths: std.StringHashMapUnmanaged(void) = .empty;
        for (tables) |t| {
            if (!t.is(@tagName(kind))) continue;
            const name = t.get("name") orelse return error.MissingBinaryName;
            if (name.len == 0) return error.MissingBinaryName;
            if ((try names.getOrPut(self.a, name)).found_existing) return error.DuplicateBinary;
            const path: S = blk: {
                if (t.get("path")) |path| break :blk try self.explicit(path);
                if (inferred.get(name)) |unique| break :blk unique orelse return error.AmbiguousBinary;
                if (kind == .bin and self.package.edition == .rust2015 and try self.file("src/main.rs")) {
                    break :blk "src/main.rs";
                }
                return error.MissingBinaryPath;
            };
            try paths.put(self.a, path, {});
            try out.append(self.a, .{
                .kind = kind,
                .path = path,
                .name = name,
                .edition = try edition(t),
                .required = try requirements(t),
                .tests = try testsOf(t),
            });
        }
        // An explicit entry can rename the inferred target or move it to another path.
        if (auto) {
            for (candidates) |candidate| {
                if (names.contains(candidate.name) or paths.contains(candidate.path)) continue;
                try out.append(self.a, candidate);
            }
        }
        const bins = out.items[first..];
        mem.sort(m.Target, bins, {}, less);
        for (bins, 0..) |bin, i| {
            if (i > 0 and eq(bin.name, bins[i - 1].name)) return error.AmbiguousBinary;
        }
    }

    fn less(_: void, l: m.Target, r: m.Target) bool {
        return mem.lessThan(u8, l.name, r.name);
    }
};

test "rust.package explicit targets and file discovery by edition" {
    const testing = std.testing;
    const io = testing.io;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "src/bin/tool");
    for ([_]S{
        "build.rs",          "src/lib.rs",         "src/main.rs", "src/bin/tool/main.rs",
        "src/bin/helper.rs", "src/bin/.hidden.rs",
    }) |path| {
        try tmp.dir.writeFile(io, .{ .sub_path = path, .data = "" });
    }
    const dir = try tmp.dir.realPathFileAlloc(io, ".", a);
    const manifest =
        \\[package]
        \\name="sample-name"
        \\[lib]
        \\proc-macro = true
        \\[[bin]]
        \\name="front"
        \\path="./src/main.rs"
        \\required-features=["enabled"]
        \\edition="2018"
        \\[[bin]]
        \\name="helper"
    ;
    var pkg: m.Package = .{ .name = "sample-name", .version = "1.0.0", .dir = dir };
    for ([_]m.Edition{ .rust2015, .rust2021 }, [_]usize{ 4, 5 }) |ed, n| {
        pkg.edition = ed;
        const targets = try discover(a, io, manifest, pkg);
        try testing.expectEqual(n, targets.len);
        try testing.expect(targets[0].kind == .build);
        try testing.expect(targets[1].kind == .proc_macro);
        try testing.expectEqualStrings("sample_name", targets[1].name);
        try testing.expectEqualStrings("front", targets[2].name);
        try testing.expectEqualStrings("enabled", targets[2].required[0]);
        try testing.expect(targets[2].edition == .rust2018);
        try testing.expectEqualStrings("src/bin/helper.rs", targets[3].path);
        if (n == 5) try testing.expectEqualStrings("src/bin/tool/main.rs", targets[4].path);
    }
    const only = try discover(a, io,
        \\[package]
        \\build=false
        \\autolib=false
        \\autobins=false
        \\[[bin]]
        \\name="tool"
    , pkg);
    try testing.expectEqual(1, only.len);
    try testing.expectEqualStrings("src/bin/tool/main.rs", only[0].path);
    const Failure = struct { src: S, err: anyerror };
    for ([_]Failure{
        .{ .src = "[package]\nbuild='missing.rs'", .err = error.MissingTargetFile },
        .{ .src = "[package]\n[[bin]]\nname='helper'\nproc-macro=true", .err = error.BinaryProcMacro },
        .{
            .src = "[package]\n[[bin]]\nname='helper'\nrequired-features='wrong'",
            .err = error.InvalidRequiredFeatures,
        },
        .{ .src = "[package]\nautobins=false\nautolib=false", .err = error.NoBuildTargets },
        .{ .src = "[package]\n[lib]\ncrate-type=['lib','proc-macro']", .err = error.MixedProcMacroTypes },
    }) |failure| {
        try testing.expectError(failure.err, discover(a, io, failure.src, pkg));
    }
    const bare = "[package]\nbuild=false\nautobins=false\nautolib=false\n";
    try testing.expectEqual(0, (try discover(a, io, bare ++ "[[bench]]\nname='b'", pkg)).len);
    try tmp.dir.createDirPath(io, "examples");
    try tmp.dir.writeFile(io, .{ .sub_path = "examples/e.rs", .data = "" });
    try testing.expectEqual(0, (try discover(a, io, bare, pkg)).len);
    try testing.expectError(error.NoBuildTargets, discover(a, io, bare ++ "autoexamples=false", pkg));
    try tmp.dir.createDirPath(io, "tests/big");
    for ([_]S{ "tests/a.rs", "tests/big/main.rs", "tests/big/part.rs", "tests/data.txt" }) |path| {
        try tmp.dir.writeFile(io, .{ .sub_path = path, .data = "" });
    }
    const names =
        "[package]\n[lib]\ntest=false\n[[test]]\nname='x'\npath='tests/a.rs'\nharness=false\nrequired-features=['f']\n";
    for ([_]S{
        "[package]",
        names,
        "[package]\nautotests=false\n[[test]]\nname='big'",
    }, [_][]const S{ &.{ "a", "big" }, &.{ "big", "x" }, &.{"big"} }) |src, want| {
        const found = try integration(a, io, try toml.parse(a, src), pkg);
        try testing.expectEqual(want.len, found.len);
        for (want, found) |name, target| {
            try testing.expectEqualStrings(name, target.name);
            try testing.expect(target.kind == .@"test" and
                target.tests == @as(m.Tests, if (eq(name, "x")) .own else .harness));
        }
    }
    try testing.expectEqual(.none, (try discover(a, io, names, pkg))[1].tests);
    try tmp.dir.writeFile(io, .{ .sub_path = "src/bin/tool.rs", .data = "" });
    try testing.expectError(error.AmbiguousBinary, discover(a, io, "[package]", pkg));
}

test "rust.package a target can be a .bl file, and a .rs file of its name comes first" {
    const testing = std.testing;
    const io = testing.io;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "src/bin/tool");
    for ([_]S{
        "src/lib.bl",        "src/main.rs",       "src/main.bl", "src/bin/tool/main.bl",
        "src/bin/helper.bl", "src/bin/notes.txt",
    }) |path| {
        try tmp.dir.writeFile(io, .{ .sub_path = path, .data = "" });
    }
    const dir = try tmp.dir.realPathFileAlloc(io, ".", a);
    const targets = try discover(a, io, "[package]\nname='x'", .{
        .name = "x",
        .version = "1.0.0",
        .dir = dir,
        .edition = .rust2024,
    });
    const wanted = [_]S{ "src/lib.bl", "src/main.rs", "src/bin/helper.bl", "src/bin/tool/main.bl" };
    try testing.expectEqual(wanted.len, targets.len);
    for (wanted) |path| {
        for (targets) |t| {
            if (mem.eql(u8, t.path, path)) break;
        } else return error.TargetNotFound;
    }
}
