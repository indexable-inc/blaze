const builtin = @import("builtin");
const std = @import("std");
const Allocator = std.mem.Allocator;

/// Persistent batch executor for callers supplying compiled SFI images.
pub const sfi_test_runner = @import("../accel/mod.zig").sfi_test_runner;

const Io = std.Io;
const valid_store = @import("../valid_store.zig");
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const common = @import("common.zig");
const diagnose = @import("common.zig").diagnose;
const readManifest = @import("common.zig").readManifest;
const Bytes = @import("common.zig").Bytes;
const eq = @import("common.zig").eq;
const Target = @import("target.zig").Target;
const absolute = @import("build_cmd.zig").absolute;
const emitBuild = @import("build_cmd.zig").emitBuild;

// Cargo metadata must agree between compile-time env! and the guest's envp.
// Keep copies of the old values since setenv can invalidate getenv pointers.
pub const TestEnv = struct {
    const Variable = struct { key: [:0]const u8, value: [:0]const u8, old: ?[:0]const u8 };
    const EnvPtr = ?[*:0]const u8;
    const windows = builtin.os.tag == .windows;
    extern "c" fn setenv(name: [*:0]const u8, value: [*:0]const u8, overwrite: c_int) c_int;
    extern "c" fn unsetenv(name: [*:0]const u8) c_int;
    extern "c" fn _putenv_s(name: [*:0]const u8, value: [*:0]const u8) c_int;

    storage: std.heap.ArenaAllocator.State = .init,
    variables: std.ArrayList(Variable) = .empty,
    outputs: std.ArrayList(Bytes) = .empty,
    temp_dir: ?Bytes = null,
    pending: ?Target.Package = null,
    has_integration_tests: bool = false,
    environ: std.process.Environ = .empty,
    io: Io,

    fn change(key: [:0]const u8, value: ?[:0]const u8) !void {
        const rc = if (windows)
            _putenv_s(key.ptr, if (value) |v| v.ptr else "")
        else if (value) |v| setenv(key.ptr, v.ptr, 1) else unsetenv(key.ptr);
        if (rc != 0) return error.CargoEnvironmentFailed;
    }

    fn put(self: *TestEnv, tmp: Allocator, name: Bytes, value: Bytes) !void {
        if (value.len == 0) return;
        if (std.mem.findAny(u8, name, "=\x00") != null or std.mem.findScalar(u8, value, 0) != null)
            return error.InvalidCargoEnvironment;
        const key = try tmp.dupeSentinel(u8, name, 0);
        const v = try tmp.dupeSentinel(u8, value, 0);
        const old = if (std.c.getenv(key.ptr)) |p| try tmp.dupeSentinel(u8, std.mem.span(p), 0) else null;
        try self.variables.ensureUnusedCapacity(tmp, 1);
        try change(key, v);
        self.variables.appendAssumeCapacity(.{ .key = key, .value = v, .old = old });
    }

    pub fn deinit(self: *TestEnv, gpa: Allocator) void {
        while (self.variables.pop()) |v| change(v.key, v.old) catch |err|
            std.log.err("cannot restore {s}: {s}", .{ v.key, @errorName(err) });
        for (self.outputs.items) |output| Io.Dir.deleteFileAbsolute(self.io, output) catch |err| {
            if (err != error.FileNotFound) std.log.err("cannot remove {s}: {s}", .{ output, @errorName(err) });
        };
        if (self.temp_dir) |dir| Io.Dir.deleteDirAbsolute(self.io, dir) catch |err|
            std.log.err("cannot remove {s}: {s}", .{ dir, @errorName(err) });
        self.storage.promote(gpa).deinit();
    }

    pub fn merged(self: TestEnv, tmp: Allocator, original: []const EnvPtr) ![]const EnvPtr {
        if (!windows and self.variables.items.len == 0) return original;
        var env = try self.environ.createMap(tmp);
        defer env.deinit();
        for (self.variables.items) |v| try env.put(v.key, v.value);
        return (try env.createPosixBlock(tmp, .{})).slice;
    }

    pub fn init(gpa: Allocator, io: Io, path: Bytes, environ: std.process.Environ, list: bool) !TestEnv {
        var self: TestEnv = .{ .environ = environ, .io = io };
        if (valid_store.parseValId(path) != null or !try workspace.pathExists(io, path)) return self;
        errdefer self.deinit(gpa);
        {
            var arena = self.storage.promote(gpa);
            defer self.storage = arena.state;
            const tmp = arena.allocator();
            const full = try Io.Dir.cwd().realPathFileAlloc(io, path, tmp);
            const directory = (try Io.Dir.cwd().statFile(io, full, .{})).kind == .directory;
            var parent: ?Bytes = if (directory) full else std.fs.path.dirname(full);
            var under_tests = false;
            while (parent) |dir| : (parent = std.fs.path.dirname(dir)) {
                under_tests = under_tests or eq(std.fs.path.basename(dir), "tests");
                if (!try workspace.pathExists(io, try std.fs.path.join(tmp, &.{ dir, "Cargo.toml" }))) continue;
                const data = try readManifest(tmp, io, dir);
                try self.put(tmp, "CARGO_MANIFEST_DIR", dir);
                try self.put(tmp, "CARGO_PKG_NAME", data.package.name);
                try self.put(tmp, "CARGO_PKG_VERSION", data.package.version);
                if (list) break;
                const pkg: Target.Package = .{ .dir = dir, .data = data };
                const tests = try std.fs.path.join(tmp, &.{ dir, "tests" });
                self.pending = pkg;
                self.has_integration_tests = under_tests or data.tests.items.len != 0 or
                    (try workspace.pathExists(io, tests) and (try Io.Dir.cwd().statFile(io, tests, .{})).kind == .directory);
                break;
            }
        }
        return self;
    }

    pub fn discover(self: *TestEnv, gpa: Allocator, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, load: workspace.LoadOptions, release: bool) !void {
        const pkg = self.pending orelse return;
        const item_files = res.items.items(.file_id);
        const file_paths = ws.files.items(.path);
        const file_srcs = ws.files.items(.src);
        var need_bins = false;
        for (res.test_items.items) |entry| {
            if (entry.ignored) continue;
            const fi = item_files[entry.item_id];
            const fpath = ws.interner.get(file_paths[fi]);
            if (std.mem.find(u8, file_srcs[fi], "CARGO_BIN_EXE_") != null) {
                need_bins = true;
                break;
            }
            if (self.has_integration_tests and (std.mem.indexOf(u8, fpath, "/tests/") != null or std.mem.indexOf(u8, fpath, "\\tests\\") != null)) {
                need_bins = true;
                break;
            }
        }
        if (!need_bins) return;
        var arena = self.storage.promote(gpa);
        defer self.storage = arena.state;
        try self.binaries(gpa, arena.allocator(), pkg, load, release);
        self.pending = null;
    }

    fn binaries(self: *TestEnv, gpa: Allocator, tmp: Allocator, pkg: Target.Package, load: workspace.LoadOptions, release: bool) !void {
        var bin_deps: std.ArrayList(workspace.DepSpec) = .empty;
        try bin_deps.appendSlice(tmp, load.deps);
        const lib_src: ?Bytes = if (pkg.data.lib_path) |rel|
            try std.fs.path.join(tmp, &.{ pkg.dir, rel })
        else
            try workspace.implicitSource(tmp, self.io, pkg.dir, "src/lib");
        if (lib_src) |lib_path| {
            if (try workspace.pathExists(self.io, lib_path)) {
                const raw_name = pkg.data.lib_name orelse pkg.data.package.name;
                if (raw_name.len != 0) {
                    const lib_name = try tmp.dupe(u8, raw_name);
                    std.mem.replaceScalar(u8, lib_name, '-', '_');
                    const exists = for (bin_deps.items) |d| {
                        if (eq(d.name, lib_name)) break true;
                    } else false;
                    if (!exists) try bin_deps.append(tmp, .{ .name = lib_name, .path = lib_path });
                }
            }
        }
        for (pkg.data.bins.items) |entry| {
            const src = try pkg.binary(tmp, self.io, entry);
            const name = if (entry.name.len != 0) entry.name else std.fs.path.stem(src);
            try self.buildBin(.{
                .gpa = gpa,
                .tmp = tmp,
                .name = name,
                .src = src,
                .bin_deps = bin_deps.items,
                .load = load,
                .release = release,
            });
        }
        if (pkg.data.bins.items.len == 0 and pkg.data.package.name.len != 0) {
            if (try workspace.implicitSource(tmp, self.io, pkg.dir, "src/main")) |src|
                try self.buildBin(.{
                    .gpa = gpa,
                    .tmp = tmp,
                    .name = pkg.data.package.name,
                    .src = src,
                    .bin_deps = bin_deps.items,
                    .load = load,
                    .release = release,
                });
        }
        const base = try std.fs.path.join(tmp, &.{ pkg.dir, "src", "bin" });
        var dir = Io.Dir.openDirAbsolute(self.io, base, .{ .iterate = true }) catch |err| switch (err) {
            error.FileNotFound => return,
            else => return err,
        };
        defer dir.close(self.io);
        var it = dir.iterate();
        while (try it.next(self.io)) |entry| {
            if (entry.kind == .directory or !workspace.isSource(entry.name)) continue;
            const src = try std.fs.path.join(tmp, &.{ base, entry.name });
            try self.buildBin(.{
                .gpa = gpa,
                .tmp = tmp,
                .name = std.fs.path.stem(src),
                .src = src,
                .bin_deps = bin_deps.items,
                .load = load,
                .release = release,
            });
        }
    }

    fn buildBin(self: *TestEnv, options: struct {
        gpa: Allocator,
        tmp: Allocator,
        name: Bytes,
        src: Bytes,
        bin_deps: []const workspace.DepSpec,
        load: workspace.LoadOptions,
        release: bool,
    }) !void {
        const gpa = options.gpa;
        const tmp = options.tmp;
        const name = options.name;
        const src = options.src;
        const bin_deps = options.bin_deps;
        const load = options.load;
        const release = options.release;

        const key = try std.fmt.allocPrint(tmp, "CARGO_BIN_EXE_{s}", .{name});
        for (self.variables.items) |v| if (eq(v.key, key)) return;
        if (self.temp_dir == null) {
            const root = if (windows) workspace.lookupEnv(self.environ, "TEMP") orelse return error.NoTempDirectory else workspace.lookupEnv(self.environ, "TMPDIR") orelse "/tmp";
            var nonce: u128 = undefined;
            self.io.random(std.mem.asBytes(&nonce));
            const leaf = try std.fmt.allocPrint(tmp, "blaze-test-{x}", .{nonce});
            const dir = try std.fs.path.join(tmp, &.{ try absolute(tmp, self.io, root), leaf });
            try Io.Dir.createDirAbsolute(self.io, dir, if (windows) .default_dir else .fromMode(0o700));
            self.temp_dir = dir;
        }
        const leaf = try std.fmt.allocPrint(tmp, "{d}{s}", .{ self.outputs.items.len, if (windows) ".exe" else "" });
        const output = try std.fs.path.join(tmp, &.{ self.temp_dir.?, leaf });
        try self.outputs.append(tmp, output);
        var buf: [512]u8 = undefined;
        var sink = Io.Writer.Discarding.init(&buf);
        var binary_load = load;
        binary_load.deps = bin_deps;
        binary_load.include_tests = false;
        const status = try emitBuild(gpa, self.io, &sink.writer, .{
            .silent = true,
            .target = .{ .positional = src, .quiet = true },
            .build_target = switch (builtin.os.tag) {
                .macos => .aarch64_macos,
                .windows => .x86_64_windows,
                .linux => .x86_64_linux,
                else => return error.UnsupportedHost,
            },
            .out = output,
            .release = release,
            .stats = false,
            .load = binary_load,
        });
        if (status != 0) return diagnose("could not build test binary '{s}' from '{s}'", .{ name, src });
        try self.put(tmp, key, output);
    }
};
