const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const valid_store = @import("../valid_store.zig");
const manifest = @import("../front/manifest.zig");
const workspace = @import("../sema/workspace/mod.zig");
const gh_fetch = @import("../store/gh_fetch.zig");
const report = @import("../report/mod.zig");
const common = @import("common.zig");
const diagnose = @import("common.zig").diagnose;
const readManifest = @import("common.zig").readManifest;
const positiveOption = @import("common.zig").positiveOption;
const emitDiagnostics = @import("common.zig").emitDiagnostics;
const elapsedMs = @import("common.zig").elapsedMs;
const Bytes = @import("common.zig").Bytes;
const eq = @import("common.zig").eq;

pub fn refreshFlag(arg: Bytes) bool {
    return eq(arg, "--refresh") or eq(arg, "--no-cache");
}

pub fn remoteInput(tmp: Allocator, io: Io, environ: std.process.Environ, arg: Bytes, refresh: bool) !?gh_fetch.ResolvedRemote {
    const spec = (gh_fetch.parseRemoteSpec(arg) catch return diagnose("invalid remote spec '{s}'", .{arg})) orelse return null;
    return gh_fetch.resolve(tmp, io, environ, spec, .{ .refresh = refresh }) catch |err| {
        if (err == error.MissingSubpath) return diagnose("path '{s}' does not exist in the repository", .{arg});
        return diagnose("could not fetch '{s}': {s}", .{ arg, @errorName(err) });
    };
}

pub const Target = struct {
    refresh: bool = false,
    collect_errors: u32 = 1,
    json_errors: bool = false,

    quiet: bool = false,
    positional: ?[]const u8 = null,
    pkg: ?[]const u8 = null,
    bin: ?[]const u8 = null,
    example: ?Bytes = null,

    pub fn reporting(self: Target) bool {
        return self.json_errors or self.collect_errors > 1;
    }

    pub fn option(self: *Target, args: []const []const u8, i: *usize) !bool {
        const arg = args[i.*];
        if (refreshFlag(arg)) {
            self.refresh = true;
            return true;
        }
        if (eq(arg, "--json-errors")) {
            self.json_errors = true;
            self.quiet = true;
            return true;
        }
        if (try positiveOption("--collect-errors", args, i)) |n| {
            self.collect_errors = n;
            return true;
        }
        if (eq(arg, "-q") or eq(arg, "--quiet")) {
            self.quiet = true;
            return true;
        }
        const slot = if (std.mem.eql(u8, arg, "-p") or std.mem.eql(u8, arg, "--package"))
            &self.pkg
        else if (std.mem.eql(u8, arg, "--bin"))
            &self.bin
        else
            return false;
        if (slot.* != null) return diagnose("duplicate option '{s}'", .{arg});
        i.* += 1;
        if (i.* == args.len or std.mem.startsWith(u8, args[i.*], "-"))
            return diagnose("expected a name after '{s}'", .{arg});
        slot.* = args[i.*];
        return true;
    }

    pub const Package = struct {
        dir: []const u8,
        data: manifest.Manifest,

        fn defaultPath(self: Package, tmp: Allocator, io: Io) ![]const u8 {
            return switch (self.data.bins.items.len) {
                0 => if (self.data.lib_path) |rel|
                    (try workspace.implicitSource(tmp, io, self.dir, "src/main")) orelse try std.fs.path.join(tmp, &.{ self.dir, rel })
                else
                    try defaultEntry(tmp, io, self.dir),
                1 => try self.binary(tmp, io, self.data.bins.items[0]),
                else => return diagnose("multiple binaries in '{s}', select one with --bin <name>", .{self.dir}),
            };
        }

        pub fn binary(self: Package, tmp: Allocator, io: Io, entry: manifest.TargetEntry) ![]const u8 {
            if (entry.path) |rel| return std.fs.path.join(tmp, &.{ self.dir, rel });
            if (try self.implicitBinary(tmp, io, entry.name)) |path| return path;
            return diagnose("no source found for binary '{s}' in '{s}'", .{ entry.name, self.dir });
        }

        fn examplePath(self: Package, tmp: Allocator, io: Io, name: Bytes) !?Bytes {
            var explicit: ?manifest.TargetEntry = null;
            for (self.data.examples.items) |entry| {
                if (!eq(entry.name, name)) continue;
                if (explicit != null) return diagnose("duplicate example '{s}' in '{s}'", .{ name, self.dir });
                explicit = entry;
            }
            if (explicit) |entry| {
                if (entry.path) |rel| {
                    const path = try std.fs.path.join(tmp, &.{ self.dir, rel });
                    if (!workspace.isSource(path) or !try workspace.pathExists(io, path))
                        return diagnose("invalid source '{s}' for example '{s}'", .{ path, name });
                    return path;
                }
            } else if (!self.data.package.autoexamples) return null;
            if (name.len == 0 or eq(name, ".") or eq(name, "..") or !eq(name, std.fs.path.basename(name))) return null;
            const stem = try std.fs.path.join(tmp, &.{ "examples", name });
            const flat = try workspace.implicitSource(tmp, io, self.dir, stem);
            const nested = try workspace.implicitSource(tmp, io, self.dir, try std.fs.path.join(tmp, &.{ stem, "main" }));
            if (flat != null and nested != null) return diagnose("duplicate example '{s}' in '{s}'", .{ name, self.dir });
            if (flat == null and nested == null and explicit != null)
                return diagnose("no source found for example '{s}' in '{s}'", .{ name, self.dir });
            return flat orelse nested;
        }

        fn implicitBinary(self: Package, tmp: Allocator, io: Io, name: Bytes) !?Bytes {
            if (name.len == 0 or eq(name, ".") or eq(name, "..") or !eq(name, std.fs.path.basename(name))) return null;
            for (workspace.source_extensions) |ext| {
                if (eq(name, self.data.package.name)) {
                    const main_path = try std.fmt.allocPrint(tmp, "{s}/src/main{s}", .{ self.dir, ext });
                    if (try workspace.pathExists(io, main_path)) return main_path;
                }
                const flat = try std.fmt.allocPrint(tmp, "{s}/src/bin/{s}{s}", .{ self.dir, name, ext });
                if (try workspace.pathExists(io, flat)) return flat;
                const nested = try std.fmt.allocPrint(tmp, "{s}/src/bin/{s}/main{s}", .{ self.dir, name, ext });
                if (try workspace.pathExists(io, nested)) return nested;
            }
            return null;
        }
    };

    fn defaultEntry(tmp: Allocator, io: Io, dir: Bytes) !Bytes {
        if (try workspace.implicitSource(tmp, io, dir, "src/main")) |path| return path;
        return (try workspace.implicitSource(tmp, io, dir, "src/lib")) orelse dir;
    }

    fn selectPath(self: Target, tmp: Allocator, io: Io, executable: bool) !Input {
        var base: []const u8 = ".";
        var name: ?[]const u8 = null;
        if (self.positional) |arg| {
            if (try workspace.pathExists(io, arg)) {
                if (self.pkg == null and self.bin == null and self.example == null and (!executable or workspace.isSource(arg))) return .{ .path = arg };
                base = arg;
            } else {
                name = arg;
            }
        }
        const cargo = try std.fs.path.join(tmp, &.{ base, "Cargo.toml" });
        if (!try workspace.pathExists(io, cargo)) {
            if (name) |arg| return diagnose("path '{s}' does not exist and no Cargo.toml was found", .{arg});
            if (self.pkg == null and self.bin == null and self.example == null) return .{ .path = if (executable) try defaultEntry(tmp, io, base) else base };
            return diagnose("no '{s}' found, specify a source path", .{cargo});
        }
        if (name == null and self.pkg == null and self.bin == null and self.example == null and !executable) return .{ .path = base };

        const root = try readManifest(tmp, io, base);
        var graph = @import("../sema/workspace/graph.zig").CargoGraph{ .tmp = tmp, .io = io, .report = loadReport };
        const members = try @import("../sema/workspace/membership.zig").collect(&graph, base, root);
        var candidates: std.ArrayList(Package) = .empty;
        for (members.entries.items) |member| {
            if (name == null and self.pkg == null and !member.selected) continue;
            const dir = if (eq(member.rel, ".")) base else try std.fs.path.join(tmp, &.{ base, member.rel });
            try candidates.append(tmp, .{ .dir = dir, .data = member.data });
        }
        const packages = candidates.items;
        if (name == null and self.pkg == null and self.bin == null and self.example == null) {
            if (packages.len != 1) return diagnose("expected one default package, select one with -p", .{});
            return .{ .path = try packages[0].defaultPath(tmp, io) };
        }

        if (self.example) |wanted| {
            var result: ?Input = null;
            for (packages) |pkg| {
                const pkg_name = pkg.data.package.name;
                if (pkg_name.len == 0) continue;
                if (self.pkg) |package| if (!eq(package, pkg_name)) continue;
                if (name) |arg| if (!eq(arg, pkg_name)) continue;
                const path = try pkg.examplePath(tmp, io, wanted) orelse continue;
                if (result != null) return diagnose("multiple examples named '{s}', select one with -p", .{wanted});
                result = .{ .path = path, .example_dir = pkg.dir };
            }
            return result orelse return diagnose("unknown example '{s}'", .{wanted});
        }

        var selected: ?Package = null;
        var binary_path: ?[]const u8 = null;
        var available: std.ArrayListUnmanaged([]const u8) = .empty;
        for (packages) |pkg| {
            const pkg_name = pkg.data.package.name;
            if (pkg_name.len != 0 and available.items.len < 12) try available.append(tmp, pkg_name);
            const matches = self.pkg == null or std.mem.eql(u8, self.pkg.?, pkg_name);
            const named_pkg = name != null and std.mem.eql(u8, name.?, pkg_name);
            if (matches and (name == null or named_pkg)) selected = pkg;
            for (pkg.data.bins.items) |entry| {
                if (available.items.len < 12) try available.append(tmp, entry.name);
                if (!matches or (self.bin != null and name != null and !named_pkg)) continue;
                const wanted = self.bin orelse name orelse continue;
                if (!std.mem.eql(u8, entry.name, wanted)) continue;
                if (binary_path != null) return diagnose("multiple binaries named '{s}', select one with -p", .{wanted});
                binary_path = try pkg.binary(tmp, io, entry);
            }
        }
        if (binary_path) |path| return .{ .path = path };
        if (self.bin) |wanted| {
            for (packages) |pkg| {
                if (self.pkg) |package| if (!eq(package, pkg.data.package.name)) continue;
                if (name) |arg| if (!eq(arg, pkg.data.package.name)) continue;
                const path = try pkg.implicitBinary(tmp, io, wanted) orelse continue;
                if (binary_path != null) return diagnose("multiple binaries named '{s}', select one with -p", .{wanted});
                binary_path = path;
            }
            if (binary_path) |path| return .{ .path = path };
        }
        if (self.bin == null and self.example == null) {
            if (selected) |pkg| {
                if (executable) return .{ .path = try pkg.defaultPath(tmp, io) };
                return .{ .path = pkg.dir };
            }
        }
        const targets = if (available.items.len == 0) "(none)" else try std.mem.join(tmp, ", ", available.items);
        return diagnose("unknown target '{s}' (available: {s})\nhint: to pass arguments to the binary, use: blaze run -- <args>", .{
            self.bin orelse name orelse self.pkg.?, targets,
        });
    }
};

pub fn tryJobs(args: []const []const u8, i: *usize, jobs: *u32) !bool {
    const arg = args[i.*];
    const value = if (std.mem.startsWith(u8, arg, "--jobs=")) arg[7..] else if (std.mem.eql(u8, arg, "-j") or std.mem.eql(u8, arg, "--jobs")) blk: {
        i.* += 1;
        if (i.* == args.len) {
            return diagnose("missing --jobs value", .{});
        }
        break :blk args[i.*];
    } else return false;
    jobs.* = std.fmt.parseInt(u32, value, 10) catch {
        return diagnose("invalid --jobs '{s}'", .{value});
    };
    return true;
}

pub fn parseDepSpec(arg: []const u8) ?workspace.DepSpec {
    const eq_pos = std.mem.indexOfScalar(u8, arg, '=') orelse return null;
    if (eq_pos == 0 or eq_pos + 1 >= arg.len) return null;
    return .{
        .name = arg[0..eq_pos],
        .path = arg[eq_pos + 1 ..],
    };
}

pub fn loadReport(what: workspace.LoadOptions.Report) anyerror!void {
    switch (what) {
        .missing_source => |path| return diagnose("source file or manifest not found: '{s}'", .{path}),
        .missing_workspace_field => |at| return diagnose("{s}: `{s}.workspace = true`, but the workspace manifest has no `{s}` in [workspace.package]", .{ at.manifest, at.field, at.field }),
        .skipped_build_scripts => |names| {
            std.debug.print("warn: build scripts are not run yet, so cfgs, variables and files they provide are missing:", .{});
            for (names, 0..) |name, i| std.debug.print("{s}{s}", .{ if (i == 0) " " else ", ", name });
            std.debug.print("\n", .{});
        },
    }
}

fn fetchLocked(tmp: Allocator, io: Io, cargo: Bytes, bytes: Bytes, pkg: *const manifest.LockPackage) !void {
    if (try manifest.Source.parse(pkg.source)) |source| switch (source) {
        .git => |git| return @import("../store/git_checkout.zig").fetch(tmp, io, cargo, git.url, git.commit) catch |err|
            return diagnose("cannot fetch {s} {s} from {s} at {s} ({t})", .{ pkg.name, pkg.version, git.url, git.commit, err }),
        .registry => {},
    };
    _ = gh_fetch.fetchLocked(tmp, io, cargo, bytes) catch |err|
        return diagnose("missing {s} {s} in '{s}/registry/src', fetch failed ({t}). Run `cargo fetch --locked` in the project", .{ pkg.name, pkg.version, cargo, err });
}

pub const Input = struct {
    has_cargo_lock: bool = false,
    example_dir: ?Bytes = null,
    json_errors: bool = false,
    path: Bytes,
    id: ?valid_store.ValId = null,
    quiet: bool = false,

    pub fn select(target: Target, tmp: Allocator, io: Io, environ: std.process.Environ, command: Command) !Input {
        if (target.example != null and target.bin != null) return diagnose("--example conflicts with --bin", .{});
        var local = target;
        var locked = false;
        if (target.positional) |arg| {
            if (valid_store.parseValId(arg)) |id| {
                if (target.example != null) return diagnose("--example requires a package", .{});
                return .{ .path = arg, .id = id, .json_errors = target.json_errors };
            }
            if (try remoteInput(tmp, io, environ, arg, target.refresh)) |remote| {
                local.positional = remote.path;
                locked = remote.has_cargo_lock;
            }
        }
        var input = try local.selectPath(tmp, io, commands.get(command).executable);
        input.has_cargo_lock = locked;
        input.quiet = target.quiet;
        input.json_errors = target.json_errors;
        return input;
    }

    pub fn load(self: Input, gpa: Allocator, io: Io, options: workspace.LoadOptions) !workspace.Workspace {
        if (self.id != null and options.hasFeatureSelection()) return diagnose("feature selection requires a source manifest", .{});
        var load_options = options;
        load_options.workspace_selection = .defaults;
        if (options.resolve_cargo_lock) load_options.fetch_locked = fetchLocked;
        if (!self.json_errors) load_options.report = loadReport;
        const result = if (self.id) |id| blk: {
            const cache_root = try valid_store.resolveCacheDir(gpa, options.environ);
            defer gpa.free(cache_root);
            break :blk valid_store.loadWorkspace(gpa, io, cache_root, id, options.include_tests);
        } else workspace.Workspace.loadFromPathWithOptions(gpa, io, self.path, load_options);
        return result catch |err| {
            if (err == error.Diagnosed) return err;
            if (!self.json_errors and err == error.FileNotFound) try loadReport(.{ .missing_source = self.path });
            if (!self.json_errors) return err;
            try emitDiagnostics(io, &.{.{ .kind = @errorName(err), .file = self.path }}, true);
            return error.Diagnosed;
        };
    }

    pub fn parseMs(self: Input, start: Io.Clock.Timestamp, end: Io.Clock.Timestamp) f64 {
        return if (self.id != null) 0 else elapsedMs(start, end);
    }

    pub fn hint(self: Input, a: Allocator, files: usize, ms: f64, requested: bool) !?report.Hint {
        if (!requested or self.quiet or self.id != null) return null;
        return .{
            .text = try std.fmt.allocPrint(a, "Save ~{d:.1} ms/run ({d} files) {s} run `blaze explain fast-run` for details", .{ ms, files, if (common.cfg.format == .plain) "--" else "—" }),
            .command = "blaze explain fast-run",
        };
    }
};

pub const Command = enum { build, check, run, tests, import_source };
const commands = std.EnumArray(Command, struct { executable: bool, release: bool }).init(.{
    .build = .{ .executable = true, .release = true },
    .check = .{ .executable = false, .release = false },
    .run = .{ .executable = true, .release = true },
    .import_source = .{ .executable = false, .release = false },
    .tests = .{ .executable = false, .release = true },
});

pub const Options = struct {
    command: Command,
    jobs: u32 = 0,
    stats: bool = false,
    release: bool = false,
    tests: bool = false,
    deps: std.ArrayListUnmanaged(workspace.DepSpec) = .empty,

    features: std.ArrayListUnmanaged(Bytes) = .empty,
    all_features: bool = false,
    no_default_features: bool = false,

    pub fn deinit(self: *Options, gpa: Allocator) void {
        self.features.deinit(gpa);
        self.deps.deinit(gpa);
    }

    pub fn withSelection(self: *const Options, base: workspace.LoadOptions) workspace.LoadOptions {
        var load = base;
        load.deps = self.deps.items;
        load.jobs = self.jobs;
        load.include_tests = self.tests;
        load.features = self.features.items;
        load.no_default_features = self.no_default_features;
        load.all_features = self.all_features;
        return load;
    }

    pub fn consume(self: *Options, gpa: Allocator, target: *Target, args: []const Bytes, i: *usize) !bool {
        if (self.command == .import_source) {
            if (refreshFlag(args[i.*])) {
                target.refresh = true;
                return true;
            }
        } else if (try target.option(args, i)) return true;
        if (self.command == .run and (eq(args[i.*], "--example") or std.mem.startsWith(u8, args[i.*], "--example="))) {
            if (target.example != null) return diagnose("duplicate --example", .{});
            const value = if (eq(args[i.*], "--example")) try common.nextValue(args, i) else args[i.*]["--example=".len..];
            if (value.len == 0 or value[0] == '-') return diagnose("expected a name after --example", .{});
            target.example = value;
            return true;
        }
        if (try tryJobs(args, i, &self.jobs)) return true;
        const arg = args[i.*];
        if (self.command != .import_source and eq(arg, "--all-features")) {
            self.all_features = true;
        } else if (self.command != .import_source and eq(arg, "--no-default-features")) {
            self.no_default_features = true;
        } else if (self.command != .import_source and (eq(arg, "--features") or eq(arg, "-F") or std.mem.startsWith(u8, arg, "--features="))) {
            const list = if (std.mem.startsWith(u8, arg, "--features=")) arg["--features=".len..] else try common.nextValue(args, i);
            var names = std.mem.tokenizeAny(u8, list, ", \t\r\n");
            const before = self.features.items.len;
            while (names.next()) |name| try self.features.append(gpa, name);
            if (self.features.items.len == before) return diagnose("empty feature list", .{});
        } else if (eq(arg, "--stats")) {
            self.stats = true;
        } else if (eq(arg, "--release") and commands.get(self.command).release) {
            self.release = true;
        } else if (eq(arg, "--test")) {
            self.tests = true;
        } else {
            const separate = eq(arg, "--dep") and (self.command == .import_source or i.* + 1 < args.len);
            if (!separate and !std.mem.startsWith(u8, arg, "--dep=")) return false;
            const value = if (separate) blk: {
                if (self.command == .import_source) break :blk try common.nextValue(args, i);
                i.* += 1;
                break :blk args[i.*];
            } else arg["--dep=".len..];
            const dep = parseDepSpec(value) orelse {
                if (self.command == .import_source) return diagnose("expected name=path, got '{s}'", .{value});
                if (separate) return diagnose("invalid --dep '{s}' (expected name=path)", .{value});
                return diagnose("invalid '{s}' (expected --dep=name=path)", .{arg});
            };
            try self.deps.append(gpa, dep);
        }
        return true;
    }
};

pub const BuildTarget = enum {
    aarch64_macos,
    x86_64_sfi,
    x86_64_linux,
    x86_64_windows,

    pub fn parse(value: Bytes) ?BuildTarget {
        if (eq(value, "aarch64-macos") or eq(value, "aarch64")) return .aarch64_macos;
        if (eq(value, "x86_64-sfi")) return .x86_64_sfi;
        if (eq(value, "x86_64-linux") or eq(value, "x86_64-linux-gnu") or eq(value, "x86_64")) return .x86_64_linux;
        if (eq(value, "x86_64-windows") or eq(value, "x86_64-windows-gnu")) return .x86_64_windows;
        return null;
    }

    pub fn triple(self: BuildTarget) Bytes {
        return switch (self) {
            .aarch64_macos => "aarch64-apple-darwin",
            .x86_64_linux => "x86_64-unknown-linux-gnu",
            .x86_64_windows => "x86_64-pc-windows-gnu",
            .x86_64_sfi => "x86_64-sfi",
        };
    }
};

/// Dependencies and disabled patch names borrow the caller's option storage.
pub fn parseBuild(init: std.process.Init, args: []const Bytes, shared: *Options, patches: *@import("check_cmd.zig").PatchOptions) !@import("build_cmd.zig").BuildOptions {
    const gpa = init.gpa;
    var target: Target = .{};
    var superopt = false;
    var super_path: ?Bytes = null;
    var build_target: BuildTarget = .aarch64_macos;
    var function_map = false;
    var dsym = false;
    var verify = false;
    var ix_bin: ?Bytes = null;
    var emit_ixtb_opt: ?Bytes = null;
    var native_bundle = false;
    var emit_ixtv_opt: ?[]const u8 = null;
    var out_path_opt: ?[]const u8 = null;
    var sfi_mode = false;
    var sfi_bti = false;

    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (try patches.consume(args, &i)) continue;
        if (try shared.consume(gpa, &target, args, &i)) continue;

        if (eq(arg, "--verify")) {
            verify = true;
        } else if (eq(arg, "--ix-bin")) {
            ix_bin = try common.nextValue(args, &i);
        } else if (std.mem.startsWith(u8, arg, "--ix-bin=")) {
            ix_bin = arg["--ix-bin=".len..];
        } else if (eq(arg, "--target") or std.mem.startsWith(u8, arg, "--target=")) {
            const value = if (eq(arg, "--target")) try common.nextValue(args, &i) else arg["--target=".len..];
            build_target = BuildTarget.parse(value) orelse return diagnose("unknown target '{s}'", .{value});
        } else if (eq(arg, "--cargo-lock") or eq(arg, "--resolve-deps")) {
            continue; // Build already resolves Cargo.lock.
        } else if (eq(arg, "--speculative")) {
            return diagnose("'--speculative' is a synthetic microbenchmark only; run 'blaze bench-ood' instead", .{});
        } else if (eq(arg, "--superopt")) {
            superopt = true;
        } else if (eq(arg, "--superopt-cache") or std.mem.startsWith(u8, arg, "--superopt-cache=")) {
            super_path = if (eq(arg, "--superopt-cache")) try common.nextValue(args, &i) else arg["--superopt-cache=".len..];
            if (super_path.?.len == 0) return diagnose("empty superopt cache path", .{});
            superopt = true;
        } else if (std.mem.eql(u8, arg, "--sfi") or std.mem.eql(u8, arg, "--sfi=guard4g")) {
            sfi_mode = true;
            sfi_bti = false;
        } else if (std.mem.eql(u8, arg, "--sfi=bti")) {
            sfi_mode = true;
            sfi_bti = true;
        } else if (eq(arg, "--debug-info") or eq(arg, "--dsym")) {
            dsym = true;
        } else if (std.mem.eql(u8, arg, "--function-map")) {
            function_map = true;
        } else if (eq(arg, "--emit-bundle") or std.mem.startsWith(u8, arg, "--emit-bundle=") or eq(arg, "--emit-ixtb") or std.mem.startsWith(u8, arg, "--emit-ixtb=")) {
            if (emit_ixtb_opt != null) return diagnose("duplicate bundle output", .{});
            native_bundle = std.mem.startsWith(u8, arg, "--emit-bundle");
            emit_ixtb_opt = if (std.mem.findScalar(u8, arg, '=')) |pos| arg[pos + 1 ..] else try common.nextValue(args, &i);
        } else if (eq(arg, "--emit-ixtv")) {
            emit_ixtv_opt = try common.nextValue(args, &i);
        } else if (std.mem.startsWith(u8, arg, "--emit-ixtv=")) {
            emit_ixtv_opt = arg["--emit-ixtv=".len..];
        } else if (std.mem.eql(u8, arg, "-o") and i + 1 < args.len) {
            i += 1;
            out_path_opt = args[i];
        } else if (target.positional != null or std.mem.startsWith(u8, arg, "-")) {
            return diagnose("unexpected argument '{s}'", .{arg});
        } else {
            target.positional = arg;
        }
    }

    if (verify) {
        const source = target.positional orelse return diagnose("--verify requires a source file", .{});
        if (!workspace.isSource(source)) return diagnose("--verify requires a .bl or .rs file", .{});
        if (emit_ixtb_opt == null) emit_ixtb_opt = try std.mem.concat(init.arena.allocator(), u8, &.{ source, ".ixtb" });
        if (ix_bin == null) ix_bin = workspace.lookupEnv(init.minimal.environ, "BLAZE_IX_BIN");
        if (ix_bin) |bin| if (bin.len == 0) return diagnose("empty verifier path", .{});
        sfi_mode = true;
    } else if (ix_bin != null) return diagnose("--ix-bin requires --verify", .{});
    if (out_path_opt == null and emit_ixtv_opt == null and emit_ixtb_opt == null and !target.reporting()) return diagnose("missing -o <out>, --emit-ixtv <path>, or --emit-ixtb <path>", .{});
    if (superopt and super_path == null) {
        const alloc = init.arena.allocator();
        super_path = try std.fs.path.join(alloc, &.{ try valid_store.resolveCacheDir(alloc, init.minimal.environ), "superopt.cache" });
    }
    return .{
        .super_path = super_path,
        .target = target,
        .build_target = build_target,
        .patch_policy = patches.policy(),
        .out = out_path_opt,
        .packet = emit_ixtv_opt,
        .function_map = function_map,
        .dsym = dsym,
        .bundle = emit_ixtb_opt,
        .native_bundle = native_bundle,
        .verify = verify,
        .ix_bin = ix_bin,
        .sfi = sfi_mode,
        .bti = sfi_bti,
        .stats = shared.stats,
        .release = shared.release,
        .load = shared.withSelection(.{
            .compute_content_hashes = false,
            .resolve_cargo_lock = true,
            .environ = init.minimal.environ,
        }),
    };
}

test "main.workspace globs select a package and load the virtual root" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data = "[workspace]\nmembers = ['crates/*']\n" });
    try tmp.dir.createDirPath(t.io, "crates/a/src");
    try tmp.dir.createDirPath(t.io, "crates/b/src");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "crates/a/Cargo.toml", .data = "[package]\nname='a'\n[dependencies]\nb={path='../b'}" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "crates/b/Cargo.toml", .data = "[package]\nname='b'" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "crates/a/src/main.rs", .data = "fn main() { b::hello(); }" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "crates/b/src/lib.rs", .data = "pub fn hello() {}" });
    const target = Target{ .positional = root, .pkg = "a" };
    try t.expectEqualStrings(try std.fs.path.join(a, &.{ root, "crates/a" }), (try target.selectPath(a, t.io, false)).path);
    var ws = try (Input{ .path = root }).load(t.allocator, t.io, .{});
    defer ws.deinit(t.allocator);
    try t.expectEqual(2, ws.crates.len);
    try t.expectEqual(2, ws.files.len);
}
