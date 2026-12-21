const std = @import("std");
const Allocator = std.mem.Allocator;
const manifest = @import("../../front/manifest.zig");
const macro = @import("../../front/macro/mod.zig");
const readFileAnyPath = @import("discovery.zig").readFileAnyPath;
const openDirAnyPath = @import("discovery.zig").openDirAnyPath;
const LoadOptions = @import("mod.zig").LoadOptions;
const CargoGraph = @import("graph.zig").CargoGraph;

pub const DiskSource = struct { name: []const u8, path: []const u8 };
pub const Package = struct {
    source: ?DiskSource = null,
    dir: []const u8,
    m: manifest.Manifest,
    cfg: macro.CfgEnv = .{},
    locked: ?*const manifest.LockPackage = null,
    // Vendored registry sources share path semantics, but not checksum cache eligibility.
    published: bool = false,
    alias: []const u8 = "",
    edge_start: u32 = 0,
    enabled: std.ArrayListUnmanaged([]const u8) = .empty,

    fn enable(self: *Package, tmp: Allocator, name: []const u8) !void {
        for (self.enabled.items) |item| {
            if (std.mem.eql(u8, item, name)) return;
        }
        try self.enabled.append(tmp, name);
    }

    // Cargo creates an implicit feature for an optional dependency unless
    // a feature explicitly activates it through dep:name.
    fn implicitFeature(self: *const Package, dep: manifest.Dependency) bool {
        if (!dep.optional) return false;
        for (self.m.feature_names.items) |name| {
            for (self.m.featureEnables(name)) |value| {
                if (std.mem.startsWith(u8, value, "dep:") and std.mem.eql(u8, value[4..], dep.name)) return false;
            }
        }
        return true;
    }

    pub fn configureAll(self: *Package, tmp: Allocator) !void {
        try self.configure(tmp, false, self.m.feature_names.items);
        for (self.m.dependencies.items) |dep| {
            if (self.implicitFeature(dep)) try self.configure(tmp, false, &.{dep.name});
        }
    }

    pub fn request(self: *Package, tmp: Allocator, feature: []const u8) !bool {
        var name = feature;
        if (forwardedFeature(feature, self.m.package.name)) |local| name = local;
        const known = for (self.m.feature_names.items) |decl| {
            if (std.mem.eql(u8, name, decl)) break true;
        } else if (self.m.findDependency(name)) |dep| self.implicitFeature(dep) else false;
        if (!known) {
            const slash = std.mem.findScalar(u8, name, '/') orelse return false;
            if (slash + 1 == name.len or std.mem.findScalar(u8, name[slash + 1 ..], '/') != null) return false;
            if (self.m.findDependency(std.mem.trimEnd(u8, name[0..slash], "?")) == null) return false;
        }
        try self.configure(tmp, false, &.{name});
        return true;
    }

    pub fn configure(self: *Package, tmp: Allocator, defaults: bool, requested: []const []const u8) !void {
        var i = self.enabled.items.len;
        if (defaults) {
            for (self.m.feature_names.items) |name| {
                if (std.mem.eql(u8, name, "default")) try self.enable(tmp, name);
            }
            for (self.m.default_features.items) |name| try self.enable(tmp, name);
        }
        for (requested) |name| try self.enable(tmp, name);
        while (i < self.enabled.items.len) : (i += 1) {
            const name = self.enabled.items[i];
            for (self.m.featureEnables(name)) |child| try self.enable(tmp, child);
            if (std.mem.findScalar(u8, name, '/')) |slash| {
                if (slash > 0 and name[slash - 1] != '?') try self.enable(tmp, name[0..slash]);
            }
        }
        self.cfg.features = self.enabled.items;
    }

    pub fn forwardedFeature(feature: []const u8, alias: []const u8) ?[]const u8 {
        const slash = std.mem.findScalar(u8, feature, '/') orelse return null;
        if (!std.mem.eql(u8, std.mem.trimEnd(u8, feature[0..slash], "?"), alias)) return null;
        return feature[slash + 1 ..];
    }

    pub fn configureForwarded(self: *Package, tmp: Allocator, alias: []const u8, features: []const []const u8) !void {
        for (features) |feature| {
            if (forwardedFeature(feature, alias)) |name| try self.configure(tmp, false, &.{name});
        }
    }

    pub fn optionalEnabled(self: Package, alias: []const u8) bool {
        if (self.cfg.hasFeature(alias)) return true;
        for (self.enabled.items) |name| {
            if (std.mem.startsWith(u8, name, "dep:") and std.mem.eql(u8, name[4..], alias)) return true;
        }
        return false;
    }
};

fn addPatches(self: *CargoGraph, base: []const u8, patches: []const manifest.PatchSpec) !void {
    for (patches) |patch| {
        const path = patch.path orelse continue;
        try self.patches.put(self.tmp, patch.package orelse patch.name, try @import("discovery.zig").resolvePath(self.tmp, &.{ base, path }));
    }
}

pub fn discoverSources(self: *CargoGraph, start: []const u8) ![]const u8 {
    const config = try manifest.loadCargoConfigUpwards(self.tmp, self.io, start);
    var origin = start;
    if (config) |loaded| {
        if (loaded.config.vendoredDirectory()) |path| {
            const vendor = try @import("discovery.zig").resolvePath(self.tmp, &.{ loaded.config_root, path });
            self.vendor = vendor;
            // Packaged crates can ship a standalone lockfile and workspace.
            // Resolve them in the consuming project's source context.
            var ancestor = std.fs.path.dirname(start);
            while (ancestor) |dir| : (ancestor = std.fs.path.dirname(dir)) {
                if (std.mem.eql(u8, dir, vendor)) {
                    origin = loaded.config_root;
                    break;
                }
            }
        }
    }
    var base = origin;
    while (true) {
        if (try readRaw(self, base)) |m| {
            if (m.has_workspace or std.mem.eql(u8, base, origin)) try addPatches(self, base, m.patches.items);
            if (m.has_workspace) break;
        }
        base = std.fs.path.dirname(base) orelse break;
    }
    if (config) |loaded| try addPatches(self, loaded.config_root, loaded.config.patches.items);
    return origin;
}

fn vendorMatches(self: *CargoGraph, dir: []const u8, name: []const u8, locked: ?*const manifest.LockPackage, req: ?[]const u8) !bool {
    const m = try read(self, dir) orelse return false;
    if (!std.mem.eql(u8, m.package.name, name)) return false;
    if (locked) |pkg| return std.mem.eql(u8, m.package.version, pkg.version);
    return req == null or manifest.matchesVersionPrefix(m.package.version, req.?);
}

pub fn vendorDir(self: *CargoGraph, dep: manifest.Dependency, locked: ?*const manifest.LockPackage) !?[]const u8 {
    const base = self.vendor orelse return null;
    const name = dep.package orelse dep.name;
    if (name.len == 0 or std.mem.eql(u8, name, ".") or std.mem.eql(u8, name, "..") or std.mem.findAny(u8, name, "/\\") != null)
        return error.InvalidVendorPackage;
    const version = if (locked) |pkg| pkg.version else dep.version;
    if (version) |ver| {
        if (std.mem.findAny(u8, ver, "/\\") != null) return error.InvalidVendorPackage;
        const leaf = try std.fmt.allocPrint(self.tmp, "{s}-{s}", .{ name, ver });
        const path = try std.fs.path.join(self.tmp, &.{ base, leaf });
        if (try vendorMatches(self, path, name, locked, dep.version)) return try canonical(self, path);
    }
    const plain = try std.fs.path.join(self.tmp, &.{ base, name });
    if (try vendorMatches(self, plain, name, locked, dep.version)) return try canonical(self, plain);

    // Nonstandard directory names require manifest inspection. Index once per graph.
    if (self.vendor_index == null) {
        var dir = openDirAnyPath(self.io, base, .{ .iterate = true }) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        defer dir.close(self.io);
        self.vendor_index = .empty;
        var iter = dir.iterate();
        while (try iter.next(self.io)) |entry| {
            if (entry.kind != .directory) continue;
            const path = try std.fs.path.join(self.tmp, &.{ base, entry.name });
            const m = try readRaw(self, path) orelse continue;
            const slot = try self.vendor_index.?.getOrPut(self.tmp, m.package.name);
            if (!slot.found_existing) slot.value_ptr.* = .empty;
            try slot.value_ptr.append(self.tmp, path);
        }
    }
    const candidates = self.vendor_index.?.get(name) orelse return null;
    var found: ?[]const u8 = null;
    for (candidates.items) |path| {
        if (!try vendorMatches(self, path, name, locked, dep.version)) continue;
        if (found != null) return error.AmbiguousVendorPackage;
        found = path;
    }
    return if (found) |path| try canonical(self, path) else null;
}

pub fn readLock(self: *CargoGraph, start: []const u8) !void {
    var base = start;
    for (0..6) |_| {
        const path = try std.fs.path.join(self.tmp, &.{ base, "Cargo.lock" });
        const data = readFileAnyPath(self.tmp, self.io, path) catch |err| switch (err) {
            error.FileNotFound => {
                base = std.fs.path.dirname(base) orelse break;
                continue;
            },
            else => return err,
        };
        self.lock = try manifest.parseCargoLock(self.tmp, data);
        self.lock_bytes = data;
        const root = &self.packages.items[0];
        if (!std.mem.eql(u8, base, self.root_dir orelse root.dir)) {
            if (self.lock.?.findPackage(root.m.package.name, root.m.package.version) != null)
                try restrictDefaults(self, root);
        }
        break;
    }
}

// An ancestor lock may omit optional dependencies, including ones enabled
// by a forwarded feature (e.g. rand_core/os_rng). Keep each default atomic.
fn restrictDefaults(self: *CargoGraph, root: *Package) !void {
    if (root.enabled.items.len == 0) return;
    var kept: std.ArrayList([]const u8) = .empty;
    for (root.m.default_features.items) |feature| {
        if (try availableDefault(self, root, feature)) try kept.append(self.tmp, feature);
    }
    if (kept.items.len == root.m.default_features.items.len) return;
    root.enabled.clearRetainingCapacity();
    try root.configure(self.tmp, false, kept.items);
}

fn availableDefault(self: *CargoGraph, root: *const Package, feature: []const u8) !bool {
    var branch = Package{ .dir = root.dir, .m = root.m };
    try branch.configure(self.tmp, false, &.{feature});
    var pending: std.ArrayList(Package) = .empty;
    var children: std.StringHashMapUnmanaged(Package) = .empty;
    try pending.append(self.tmp, branch);
    while (pending.pop()) |pkg| {
        for (pkg.m.dependencies.items) |dep| {
            if (dep.workspace or dep.path != null or self.patches.contains(dep.package orelse dep.name)) continue;
            // Required dependencies bring their own features independently
            // of this branch. Only follow features forwarded to them.
            if (dep.optional) {
                if (!pkg.optionalEnabled(dep.name)) continue;
            } else {
                for (pkg.enabled.items) |name| {
                    if (Package.forwardedFeature(name, dep.name) != null) break;
                } else continue;
            }
            const locked = try lockedDep(self, &pkg, dep) orelse {
                // Required edges are diagnosed by resolve, independent of defaults.
                if (dep.optional) return false;
                continue;
            };
            const dir = try vendorDir(self, dep, locked) orelse continue;
            const entry = try children.getOrPut(self.tmp, dir);
            const child = entry.value_ptr;
            if (!entry.found_existing) child.* = .{
                .dir = dir,
                .m = try read(self, dir) orelse return error.MissingDependencyManifest,
                .locked = locked,
            };
            const before = child.enabled.items.len;
            if (dep.optional) try child.configure(self.tmp, dep.default_features, dep.features.items);
            try child.configureForwarded(self.tmp, dep.name, pkg.enabled.items);
            if (child.enabled.items.len != before) try pending.append(self.tmp, child.*);
        }
    }
    return true;
}

pub fn lockedDep(self: *CargoGraph, pkg: *const Package, dep: manifest.Dependency) !?*const manifest.LockPackage {
    const lock = self.lock orelse return null;
    const name = dep.package orelse dep.name;
    const parent = pkg.locked orelse lock.findPackage(pkg.m.package.name, pkg.m.package.version);
    var requirement = dep.version;
    if (parent) |p| {
        for (p.dependencies.items) |ref| {
            var parts = std.mem.tokenizeScalar(u8, ref, ' ');
            if (!std.mem.eql(u8, parts.next() orelse continue, name)) continue;
            // A lock edge already records Cargo’s resolved version, which
            // may be newer than the manifest’s minimum requirement.
            requirement = null;
            const version = parts.next() orelse break;
            const from = parts.next();
            for (lock.packages.items) |*candidate| {
                if (!std.mem.eql(u8, candidate.name, name) or !std.mem.eql(u8, candidate.version, version)) continue;
                // Cargo names the source when two share a name and version.
                if (from) |source| if (!manifest.Source.named(candidate.source, source)) continue;
                return candidate;
            }
            return null;
        }
    }
    var found: ?*const manifest.LockPackage = null;
    for (lock.packages.items) |*candidate| {
        if (!std.mem.eql(u8, candidate.name, name)) continue;
        if (requirement) |req| {
            if (!manifest.matchesVersionPrefix(candidate.version, req)) continue;
        }
        if (found != null) return error.AmbiguousLockedPackage;
        found = candidate;
    }
    return found;
}

pub fn registryDir(self: *CargoGraph, paths: LoadOptions.CargoPaths, pkg: *const manifest.LockPackage, fetch_locked: ?LoadOptions.FetchLocked) ![]const u8 {
    return findRegistryDir(self, paths, pkg) catch |err| {
        if (err != error.MissingRegistrySource and err != error.FileNotFound) return err;
        const fetch = fetch_locked orelse return err;
        const bytes = self.lock_bytes orelse return err;
        try fetch(self.tmp, self.io, try paths.cargoHome(self.tmp), bytes, pkg);
        // Fetching publishes a new registry directory. Discard negative
        // manifest probes and enumerate it once for the entire lock.
        self.lock_bytes = null;
        self.registry_dirs.clearRetainingCapacity();
        self.manifests.clearRetainingCapacity();
        return findRegistryDir(self, paths, pkg);
    };
}

/// The packages of one checkout, nearest the root first.
pub const GitRepo = struct { dirs: []const []const u8, unreadable: ?anyerror };

pub fn gitDir(self: *CargoGraph, paths: LoadOptions.CargoPaths, pkg: *const manifest.LockPackage, fetch_locked: ?LoadOptions.FetchLocked) ![]const u8 {
    const commit = (try manifest.Source.parse(pkg.source)).?.git.commit;
    const entry = try self.git_repos.getOrPut(self.tmp, commit);
    if (!entry.found_existing) {
        errdefer _ = self.git_repos.remove(commit);
        const checkouts = @import("../../store/git_checkout.zig");
        const home = try paths.cargoHome(self.tmp);
        const root = try checkouts.find(self.tmp, self.io, home, commit) orelse fetched: {
            const fetch = fetch_locked orelse return error.MissingGitCheckout;
            try fetch(self.tmp, self.io, home, self.lock_bytes orelse "", pkg);
            break :fetched try checkouts.find(self.tmp, self.io, home, commit) orelse return error.MissingGitCheckout;
        };
        entry.value_ptr.* = try indexGitRepo(self, root);
    }
    for (entry.value_ptr.dirs) |dir| {
        const m = (try read(self, dir)).?;
        if (std.mem.eql(u8, m.package.name, pkg.name) and std.mem.eql(u8, m.package.version, pkg.version)) return canonical(self, dir);
    }
    return entry.value_ptr.unreadable orelse error.MissingGitPackage;
}

/// A dependency names only the repository. Its folder is found by package
/// name, so read every manifest once. Breadth first and sorted: when two
/// folders hold the same package the choice does not depend on the disk.
fn indexGitRepo(self: *CargoGraph, root: []const u8) !GitRepo {
    var found: std.ArrayList([]const u8) = .empty;
    var unreadable: ?anyerror = null;
    var queue: std.ArrayList([]const u8) = .empty;
    try queue.append(self.tmp, root);
    var at: usize = 0;
    while (at < queue.items.len) : (at += 1) {
        const path = queue.items[at];
        // Repositories hold broken manifests as test data. One matters only
        // if the package is then missing.
        if (read(self, path)) |m| {
            if (m != null and m.?.package.name.len != 0) try found.append(self.tmp, path);
        } else |err| {
            if (err == error.OutOfMemory) return err;
            unreadable = unreadable orelse err;
        }
        var dir = try openDirAnyPath(self.io, path, .{ .iterate = true });
        defer dir.close(self.io);
        const first = queue.items.len;
        var iter = dir.iterate();
        while (try iter.next(self.io)) |child| {
            if (child.kind != .directory or child.name[0] == '.' or std.mem.eql(u8, child.name, "target")) continue;
            try queue.append(self.tmp, try std.fs.path.join(self.tmp, &.{ path, child.name }));
        }
        std.mem.sortUnstable([]const u8, queue.items[first..], {}, struct {
            fn less(_: void, l: []const u8, r: []const u8) bool {
                return std.mem.lessThan(u8, l, r);
            }
        }.less);
    }
    return .{ .dirs = found.items, .unreadable = unreadable };
}

fn findRegistryDir(self: *CargoGraph, paths: LoadOptions.CargoPaths, pkg: *const manifest.LockPackage) ![]const u8 {
    if (self.registry_dirs.items.len == 0) {
        const home = try paths.cargoHome(self.tmp);
        const src = try std.fs.path.join(self.tmp, &.{ home, "registry", "src" });
        var dir = try openDirAnyPath(self.io, src, .{ .iterate = true });
        defer dir.close(self.io);
        var iter = dir.iterate();
        while (try iter.next(self.io)) |entry| {
            if (entry.kind == .directory) try self.registry_dirs.append(self.tmp, try std.fs.path.join(self.tmp, &.{ src, entry.name }));
        }
    }
    if (std.mem.findAny(u8, pkg.name, "/\\") != null or std.mem.findAny(u8, pkg.version, "/\\") != null)
        return error.InvalidLockedPackage;
    const leaf = try std.fmt.allocPrint(self.tmp, "{s}-{s}", .{ pkg.name, pkg.version });
    for (self.registry_dirs.items) |base| {
        const dir = try std.fs.path.join(self.tmp, &.{ base, leaf });
        if (try read(self, dir)) |m| {
            if (!std.mem.eql(u8, m.package.name, pkg.name) or !std.mem.eql(u8, m.package.version, pkg.version))
                return error.RegistryPackageMismatch;
            return dir;
        }
    }
    return error.MissingRegistrySource;
}

// Cargo defaults a package with no edition to Rust 2015. Loose sources
// have no Cargo compatibility contract and retain the compiler default.
pub fn sourceEdition(m: manifest.Manifest) []const u8 {
    if (m.package.edition.len != 0) return m.package.edition;
    return if (m.package.name.len == 0) "2024" else "2015";
}

pub fn read(self: *CargoGraph, dir: []const u8) !?manifest.Manifest {
    var m = try readRaw(self, dir) orelse return null;
    if (m.package.inherits.count() != 0) {
        var root = m;
        var base = dir;
        while (!root.has_workspace) {
            base = std.fs.path.dirname(base) orelse return missingField(self, dir, m.package);
            root = try readRaw(self, base) orelse continue;
        }
        if (!m.package.inherit(root.workspace_package)) return missingField(self, dir, m.package);
    }
    return m;
}

fn missingField(self: *CargoGraph, dir: []const u8, package: manifest.PackageInfo) anyerror {
    var fields = package.inherits.iterator();
    const field = try self.tmp.dupe(u8, @tagName(fields.next().?));
    std.mem.replaceScalar(u8, field, '_', '-');
    if (self.report) |report| try report(.{ .missing_workspace_field = .{ .manifest = try std.fs.path.join(self.tmp, &.{ dir, "Cargo.toml" }), .field = field } });
    return error.MissingWorkspaceField;
}

fn readRaw(self: *CargoGraph, dir: []const u8) !?manifest.Manifest {
    const entry = try self.manifests.getOrPut(self.tmp, dir);
    if (entry.found_existing) return entry.value_ptr.*;
    entry.value_ptr.* = null;
    const path = try std.fs.path.join(self.tmp, &.{ dir, "Cargo.toml" });
    const data = readFileAnyPath(self.tmp, self.io, path) catch |err| switch (err) {
        error.FileNotFound => return null,
        else => return err,
    };
    entry.value_ptr.* = try manifest.parse(self.tmp, data);
    return entry.value_ptr.*;
}
pub fn register(self: *CargoGraph, dir: []const u8, m: manifest.Manifest) !void {
    try self.dirs.put(self.tmp, dir, @intCast(self.packages.items.len));
    try self.packages.append(self.tmp, .{ .dir = dir, .m = m });
}
pub fn canonical(self: *CargoGraph, path: []const u8) ![]const u8 {
    if (self.dirs.getKey(path)) |known| return known;
    return @import("discovery.zig").logicalPath(try std.Io.Dir.cwd().realPathFileAlloc(self.io, path, self.tmp));
}

pub fn depDir(self: *CargoGraph, pkg: *const Package, dep: *manifest.Dependency, opts: LoadOptions) !?[]const u8 {
    // A published path refers to the author's checkout, never to our filesystem.
    if (pkg.published) return null;
    var base = pkg.dir;
    var path = dep.path;
    if (dep.workspace) {
        for (0..5) |_| {
            if (try read(self, base)) |m| {
                if (m.findWorkspaceDependency(dep.name)) |inherited| {
                    path = inherited.path;
                    dep.package = inherited.package;
                    dep.version = inherited.version;
                    dep.default_features = inherited.default_features and dep.default_features;
                    dep.optional = inherited.optional or dep.optional;
                    var features = try inherited.features.clone(self.tmp);
                    try features.appendSlice(self.tmp, dep.features.items);
                    dep.features = features;
                    break;
                }
                if (m.has_workspace) {
                    const members = try @import("membership.zig").collect(self, base, m);
                    for (members.entries.items) |member| {
                        if (std.mem.eql(u8, member.data.package.name, dep.package orelse dep.name))
                            return try canonical(self, try std.fs.path.join(self.tmp, &.{ base, member.rel }));
                    }
                    break;
                }
            }
            base = std.fs.path.dirname(base) orelse break;
        }
    }
    const rel = path orelse return null;
    const dir = if (std.fs.path.isAbsolute(rel)) rel else try std.fs.path.join(self.tmp, &.{ base, rel });
    return canonical(self, dir) catch |err| {
        if (err == error.FileNotFound) return opts.missing(dir);
        return err;
    };
}

test "vendored defaults keep local and locked branches but prune absent forwarded dependencies" {
    const t = std.testing;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(io, ".cargo");
    try tmp.dir.createDirPath(io, "vendor/root");
    try tmp.dir.createDirPath(io, "vendor/helper");
    try tmp.dir.writeFile(io, .{ .sub_path = ".cargo/config.toml", .data =
        \\[source.crates-io]
        \\replace-with = "local"
        \\[source.local]
        \\directory = "vendor"
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.lock", .data =
        \\[[package]]
        \\name = "root"
        \\version = "1.0.0"
        \\[[package]]
        \\name = "helper"
        \\version = "1.0.0"
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "vendor/helper/Cargo.toml", .data =
        \\[package]
        \\name = "helper"
        \\version = "1.0.0"
        \\[features]
        \\extra = ["dep:missing"]
        \\[dependencies]
        \\missing = { version = "1", optional = true }
    });
    const m = try manifest.parse(a,
        \\[package]
        \\name = "root"
        \\version = "1.0.0"
        \\[features]
        \\default = ["plain", "local", "direct", "nested"]
        \\plain = ["absent?/std"]
        \\local = ["dep:alias"]
        \\direct = ["dep:absent"]
        \\nested = ["alias/extra"]
        \\[dependencies]
        \\alias = { package = "helper", version = "1", optional = true }
        \\absent = { version = "1", optional = true }
    );
    var graph = CargoGraph{ .tmp = a, .io = io };
    try register(&graph, try tmp.dir.realPathFileAlloc(io, "vendor/root", a), m);
    const root = &graph.packages.items[0];
    // Registration leaves defaults undecided until the command supplies its selection.
    try t.expectEqual(0, root.enabled.items.len);
    try graph.prepareRoot(.{ .resolve_cargo_lock = true, .include_tests = true });
    try t.expect(root.cfg.hasFeature("plain"));
    try t.expect(root.cfg.hasFeature("local"));
    try t.expect(root.optionalEnabled("alias"));
    try t.expect(!root.cfg.hasFeature("direct"));
    try t.expect(!root.cfg.hasFeature("nested"));
    try t.expect(!root.optionalEnabled("absent"));
}

test "a cold registry fetches the lock once and discovers the published manifest" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const cargo = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const paths: LoadOptions.CargoPaths = .{ .cargo_home = cargo, .home = null };
    const pkg = manifest.LockPackage{ .name = "demo", .version = "1.0.0" };
    var graph = CargoGraph{ .tmp = a, .io = t.io, .lock_bytes = "lock contents" };
    const fetch = struct {
        fn run(alloc: Allocator, io: std.Io, home: []const u8, bytes: []const u8, selected: *const manifest.LockPackage) !void {
            try t.expectEqualStrings("demo", selected.name);
            try t.expectEqualStrings("lock contents", bytes);
            const dir = try std.fs.path.join(alloc, &.{ home, "registry", "src", "test", "demo-1.0.0" });
            try std.Io.Dir.cwd().createDirPath(io, dir);
            try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = try std.fs.path.join(alloc, &.{ dir, "Cargo.toml" }), .data = "[package]\nname='demo'\nversion='1.0.0'\n" });
        }
    }.run;
    try t.expectError(error.FileNotFound, registryDir(&graph, paths, &pkg, null));
    const dir = try registryDir(&graph, paths, &pkg, fetch);
    try t.expectEqualStrings("demo-1.0.0", std.fs.path.basename(dir));
    try t.expectEqualStrings(dir, try registryDir(&graph, paths, &pkg, null));
}
