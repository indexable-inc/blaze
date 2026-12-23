//! Only selected roots and requested local dependencies pay to read source.
const std = @import("std");
const m = @import("model.zig");
const graph = @import("mod.zig");
const discover = @import("discover.zig");
const Member = discover.Member;
const file = @import("project_file.zig");
const units = @import("units.zig");
const Vendor = @import("vendor.zig").Vendor;
const Record = @import("index.zig").Record;
const A = std.mem.Allocator;
const S = m.S;
const path = std.fs.path;
const cwd = std.Io.Dir.cwd;

fn eq(x: S, y: S) bool {
    return std.mem.eql(u8, x, y);
}
fn exists(io: std.Io, name: S) !bool {
    cwd().access(io, name, .{}) catch |err| {
        if (err == error.FileNotFound) return false;
        return err;
    };
    return true;
}

const Location = struct {
    root: S,
    dir: S,

    fn selected(l: Location, a: A, all: []const Member) ![]const Member {
        for (all) |p| if (eq(p.dir, l.dir)) return a.dupe(Member, &.{p});
        if (!eq(l.root, l.dir) or all.len == 0) return error.NoTargets;
        var programs: std.ArrayList(Member) = .empty;
        for (all) |p| if (p.main != null) try programs.append(a, p);
        return if (programs.items.len == 0) all else programs.items;
    }

    pub fn dirs(l: Location, a: A, c: *graph.Cache) ![]const S {
        const chosen = try l.selected(a, try discover.members(a, c.io, l.root, &c.clash));
        const out = try a.alloc(S, chosen.len);
        for (chosen, out) |p, *d| d.* = p.dir;
        return out;
    }
};

pub fn locate(a: A, c: *graph.Cache, dir: S) !?Location {
    const abs = if (path.isAbsolute(dir)) try path.resolveAlloc(a, &.{dir}) else try cwd().realPathFileAlloc(c.io, dir, a);
    if (c.src_dir.len != 0 and @import("workspace.zig").within(c.src_dir, abs)) return null;
    var here: S = abs;
    while (true) {
        if (try exists(c.io, try path.join(a, &.{ here, "project.bl" }))) return .{ .root = here, .dir = abs };
        if (eq(path.basename(here), "vendor") or try exists(c.io, try path.join(a, &.{ here, "Cargo.toml" }))) return null;
        here = path.dirname(here) orelse return null;
    }
}

const Candidate = union(enum) { member: Member, outside: file.Use };
const Visible = std.StringArrayHashMapUnmanaged(Candidate);

/// First segments available to every member, including its own library.
pub fn visiblePackages(a: A, all: []const Member, project: file.Project, why: *S) !Visible {
    var out: Visible = .empty;
    for (all) |member| try out.put(a, try units.normalized(a, member.name), .{ .member = member });
    for (project.uses) |use| {
        const key = try units.normalized(a, use.name);
        if (out.contains(key)) {
            why.* = try std.fmt.allocPrint(a, "ambiguous package name {s}", .{key});
            return error.AmbiguousExtern;
        }
        try out.put(a, key, .{ .outside = use });
    }
    return out;
}

const Provider = struct {
    a: A,
    c: *graph.Cache,
    project: file.Project,
    visible: Visible,
    by_dir: std.StringHashMapUnmanaged(Member) = .empty,
    github_dirs: std.StringHashMapUnmanaged(S) = .empty,
    vendor: Vendor,

    fn dependency(p: *Provider, candidate: Candidate) !m.Dep {
        switch (candidate) {
            .member => |child| return .{ .name = child.name, .package = child.name, .path = child.dir },
            .outside => |use| {
                var dep: m.Dep = .{ .name = use.name, .package = use.name, .renamed = true, .features = use.features, .default_features = use.default_features };
                if (std.mem.startsWith(u8, use.version, "github:")) {
                    const dir = try p.vendor.github(use.name, use.version);
                    try p.github_dirs.put(p.a, dir, use.version);
                    dep.path = dir;
                } else dep.req = try std.mem.concat(p.a, u8, &.{ "=", use.version });
                return dep;
            },
        }
    }

    fn package(p: *Provider, member: Member, root: bool, testing: bool) !m.Package {
        const a = p.a;
        var source = member;
        if (!root) source.main = null;
        var targets: std.ArrayList(m.Target) = .empty;
        if (source.lib) |lib| try targets.append(a, .{ .name = member.name, .path = lib, .kind = .lib });
        if (source.main) |main| try targets.append(a, .{ .name = member.name, .path = main, .kind = .bin });
        if (targets.items.len == 0) return error.MissingLibraryTarget;
        var deps: std.ArrayList(m.Dep) = .empty;
        for (try discover.references(a, p.c.io, source, testing)) |name| {
            const candidate = p.visible.get(name) orelse continue;
            if (candidate == .member and eq(candidate.member.dir, member.dir)) continue;
            try deps.append(a, try p.dependency(candidate));
        }
        var features: std.ArrayList(m.Feature) = .empty;
        for (p.project.packages) |override| if (eq(override.name, member.name)) {
            try features.append(a, .{ .name = "default", .values = override.features });
            for (override.features) |name| if (!eq(name, "default")) try features.append(a, .{ .name = name, .values = &.{} });
        };
        return .{ .dir = member.dir, .name = member.name, .version = "0.0.0", .resolver = 3, .edition = m.Edition.fromString(p.project.edition), .targets = targets.items, .deps = deps.items, .features = features.items };
    }

    pub fn local(p: *Provider, dir: S) !m.Package {
        if (p.by_dir.get(dir)) |member| return p.package(member, false, false);
        return p.c.local(dir);
    }
    pub fn prepare(_: *Provider, _: A, _: []const m.Dep, _: []const m.Request, _: []const m.Patch) !void {}
    pub fn records(p: *Provider, name: S) ![]const Record {
        return p.vendor.records(name);
    }
    pub fn registry(p: *Provider, name: S, r: Record) !m.Package {
        return p.vendor.registry(name, r);
    }
};

pub fn plan(a: A, c: *graph.Cache, l: Location, opts: m.Options, write: bool) ![]const units.Unit {
    c.project_root = l.root;
    if (try exists(c.io, try path.join(a, &.{ l.root, "Cargo.toml" }))) c.note = "note: project.bl takes precedence over Cargo.toml at the project root";
    const bytes = try cwd().readFileAlloc(c.io, try path.join(a, &.{ l.root, "project.bl" }), a, .limited(4 << 20));
    const project = try file.parse(a, bytes, &c.clash);
    if (!eq(project.edition, "blaze-2027") and !eq(project.edition, "blaze-2026.11")) return error.InvalidEdition;
    const all = try discover.members(a, c.io, l.root, &c.clash);
    var provider: Provider = .{ .a = a, .c = c, .project = project, .visible = try visiblePackages(a, all, project, &c.clash), .vendor = try Vendor.init(a, c, l.root) };
    for (all) |member| try provider.by_dir.put(a, member.dir, member);
    for (project.packages) |override| {
        for (all) |member| {
            if (eq(override.name, member.name)) break;
        } else {
            c.clash = try std.fmt.allocPrint(a, "no project package named {s}", .{override.name});
            return error.UnknownProjectPackage;
        }
    }
    for (project.uses) |use| {
        if (std.mem.startsWith(u8, use.version, "github:")) continue;
        _ = @import("semver.zig").Version.parse(use.version) catch {
            const newest = try provider.vendor.newest(use.name, use.version);
            c.clash = try std.fmt.allocPrint(a, "{s} needs an exact version, got {s}{s}{s}", .{ use.name, use.version, if (newest != null) ", try " else "", newest orelse "" });
            return error.ExpectedExactVersion;
        };
    }
    const chosen = try l.selected(a, all);
    var external: std.ArrayList(m.Package) = .empty;
    const result = try resolve(&provider, l, chosen, opts, write, &external);
    const sync = @import("project_lock.zig").sync;
    if (!write) {
        // Most projects have identical pins with and without the test harness.
        sync(a, c.io, l.root, external.items, false, !eq(l.dir, l.root), &c.clash) catch |err| {
            if (err != error.StaleProjectLock or !eq(l.dir, l.root)) return err;
            // Only extra lines can belong to the other configuration.
            try sync(a, c.io, l.root, external.items, false, true, &c.clash);
            c.clash = "";
            var other = opts;
            other.testing = !opts.testing;
            _ = try resolve(&provider, l, chosen, other, false, &external);
            try sync(a, c.io, l.root, external.items, false, false, &c.clash);
        };
    } else {
        var tests = opts;
        tests.testing = true;
        _ = try resolve(&provider, l, chosen, tests, true, &external);
        try sync(a, c.io, l.root, external.items, true, false, &c.clash);
    }
    return result;
}

fn resolve(provider: *Provider, l: Location, chosen: []const Member, opts: m.Options, write: bool, external: *std.ArrayList(m.Package)) ![]const units.Unit {
    const a = provider.a;
    const c = provider.c;
    const roots = try a.alloc(m.Package, chosen.len);
    for (chosen, roots) |member, *root| root.* = try provider.package(member, true, opts.testing);
    const lock = if (write) try graph.readLock(a, c.io, l.root) else try @import("project_lock.zig").preferences(a, c.io, l.root);
    const nodes = graph.resolve(a, provider, .{ .roots = roots, .opts = opts, .clash = &c.clash, .lock = lock }) catch |err| {
        if (!write and (err == error.MissingIndex or err == error.MissingRegistrySource or err == error.VersionConflict))
            c.clash = try std.fmt.allocPrint(a, "{s}run blaze lock {s}", .{ if (c.clash.len == 0) "" else try std.mem.concat(a, u8, &.{ c.clash, "\n" }), l.root });
        return err;
    };
    c.clash = "";
    // Semver precedence ignores build metadata. An explicit pin includes it.
    for (nodes) |node| {
        if (!provider.by_dir.contains(node.pkg.dir)) continue;
        for (node.edges) |edge| {
            const dep = node.pkg.deps[edge.dep];
            if (dep.path == null and !eq(dep.req[1..], nodes[edge.node].pkg.version)) return error.PathVersionMismatch;
        }
    }
    const result = try units.emitDiagnosed(a, nodes, opts, &c.clash);
    for (nodes) |node| {
        var pkg = node.pkg;
        if (provider.by_dir.contains(pkg.dir)) continue;
        if (provider.github_dirs.get(pkg.dir)) |spec| pkg.version = spec;
        try external.append(a, pkg);
    }
    return result;
}

pub fn updateLock(a: A, c: *graph.Cache, dir: S) !void {
    const l = try locate(a, c, dir) orelse return error.ExpectedProject;
    _ = try plan(a, c, l, .own, true);
}

test "rust.package project reaches two of three members and prints a cycle" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    var cache: graph.Cache = .{ .a = a, .io = io, .until = null, .src_dir = "", .index_dir = root };
    for ([_]S{ "app", "modules/math-core/src", "unused" }) |dir| try tmp.dir.createDirPath(io, dir);
    try tmp.dir.writeFile(io, .{ .sub_path = "project.bl", .data =
        \\Project { uses: { absent: "1.0.0" }, packages: { "math-core": { features: ["wide"] } }, .. }
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data = "unreadable as a Cargo manifest" });
    try tmp.dir.writeFile(io, .{ .sub_path = "app/main.bl", .data = "use math_core::add; fn main() { add(); }" });
    try tmp.dir.writeFile(io, .{ .sub_path = "modules/math-core/src/lib.bl", .data = "pub fn add() {}" });
    try tmp.dir.writeFile(io, .{ .sub_path = "unused/lib.bl", .data = "use absent::broken;" });
    const result = try graph.plan(a, &cache, root, .own);
    try t.expectEqual(2, result.len);
    try t.expect(cache.note.len != 0);
    try t.expectEqualStrings("math_core", result[0].crate_name);
    try t.expectEqual(m.Edition.blaze2027, result[0].edition);
    try t.expectEqual(0, result[1].dependencies[0].unit);
    try t.expectEqualStrings("app", result[1].crate_name);
    for (result[0].features) |feature| {
        if (eq(feature, "wide")) break;
    } else return error.MissingFeature;
    try tmp.dir.writeFile(io, .{ .sub_path = "modules/math-core/src/lib.bl", .data = "pub fn add() { app::run(); }" });
    try tmp.dir.writeFile(io, .{ .sub_path = "app/lib.bl", .data = "pub fn run() {}" });
    try t.expectError(error.PackageCycle, graph.plan(a, &cache, root, .own));
    try t.expectEqualStrings("app -> math-core -> app", cache.clash);
}

test "rust.package project locks a vendored Cargo crate only on request" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    var cache: graph.Cache = .{ .a = a, .io = io, .until = null, .src_dir = "", .index_dir = root };
    try tmp.dir.createDirPath(io, "vendor/rusty/src");
    try tmp.dir.writeFile(io, .{ .sub_path = "vendor/rusty/Cargo.toml", .data = "[package]\nname='rusty'\nversion='1.2.3'\nedition='2021'\n[features]\ndefault=['slow']\nslow=[]\nfast=[]\n" });
    const lib = "vendor/rusty/src/lib.rs";
    try tmp.dir.writeFile(io, .{ .sub_path = lib, .data = "pub fn run() {}" });
    try tmp.dir.writeFile(io, .{ .sub_path = "main.bl", .data = "fn main() { rusty::run(); }" });
    try tmp.dir.writeFile(io, .{ .sub_path = "project.bl", .data =
        \\Project { uses: { rusty: "^1" }, .. }
    });
    try t.expectError(error.ExpectedExactVersion, graph.plan(a, &cache, root, .own));
    try t.expect(std.mem.find(u8, cache.clash, "1.2.3") != null);
    try tmp.dir.writeFile(io, .{ .sub_path = "project.bl", .data =
        \\Project { uses: { rusty: { version: "1.2.3", features: ["fast"], default_features: false } }, .. }
    });
    try t.expectError(error.MissingProjectLock, graph.plan(a, &cache, root, .own));
    try updateLock(a, &cache, root);
    const result = try graph.plan(a, &cache, root, .own);
    try t.expectEqual(2, result.len);
    try t.expectEqual(m.Edition.rust2021, result[0].edition);
    try t.expectEqual(1, result[0].features.len);
    try t.expectEqualStrings("fast", result[0].features[0]);
    try tmp.dir.writeFile(io, .{ .sub_path = "main.bl", .data = "#[cfg(test)] mod tests { use rusty::run; } fn main() {}" });
    try updateLock(a, &cache, root);
    try t.expectEqual(1, (try graph.plan(a, &cache, root, .own)).len);
    var tests: m.Options = .own;
    tests.testing = true;
    try t.expectEqual(2, (try graph.plan(a, &cache, root, tests)).len);
    try tmp.dir.writeFile(io, .{ .sub_path = lib, .data = "pub fn run() { }" });
    try t.expectError(error.StaleProjectLock, graph.plan(a, &cache, root, .own));
    const cargo = try graph.plan(a, &cache, try path.join(a, &.{ root, "vendor/rusty" }), .own);
    try t.expectEqualStrings("rusty", cargo[0].crate_name);
    try t.expect(cache.project_root == null);
}
