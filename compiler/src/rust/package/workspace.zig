//! Workspace selection and path sources. The caller owns the arena for the plan.
const std = @import("std");
const m = @import("model.zig");
const manifest = @import("build_inputs.zig");
const targets = @import("targets.zig");
const toml = @import("toml.zig");
const profile = @import("profile.zig");
const discover = @import("discover.zig");
const project_file = @import("project_file.zig");
const units = @import("units.zig");
const A = std.mem.Allocator;
const Io = std.Io;
const S = m.S;
const path = std.fs.path;
const ArrayList = std.ArrayList;
const StringHashMapUnmanaged = std.StringHashMapUnmanaged;
const mem = std.mem;
const assert = std.debug.assert;

const cargo_toml = "Cargo.toml";
const project_bl = "project.bl";
const package_bl = "package.bl";
const workspace_key = "workspace";
const package_key = "package";

const Document = struct {
    dir: S,
    tables: []const toml.Table,

    fn open(a: A, io: Io, dir: S) !Document {
        const file = try path.join(a, &.{ dir, cargo_toml });
        const src = try Io.Dir.cwd().readFileAlloc(io, file, a, .limited(16 << 20));
        return .{ .dir = dir, .tables = try toml.parse(a, src) };
    }

    fn get(d: Document, key: S) ?toml.Table {
        for (d.tables) |t| if (t.is(key)) return t;
        // TOML creates parent tables implicitly.
        if (eq(key, workspace_key)) {
            for (d.tables) |t| {
                if (t.path.len > 1 and eq(t.path[0], key)) return .{ .path = t.path[0..1] };
            }
        }
        return null;
    }

    fn workspace(d: Document, a: A, io: Io, limit: ?S) !?Document {
        if (d.get(workspace_key) != null) return d;
        if (d.get(package_key)) |p| {
            if (p.get(workspace_key)) |rel| {
                const folder = try path.resolveAlloc(a, &.{ d.dir, rel });
                if (limit) |base| if (!within(base, folder)) return error.OutsideGitCheckout;
                const root = try open(a, io, folder);
                if (root.get(workspace_key) == null) return error.MissingWorkspace;
                return root;
            }
        }
        var dir = d.dir;
        while (path.dirname(dir)) |parent| {
            if (limit) |base| if (!within(base, parent)) break;
            if (parent.len >= dir.len) break;
            dir = parent;
            const candidate = open(a, io, dir) catch |err| switch (err) {
                error.FileNotFound => continue,
                else => return err,
            };
            if (candidate.get(workspace_key)) |ws| return if (try holds(a, ws, dir, d.dir)) candidate else null;
        }
        return null;
    }

    fn resolver(root: Document, a: A) !u8 {
        const table = root.get(workspace_key) orelse return error.MissingWorkspace;
        if (table.get("resolver")) |s| return parseResolver(s);
        if (root.get(package_key) == null) return 1;
        return (try manifest.parseTables(a, root.tables, root.dir, root.tables, root.dir)).resolver;
    }

    fn package(d: Document, a: A, io: Io, ws: ?Document) !m.Package {
        var p = try manifest.parseTables(
            a,
            d.tables,
            d.dir,
            if (ws) |w| w.tables else null,
            if (ws) |w| w.dir else d.dir,
        );
        p.targets = try targets.discoverTables(a, io, d.tables, p);
        return p;
    }

    fn patchSources(d: Document, a: A) ![]const m.Patch {
        var result: ArrayList(m.Patch) = .empty;
        for (d.tables) |t| {
            if (t.path.len == 0 or !eq(t.path[0], "patch")) continue;
            if (t.path.len >= 2 and !eq(t.path[1], "crates-io")) return error.UnsupportedPatchRegistry;
            if (t.path.len < 3) {
                if (t.fields.len != 0) return error.UnsupportedPatch;
                continue;
            }
            if (t.path.len != 3) return error.UnsupportedPatch;
            const git = t.get("git");
            if (t.field("git") != null and t.field("path") != null) return error.UnsupportedPatchSource;
            try result.append(a, .{
                .package = t.get(package_key) orelse t.path[2],
                .source = if (git != null) .git else if (t.get("path")) |rel|
                    .{ .path = try path.resolveAlloc(a, &.{ d.dir, rel }) }
                else
                    return error.UnsupportedPatchSource,
            });
        }
        return result.items;
    }
};

fn eq(x: S, y: S) bool {
    return mem.eql(u8, x, y);
}

pub fn within(base: S, dir: S) bool {
    return mem.startsWith(u8, dir, base) and (dir.len == base.len or path.isSep(dir[base.len]));
}

pub const Workspace = struct {
    roots: []const m.Package,
    patches: []const m.Patch,
    dir: S,
    profile: []const profile.Rule,
};

/// Whether `dir`, somewhere below the root of the workspace `ws`, belongs to it. As in Cargo, `exclude` covers all that
/// is below a path, except a member that is listed without a glob.
fn holds(a: A, ws: toml.Table, root: S, dir: S) !bool {
    for (ws.list("members") orelse &.{}) |rel| if (within(try path.resolveAlloc(a, &.{ root, rel }), dir)) return true;
    for (ws.list("exclude") orelse &.{}) |rel| if (within(try path.resolveAlloc(a, &.{ root, rel }), dir)) return false;
    return true;
}

/// Whether the package in `dir` lies in the workspace of `root` and is of it. A package elsewhere may name a workspace,
/// but that is its own word.
pub fn isMember(a: A, io: Io, root: S, dir: S) !bool {
    if (!within(root, dir)) return false;
    const d = try Document.open(a, io, dir);
    return eq((try d.workspace(a, io, null) orelse d).dir, root);
}

fn absolute(a: A, io: Io, dir: S) !S {
    return if (path.isAbsolute(dir))
        try path.resolveAlloc(a, &.{dir})
    else
        try Io.Dir.cwd().realPathFileAlloc(io, dir, a);
}

pub fn single(a: A, io: Io, dir: S) !m.Package {
    return singleBelow(a, io, dir, null);
}

pub fn singleBelow(a: A, io: Io, dir: S, limit: ?S) !m.Package {
    const d = try Document.open(a, io, try absolute(a, io, dir));
    // Check explicit targets before discovery probes the file system.
    if (limit) |base| {
        for (d.tables) |t| {
            const rel = if (t.is(package_key)) t.get("build") else t.get("path");
            if (rel) |s| if (!within(base, try path.resolveAlloc(a, &.{ d.dir, s }))) return error.OutsideGitCheckout;
        }
    }
    // A published manifest has already expanded workspace inheritance.
    const ws = for (d.tables) |t| {
        if (t.get(workspace_key) != null or t.is(workspace_key)) break try d.workspace(a, io, limit);
    } else null;
    const p = try d.package(a, io, ws);
    if (limit) |base| {
        for (p.deps) |dep| {
            if (dep.path) |folder| if (!within(base, folder)) return error.OutsideGitCheckout;
        }
    }
    return p;
}

/// Resolve leading parent steps in the walked name, never through the filesystem.
/// A later parent step could follow a link before backing out of it.
fn linkDestination(a: A, name: S, raw: S) !S {
    if (raw.len == 0 or raw[0] == '/' or mem.indexOfAny(u8, raw, "\\:") != null) return error.UnsupportedGitEntry;
    var base = path.dirname(name) orelse "";
    var parts = mem.splitScalar(u8, raw, '/');
    var names: ArrayList(S) = .empty;
    defer names.deinit(a);
    try names.append(a, base);
    while (parts.next()) |part| {
        if (part.len == 0) return error.UnsupportedGitEntry;
        if (eq(part, ".")) {
            if (parts.peek() == null) return error.UnsupportedGitEntry;
            continue;
        }
        if (eq(part, "..")) {
            if (names.items.len != 1 or base.len == 0) return error.OutsideGitCheckout;
            base = path.dirname(base) orelse "";
        } else {
            try names.append(a, part);
        }
    }
    if (names.items.len == 1) return error.UnsupportedGitEntry;
    names.items[0] = base;
    return path.join(a, names.items);
}

pub const GitPackage = struct {
    dir: S,
    excluded: bool,
};

fn inHiddenDir(rel: S) bool {
    const dir_part = path.dirname(rel) orelse return false;
    var parts = mem.tokenizeAny(u8, dir_part, "/\\");
    while (parts.next()) |part| if (part[0] == '.') return true;
    return false;
}

fn inTargetDir(root: S, folder: S, manifest_dirs: *const StringHashMapUnmanaged(void)) bool {
    var cur = folder;
    while (!eq(cur, root)) {
        const parent = path.dirname(cur) orelse break;
        if (parent.len >= cur.len) break;
        if (eq(path.basename(cur), "target") and manifest_dirs.contains(parent)) return true;
        cur = parent;
    }
    return false;
}

const AncestorWs = struct {
    dir: S,
    members: []const S,
    exclude: []const S,

    fn init(a: A, dir: S, ws: toml.Table) !AncestorWs {
        const raw_members = ws.list("members") orelse &.{};
        const members = try a.alloc(S, raw_members.len);
        for (raw_members, members) |rel, *to| to.* = try path.resolveAlloc(a, &.{ dir, rel });
        const raw_exclude = ws.list("exclude") orelse &.{};
        const exclude = try a.alloc(S, raw_exclude.len);
        for (raw_exclude, exclude) |rel, *to| to.* = try path.resolveAlloc(a, &.{ dir, rel });
        return .{ .dir = dir, .members = members, .exclude = exclude };
    }

    fn excludes(self: AncestorWs, folder: S) bool {
        if (!within(self.dir, folder) or eq(self.dir, folder)) return false;
        for (self.members) |member| if (within(member, folder)) return false;
        for (self.exclude) |ex| if (within(ex, folder)) return true;
        return false;
    }
};

fn inIgnoredProjectDir(root: S, folder: S) bool {
    assert(within(root, folder));
    if (eq(root, folder)) return false;
    const rel = mem.trimStart(u8, folder[root.len..], "/\\");
    var parts = mem.tokenizeAny(u8, rel, "/\\");
    while (parts.next()) |part| if (!discover.searched(part)) return true;
    return false;
}

fn inPackageOwnDir(root: S, folder: S, package_dirs: *const StringHashMapUnmanaged(void)) bool {
    assert(within(root, folder));
    var cur = folder;
    while (!eq(cur, root)) {
        const parent = path.dirname(cur) orelse break;
        if (parent.len >= cur.len) break;
        const base = path.basename(cur);
        if ((eq(base, "src") or eq(base, "tests") or eq(base, "examples") or eq(base, "benches")) and
            package_dirs.contains(parent))
        {
            return true;
        }
        cur = parent;
    }
    return false;
}

fn appendGitPackage(
    a: A,
    lists: *StringHashMapUnmanaged(ArrayList(GitPackage)),
    name: S,
    pkg: GitPackage,
) !void {
    const entry = try lists.getOrPut(a, name);
    if (!entry.found_existing) entry.value_ptr.* = .empty;
    try entry.value_ptr.append(a, pkg);
}

fn collectProjectGitPackages(
    a: A,
    io: Io,
    root: S,
    project_manifests: []const S,
    workspaces: []const AncestorWs,
    manifest_dirs: *const StringHashMapUnmanaged(void),
    cargo_pkg_dirs: *const StringHashMapUnmanaged(void),
    cargo_primary_names: *const StringHashMapUnmanaged(void),
    lists: *StringHashMapUnmanaged(ArrayList(GitPackage)),
) !void {
    assert(path.isAbsolute(root));
    var package_dirs: StringHashMapUnmanaged(void) = .empty;
    var cargo_it = cargo_pkg_dirs.keyIterator();
    while (cargo_it.next()) |dir| try package_dirs.put(a, dir.*, {});
    for (project_manifests) |folder| {
        if (inTargetDir(root, folder, manifest_dirs) or
            inIgnoredProjectDir(root, folder) or
            inPackageOwnDir(root, folder, &package_dirs))
        {
            continue;
        }
        const file = try path.join(a, &.{ folder, project_bl });
        // Propagate filesystem and I/O errors; skip only malformed or source-file project.bl fixtures.
        const src = try Io.Dir.cwd().readFileAlloc(io, file, a, .limited(4 << 20));
        var why: S = "";
        const parsed = project_file.parse(a, src, &why) catch |err| switch (err) {
            error.OutOfMemory => return err,
            else => continue,
        };
        const members = discover.members(a, io, folder, parsed.name, &why) catch |err| switch (err) {
            error.OutOfMemory => return err,
            error.DuplicatePackageName => continue,
            else => return err,
        };
        var taken: StringHashMapUnmanaged(void) = .empty;
        for (members) |member| {
            try package_dirs.put(a, member.dir, {});
            if (member.lib != null) try taken.put(a, try units.normalized(a, member.name), {});
        }
        for (parsed.uses) |use| try taken.put(a, try units.normalized(a, use.name), {});
        for (members) |member| {
            if (member.lib == null or cargo_pkg_dirs.contains(member.dir)) continue;
            // A checkout root directory is named after its commit hash, not a stable package name.
            if (eq(member.dir, root) and parsed.name.len == 0) continue;
            var excluded = false;
            for (workspaces) |ws| {
                if (ws.excludes(member.dir)) {
                    excluded = true;
                    break;
                }
            }
            const pkg: GitPackage = .{ .dir = member.dir, .excluded = excluded };
            try appendGitPackage(a, lists, member.name, pkg);
            if (eq(member.short, member.name)) continue;
            const short_norm = try units.normalized(a, member.short);
            if (discover.reserved(short_norm) or taken.contains(short_norm)) continue;
            if (cargo_primary_names.contains(short_norm)) continue;
            try appendGitPackage(a, lists, member.short, pkg);
        }
    }
}

/// Locate packages by name anywhere in the pinned tree (`Cargo.toml` or `project.bl`).
/// Inspect the entire tree before opening a manifest so a link cannot bypass path checks.
pub fn gitPackages(a: A, io: Io, root: S) !StringHashMapUnmanaged([]const GitPackage) {
    assert(path.isAbsolute(root));
    var dir = try Io.Dir.cwd().openDir(io, root, .{ .iterate = true, .follow_symlinks = false });
    defer dir.close(io);
    var walk = try dir.walk(a);
    defer walk.deinit();
    var manifests: ArrayList(S) = .empty;
    var project_manifests: ArrayList(S) = .empty;
    var destinations: StringHashMapUnmanaged(void) = .empty;
    while (try walk.next(io)) |entry| {
        const base = path.basename(entry.path);
        if (entry.kind == .sym_link) {
            if (eq(base, cargo_toml) or eq(base, project_bl) or eq(base, package_bl)) return error.UnsupportedGitEntry;
            var buf: [std.fs.max_path_bytes]u8 = undefined;
            const n = try dir.readLink(io, entry.path, &buf);
            try destinations.put(a, try linkDestination(a, entry.path, buf[0..n]), {});
            continue;
        }
        if (entry.kind != .file and entry.kind != .directory) return error.UnsupportedGitEntry;
        if (entry.kind == .file and !inHiddenDir(entry.path)) {
            if (eq(base, cargo_toml)) {
                try manifests.append(a, try path.resolveAlloc(a, &.{ root, path.dirname(entry.path) orelse "" }));
            } else if (eq(base, project_bl)) {
                try project_manifests.append(
                    a,
                    try path.resolveAlloc(a, &.{ root, path.dirname(entry.path) orelse "" }),
                );
            }
        }
    }
    // A second walk only for trees with links keeps memory proportional to the
    // links. A regular file seen without following links cannot be a chain,
    // a directory alias or a target reached through a symlinked ancestor.
    if (destinations.count() != 0) {
        var files = try dir.walk(a);
        defer files.deinit();
        while (try files.next(io)) |entry| {
            if (entry.kind == .file) _ = destinations.remove(entry.path);
        }
        if (destinations.count() != 0) return error.UnsupportedGitEntry;
    }
    const less = struct {
        fn before(_: void, x: S, y: S) bool {
            return mem.lessThan(u8, x, y);
        }
    }.before;
    mem.sortUnstable(S, manifests.items, {}, less);
    mem.sortUnstable(S, project_manifests.items, {}, less);
    var workspaces: ArrayList(AncestorWs) = .empty;
    var manifest_dirs: StringHashMapUnmanaged(void) = .empty;
    var cargo_pkg_dirs: StringHashMapUnmanaged(void) = .empty;
    var cargo_primary_names: StringHashMapUnmanaged(void) = .empty;
    var lists: StringHashMapUnmanaged(ArrayList(GitPackage)) = .empty;
    for (manifests.items) |folder| {
        if (inTargetDir(root, folder, &manifest_dirs)) continue;
        try manifest_dirs.put(a, folder, {});
        const file = try path.join(a, &.{ folder, cargo_toml });
        // Propagate filesystem and I/O errors; skip only malformed TOML fixtures inside the checkout.
        const src = try Io.Dir.cwd().readFileAlloc(io, file, a, .limited(16 << 20));
        const tables = toml.parse(a, src) catch |err| switch (err) {
            error.OutOfMemory => return err,
            else => continue,
        };
        const d: Document = .{ .dir = folder, .tables = tables };
        var excluded = false;
        for (workspaces.items) |ws| {
            if (ws.excludes(folder)) {
                excluded = true;
                break;
            }
        }
        if (d.get(workspace_key)) |ws_table| try workspaces.append(a, try AncestorWs.init(a, folder, ws_table));
        const pkg = d.get(package_key) orelse continue;
        const name = pkg.get("name") orelse continue;
        try cargo_pkg_dirs.put(a, folder, {});
        if (!excluded) try cargo_primary_names.put(a, try units.normalized(a, name), {});
        try appendGitPackage(a, &lists, name, .{ .dir = folder, .excluded = excluded });
    }
    try collectProjectGitPackages(
        a,
        io,
        root,
        project_manifests.items,
        workspaces.items,
        &manifest_dirs,
        &cargo_pkg_dirs,
        &cargo_primary_names,
        &lists,
    );
    var packages: StringHashMapUnmanaged([]const GitPackage) = .empty;
    var it = lists.iterator();
    while (it.next()) |entry| try packages.put(a, entry.key_ptr.*, entry.value_ptr.items);
    return packages;
}

pub fn patches(a: A, io: Io, dir: S) ![]const m.Patch {
    const d = try Document.open(a, io, try absolute(a, io, dir));
    const root = (try d.workspace(a, io, null)) orelse d;
    return root.patchSources(a);
}

/// What the manifest in `dir` says about the checks, whatever workspace is around it.
pub fn profileOf(a: A, io: Io, dir: S) ![]const profile.Rule {
    return profile.read(a, (try Document.open(a, io, dir)).tables);
}

pub fn load(a: A, io: Io, dir: S) ![]const m.Package {
    return (try read(a, io, dir)).roots;
}

pub fn read(a: A, io: Io, dir: S) !Workspace {
    return readSelected(a, io, dir, .defaults);
}

const Selection = enum { defaults, all, single };

/// An explicit member can be the workspace root, even when other packages are the defaults.
pub fn readSelected(a: A, io: Io, dir: S, selection: Selection) !Workspace {
    const d = try Document.open(a, io, try absolute(a, io, dir));
    const ws = try d.workspace(a, io, null);
    const root = ws orelse d;
    return .{
        .roots = try select(a, io, if (selection == .all) root else d, ws, selection),
        .patches = try root.patchSources(a),
        .dir = root.dir,
        .profile = try profile.read(a, root.tables),
    };
}

fn select(a: A, io: Io, d: Document, ws: ?Document, selection: Selection) ![]const m.Package {
    const table = d.get(workspace_key);
    if (table) |t| {
        for ([_]S{ "members", "default-members", "exclude" }) |key| {
            if (t.field(key) != null and t.list(key) == null) return error.InvalidWorkspaceList;
        }
    }
    const defaults = if (selection != .defaults) null else if (table) |t| t.list("default-members") else null;
    if (table == null or
        selection == .single or
        (selection == .defaults and d.get(package_key) != null and defaults == null))
    {
        const result = try a.alloc(m.Package, 1);
        result[0] = try d.package(a, io, ws);
        if (ws) |root| {
            if (!eq(root.dir, d.dir)) {
                result[0].resolver = try root.resolver(a);
            }
        }
        return result;
    }
    const resolver = try d.resolver(a);
    var members: Paths = .{ .a = a, .io = io };
    if (selection == .all and d.get(package_key) != null) try members.add(d.dir);
    for (defaults orelse table.?.list("members") orelse &.{}) |pattern| try members.expand(d.dir, pattern);
    var result: ArrayList(m.Package) = .empty;
    var index: usize = 0;
    while (index < members.list.items.len) : (index += 1) {
        const dir = members.list.items[index];
        if (!eq(dir, d.dir) and !try holds(a, table.?, d.dir, dir)) continue;
        const member = if (eq(dir, d.dir)) d else try Document.open(a, io, dir);
        if (!eq(dir, d.dir) and member.get(workspace_key) != null) return error.NestedWorkspace;
        var p = try member.package(a, io, ws);
        p.resolver = resolver;
        try result.append(a, p);
        // In-tree path dependencies become members even when absent from 'members'.
        if (defaults == null) {
            for (p.deps) |dep| {
                if (dep.path) |child| {
                    if (within(d.dir, child)) try members.add(child);
                }
            }
        }
    }
    if (result.items.len == 0) return error.EmptyWorkspace;
    return result.items;
}

fn parseResolver(s: S) !u8 {
    if (s.len != 1 or s[0] < '1' or s[0] > '3') return error.UnsupportedResolver;
    return s[0] - '0';
}

const Paths = struct {
    a: A,
    io: Io,
    list: ArrayList(S) = .empty,
    seen: StringHashMapUnmanaged(void) = .empty,

    fn add(self: *Paths, dir: S) !void {
        if (!(try self.seen.getOrPut(self.a, dir)).found_existing) try self.list.append(self.a, dir);
    }

    /// A glob takes the folders that hold a crate. Others hold a pin (compiler/catalog.zig), proofs or files of the
    /// website.
    fn crate(io: Io, dir: Io.Dir, name: S) !bool {
        var folder = try dir.openDir(io, name, .{});
        defer folder.close(io);
        folder.access(io, cargo_toml, .{}) catch |err| return if (err == error.FileNotFound) false else err;
        return true;
    }

    fn expand(self: *Paths, base: S, pattern: S) !void {
        if (mem.indexOfAny(u8, pattern, "[]?") != null or mem.indexOf(u8, pattern, "**") != null) {
            return error.UnsupportedWorkspaceGlob;
        }
        const star = mem.indexOfScalar(u8, pattern, '*') orelse
            return self.add(try path.resolveAlloc(self.a, &.{ base, pattern }));
        if (mem.indexOfScalar(u8, pattern[star + 1 ..], '*') != null) return error.UnsupportedWorkspaceGlob;
        const start = if (mem.lastIndexOfScalar(u8, pattern[0..star], '/')) |i| i + 1 else 0;
        const end = mem.indexOfScalarPos(u8, pattern, star, '/') orelse pattern.len;
        const parent = try path.resolveAlloc(self.a, &.{ base, pattern[0..start] });
        var dir = try Io.Dir.cwd().openDir(self.io, parent, .{ .iterate = true });
        defer dir.close(self.io);
        var it = dir.iterate();
        const old = self.list.items.len;
        while (try it.next(self.io)) |entry| {
            if (entry.kind != .directory) continue;
            const name = entry.name;
            if (name.len < end - start - 1 or
                !mem.startsWith(u8, name, pattern[start..star]) or
                !mem.endsWith(u8, name, pattern[star + 1 .. end]))
            {
                continue;
            }
            const rest = pattern[@min(end + 1, pattern.len)..];
            if (rest.len == 0 and !try crate(self.io, dir, name)) continue;
            try self.add(try path.resolveAlloc(self.a, &.{ parent, name, rest }));
        }
        mem.sortUnstable(S, self.list.items[old..], {}, struct {
            fn less(_: void, x: S, y: S) bool {
                return mem.lessThan(u8, x, y);
            }
        }.less);
    }
};

test "rust.package workspace selection, inheritance and patches" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const io = t.io;
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
        \\[workspace]
        \\members = ["parts/*"]
        \\exclude = ["parts/ignored"]
        \\resolver = "2"
        \\[workspace.package]
        \\version = "1.2.3"
        \\[profile.dev]
        \\overflow-checks = false
        \\[patch.crates-io]
        \\item = { path = "parts/item" }
    });
    try tmp.dir.createDirPath(io, "parts/ignored");
    try tmp.dir.createDirPath(io, "parts/item/src");
    try tmp.dir.writeFile(io, .{ .sub_path = "parts/item/src/lib.rs", .data = "" });
    try tmp.dir.writeFile(io, .{ .sub_path = "parts/item/Cargo.toml", .data =
        \\[package]
        \\name = "item"
        \\version.workspace = true
    });
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    const w = try read(a, io, root);
    try t.expectEqual(1, w.roots.len);
    try t.expectEqual(2, w.roots[0].resolver);
    try t.expectEqualStrings("1.2.3", w.roots[0].version);
    try t.expectEqual(1, w.patches.len);
    try t.expectEqualStrings(w.roots[0].dir, w.patches[0].source.path);
    const child = try read(a, io, w.roots[0].dir);
    try t.expectEqualStrings(root, child.dir);
    try t.expectEqual(1, child.profile.len);
    try t.expectEqual(2, child.roots[0].resolver);
    try t.expectEqualStrings("1.2.3", (try single(a, io, w.roots[0].dir)).version);
}

test "rust.package a member listed by name is in the workspace below an excluded directory" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const io = t.io;
    try tmp.dir.writeFile(io, .{
        .sub_path = "Cargo.toml",
        .data = "[workspace]\nmembers = ['crates/*', 'crates/app/ui']\nexclude = ['crates/app']\n",
    });
    for ([_][2]S{
        .{ "crates/app/ui", "[dependencies]\nvendored = { path = '../vendored' }\n" },
        .{ "crates/app/vendored", "" },
    }) |x| {
        try tmp.dir.createDirPath(io, try path.join(a, &.{ x[0], "src" }));
        try tmp.dir.writeFile(io, .{ .sub_path = try path.join(a, &.{ x[0], "src/lib.rs" }), .data = "" });
        try tmp.dir.writeFile(io, .{
            .sub_path = try path.join(a, &.{ x[0], "Cargo.toml" }),
            .data = try std.fmt.allocPrint(a, "[package]\nname = '{s}'\nversion = '1.0.0'\n{s}", .{
                path.basename(x[0]),
                x[1],
            }),
        });
    }
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    // Nor has `crates/rg`, which pins a program elsewhere.
    try tmp.dir.createDirPath(io, "crates/rg");
    try tmp.dir.writeFile(io, .{ .sub_path = "crates/rg/package.bl", .data = "" });
    // `crates/app` matches the glob and has no manifest. What is vendored is a dependency, not a member.
    const roots = try load(a, io, root);
    try t.expectEqual(1, roots.len);
    try t.expectEqualStrings("ui", roots[0].name);
    try t.expectEqualStrings(root, (try read(a, io, roots[0].dir)).dir);
    const vendored = try path.join(a, &.{ root, "crates", "app", "vendored" });
    try t.expectEqualStrings(vendored, (try read(a, io, vendored)).dir);
}
