//! Decode build inputs without touching the file system.
const std = @import("std");
const m = @import("model.zig");
const toml = @import("toml.zig");
const A = std.mem.Allocator;
const S = m.S;
const Table = toml.Table;
const ArrayList = std.ArrayList;
const mem = std.mem;
const testing = std.testing;

const workspace_key = "workspace";
const package_key = "package";
const Kind = @FieldType(m.Dep, "kind");

fn eq(x: S, y: S) bool {
    return mem.eql(u8, x, y);
}

fn boolean(t: Table, key: S) !?bool {
    const field = t.field(key) orelse return null;
    if (!field.quoted and field.array == null) {
        if (eq(field.value, "true")) return true;
        if (eq(field.value, "false")) return false;
    }
    return error.ManifestBoolean;
}

fn dependencyKind(key: S) ?Kind {
    if (eq(key, "dependencies")) return .normal;
    if (eq(key, "build-dependencies") or eq(key, "build_dependencies")) return .build;
    if (eq(key, "dev-dependencies") or eq(key, "dev_dependencies")) return .dev;
    return null;
}

const Source = union(enum) {
    short: toml.Field,
    full: Table,
};
const Inherited = struct {
    dir: S,
    map: std.StringHashMapUnmanaged(Source) = .empty,

    fn get(self: *const Inherited, a: A, name: S) !m.Dep {
        const source = self.map.get(name) orelse return error.MissingWorkspaceDependency;
        return switch (source) {
            .short => |f| try shorthand(f),
            .full => |t| try readDep(a, t, self.dir, null),
        };
    }
};

const DepError = A.Error || error{
    ManifestBoolean,
    NeedWorkspace,
    MissingWorkspaceDependency,
    InvalidGitDependency,
    AlternateRegistry,
    ArtifactDependency,
    MissingDependencySource,
    DependencyFeatures,
    DependencyVersionString,
};

fn readDep(a: A, t: Table, dir: S, inherited: ?*const Inherited) DepError!m.Dep {
    const name = t.path[t.path.len - 1];
    const from_workspace = try boolean(t, workspace_key) orelse false;
    var d: m.Dep = if (from_workspace)
        try (inherited orelse return error.NeedWorkspace).get(a, name)
    else
        .{ .name = name, .package = name };
    if (t.field("git")) |url| {
        if (from_workspace or
            t.field("path") != null or
            !url.quoted or
            !@import("package_source.zig").isGitUrl(url.value))
        {
            return error.InvalidGitDependency;
        }
        d.git = try mem.concat(a, u8, &.{ "git+", url.value });
    }
    for ([_]S{ "tag", "branch", "rev" }) |key| {
        if (t.field(key)) |value| {
            const source = d.git orelse return error.InvalidGitDependency;
            if (from_workspace or
                !value.quoted or
                value.value.len == 0 or
                mem.indexOfAny(u8, value.value, "&#") != null or
                mem.indexOfScalar(u8, source, '?') != null)
            {
                return error.InvalidGitDependency;
            }
            d.git = try mem.concat(a, u8, &.{ source, "?", key, "=", value.value });
        }
    }
    if (t.get("registry") != null or t.get("registry-index") != null) return error.AlternateRegistry;
    if (t.field("artifact") != null) return error.ArtifactDependency;
    if (t.get(package_key)) |s| {
        d.package = s;
        d.renamed = true;
    }
    if (t.get("version")) |s| d.req = s;
    if (t.get("path")) |s| d.path = try std.fs.path.resolveAlloc(a, &.{ dir, s });
    if (d.git != null and d.path != null) return error.InvalidGitDependency;
    if (!from_workspace and t.get("version") == null and d.path == null and d.git == null) {
        return error.MissingDependencySource;
    }
    if (try boolean(t, "optional")) |b| d.optional = b;
    const default_features = try boolean(t, "default-features") orelse try boolean(t, "default_features");
    if (default_features) |b| d.default_features = b or (from_workspace and d.default_features);
    if (t.field("features")) |f| {
        const items = f.array orelse return error.DependencyFeatures;
        d.features = if (d.features.len == 0) items else try mem.concat(a, S, &.{ d.features, items });
    }
    return d;
}

fn shorthand(f: toml.Field) !m.Dep {
    if (!f.quoted) return error.DependencyVersionString;
    return .{ .name = f.key, .package = f.key, .req = f.value };
}

fn defaults(a: A, tables: []const Table, dir: S) !Inherited {
    var out: Inherited = .{ .dir = dir };
    for (tables) |t| {
        if (t.path.len < 2 or !eq(t.path[0], workspace_key) or !eq(t.path[1], "dependencies")) continue;
        if (t.path.len == 2) {
            for (t.fields) |f| try out.map.put(a, f.key, .{ .short = f });
        } else if (t.path.len == 3) {
            try out.map.put(a, t.path[2], .{ .full = t });
        } else return error.DependencyTable;
    }
    return out;
}

fn packageTable(a: A, tables: []const Table, workspace: []const Table) !Table {
    var base: ?Table = null;
    var inherited: Table = .{ .path = &.{} };
    for (workspace) |t| {
        if (t.path.len == 2 and eq(t.path[0], workspace_key) and eq(t.path[1], package_key)) inherited = t;
    }
    var fields: ArrayList(toml.Field) = .empty;
    for (tables) |t| {
        if (t.is(package_key) or t.is("project")) base = t;
        if (t.path.len == 2 and
            eq(t.path[0], package_key) and
            !eq(t.path[1], "metadata") and
            (try boolean(t, workspace_key) orelse false))
        {
            try fields.append(a, inherited.field(t.path[1]) orelse return error.MissingWorkspaceField);
        }
    }
    const pkg = base orelse return error.MissingPackage;
    if (fields.items.len == 0) return pkg;
    try fields.appendSlice(a, pkg.fields);
    return .{ .path = pkg.path, .fields = fields.items };
}

pub fn environment(a: A, p: m.Package, t: Table) ![]const m.Env {
    var out: ArrayList(m.Env) = .empty;
    try out.append(a, .{ .name = "CARGO_MANIFEST_DIR", .value = p.dir });
    try out.append(a, .{ .name = "CARGO_MANIFEST_PATH", .value = try std.fs.path.join(a, &.{ p.dir, "Cargo.toml" }) });
    try out.append(a, .{ .name = "CARGO_PKG_NAME", .value = p.name });
    try out.append(a, .{ .name = "CARGO_PKG_VERSION", .value = p.version });
    const version = try @import("semver.zig").Version.parse(p.version);
    const no_build = p.version[0 .. mem.indexOfScalar(u8, p.version, '+') orelse p.version.len];
    const dash = mem.indexOfScalar(u8, no_build, '-');
    var nums = mem.splitScalar(u8, no_build[0 .. dash orelse no_build.len], '.');
    inline for (.{ "MAJOR", "MINOR", "PATCH" }) |part| {
        try out.append(a, .{
            .name = "CARGO_PKG_VERSION_" ++ part,
            .value = nums.next() orelse return error.ManifestVersion,
        });
    }
    try out.append(a, .{ .name = "CARGO_PKG_VERSION_PRE", .value = version.pre });
    try out.append(a, .{ .name = "CARGO_PKG_AUTHORS", .value = try mem.join(a, ":", t.list("authors") orelse &.{}) });
    inline for (.{
        "description",
        "homepage",
        "repository",
        "license",
        "license-file",
        "readme",
        "rust-version",
    }, .{
        "DESCRIPTION",
        "HOMEPAGE",
        "REPOSITORY",
        "LICENSE",
        "LICENSE_FILE",
        "README",
        "RUST_VERSION",
    }) |key, suffix| {
        const f = t.field(key);
        try out.append(a, .{
            .name = "CARGO_PKG_" ++ suffix,
            .value = if (f != null and f.?.quoted) f.?.value else "",
        });
    }
    return out.items;
}

/// Whether the package has the lints of its workspace.
fn inherits(tables: []const Table) bool {
    for (tables) |t| if (t.is("lints")) if (t.get(workspace_key)) |x| return eq(x, "true");
    return false;
}

/// `[lints.rust]`, or `[workspace.lints.rust]`. A lint has a level or a table with one.
fn lints(p: *m.Package, tables: []const Table, of_workspace: bool) void {
    for (tables) |t| {
        const path = if (of_workspace)
            (if (t.path.len != 0 and eq(t.path[0], workspace_key)) t.path[1..] else continue)
        else
            t.path;
        if (path.len < 2 or !eq(path[0], "lints") or !eq(path[1], "rust")) continue;
        for (t.fields) |field| {
            const name = switch (path.len) {
                2 => field.key,
                3 => if (eq(field.key, "level")) path[2] else continue,
                else => continue,
            };
            if (eq(name, m.overflowing_lint)) {
                // Only an attribute can say `expect`.
                p.overflowing = if (eq(field.value, "expect")) .wrong else m.Overflowing.of(field.value) orelse .wrong;
            } else if (m.uncheckedLint(name, field.value)) p.unchecked_lints = true;
        }
    }
}

pub fn parseTables(a: A, tables: []const Table, dir: S, workspace: ?[]const Table, workspace_dir: S) !m.Package {
    const ws = workspace orelse tables;
    const pkg = try packageTable(a, tables, ws);
    const edition = pkg.get("edition") orelse "2015";
    const ed = @import("../edition.zig").manifest(edition) orelse return error.ManifestEdition;
    var p: m.Package = .{
        .name = pkg.get("name") orelse return error.MissingPackageName,
        .dir = dir,
        .version = pkg.get("version") orelse "0.0.0",
        .edition = ed,
        .links = pkg.get("links"),
        .rust_version = pkg.get("rust-version"),
    };
    var resolver = pkg.get("resolver");
    for (ws) |t| {
        if (t.is(workspace_key)) {
            resolver = t.get("resolver") orelse resolver;
        }
    }
    if (resolver) |s| {
        if (s.len != 1 or s[0] < '1' or s[0] > '3') return error.ManifestResolver;
        p.resolver = s[0] - '0';
    } else p.resolver = switch (ed) {
        .rust2024, .blaze, .blaze2027 => 3,
        .rust2021 => 2,
        .rust2015, .rust2018 => 1,
    };

    var deps: ArrayList(m.Dep) = .empty;
    var features: ArrayList(m.Feature) = .empty;
    var inherited: ?Inherited = null;
    for (tables) |t| {
        if (t.is("features")) {
            for (t.fields) |f| {
                try features.append(a, .{ .name = f.key, .values = f.array orelse return error.ManifestFeatureArray });
            }
            continue;
        }
        if (t.is("replace")) return error.DependencyReplace;
        if (t.path.len == 3 and eq(t.path[0], package_key) and eq(t.path[1], "metadata") and eq(t.path[2], "blaze")) {
            if (t.field("build-reads")) |f| p.wanted_reads = f.array orelse return error.InvalidBuildReads;
            if (t.field("test-writes")) |f| p.wanted_test_writes = f.array orelse return error.InvalidTestWrites;
            continue;
        }
        if (t.path.len == 0) continue;
        const is_target = eq(t.path[0], "target");
        const i: usize = if (is_target) 2 else 0;
        if (t.path.len <= i) continue;
        const kind = dependencyKind(t.path[i]) orelse continue;
        const target = if (is_target) t.path[1] else null;
        if (t.path.len == i + 1) {
            for (t.fields) |f| {
                var d = try shorthand(f);
                d.kind = kind;
                d.target = target;
                try deps.append(a, d);
            }
        } else if (t.path.len == i + 2) {
            if (t.field(workspace_key) != null and inherited == null) inherited = try defaults(a, ws, workspace_dir);
            var d = try readDep(a, t, dir, if (inherited) |*map| map else null);
            d.kind = kind;
            d.target = target;
            try deps.append(a, d);
        } else return error.DependencyTable;
    }
    p.deps = deps.items;
    p.features = features.items;
    const inherited_lints = inherits(tables);
    lints(&p, if (inherited_lints) ws else tables, inherited_lints);
    p.env = try environment(a, p, pkg);
    return p;
}

pub fn parse(a: A, src: S, dir: S, workspace: ?S) !m.Package {
    return parseTables(a, try toml.parse(a, src), dir, if (workspace) |s| try toml.parse(a, s) else null, dir);
}

test "rust.package a manifest lets numbers wrap that their type cannot hold" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const package = "[package]\nname='a'\n";
    const ws = "[workspace.lints.rust]\noverflowing_literals = 'allow'\nunsafe_code = 'forbid'\n";
    for ([_]struct { S, ?S, m.Overflowing }{
        .{ "", null, .wrong },
        .{ "", ws, .wrong },
        .{ "[lints.rust]\noverflowing_literals = 'allow'", null, .allowed },
        .{ "[lints.rust]\noverflowing_literals = 'deny'", null, .wrong },
        .{ "[lints.rust]\noverflowing_literals = 'expect'", null, .wrong },
        .{ "[lints.rust]\noverflowing_literals = 'forbid'", null, .forbidden },
        .{ "[lints.rust]\noverflowing_literals = { level = 'forbid', priority = 1 }", null, .forbidden },
        .{ "[lints.rust.overflowing_literals]\nlevel = 'forbid'", null, .forbidden },
        .{ "[lints.rust]\noverflowing_literals = { level = 'warn', priority = 1 }", null, .allowed },
        .{ "[lints.rust]\nunused = 'allow'", null, .wrong },
        .{ "[lints.clippy]\noverflowing_literals = 'allow'", null, .wrong },
        .{ "[lints]\nworkspace = true", ws, .allowed },
        .{
            "[lints]\nworkspace = true",
            "[workspace.lints.rust]\noverflowing_literals = 'forbid'\nunsafe_code = 'forbid'\n",
            .forbidden,
        },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        const parsed = try parse(a, try mem.concat(a, u8, &.{ package, case[0] }), "a", case[1]);
        try testing.expectEqual(case[2], parsed.overflowing);
        try testing.expectEqual(eq(case[0], "[lints]\nworkspace = true"), parsed.unchecked_lints);
    }
}

test "rust.package inherited and targeted manifest forms" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const ws = try toml.parse(a,
        \\[workspace.package]
        \\version = "1.0.0-alpha+tag"
        \\edition = "2024"
        \\[workspace.dependencies]
        \\alias = { package = "actual", path = "sub", features = ["one"], default-features = false }
    );
    const local = try toml.parse(a,
        \\[package]
        \\name='app'
        \\version.workspace = true
        \\edition = { workspace = true }
        \\[dependencies]
        \\direct = "1"
        \\alias = { workspace = true, features = ["two"], optional = true }
        \\[target.'cfg(target_family = "unix")'.build-dependencies.tool]
        \\version = "0.2"
        \\[features]
        \\extra = ["dep:alias",
        \\         "alias?/more",]
    );
    const p = try parseTables(a, local, "/w/app", ws, "/w");
    const t = testing;
    try t.expectEqual(3, p.resolver);
    try t.expectEqual(3, p.deps.len);
    const alias = p.deps[1];
    try t.expectEqualStrings("actual", alias.package);
    try t.expect(alias.optional and !alias.default_features);
    try t.expectEqualStrings("sub", std.fs.path.basename(alias.path.?));
    try t.expectEqual(2, alias.features.len);
    try t.expectEqual(.build, p.deps[2].kind);
    try t.expectEqualStrings("alias?/more", p.features[0].values[1]);
}

test "rust.ext_types inherited edition and invalid versions" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const pkg = "[package]\nname='sample'\n";
    const p = try parse(
        arena.allocator(),
        pkg ++ "edition.workspace=true",
        ".",
        "[workspace.package]\nedition='blaze-2026.11'",
    );
    try testing.expectEqual(.blaze, p.edition);
    try testing.expectEqual(3, p.resolver);
    try testing.expectError(
        error.ManifestEdition,
        parse(arena.allocator(), pkg ++ "edition='blaze-2026.12'", ".", null),
    );
}
