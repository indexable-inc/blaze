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
const heap = std.heap;
const debug = std.debug;

const workspace_key = "workspace";
const package_key = "package";
const Kind = @FieldType(m.Dep, "kind");

fn eq(x: S, y: S) bool {
    return mem.eql(u8, x, y);
}

fn boolean(t: Table, key: S) !?bool {
    const field = (t.unique(key) catch return error.ManifestBoolean) orelse return null;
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
fn inherits(tables: []const Table) !bool {
    var shared = false;
    for (tables) |t| {
        if (t.below(&.{ "lints", workspace_key }) != null) return error.ManifestBoolean;
        if (t.is("lints")) {
            if (t.multiple) return error.LintLevel;
            shared = try boolean(t, workspace_key) orelse false;
        }
    }
    // Cargo refuses any other lint beside `workspace = true`.
    if (shared) {
        for (tables) |t| {
            const rest = t.below(&.{"lints"}) orelse continue;
            if (rest.len != 0) return error.LintLevel;
            for (t.fields) |f| {
                if (!eq(f.key, workspace_key)) return error.LintLevel;
            }
        }
    }
    return shared;
}

/// `name = "allow"`, or a table with a level, below the header of rustc's lints.
const Line = struct {
    name: S,
    level: m.Level,
    priority: i8 = 0,

    /// Cargo gives rustc the lines by priority and then from z to a.
    fn before(_: void, x: Line, y: Line) bool {
        return if (x.priority != y.priority) x.priority < y.priority else mem.lessThan(u8, y.name, x.name);
    }

    fn levelOf(written: ?toml.Field) error{LintLevel}!m.Level {
        const field = written orelse return error.LintLevel;
        if (!field.quoted or field.array != null) return error.LintLevel;
        const level = std.meta.stringToEnum(m.Level, field.value) orelse return error.LintLevel;
        // Only an attribute can expect a lint.
        return if (level == .expect) error.LintLevel else level;
    }

    fn priorityOf(written: ?toml.Field) error{LintPriority}!i8 {
        const field = written orelse return 0;
        if (field.quoted or field.array != null) return error.LintPriority;
        const text = field.value;
        if (mem.find(u8, text, "__") != null) return error.LintPriority;
        const signed = text.len != 0 and (text[0] == '+' or text[0] == '-');
        const digits = text[@intFromBool(signed)..];
        if (digits.len > 1 and digits[0] == '0') {
            switch (digits[1]) {
                'b', 'o', 'x' => if (signed) return error.LintPriority,
                else => return error.LintPriority,
            }
        }
        return std.fmt.parseInt(i8, text, 0) catch return error.LintPriority;
    }
};

/// In the order in which rustc gets them.
fn linesBelow(a: A, tables: []const Table, header: []const S) ![]const Line {
    var out: ArrayList(Line) = .empty;
    for (tables) |t| {
        const prefix = header[0..@min(t.path.len, header.len)];
        const rest = t.below(prefix) orelse continue;
        if (rest.len >= 2 and eq(rest[1], "priority")) return error.LintPriority;
        if (t.multiple) return error.LintLevel;
        if (t.path.len < header.len) continue;
        switch (rest.len) {
            0 => for (t.fields) |f| try out.append(a, .{ .name = f.key, .level = try Line.levelOf(f) }),
            1 => try out.append(a, .{
                .name = rest[0],
                .level = try Line.levelOf(t.unique("level") catch return error.LintLevel),
                .priority = try Line.priorityOf(t.unique("priority") catch return error.LintPriority),
            }),
            else => if (eq(rest[1], "level")) return error.LintLevel,
        }
    }
    // A shorthand level and a table for the same lint occupy different rows.
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    for (out.items) |line| {
        if ((try seen.getOrPut(a, line.name)).found_existing) return error.LintLevel;
    }
    mem.sort(Line, out.items, {}, Line.before);
    return out.items;
}

fn lintsOf(lines: []const Line) m.Lints {
    var out: m.Lints = .unsaid;
    for (std.enums.values(m.Lint)) |lint| {
        var ruling: ?m.Ruling = null;
        for (lines) |line| {
            if (lint.answers(line.name)) {
                ruling = m.Ruling.within(line.level.ruling(), ruling);
            }
        }
        out.ruled.set(lint, ruling orelse continue);
    }
    return out;
}

/// Whether a line makes an error of a lint that Blaze does not have.
fn unchecked(lines: []const Line) bool {
    for (lines) |line| if (m.uncheckedLint(line.name, line.level)) return true;
    return false;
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
    const shared = try inherits(tables);
    const header: []const S = if (shared) &.{ "workspace", "lints", "rust" } else &.{ "lints", "rust" };
    const lines = try linesBelow(a, if (shared) ws else tables, header);
    p.lints = lintsOf(lines);
    p.unchecked_lints = unchecked(lines);
    p.env = try environment(a, p, pkg);
    return p;
}

pub fn parse(a: A, src: S, dir: S, workspace: ?S) !m.Package {
    return parseTables(a, try toml.parse(a, src), dir, if (workspace) |s| try toml.parse(a, s) else null, dir);
}

test "rust.package a manifest allows what rustc's lints name" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const package = "[package]\nname='a'\n";
    const ws = "[workspace.lints.rust]\noverflowing_literals = 'allow'\n";
    const own = "[lints.rust]\npatterns_in_fns_without_body = ";
    for ([_]struct { m.Lint, S, ?S, m.Ruling }{
        .{ .overflowing_literals, "", null, .wrong },
        .{ .overflowing_literals, "", ws, .wrong },
        .{ .overflowing_literals, "[lints.rust]\noverflowing_literals = 'allow'", null, .allowed },
        .{ .overflowing_literals, "[lints.rust]\noverflowing_literals = 'deny'", null, .wrong },
        .{ .overflowing_literals, "[lints.rust]\noverflowing_literals = 'forbid'", null, .forbidden },
        .{
            .overflowing_literals,
            "[lints.rust]\noverflowing_literals = { level = 'forbid', priority = 1 }",
            null,
            .forbidden,
        },
        .{ .overflowing_literals, "[lints.rust.overflowing_literals]\nlevel = 'forbid'", null, .forbidden },
        .{
            .overflowing_literals,
            "[lints]\nworkspace = true",
            "[workspace.lints.rust]\noverflowing_literals = 'forbid'",
            .forbidden,
        },
        .{
            .overflowing_literals,
            "[lints.rust]\noverflowing_literals = { level = 'warn', priority = 1 }",
            null,
            .allowed,
        },
        .{ .overflowing_literals, "[lints.rust]\nunused = 'allow'", null, .wrong },
        .{ .overflowing_literals, "[lints.rust]\nfuture_incompatible = 'allow'", null, .wrong },
        .{ .overflowing_literals, "[lints.clippy]\noverflowing_literals = 'allow'", null, .wrong },
        .{ .overflowing_literals, "[lints]\nworkspace = true", ws, .allowed },
        .{ .patterns_in_fns_without_body, "[lints]\nworkspace = true", ws, .wrong },
        .{ .patterns_in_fns_without_body, own ++ "'allow'", null, .allowed },
        .{ .patterns_in_fns_without_body, "[lints.rust]\nfuture_incompatible = 'allow'", null, .allowed },
        .{ .patterns_in_fns_without_body, "[lints.rust]\npatterns-in-fns-without-body = 'allow'", null, .allowed },
        .{
            .patterns_in_fns_without_body,
            "[lints.rust]\nfuture-incompatible = { level = 'allow', priority = -1 }",
            null,
            .allowed,
        },
        // At equal priority, reverse name order puts future_incompatible after patterns_in_fns_without_body.
        .{ .patterns_in_fns_without_body, own ++ "'deny'\nfuture_incompatible = 'allow'", null, .allowed },
        .{ .patterns_in_fns_without_body, own ++ "'allow'\nfuture_incompatible = 'deny'", null, .wrong },
        .{
            .patterns_in_fns_without_body,
            own ++ "'deny'\nfuture_incompatible = { level = 'allow', priority = -1 }",
            null,
            .wrong,
        },
        .{
            .patterns_in_fns_without_body,
            own ++ "{ level = 'allow', priority = 1 }\nfuture_incompatible = 'deny'",
            null,
            .allowed,
        },
        .{
            .patterns_in_fns_without_body,
            own ++ "'deny'\nfuture_incompatible = { level = 'allow', priority = 0x1 }",
            null,
            .allowed,
        },
        // Nothing after a `forbid` takes it back.
        .{
            .patterns_in_fns_without_body,
            own ++ "'allow'\nfuture_incompatible = { level = 'forbid', priority = -1 }",
            null,
            .forbidden,
        },
        .{ .patterns_in_fns_without_body, own ++ "'forbid'\nfuture_incompatible = 'allow'", null, .forbidden },
    }) |case| {
        errdefer debug.print("{t}: {s}\n", .{ case[0], case[1] });
        try testing.expectEqual(
            case[3],
            (try parse(a, try mem.concat(a, u8, &.{ package, case[1] }), "a", case[2])).lints.ruled.get(case[0]),
        );
    }
    // An error that a check cannot promise is one of a lint that Blaze does not have. A group has such lints too.
    for ([_]struct { S, ?S, bool }{
        .{ "[lints.rust]\nunsafe_code = 'forbid'", null, true },
        .{ "[lints.rust]\nunsafe_code = 'warn'", null, false },
        .{ "[lints.rust.unsafe_code]\nlevel = 'deny'", null, true },
        .{ "[lints]\nworkspace = true", "[workspace.lints.rust]\nunsafe_code = 'deny'", true },
        .{ "", "[workspace.lints.rust]\nunsafe_code = 'deny'", false },
        .{ own ++ "'deny'\noverflowing-literals = 'forbid'", null, false },
        .{ "[lints.rust]\nfuture_incompatible = 'deny'", null, true },
        .{ "[lints.clippy]\nall = 'deny'", null, false },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        try testing.expectEqual(
            case[2],
            (try parse(a, try mem.concat(a, u8, &.{ package, case[0] }), "a", case[1])).unchecked_lints,
        );
    }
    for ([_]S{ "'high'", "'1'", "1000", "{}", "{ value = 1 }" }) |priority| {
        try testing.expectError(
            error.LintPriority,
            parse(
                a,
                try mem.concat(a, u8, &.{ package, own, "{ level = 'allow', priority = ", priority, " }" }),
                "a",
                null,
            ),
        );
    }
    for ([_]S{ "'alow'", "'expect'", "{ priority = 1 }", "['allow']" }) |level| {
        try testing.expectError(error.LintLevel, parse(a, try mem.concat(a, u8, &.{ package, own, level }), "a", null));
    }
    // So it is for a lint that Blaze does not have.
    try testing.expectError(error.LintLevel, parse(a, package ++ "[lints.rust]\nunsafe_code = 'alow'", "a", null));
}

test "rust.package a lint table cannot repeat its level" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const prefix = "[package]\nname='a'\n[lints.rust";
    for ([_]S{
        ".overflowing_literals]\nlevel='allow'\nlevel='deny'",
        "]\noverflowing_literals='allow'\noverflowing_literals='deny'",
        "]\noverflowing_literals='allow'\noverflowing_literals.level='deny'",
    }) |fields| {
        try testing.expectError(error.LintLevel, parse(a, try mem.concat(a, u8, &.{ prefix, fields }), "a", null));
    }
}

test "rust.package a lint table cannot repeat its priority" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const prefix = "[package]\nname='a'\n[lints.rust]\noverflowing_literals=";
    try testing.expectError(error.LintPriority, parse(arena.allocator(), prefix ++
        "{level='allow',priority=1,priority=-1}", "a", null));
}

test "rust.package workspace lint inheritance requires a boolean" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const prefix = "[package]\nname='a'\n[lints]\nworkspace=";
    const ws = "[workspace.lints.rust]\npatterns_in_fns_without_body='allow'";
    for ([_]S{ "\"true\"", "['true']", "{}", "true\nworkspace=false" }) |value| {
        errdefer debug.print("workspace={s}\n", .{value});
        try testing.expectError(error.ManifestBoolean, parse(a, try mem.concat(a, u8, &.{ prefix, value }), "a", ws));
    }
}

test "rust.package workspace lint inheritance cannot discard local settings" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const ws = "[workspace.lints.rust]\npatterns_in_fns_without_body='allow'";
    const local = "[lints.rust]\npatterns_in_fns_without_body='forbid'";
    const package = "[package]\nname='a'\n";
    const shared = "[lints]\nworkspace=true\n";
    for ([_]S{
        shared ++ local,
        local ++ "\n" ++ shared,
        shared ++ "[lints.rust.patterns_in_fns_without_body]\nlevel='allow'\nlevel='deny'",
        shared ++ "rust.patterns_in_fns_without_body = {level='forbid'}",
        shared ++ "[lints.clippy]\nall='deny'",
    }) |fields| {
        errdefer debug.print("{s}\n", .{fields});
        try testing.expectError(error.LintLevel, parse(a, try mem.concat(a, u8, &.{ package, fields }), "a", ws));
    }
    const own = try parse(a, package ++ "[lints]\nworkspace=false\n" ++ local, "a", ws);
    try testing.expectEqual(.forbidden, own.lints.ruled.get(.patterns_in_fns_without_body));
}

test "rust.package lint priorities must be TOML integers" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const prefix = "[package]\nname='a'\n[lints.rust.overflowing_literals]\nlevel='allow'\npriority=";
    for ([_]S{ "0", "+0", "-0", "+1_2_7", "-128", "0x7_F", "0o1_77", "0b111_1111" }) |value| {
        errdefer debug.print("priority={s}\n", .{value});
        _ = try parse(a, try mem.concat(a, u8, &.{ prefix, value }), "a", null);
    }
    for ([_]S{
        "01",   "-01", "+00",  "0_1", "1__0", "_1", "1_", "0x_1", "0x1__0", "0X1", "+0b1",
        "-0o1", "128", "-129",
    }) |value| {
        errdefer debug.print("priority={s}\n", .{value});
        try testing.expectError(error.LintPriority, parse(a, try mem.concat(a, u8, &.{ prefix, value }), "a", null));
    }
}

test "rust.package a dotted lint level must be a string" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const prefix = "[package]\nname='a'\n[lints.rust]\npatterns_in_fns_without_body.level = ";
    const a = arena.allocator();
    const pkg = try parse(a, prefix ++ "'allow'", "a", null);
    try testing.expectEqual(.allowed, pkg.lints.ruled.get(.patterns_in_fns_without_body));
    try testing.expectError(error.LintLevel, parse(a, prefix ++ "{}", "a", null));
}

test "rust.package an array of lint tables cannot grant permission" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const package = "[package]\nname='a'\n";
    try testing.expectError(error.LintLevel, parse(a, package ++
        "[[lints.rust.patterns_in_fns_without_body]]\nlevel = 'allow'", "a", null));
    try testing.expectError(error.LintLevel, parse(a, package ++
        "[[lints.rust]]\noverflowing_literals = 'allow'", "a", null));
    try testing.expectError(error.LintLevel, parse(a, package ++
        "[[lints]]\nrust.overflowing_literals = 'allow'", "a", null));
    try testing.expectError(
        error.LintLevel,
        parse(
            a,
            package ++ "[lints]\nworkspace = true",
            "a",
            "[[workspace.lints.rust.overflowing_literals]]\nlevel = 'allow'",
        ),
    );
}

test "rust.package inherited and targeted manifest forms" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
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
    var arena = heap.ArenaAllocator.init(testing.allocator);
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
