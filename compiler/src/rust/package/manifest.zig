//! Zero-dependency `Cargo.toml` package, workspace, target, and dependency parser.
//!
//! Zero-copy slices referencing the input TOML buffer wherever possible.

const std = @import("std");
const Allocator = std.mem.Allocator;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const mem = std.mem;
const testing = std.testing;

const Strings = ArrayListUnmanaged([]const u8);

const TomlCursor = @import("manifest_toml.zig").TomlCursor;
const ParseError = @import("manifest_toml.zig").ParseError;
const document = @import("manifest_document.zig");
pub const Source = @import("package_source.zig").Source;

pub const Dependency = struct {
    name: []const u8,
    version: ?[]const u8 = null,
    path: ?[]const u8 = null,
    package: ?[]const u8 = null,
    features: Strings = .empty,
    optional: bool = false,
    workspace: bool = false,
    default_features: bool = true,
    target: ?[]const u8 = null,
};

pub const TargetEntry = struct {
    name: []const u8 = "",
    path: ?[]const u8 = null,
};

pub const PackageInfo = struct {
    name: []const u8 = "",
    version: []const u8 = "",
    edition: []const u8 = "",
    autoexamples: bool = true,
    rust_version: []const u8 = "",
    /// Joined with `:`, as Cargo passes them on.
    authors: []const u8 = "",
    description: []const u8 = "",
    homepage: []const u8 = "",
    repository: []const u8 = "",
    license: []const u8 = "",
    license_file: []const u8 = "",
    /// Null finds `build.rs`. Empty is `build = false`: no script.
    build: ?[]const u8 = null,
    /// Written as `field.workspace = true`, and empty until `inherit`.
    inherits: std.EnumSet(Inherited) = .empty,

    /// Text that a member may take from `[workspace.package]`.
    pub const Inherited = enum {
        version,
        edition,
        rust_version,
        authors,
        description,
        homepage,
        repository,
        license,
        license_file,
    };

    /// False leaves in `inherits` what the workspace does not have.
    pub fn inherit(self: *PackageInfo, workspace: PackageInfo) bool {
        var fields = self.inherits.iterator();
        while (fields.next()) |field| switch (field) {
            inline else => |f| {
                const value = @field(workspace, @tagName(f));
                if (value.len == 0) continue;
                @field(self, @tagName(f)) = value;
                self.inherits.remove(f);
            },
        };
        return self.inherits.count() == 0;
    }
};

pub const PatchSpec = struct {
    name: []const u8,
    package: ?[]const u8 = null,
    path: ?[]const u8 = null,
};

pub const Manifest = struct {
    call_grant: ?[]const u8 = null,
    call_context: ?[]const u8 = null,
    patches: ArrayListUnmanaged(PatchSpec) = .empty,
    decoded: std.heap.ArenaAllocator.State = .init,
    feature_names: Strings = .empty,
    default_features: Strings = .empty,
    feature_values: ArrayListUnmanaged(Strings) = .empty,

    package: PackageInfo = .{},
    lib_path: ?[]const u8 = null,
    lib_name: ?[]const u8 = null,
    has_workspace: bool = false,
    workspace_dependencies: ArrayListUnmanaged(Dependency) = .empty,
    workspace_package: PackageInfo = .{},
    workspace_defaults: ?Strings = null,
    workspace_exclude: Strings = .empty,
    workspace_members: ArrayListUnmanaged([]const u8) = .empty,
    examples: ArrayListUnmanaged(TargetEntry) = .empty,
    bins: ArrayListUnmanaged(TargetEntry) = .empty,
    tests: ArrayListUnmanaged(TargetEntry) = .empty,
    dependencies: ArrayListUnmanaged(Dependency) = .empty,
    dev_dependencies: ArrayListUnmanaged(Dependency) = .empty,
    build_dependencies: ArrayListUnmanaged(Dependency) = .empty,

    pub fn deinit(self: *Manifest, gpa: Allocator) void {
        self.decoded.promote(gpa).deinit();
        self.patches.deinit(gpa);
        self.feature_names.deinit(gpa);
        self.default_features.deinit(gpa);
        for (self.feature_values.items) |*values| values.deinit(gpa);
        self.feature_values.deinit(gpa);
        for ([_][]Dependency{
            self.dependencies.items,       self.workspace_dependencies.items, self.dev_dependencies.items,
            self.build_dependencies.items,
        }) |deps| {
            for (deps) |*dep| dep.features.deinit(gpa);
        }
        if (self.workspace_defaults) |*defaults| defaults.deinit(gpa);
        self.workspace_exclude.deinit(gpa);
        self.workspace_members.deinit(gpa);
        self.workspace_dependencies.deinit(gpa);
        self.examples.deinit(gpa);
        self.bins.deinit(gpa);
        self.tests.deinit(gpa);
        self.dependencies.deinit(gpa);
        self.dev_dependencies.deinit(gpa);
        self.build_dependencies.deinit(gpa);
        self.* = .{};
    }

    pub fn featureEnables(self: *const Manifest, name: []const u8) []const []const u8 {
        if (mem.eql(u8, name, "default")) return self.default_features.items;
        for (self.feature_names.items, self.feature_values.items) |key, values| {
            if (mem.eql(u8, name, key)) return values.items;
        }
        return &.{};
    }

    fn lookup(deps: []const Dependency, name: []const u8) ?Dependency {
        for (deps) |dep| {
            if (mem.eql(u8, dep.name, name)) return dep;
        }
        return null;
    }

    pub fn findDependency(self: *const Manifest, name: []const u8) ?Dependency {
        return lookup(self.dependencies.items, name);
    }
};

pub fn parse(gpa: Allocator, src: []const u8) ParseError!Manifest {
    return document.parseDocument(gpa, src);
}

const lock_keys = std.StaticStringMap(enum { name, version, source, checksum, dependencies }).initComptime(.{
    .{ "name", .name },
    .{ "version", .version },
    .{ "source", .source },
    .{ "checksum", .checksum },
    .{ "dependencies", .dependencies },
});

pub const LockPackage = struct {
    name: []const u8,
    version: []const u8,
    source: ?[]const u8 = null,
    checksum: ?[]const u8 = null,
    dependencies: Strings = .empty,
};

/// Match a component prefix, without interpreting it as a full Cargo range.
pub fn matchesVersionPrefix(version: []const u8, requirement: []const u8) bool {
    const req = mem.trimStart(u8, requirement, " \t^~<>=");
    const prefix = mem.trimEnd(u8, req, " \t.");
    if (mem.eql(u8, prefix, "*")) return true;
    if (prefix.len == 0 or !mem.startsWith(u8, version, prefix)) return false;
    return version.len == prefix.len or switch (version[prefix.len]) {
        '.', '-', '+' => true,
        else => false,
    };
}

pub const CargoLock = struct {
    decoded: std.heap.ArenaAllocator.State = .init,
    packages: ArrayListUnmanaged(LockPackage) = .empty,

    pub fn deinit(self: *CargoLock, gpa: Allocator) void {
        self.decoded.promote(gpa).deinit();
        for (self.packages.items) |*pkg| pkg.dependencies.deinit(gpa);
        self.packages.deinit(gpa);
        self.* = .{};
    }

    pub fn findPackage(self: *const CargoLock, name: []const u8, version_prefix: ?[]const u8) ?*const LockPackage {
        for (self.packages.items) |*pkg| {
            if (!mem.eql(u8, pkg.name, name)) continue;
            if (version_prefix) |prefix| {
                if (!matchesVersionPrefix(pkg.version, prefix)) continue;
            }
            return pkg;
        }
        return null;
    }
};

/// Unescaped strings borrow src. The lock owns decoded strings.
pub fn parseCargoLock(gpa: Allocator, src: []const u8) !CargoLock {
    var lock = CargoLock{};
    errdefer lock.deinit(gpa);
    var cur = TomlCursor{ .decoded = &lock.decoded, .src = src, .pos = 0 };
    var active: ?*LockPackage = null;
    while (true) {
        cur.skipWsAndComments();
        if (cur.eof()) break;
        if (cur.peek() == '[') {
            active = null;
            if (cur.startsWith("[[package]]")) {
                const pkg = try lock.packages.addOne(gpa);
                pkg.* = .{ .name = "", .version = "" };
                active = pkg;
            }
            cur.skipLine();
            continue;
        }
        const key = mem.trim(u8, cur.readKey(), " \t");
        if (cur.peek() != '=' or key.len == 0) {
            @branchHint(.unlikely);
            return error.InvalidCargoLock;
        }
        cur.pos += 1;
        cur.skipHorizWs();
        if (active) |pkg| {
            if (lock_keys.get(key)) |field| switch (field) {
                .name => pkg.name = try cur.readStringValue(gpa),
                .version => pkg.version = try cur.readStringValue(gpa),
                .source => pkg.source = try cur.readStringValue(gpa),
                .checksum => pkg.checksum = try cur.readStringValue(gpa),
                .dependencies => try cur.readStringArray(gpa, &pkg.dependencies),
            } else {
                @branchHint(.unlikely);
                cur.skipValue();
            }
        } else cur.skipValue();
        cur.skipLine();
    }
    for (lock.packages.items) |pkg| {
        if (pkg.name.len == 0 or pkg.version.len == 0) {
            @branchHint(.unlikely);
            return error.InvalidCargoLock;
        }
    }
    return lock;
}

test "target dependency subtables preserve cfg and dependency bucket" {
    const gpa = testing.allocator;
    var m = try parse(gpa,
        \\[target.'cfg(unix)'.dependencies.libc]
        \\version = "0.2"
        \\[target.'cfg(unix)'.dev-dependencies.fixture]
        \\optional = true
        \\[target.'cfg(unix)'.build-dependencies.cc]
        \\version = "1"
    );
    defer m.deinit(gpa);
    try testing.expectEqualStrings("libc", m.dependencies.items[0].name);
    try testing.expectEqualStrings("cfg(unix)", m.dependencies.items[0].target.?);
    try testing.expectEqualStrings("0.2", m.dependencies.items[0].version.?);
    try testing.expect(m.dev_dependencies.items[0].optional);
    try testing.expectEqualStrings("cc", m.build_dependencies.items[0].name);
}

test "manifest feature edges and dependency requests" {
    const gpa = testing.allocator;
    var m = try parse(gpa,
        \\[features]
        \\default = ["std"]
        \\std = ["dep:foo", "foo/std"]
        \\[dependencies]
        \\foo = { version = "1", features = ["std"], optional = true }
        \\[dependencies.bar]
        \\features = ["extra"]
    );
    defer m.deinit(gpa);
    try testing.expectEqual(2, m.feature_names.items.len);
    try testing.expectEqualStrings("std", m.default_features.items[0]);
    try testing.expectEqualStrings("dep:foo", m.featureEnables("std")[0]);
    try testing.expectEqualStrings("std", m.findDependency("foo").?.features.items[0]);
    try testing.expectEqualStrings("extra", m.findDependency("bar").?.features.items[0]);
}

test "Cargo.lock package versions and multiline dependency edges" {
    const gpa = testing.allocator;
    var lock = try parseCargoLock(gpa,
        \\version = 4
        \\[[package]]
        \\name = "foo"
        \\version = "1.0.2"
        \\[[package]]
        \\name = "foo"
        \\version = "2.0.0"
        \\source = "registry+example"
        \\checksum = "abc"
        \\dependencies = [
        \\ "foo 1.0.2", # version-qualified
        \\ "bar",
        \\]
    );
    defer lock.deinit(gpa);
    try testing.expectEqual(2, lock.packages.items.len);
    const pkg = lock.findPackage("foo", "2.").?;
    try testing.expectEqualStrings("registry+example", pkg.source.?);
    try testing.expectEqualStrings("abc", pkg.checksum.?);
    try testing.expectEqualStrings("foo 1.0.2", pkg.dependencies.items[0]);
    try testing.expectEqualStrings("bar", pkg.dependencies.items[1]);
    try testing.expect(lock.findPackage("foo", "3") == null);
}

test "manifest workspace inheritance, escapes and dependency defaults" {
    const gpa = testing.allocator;
    var m = try parse(gpa,
        \\[package]
        \\version.workspace = true
        \\description = "\"\\\n\r\t\b\f\u00E9\U0001F600"
        \\[workspace]
        \\exclude = ["a\u002fb", 'a\n']
        \\[workspace.package]
        \\version = "1.2"
        \\[dependencies]
        \\foo = { version = "1", default-features = false }
        \\bar = { default_features = false }
        \\[dependencies.baz]
        \\default-features = false
    );
    defer m.deinit(gpa);
    try testing.expect(m.package.inherits.contains(.version));
    try testing.expectEqualStrings("1.2", m.workspace_package.version);
    try testing.expectEqualStrings("\"\\\n\r\t\x08\x0cé😀", m.package.description);
    try testing.expectEqualStrings("a/b", m.workspace_exclude.items[0]);
    try testing.expectEqualStrings("a\\n", m.workspace_exclude.items[1]);
    for ([_][]const u8{ "foo", "bar", "baz" }) |name| {
        try testing.expect(!m.findDependency(name).?.default_features);
    }
    try testing.expectError(error.InvalidEscape, parse(gpa, "[package]\nname = \"\\uD800\""));
}

test "lock lookup respects version component boundaries and decoded values" {
    const gpa = testing.allocator;
    var lock = try parseCargoLock(gpa,
        \\[[package]]
        \\name = "a"
        \\version = "10.0.0"
        \\[[package]]
        \\name = "a"
        \\version = "1.20.0"
        \\[[package]]
        \\name = "\u0061"
        \\version = "1.2.9"
    );
    defer lock.deinit(gpa);
    try testing.expectEqualStrings("1.20.0", lock.findPackage("a", "1").?.version);
    try testing.expectEqualStrings("1.2.9", lock.findPackage("a", "^ 1.2").?.version);
    try testing.expect(!matchesVersionPrefix("20.0.0", "2."));
    try testing.expect(!matchesVersionPrefix("1.0.20", "1.0.2"));
    try testing.expect(matchesVersionPrefix("1.0.2+build", "=1.0.2"));
}
