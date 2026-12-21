//! Zero-dependency `Cargo.toml` package, workspace, target, and dependency parser.
//!
//! Zero-copy slices referencing the input TOML buffer wherever possible.

const std = @import("std");
pub const patches = @import("build_script_patches.zig");
const Allocator = std.mem.Allocator;

const Strings = std.ArrayListUnmanaged([]const u8);

const ParseError = Allocator.Error || error{InvalidEscape};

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
    pub fn buildScriptCfgs(self: PackageInfo, target: []const u8, policy: patches.PatchPolicy) ?[]const []const u8 {
        return patches.lookupBuildScriptCfgs(self.name, self.version, target, policy);
    }
    name: []const u8 = "",
    version: []const u8 = "",
    edition: []const u8 = "",
    version_workspace: bool = false,
    edition_workspace: bool = false,
    rust_version: ?[]const u8 = null,
    rust_version_workspace: bool = false,
    build: ?[]const u8 = null,
    license: ?[]const u8 = null,
    description: ?[]const u8 = null,
};

pub const PatchSpec = struct {
    name: []const u8,
    package: ?[]const u8 = null,
    path: ?[]const u8 = null,
};

pub const SourceSpec = struct {
    name: []const u8,
    replace_with: ?[]const u8 = null,
    directory: ?[]const u8 = null,
};

pub const CargoConfig = struct {
    sources: std.ArrayListUnmanaged(SourceSpec) = .empty,
    patches: std.ArrayListUnmanaged(PatchSpec) = .empty,
    decoded: std.heap.ArenaAllocator.State = .init,
    owned_src: ?[]u8 = null,

    pub fn deinit(self: *CargoConfig, gpa: Allocator) void {
        self.sources.deinit(gpa);
        self.patches.deinit(gpa);
        self.decoded.promote(gpa).deinit();
        if (self.owned_src) |src| gpa.free(src);
        self.* = .{};
    }

    pub fn vendoredDirectory(self: *const CargoConfig) ?[]const u8 {
        var name: []const u8 = "crates-io";
        var seen: [8][]const u8 = undefined;
        for (0..seen.len + 1) |hop| {
            for (self.sources.items) |source| {
                if (!std.mem.eql(u8, name, source.name)) continue;
                const next = source.replace_with orelse return source.directory;
                if (hop == seen.len) return null;
                seen[hop] = name;
                for (seen[0 .. hop + 1]) |prev| if (std.mem.eql(u8, prev, next)) return null;
                name = next;
                break;
            } else return null;
        }
        return null;
    }
};

/// Borrows src. Escaped strings and list storage belong to the result.
pub fn parseCargoConfig(gpa: Allocator, src: []const u8) !CargoConfig {
    var config = CargoConfig{};
    errdefer config.deinit(gpa);
    const parsed = try parseDocument(gpa, src, &config);
    // Config mode only populates patches and decoded strings on the manifest.
    config.patches = parsed.patches;
    config.decoded = parsed.decoded;
    return config;
}

/// Caller frees config_root separately. The config owns its backing file.
pub fn loadCargoConfigUpwards(gpa: Allocator, io: std.Io, start_dir: []const u8) !?struct { config_root: []u8, config: CargoConfig } {
    const cwd = std.Io.Dir.cwd();
    const start = try cwd.realPathFileAlloc(io, start_dir, gpa);
    defer gpa.free(start);
    var dir: []const u8 = start;
    while (true) {
        for ([_][]const u8{ "config.toml", "config" }) |file| {
            const path = try std.fs.path.join(gpa, &.{ dir, ".cargo", file });
            defer gpa.free(path);
            const src = cwd.readFileAlloc(io, path, gpa, .limited(32 * 1024 * 1024)) catch |err| switch (err) {
                error.FileNotFound => continue,
                else => return err,
            };
            errdefer gpa.free(src);
            const root = try gpa.dupe(u8, dir);
            errdefer gpa.free(root);
            var config = try parseCargoConfig(gpa, src);
            config.owned_src = src;
            return .{ .config_root = root, .config = config };
        }
        dir = std.fs.path.dirname(dir) orelse return null;
    }
}

pub const Manifest = struct {
    patches: std.ArrayListUnmanaged(PatchSpec) = .empty,
    decoded: std.heap.ArenaAllocator.State = .init,
    feature_names: Strings = .empty,
    default_features: Strings = .empty,
    feature_values: std.ArrayListUnmanaged(Strings) = .empty,

    package: PackageInfo = .{},
    lib_path: ?[]const u8 = null,
    lib_name: ?[]const u8 = null,
    has_workspace: bool = false,
    workspace_dependencies: std.ArrayListUnmanaged(Dependency) = .empty,
    workspace_version: ?[]const u8 = null,
    workspace_exclude: Strings = .empty,
    workspace_edition: ?[]const u8 = null,
    workspace_rust_version: ?[]const u8 = null,
    workspace_members: std.ArrayListUnmanaged([]const u8) = .empty,
    bins: std.ArrayListUnmanaged(TargetEntry) = .empty,
    tests: std.ArrayListUnmanaged(TargetEntry) = .empty,
    dependencies: std.ArrayListUnmanaged(Dependency) = .empty,
    dev_dependencies: std.ArrayListUnmanaged(Dependency) = .empty,
    build_dependencies: std.ArrayListUnmanaged(Dependency) = .empty,

    pub fn deinit(self: *Manifest, gpa: Allocator) void {
        self.decoded.promote(gpa).deinit();
        self.patches.deinit(gpa);
        self.feature_names.deinit(gpa);
        self.default_features.deinit(gpa);
        for (self.feature_values.items) |*values| values.deinit(gpa);
        self.feature_values.deinit(gpa);
        for ([_][]Dependency{ self.dependencies.items, self.workspace_dependencies.items, self.dev_dependencies.items, self.build_dependencies.items }) |deps| {
            for (deps) |*dep| dep.features.deinit(gpa);
        }
        self.workspace_exclude.deinit(gpa);
        self.workspace_members.deinit(gpa);
        self.workspace_dependencies.deinit(gpa);
        self.bins.deinit(gpa);
        self.tests.deinit(gpa);
        self.dependencies.deinit(gpa);
        self.dev_dependencies.deinit(gpa);
        self.build_dependencies.deinit(gpa);
        self.* = .{};
    }

    pub fn featureEnables(self: *const Manifest, name: []const u8) []const []const u8 {
        if (std.mem.eql(u8, name, "default")) return self.default_features.items;
        for (self.feature_names.items, self.feature_values.items) |key, values| {
            if (std.mem.eql(u8, name, key)) return values.items;
        }
        return &.{};
    }

    fn lookup(deps: []const Dependency, name: []const u8) ?Dependency {
        for (deps) |dep| {
            if (std.mem.eql(u8, dep.name, name)) return dep;
        }
        return null;
    }

    pub fn findDependency(self: *const Manifest, name: []const u8) ?Dependency {
        return lookup(self.dependencies.items, name);
    }

    pub fn findDevDependency(self: *const Manifest, name: []const u8) ?Dependency {
        return lookup(self.dev_dependencies.items, name);
    }

    pub fn findWorkspaceDependency(self: *const Manifest, name: []const u8) ?Dependency {
        return lookup(self.workspace_dependencies.items, name);
    }
};

const SectionKind = enum {
    none,
    features,
    package,
    lib,
    workspace_dependencies,
    workspace,
    workspace_package,
    dependencies,
    dev_dependencies,
    build_dependencies,
    target_dependencies,
    target_dev_dependencies,
    target_build_dependencies,
    bin,
    test_target,
    dep_subtable,
    patches,
    patch_subtable,
    source,
    other,
};

const DepBucket = enum { normal, dev, build, workspace };

pub fn parse(gpa: Allocator, src: []const u8) ParseError!Manifest {
    return parseDocument(gpa, src, null);
}

fn patchHeader(header: []const u8) ?[]const u8 {
    const patch = splitDottedKey(header) orelse return null;
    if (!std.mem.eql(u8, patch.head, "patch")) return null;
    const sub = splitDottedKey(patch.tail);
    const registry = trimQuotes(if (sub) |pair| pair.head else patch.tail);
    if (!std.mem.eql(u8, registry, "crates-io") and
        !std.mem.eql(u8, registry, "https://github.com/rust-lang/crates.io-index")) return null;
    return if (sub) |pair| trimQuotes(pair.tail) else "";
}

const table_headers = std.StaticStringMap(enum { package, features, lib, workspace, workspace_dependencies, workspace_package }).initComptime(.{
    .{ "package", .package },
    .{ "features", .features },
    .{ "lib", .lib },
    .{ "workspace", .workspace },
    .{ "workspace.dependencies", .workspace_dependencies },
    .{ "workspace.package", .workspace_package },
});

const package_keys = std.StaticStringMap(enum { name, version, version_workspace, edition, edition_workspace, rust_version, rust_version_workspace, build, license, description }).initComptime(.{
    .{ "name", .name },
    .{ "version", .version },
    .{ "version.workspace", .version_workspace },
    .{ "edition", .edition },
    .{ "edition.workspace", .edition_workspace },
    .{ "rust-version", .rust_version },
    .{ "rust-version.workspace", .rust_version_workspace },
    .{ "build", .build },
    .{ "license", .license },
    .{ "description", .description },
});

const dependency_keys = std.StaticStringMap(enum { features, version, path, package, optional, workspace, default_features }).initComptime(.{
    .{ "features", .features },
    .{ "version", .version },
    .{ "path", .path },
    .{ "package", .package },
    .{ "optional", .optional },
    .{ "workspace", .workspace },
    .{ "default-features", .default_features },
    .{ "default_features", .default_features },
});

const lock_keys = std.StaticStringMap(enum { name, version, source, checksum, dependencies }).initComptime(.{
    .{ "name", .name },
    .{ "version", .version },
    .{ "source", .source },
    .{ "checksum", .checksum },
    .{ "dependencies", .dependencies },
});

fn parseDocument(gpa: Allocator, src: []const u8, config: ?*CargoConfig) ParseError!Manifest {
    var m = Manifest{};
    errdefer m.deinit(gpa);

    var cur = TomlCursor{ .decoded = &m.decoded, .src = src, .pos = 0 };
    var section: SectionKind = .none;
    var active_target_cfg: ?[]const u8 = null;
    var active_dep_bucket: DepBucket = .normal;
    var active_dep_index: ?usize = null;

    while (true) {
        cur.skipWsAndComments();
        if (cur.eof()) break;

        if (cur.peek() == '[') {
            const is_array_table = cur.peekAt(1) == '[';
            if (is_array_table) {
                cur.pos += 2;
            } else {
                cur.pos += 1;
            }
            const header_raw = cur.readUntil(if (is_array_table) "]]" else "]");
            const header = std.mem.trim(u8, header_raw, " \t\r\n");
            if (is_array_table) {
                if (cur.startsWith("]]")) cur.pos += 2;
            } else {
                if (cur.peek() == ']') cur.pos += 1;
            }

            active_target_cfg = null;
            active_dep_index = null;

            const patch_name = if (is_array_table) null else patchHeader(header);
            if (patch_name) |name| {
                section = if (name.len == 0) .patches else .patch_subtable;
                if (name.len != 0) try m.patches.append(gpa, .{ .name = name });
            } else if (config) |cfg| {
                section = .other;
                if (!is_array_table and std.mem.startsWith(u8, header, "source.")) {
                    section = .source;
                    try cfg.sources.append(gpa, .{ .name = trimQuotes(header["source.".len..]) });
                }
            } else if (is_array_table) {
                if (std.mem.eql(u8, header, "bin")) {
                    section = .bin;
                    try m.bins.append(gpa, .{});
                } else if (std.mem.eql(u8, header, "test")) {
                    section = .test_target;
                    try m.tests.append(gpa, .{});
                } else {
                    section = .other;
                }
            } else if (table_headers.get(header)) |table| {
                section = switch (table) {
                    .package => .package,
                    .features => .features,
                    .lib => .lib,
                    .workspace => .workspace,
                    .workspace_dependencies => .workspace_dependencies,
                    .workspace_package => .workspace_package,
                };
                switch (table) {
                    .workspace, .workspace_dependencies, .workspace_package => m.has_workspace = true,
                    .package, .features, .lib => {},
                }
            } else if (std.mem.startsWith(u8, header, "workspace.dependencies.")) {
                const dep_name = trimQuotes(header["workspace.dependencies.".len..]);
                m.has_workspace = true;
                section = .dep_subtable;
                active_dep_bucket = .workspace;
                active_dep_index = m.workspace_dependencies.items.len;
                try m.workspace_dependencies.append(gpa, .{ .name = dep_name });
            } else {
                const dep_header = if (std.mem.startsWith(u8, header, "target.")) blk: {
                    const target = splitDottedKey(header["target.".len..]) orelse {
                        section = .other;
                        continue;
                    };
                    active_target_cfg = trimQuotes(target.head);
                    break :blk target.tail;
                } else header;
                const subtable = splitDottedKey(dep_header);
                const kind = if (subtable) |parts| parts.head else dep_header;
                if (std.mem.eql(u8, kind, "dependencies")) {
                    active_dep_bucket = .normal;
                    section = if (active_target_cfg != null) .target_dependencies else .dependencies;
                } else if (std.mem.eql(u8, kind, "dev-dependencies")) {
                    active_dep_bucket = .dev;
                    section = if (active_target_cfg != null) .target_dev_dependencies else .dev_dependencies;
                } else if (std.mem.eql(u8, kind, "build-dependencies")) {
                    active_dep_bucket = .build;
                    section = if (active_target_cfg != null) .target_build_dependencies else .build_dependencies;
                } else {
                    section = .other;
                    continue;
                }
                if (subtable) |parts| {
                    const list = switch (active_dep_bucket) {
                        .normal => &m.dependencies,
                        .dev => &m.dev_dependencies,
                        .build => &m.build_dependencies,
                        .workspace => unreachable,
                    };
                    section = .dep_subtable;
                    active_dep_index = list.items.len;
                    try list.append(gpa, .{ .name = trimQuotes(parts.tail), .target = active_target_cfg });
                }
            }
            continue;
        }

        // Parse `key = value`.
        const key_raw = cur.readKey();
        if (key_raw.len == 0) {
            cur.skipLine();
            continue;
        }
        cur.skipHorizWs();
        if (cur.peek() != '=') {
            cur.skipLine();
            continue;
        }
        cur.pos += 1; // '='
        cur.skipHorizWs();

        const key = std.mem.trim(u8, key_raw, " \t");

        switch (section) {
            .source => {
                const sources = config.?.sources.items;
                const source = &sources[sources.len - 1];
                if (std.mem.eql(u8, key, "replace-with")) {
                    source.replace_with = try cur.readStringValue(gpa);
                } else if (std.mem.eql(u8, key, "directory")) {
                    source.directory = try cur.readStringValue(gpa);
                } else cur.skipValue();
            },
            .patches => {
                if (cur.peek() == '{') {
                    var dep = Dependency{ .name = trimQuotes(key) };
                    defer dep.features.deinit(gpa);
                    try cur.parseInlineDepTable(gpa, &dep);
                    try m.patches.append(gpa, .{ .name = dep.name, .package = dep.package, .path = dep.path });
                } else cur.skipValue();
            },
            .patch_subtable => {
                const patch = &m.patches.items[m.patches.items.len - 1];
                if (std.mem.eql(u8, key, "package")) {
                    patch.package = try cur.readStringValue(gpa);
                } else if (std.mem.eql(u8, key, "path")) {
                    patch.path = try cur.readStringValue(gpa);
                } else cur.skipValue();
            },
            .features => {
                const name = trimQuotes(key);
                try m.feature_names.append(gpa, name);
                const values = try m.feature_values.addOne(gpa);
                values.* = .empty;
                try cur.readStringArray(gpa, if (std.mem.eql(u8, name, "default")) &m.default_features else values);
            },
            .package => {
                if (package_keys.get(key)) |field| switch (field) {
                    .name => m.package.name = try cur.readStringValue(gpa),
                    .version => m.package.version = try cur.readStringValue(gpa),
                    .version_workspace => m.package.version_workspace = cur.readBoolValue(),
                    .edition => m.package.edition = try cur.readStringValue(gpa),
                    .edition_workspace => m.package.edition_workspace = cur.readBoolValue(),
                    .rust_version => m.package.rust_version = try cur.readStringValue(gpa),
                    .rust_version_workspace => m.package.rust_version_workspace = cur.readBoolValue(),
                    .build => m.package.build = try cur.readStringValue(gpa),
                    .license => m.package.license = try cur.readStringValue(gpa),
                    .description => m.package.description = try cur.readStringValue(gpa),
                } else {
                    @branchHint(.unlikely);
                    cur.skipValue();
                }
            },
            .lib => {
                if (std.mem.eql(u8, key, "name")) {
                    m.lib_name = try cur.readStringValue(gpa);
                } else if (std.mem.eql(u8, key, "path")) {
                    m.lib_path = try cur.readStringValue(gpa);
                } else {
                    cur.skipValue();
                }
            },
            .workspace => {
                if (std.mem.eql(u8, key, "members")) {
                    try cur.readStringArray(gpa, &m.workspace_members);
                } else if (std.mem.eql(u8, key, "exclude")) {
                    try cur.readStringArray(gpa, &m.workspace_exclude);
                } else {
                    cur.skipValue();
                }
            },
            .workspace_package => {
                if (std.mem.eql(u8, key, "edition")) {
                    m.workspace_edition = try cur.readStringValue(gpa);
                } else if (std.mem.eql(u8, key, "version")) {
                    m.workspace_version = try cur.readStringValue(gpa);
                } else if (std.mem.eql(u8, key, "rust-version")) {
                    m.workspace_rust_version = try cur.readStringValue(gpa);
                } else {
                    cur.skipValue();
                }
            },
            .bin => {
                const entry = &m.bins.items[m.bins.items.len - 1];
                if (std.mem.eql(u8, key, "name")) {
                    entry.name = try cur.readStringValue(gpa);
                } else if (std.mem.eql(u8, key, "path")) {
                    entry.path = try cur.readStringValue(gpa);
                } else {
                    cur.skipValue();
                }
            },
            .test_target => {
                const entry = &m.tests.items[m.tests.items.len - 1];
                if (std.mem.eql(u8, key, "name")) {
                    entry.name = try cur.readStringValue(gpa);
                } else if (std.mem.eql(u8, key, "path")) {
                    entry.path = try cur.readStringValue(gpa);
                } else {
                    cur.skipValue();
                }
            },
            .workspace_dependencies, .dependencies, .dev_dependencies, .build_dependencies, .target_dependencies, .target_dev_dependencies, .target_build_dependencies => {
                const list: *std.ArrayListUnmanaged(Dependency) = switch (section) {
                    .workspace_dependencies => &m.workspace_dependencies,
                    .dependencies, .target_dependencies => &m.dependencies,
                    .dev_dependencies, .target_dev_dependencies => &m.dev_dependencies,
                    .build_dependencies, .target_build_dependencies => &m.build_dependencies,
                    else => unreachable,
                };
                if (splitDottedKey(key)) |parts| {
                    const dep_ptr = try findOrCreateDep(gpa, list, trimQuotes(parts.head), active_target_cfg);
                    try applyDepField(gpa, dep_ptr, parts.tail, &cur);
                } else {
                    var dep = Dependency{
                        .name = trimQuotes(key),
                        .target = active_target_cfg,
                    };
                    errdefer dep.features.deinit(gpa);
                    if (cur.peek() == '{') {
                        try cur.parseInlineDepTable(gpa, &dep);
                    } else if (cur.peek() == '"' or cur.peek() == '\'') {
                        dep.version = try cur.readStringValue(gpa);
                    } else {
                        cur.skipValue();
                    }
                    try list.append(gpa, dep);
                }
            },
            .dep_subtable => {
                if (active_dep_index) |idx| {
                    const dep_ptr: *Dependency = switch (active_dep_bucket) {
                        .normal => &m.dependencies.items[idx],
                        .workspace => &m.workspace_dependencies.items[idx],
                        .dev => &m.dev_dependencies.items[idx],
                        .build => &m.build_dependencies.items[idx],
                    };
                    try applyDepField(gpa, dep_ptr, key, &cur);
                } else {
                    cur.skipValue();
                }
            },
            else => cur.skipValue(),
        }
    }

    return m;
}

fn applyDepField(gpa: Allocator, dep: *Dependency, key: []const u8, cur: *TomlCursor) ParseError!void {
    switch (dependency_keys.get(key) orelse {
        @branchHint(.unlikely);
        cur.skipValue();
        return;
    }) {
        .features => return cur.readStringArray(gpa, &dep.features),
        .version => dep.version = try cur.readStringValue(gpa),
        .path => dep.path = try cur.readStringValue(gpa),
        .package => dep.package = try cur.readStringValue(gpa),
        .optional => dep.optional = cur.readBoolValue(),
        .workspace => dep.workspace = cur.readBoolValue(),
        .default_features => dep.default_features = cur.readBoolValue(),
    }
}

fn trimQuotes(s: []const u8) []const u8 {
    var out = std.mem.trim(u8, s, " \t");
    if (out.len >= 2 and ((out[0] == '"' and out[out.len - 1] == '"') or (out[0] == '\'' and out[out.len - 1] == '\''))) {
        out = out[1 .. out.len - 1];
    }
    return out;
}

fn splitDottedKey(key: []const u8) ?struct { head: []const u8, tail: []const u8 } {
    var in_quote: u8 = 0;
    for (key, 0..) |c, i| {
        if (in_quote != 0) {
            if (c == in_quote) in_quote = 0;
            continue;
        }
        if (c == '"' or c == '\'') {
            in_quote = c;
            continue;
        }
        if (c == '.') {
            const head = std.mem.trim(u8, key[0..i], " \t");
            const tail = std.mem.trim(u8, key[i + 1 ..], " \t");
            if (head.len > 0 and tail.len > 0) return .{ .head = head, .tail = tail };
        }
    }
    return null;
}

fn findOrCreateDep(
    gpa: Allocator,
    list: *std.ArrayListUnmanaged(Dependency),
    name: []const u8,
    target: ?[]const u8,
) Allocator.Error!*Dependency {
    for (list.items) |*dep| {
        const same_target = if (dep.target == null and target == null)
            true
        else if (dep.target != null and target != null)
            std.mem.eql(u8, dep.target.?, target.?)
        else
            false;
        if (same_target and std.mem.eql(u8, dep.name, name)) return dep;
    }
    try list.append(gpa, .{ .name = name, .target = target });
    return &list.items[list.items.len - 1];
}

const TomlCursor = struct {
    decoded: *std.heap.ArenaAllocator.State,
    src: []const u8,
    pos: usize,

    inline fn eof(self: *const TomlCursor) bool {
        return self.pos >= self.src.len;
    }

    inline fn peek(self: *const TomlCursor) u8 {
        if (self.pos >= self.src.len) return 0;
        return self.src[self.pos];
    }

    inline fn peekAt(self: *const TomlCursor, off: usize) u8 {
        if (self.pos + off >= self.src.len) return 0;
        return self.src[self.pos + off];
    }

    inline fn startsWith(self: *const TomlCursor, lit: []const u8) bool {
        return std.mem.startsWith(u8, self.src[self.pos..], lit);
    }

    fn skipHorizWs(self: *TomlCursor) void {
        while (!self.eof() and (self.peek() == ' ' or self.peek() == '\t')) : (self.pos += 1) {}
    }

    fn skipLine(self: *TomlCursor) void {
        while (!self.eof() and self.peek() != '\n') : (self.pos += 1) {}
        if (!self.eof()) self.pos += 1;
    }

    fn skipWsAndComments(self: *TomlCursor) void {
        while (!self.eof()) {
            const c = self.peek();
            if (c == ' ' or c == '\t' or c == '\r' or c == '\n') {
                self.pos += 1;
            } else if (c == '#') {
                self.skipLine();
            } else {
                break;
            }
        }
    }

    fn readUntil(self: *TomlCursor, delim: []const u8) []const u8 {
        const start = self.pos;
        while (!self.eof()) {
            if (self.startsWith(delim)) break;
            if (self.peek() == '\n') break;
            self.pos += 1;
        }
        return self.src[start..self.pos];
    }

    fn readKey(self: *TomlCursor) []const u8 {
        const start = self.pos;
        var in_quote: u8 = 0;
        while (!self.eof()) {
            const c = self.peek();
            if (in_quote != 0) {
                if (c == '\\' and in_quote == '"') {
                    self.pos = @min(self.src.len, self.pos + 2);
                    continue;
                }
                if (c == in_quote) in_quote = 0;
                self.pos += 1;
                continue;
            }
            if (c == '"' or c == '\'') {
                in_quote = c;
                self.pos += 1;
                continue;
            }
            if (c == '=' or c == '\n' or c == '\r' or c == '#') break;
            self.pos += 1;
        }
        return self.src[start..self.pos];
    }

    fn readStringValue(self: *TomlCursor, gpa: Allocator) ParseError![]const u8 {
        const basic = self.peek() == '"';
        const multiline = self.startsWith("\"\"\"");
        const raw = self.readRawValue();
        if (!basic or std.mem.indexOfScalar(u8, raw, '\\') == null) return raw;

        // Every escape shrinks or preserves the byte count.
        var arena = self.decoded.promote(gpa);
        defer self.decoded.* = arena.state;
        const out = try arena.allocator().alloc(u8, raw.len);
        var i: usize = 0;
        var n: usize = 0;
        while (i < raw.len) {
            const byte = raw[i];
            i += 1;
            if (byte != '\\') {
                out[n] = byte;
                n += 1;
                continue;
            }
            if (i == raw.len) {
                @branchHint(.unlikely);
                return error.InvalidEscape;
            }
            const escape = raw[i];
            i += 1;
            out[n] = switch (escape) {
                '"', '\\' => escape,
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                'b' => 8,
                'f' => 12,
                'u', 'U' => {
                    const digits: usize = if (escape == 'u') 4 else 8;
                    if (raw.len - i < digits) {
                        @branchHint(.unlikely);
                        return error.InvalidEscape;
                    }
                    const hex = raw[i..][0..digits];
                    for (hex) |c| if (!std.ascii.isHex(c)) {
                        @branchHint(.unlikely);
                        return error.InvalidEscape;
                    };
                    const cp = std.fmt.parseInt(u21, hex, 16) catch {
                        @branchHint(.unlikely);
                        return error.InvalidEscape;
                    };
                    n += std.unicode.utf8Encode(cp, out[n..]) catch {
                        @branchHint(.unlikely);
                        return error.InvalidEscape;
                    };
                    i += digits;
                    continue;
                },
                ' ', '\t', '\n', '\r' => {
                    if (!multiline) {
                        @branchHint(.unlikely);
                        return error.InvalidEscape;
                    }
                    i -= 1;
                    while (i < raw.len and (raw[i] == ' ' or raw[i] == '\t')) i += 1;
                    if (i < raw.len and raw[i] == '\r') i += 1;
                    if (i == raw.len or raw[i] != '\n') {
                        @branchHint(.unlikely);
                        return error.InvalidEscape;
                    }
                    while (i < raw.len and std.ascii.isWhitespace(raw[i])) i += 1;
                    continue;
                },
                else => {
                    @branchHint(.unlikely);
                    return error.InvalidEscape;
                },
            };
            n += 1;
        }
        return out[0..n];
    }

    fn readRawValue(self: *TomlCursor) []const u8 {
        if (self.startsWith("\"\"\"")) {
            self.pos += 3;
            if (self.peek() == '\r') self.pos += 1;
            if (self.peek() == '\n') self.pos += 1;
            const start = self.pos;
            while (!self.eof() and !self.startsWith("\"\"\"")) : (self.pos += 1) {
                if (self.peek() == '\\' and self.peekAt(1) != 0) self.pos += 1;
            }
            const end = self.pos;
            if (self.startsWith("\"\"\"")) self.pos += 3;
            return self.src[start..end];
        }
        if (self.startsWith("'''")) {
            self.pos += 3;
            if (self.peek() == '\r') self.pos += 1;
            if (self.peek() == '\n') self.pos += 1;
            const start = self.pos;
            while (!self.eof() and !self.startsWith("'''")) : (self.pos += 1) {}
            const end = self.pos;
            if (self.startsWith("'''")) self.pos += 3;
            return self.src[start..end];
        }
        if (self.peek() == '"') {
            self.pos += 1;
            const start = self.pos;
            while (!self.eof()) {
                const c = self.peek();
                if (c == '"') {
                    const out = self.src[start..self.pos];
                    self.pos += 1;
                    return out;
                }
                if (c == '\\') {
                    self.pos = @min(self.src.len, self.pos + 2);
                    continue;
                }
                self.pos += 1;
            }
            return self.src[start..self.pos];
        }
        if (self.peek() == '\'') {
            self.pos += 1;
            const start = self.pos;
            while (!self.eof() and self.peek() != '\'') : (self.pos += 1) {}
            const out = self.src[start..self.pos];
            if (!self.eof()) self.pos += 1;
            return out;
        }
        const start = self.pos;
        while (!self.eof() and self.peek() != '\n' and self.peek() != '\r' and self.peek() != '#' and self.peek() != ',' and self.peek() != '}') : (self.pos += 1) {}
        return std.mem.trim(u8, self.src[start..self.pos], " \t");
    }

    fn readBoolValue(self: *TomlCursor) bool {
        const s = self.readRawValue();
        return std.mem.eql(u8, s, "true");
    }

    fn readStringArray(self: *TomlCursor, gpa: Allocator, out: *std.ArrayListUnmanaged([]const u8)) ParseError!void {
        if (self.peek() != '[') {
            self.skipValue();
            return;
        }
        self.pos += 1;
        while (!self.eof()) {
            self.skipWsAndComments();
            if (self.peek() == ']') {
                self.pos += 1;
                return;
            }
            if (self.peek() == ',') {
                self.pos += 1;
                continue;
            }
            const before = self.pos;
            if (self.eof()) break;
            const item = try self.readStringValue(gpa);
            if (item.len > 0) try out.append(gpa, item);
            if (self.pos == before) self.pos += 1;
        }
    }

    fn parseInlineDepTable(self: *TomlCursor, gpa: Allocator, dep: *Dependency) ParseError!void {
        if (self.peek() != '{') return;
        self.pos += 1;
        while (!self.eof()) {
            self.skipWsAndComments();
            if (self.peek() == '}') {
                self.pos += 1;
                return;
            }
            if (self.peek() == ',') {
                self.pos += 1;
                continue;
            }
            const before = self.pos;
            const k = std.mem.trim(u8, self.readInlineKey(), " \t");
            self.skipHorizWs();
            if (self.peek() == '=') {
                self.pos += 1;
                self.skipHorizWs();
                try applyDepField(gpa, dep, k, self);
            } else if (self.pos == before) {
                self.pos += 1;
            }
        }
    }

    fn readInlineKey(self: *TomlCursor) []const u8 {
        const start = self.pos;
        while (!self.eof() and self.peek() != '=' and self.peek() != ',' and self.peek() != '}' and self.peek() != '\n') : (self.pos += 1) {}
        return self.src[start..self.pos];
    }

    fn skipValue(self: *TomlCursor) void {
        if (self.startsWith("\"\"\"") or self.startsWith("'''") or self.peek() == '"' or self.peek() == '\'') {
            _ = self.readRawValue();
            return;
        }
        if (self.peek() == '[' or self.peek() == '{') {
            const open = self.peek();
            const close: u8 = if (open == '[') ']' else '}';
            self.pos += 1;
            var depth: u32 = 1;
            while (!self.eof() and depth > 0) {
                const c = self.peek();
                if (c == '"' or c == '\'') {
                    _ = self.readRawValue();
                    continue;
                }
                if (c == '#') {
                    self.skipLine();
                    continue;
                }
                if (c == open) {
                    depth += 1;
                } else if (c == close) {
                    depth -= 1;
                }
                self.pos += 1;
            }
            return;
        }
        while (!self.eof() and self.peek() != '\n' and self.peek() != '\r' and self.peek() != '#' and self.peek() != ',' and self.peek() != '}') : (self.pos += 1) {}
    }
};

pub const LockPackage = struct {
    name: []const u8,
    version: []const u8,
    source: ?[]const u8 = null,
    checksum: ?[]const u8 = null,
    dependencies: Strings = .empty,
};

/// Match a component prefix, without interpreting it as a full Cargo range.
pub fn matchesVersionPrefix(version: []const u8, requirement: []const u8) bool {
    const req = std.mem.trimStart(u8, requirement, " \t^~<>=");
    const prefix = std.mem.trimEnd(u8, req, " \t.");
    if (std.mem.eql(u8, prefix, "*")) return true;
    if (prefix.len == 0 or !std.mem.startsWith(u8, version, prefix)) return false;
    return version.len == prefix.len or switch (version[prefix.len]) {
        '.', '-', '+' => true,
        else => false,
    };
}

pub const CargoLock = struct {
    decoded: std.heap.ArenaAllocator.State = .init,
    packages: std.ArrayListUnmanaged(LockPackage) = .empty,

    pub fn deinit(self: *CargoLock, gpa: Allocator) void {
        self.decoded.promote(gpa).deinit();
        for (self.packages.items) |*pkg| pkg.dependencies.deinit(gpa);
        self.packages.deinit(gpa);
        self.* = .{};
    }

    pub fn findPackage(self: *const CargoLock, name: []const u8, version_prefix: ?[]const u8) ?*const LockPackage {
        for (self.packages.items) |*pkg| {
            if (!std.mem.eql(u8, pkg.name, name)) continue;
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
        const key = std.mem.trim(u8, cur.readKey(), " \t");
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
    const gpa = std.testing.allocator;
    var m = try parse(gpa,
        \\[target.'cfg(unix)'.dependencies.libc]
        \\version = "0.2"
        \\[target.'cfg(unix)'.dev-dependencies.fixture]
        \\optional = true
        \\[target.'cfg(unix)'.build-dependencies.cc]
        \\version = "1"
    );
    defer m.deinit(gpa);
    try std.testing.expectEqualStrings("libc", m.dependencies.items[0].name);
    try std.testing.expectEqualStrings("cfg(unix)", m.dependencies.items[0].target.?);
    try std.testing.expectEqualStrings("0.2", m.dependencies.items[0].version.?);
    try std.testing.expect(m.dev_dependencies.items[0].optional);
    try std.testing.expectEqualStrings("cc", m.build_dependencies.items[0].name);
}

test "manifest feature edges and dependency requests" {
    const gpa = std.testing.allocator;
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
    try std.testing.expectEqual(2, m.feature_names.items.len);
    try std.testing.expectEqualStrings("std", m.default_features.items[0]);
    try std.testing.expectEqualStrings("dep:foo", m.featureEnables("std")[0]);
    try std.testing.expectEqualStrings("std", m.findDependency("foo").?.features.items[0]);
    try std.testing.expectEqualStrings("extra", m.findDependency("bar").?.features.items[0]);
}

test "Cargo.lock package versions and multiline dependency edges" {
    const gpa = std.testing.allocator;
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
    try std.testing.expectEqual(2, lock.packages.items.len);
    const pkg = lock.findPackage("foo", "2.").?;
    try std.testing.expectEqualStrings("registry+example", pkg.source.?);
    try std.testing.expectEqualStrings("abc", pkg.checksum.?);
    try std.testing.expectEqualStrings("foo 1.0.2", pkg.dependencies.items[0]);
    try std.testing.expectEqualStrings("bar", pkg.dependencies.items[1]);
    try std.testing.expect(lock.findPackage("foo", "3") == null);
}

test "manifest workspace inheritance, escapes and dependency defaults" {
    const gpa = std.testing.allocator;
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
    try std.testing.expect(m.package.version_workspace);
    try std.testing.expectEqualStrings("1.2", m.workspace_version.?);
    try std.testing.expectEqualStrings("\"\\\n\r\t\x08\x0cé😀", m.package.description.?);
    try std.testing.expectEqualStrings("a/b", m.workspace_exclude.items[0]);
    try std.testing.expectEqualStrings("a\\n", m.workspace_exclude.items[1]);
    for ([_][]const u8{ "foo", "bar", "baz" }) |name| {
        try std.testing.expect(!m.findDependency(name).?.default_features);
    }
    try std.testing.expectError(error.InvalidEscape, parse(gpa, "[package]\nname = \"\\uD800\""));
}

test "lock lookup respects version component boundaries and decoded values" {
    const gpa = std.testing.allocator;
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
    try std.testing.expectEqualStrings("1.20.0", lock.findPackage("a", "1").?.version);
    try std.testing.expectEqualStrings("1.2.9", lock.findPackage("a", "^ 1.2").?.version);
    try std.testing.expect(!matchesVersionPrefix("20.0.0", "2."));
    try std.testing.expect(!matchesVersionPrefix("1.0.20", "1.0.2"));
    try std.testing.expect(matchesVersionPrefix("1.0.2+build", "=1.0.2"));
}
