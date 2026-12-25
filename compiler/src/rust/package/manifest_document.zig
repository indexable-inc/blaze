//! Decode Cargo tables into the manifest model.
const std = @import("std");
const Allocator = std.mem.Allocator;
const model = @import("manifest.zig");
const Manifest = model.Manifest;
const Dependency = model.Dependency;
const TomlCursor = @import("manifest_toml.zig").TomlCursor;
const ParseError = @import("manifest_toml.zig").ParseError;
const StaticStringMap = std.StaticStringMap;
const mem = std.mem;

const path_key = "path";
const blanks = " \t";

const List = std.ArrayListUnmanaged(Dependency);
// An entry pointer lives only until the next header. Its list cannot grow
// while we are setting fields on that entry.
const Section = union(enum) {
    other,
    call_metadata,
    package,
    features,
    lib,
    workspace,
    workspace_package,
    patches,
    patch_subtable: *model.PatchSpec,
    target: *model.TargetEntry,
    dep_subtable: *Dependency,
    dependencies: struct { bucket: Bucket, target: ?[]const u8 = null },
};

fn beginSection(gpa: Allocator, m: *Manifest, header: []const u8, array: bool) Allocator.Error!Section {
    if (array) {
        const list = if (mem.eql(u8, header, "bin"))
            &m.bins
        else if (mem.eql(u8, header, "example"))
            &m.examples
        else if (mem.eql(u8, header, "test"))
            &m.tests
        else
            return .other;
        const entry = try list.addOne(gpa);
        entry.* = .{};
        return .{ .target = entry };
    }
    if (patchHeader(header)) |name| {
        if (name.len == 0) return .patches;
        const patch = try m.patches.addOne(gpa);
        patch.* = .{ .name = name };
        return .{ .patch_subtable = patch };
    }
    if (mem.eql(u8, header, "package.metadata.blaze")) return .call_metadata;
    if (table_headers.get(header)) |table| {
        if (table == .workspace or table == .workspace_package or table == .workspace_dependencies) {
            m.has_workspace = true;
        }
        return switch (table) {
            .workspace => .workspace,
            .workspace_package => .workspace_package,
            .workspace_dependencies => .{ .dependencies = .{ .bucket = .workspace } },
            .package => .package,
            .features => .features,
            .lib => .lib,
        };
    }
    if (mem.startsWith(u8, header, "workspace.dependencies.")) {
        m.has_workspace = true;
        return beginDependency(gpa, &m.workspace_dependencies, header["workspace.dependencies.".len..], null);
    }
    var target: ?[]const u8 = null;
    const dep_header = if (mem.startsWith(u8, header, "target.")) blk: {
        const parts = splitDottedKey(header["target.".len..]) orelse return .other;
        target = trimQuotes(parts.head);
        break :blk parts.tail;
    } else header;
    const sub = splitDottedKey(dep_header);
    const kind = if (sub) |parts| parts.head else dep_header;
    const bucket = buckets.get(kind) orelse return .other;
    if (sub) |parts| return beginDependency(gpa, bucket.list(m), parts.tail, target);
    return .{ .dependencies = .{ .bucket = bucket, .target = target } };
}

fn beginDependency(gpa: Allocator, list: *List, name: []const u8, target: ?[]const u8) Allocator.Error!Section {
    const dep = try list.addOne(gpa);
    dep.* = .{ .name = trimQuotes(name), .target = target };
    return .{ .dep_subtable = dep };
}

fn patchHeader(header: []const u8) ?[]const u8 {
    const patch = splitDottedKey(header) orelse return null;
    if (!mem.eql(u8, patch.head, "patch")) return null;
    const sub = splitDottedKey(patch.tail);
    const registry = trimQuotes(if (sub) |pair| pair.head else patch.tail);
    if (!mem.eql(u8, registry, "crates-io") and
        !mem.eql(u8, registry, "https://github.com/rust-lang/crates.io-index")) return null;
    return if (sub) |pair| trimQuotes(pair.tail) else "";
}

const table_headers = StaticStringMap(enum {
    package,
    features,
    lib,
    workspace,
    workspace_dependencies,
    workspace_package,
}).initComptime(.{
    .{ "package", .package },
    .{ "features", .features },
    .{ "lib", .lib },
    .{ "workspace", .workspace },
    .{ "workspace.dependencies", .workspace_dependencies },
    .{ "workspace.package", .workspace_package },
});

const package_text = StaticStringMap(model.PackageInfo.Inherited).initComptime(.{
    .{ "version", .version },
    .{ "edition", .edition },
    .{ "rust-version", .rust_version },
    .{ "authors", .authors },
    .{ "description", .description },
    .{ "homepage", .homepage },
    .{ "repository", .repository },
    .{ "license", .license },
    .{ "license-file", .license_file },
});

fn readPackageText(
    cur: *TomlCursor,
    gpa: Allocator,
    m: *Manifest,
    package: *model.PackageInfo,
    field: model.PackageInfo.Inherited,
) ParseError!void {
    // `field = { workspace = true }`
    if (cur.peek() == '{') {
        var table = Dependency{ .name = "" };
        defer table.features.deinit(gpa);
        try parseInlineDepTable(cur, gpa, &table);
        if (table.workspace) package.inherits.insert(field);
        return;
    }
    const value = if (field == .authors) blk: {
        var authors: std.ArrayListUnmanaged([]const u8) = .empty;
        defer authors.deinit(gpa);
        try cur.readStringArray(gpa, &authors);
        var arena = m.decoded.promote(gpa);
        defer m.decoded = arena.state;
        break :blk try mem.join(arena.allocator(), ":", authors.items);
    } else try cur.readStringValue(gpa);
    switch (field) {
        inline else => |f| @field(package, @tagName(f)) = value,
    }
}

const dependency_keys = StaticStringMap(enum {
    features,
    version,
    path,
    package,
    optional,
    workspace,
    default_features,
}).initComptime(.{
    .{ "features", .features },
    .{ "version", .version },
    .{ path_key, .path },
    .{ "package", .package },
    .{ "optional", .optional },
    .{ "workspace", .workspace },
    .{ "default-features", .default_features },
    .{ "default_features", .default_features },
});

pub fn parseDocument(gpa: Allocator, src: []const u8) ParseError!Manifest {
    var m = Manifest{};
    errdefer m.deinit(gpa);

    var cur = TomlCursor{ .decoded = &m.decoded, .src = src, .pos = 0 };
    var section: Section = .other;
    var indexes: [@typeInfo(Bucket).@"enum".field_names.len]DepIndex = @splat(.{});
    defer for (&indexes) |*index| index.entries.deinit(gpa);

    while (true) {
        cur.skipWsAndComments();
        if (cur.eof()) break;

        if (cur.peek() == '[') {
            const close: []const u8 = if (cur.peekAt(1) == '[') "]]" else "]";
            cur.pos += close.len;
            const header = mem.trim(u8, cur.readUntil(close), " \t\r\n");
            if (cur.startsWith(close)) cur.pos += close.len;
            section = try beginSection(gpa, &m, header, close.len == 2);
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

        const key = mem.trim(u8, key_raw, blanks);

        switch (section) {
            .call_metadata => {
                if (mem.eql(u8, key, "call-grant")) {
                    m.call_grant = try cur.readStringValue(gpa);
                } else if (mem.eql(u8, key, "call-context")) {
                    m.call_context = try cur.readStringValue(gpa);
                } else cur.skipValue();
            },
            .patches => {
                if (cur.peek() == '{') {
                    var dep = Dependency{ .name = trimQuotes(key) };
                    defer dep.features.deinit(gpa);
                    try parseInlineDepTable(&cur, gpa, &dep);
                    try m.patches.append(gpa, .{ .name = dep.name, .package = dep.package, .path = dep.path });
                } else cur.skipValue();
            },
            .patch_subtable => |patch| {
                if (mem.eql(u8, key, "package")) {
                    patch.package = try cur.readStringValue(gpa);
                } else if (mem.eql(u8, key, path_key)) {
                    patch.path = try cur.readStringValue(gpa);
                } else cur.skipValue();
            },
            .features => {
                const name = trimQuotes(key);
                try m.feature_names.append(gpa, name);
                const values = try m.feature_values.addOne(gpa);
                values.* = .empty;
                try cur.readStringArray(gpa, if (mem.eql(u8, name, "default")) &m.default_features else values);
            },
            .package => {
                const inherited = ".workspace";
                if (mem.endsWith(u8, key, inherited)) {
                    const on = cur.readBoolValue();
                    if (package_text.get(key[0 .. key.len - inherited.len])) |field| {
                        if (on) m.package.inherits.insert(field);
                    }
                } else if (package_text.get(key)) |field| {
                    try readPackageText(&cur, gpa, &m, &m.package, field);
                } else if (mem.eql(u8, key, "name")) {
                    m.package.name = try cur.readStringValue(gpa);
                } else if (mem.eql(u8, key, "autoexamples")) {
                    m.package.autoexamples = cur.readBoolValue();
                } else if (mem.eql(u8, key, "build")) {
                    if (cur.peek() == '"' or cur.peek() == '\'') {
                        m.package.build = try cur.readStringValue(gpa);
                    } else if (!cur.readBoolValue()) m.package.build = "";
                } else {
                    cur.skipValue();
                }
            },
            .lib => {
                if (mem.eql(u8, key, "name")) {
                    m.lib_name = try cur.readStringValue(gpa);
                } else if (mem.eql(u8, key, path_key)) {
                    m.lib_path = try cur.readStringValue(gpa);
                } else {
                    cur.skipValue();
                }
            },
            .workspace => {
                if (mem.eql(u8, key, "members")) {
                    try cur.readStringArray(gpa, &m.workspace_members);
                } else if (mem.eql(u8, key, "default-members")) {
                    if (m.workspace_defaults == null) m.workspace_defaults = .empty;
                    try cur.readStringArray(gpa, &m.workspace_defaults.?);
                } else if (mem.eql(u8, key, "exclude")) {
                    try cur.readStringArray(gpa, &m.workspace_exclude);
                } else {
                    cur.skipValue();
                }
            },
            .workspace_package => {
                if (package_text.get(key)) |field| {
                    try readPackageText(&cur, gpa, &m, &m.workspace_package, field);
                } else {
                    cur.skipValue();
                }
            },
            .target => |entry| {
                if (mem.eql(u8, key, "name")) {
                    entry.name = try cur.readStringValue(gpa);
                } else if (mem.eql(u8, key, path_key)) {
                    entry.path = try cur.readStringValue(gpa);
                } else {
                    cur.skipValue();
                }
            },
            .dependencies => |deps| {
                const list = deps.bucket.list(&m);
                if (splitDottedKey(key)) |parts| {
                    const dep_ptr = try indexes[@backingInt(deps.bucket)].findOrCreate(gpa, list, .{
                        .name = trimQuotes(parts.head),
                        .target = deps.target,
                    });
                    try applyDepField(gpa, dep_ptr, parts.tail, &cur);
                } else {
                    var dep = Dependency{
                        .name = trimQuotes(key),
                        .target = deps.target,
                    };
                    errdefer dep.features.deinit(gpa);
                    if (cur.peek() == '{') {
                        try parseInlineDepTable(&cur, gpa, &dep);
                    } else if (cur.peek() == '"' or cur.peek() == '\'') {
                        dep.version = try cur.readStringValue(gpa);
                    } else {
                        cur.skipValue();
                    }
                    try list.append(gpa, dep);
                }
            },
            .dep_subtable => |dep| try applyDepField(gpa, dep, key, &cur),
            .other => cur.skipValue(),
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
    var out = mem.trim(u8, s, blanks);
    if (out.len >= 2 and
        ((out[0] == '"' and out[out.len - 1] == '"') or (out[0] == '\'' and out[out.len - 1] == '\'')))
    {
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
            const head = mem.trim(u8, key[0..i], blanks);
            const tail = mem.trim(u8, key[i + 1 ..], blanks);
            if (head.len > 0 and tail.len > 0) return .{ .head = head, .tail = tail };
        }
    }
    return null;
}

const Bucket = enum {
    normal,
    dev,
    build,
    workspace,

    fn list(self: Bucket, m: *Manifest) *List {
        return switch (self) {
            .normal => &m.dependencies,
            .dev => &m.dev_dependencies,
            .build => &m.build_dependencies,
            .workspace => &m.workspace_dependencies,
        };
    }
};

const buckets = StaticStringMap(Bucket).initComptime(.{
    .{ "dependencies", .normal },
    .{ "dev-dependencies", .dev },
    .{ "build-dependencies", .build },
});

// Only dotted keys need an index. Catch up with inline and subtable entries
// once per list, retaining the first match even for duplicate declarations.
const DepIndex = struct {
    const Key = struct { name: []const u8, target: ?[]const u8 };
    const Context = struct {
        pub fn hash(_: Context, key: Key) u64 {
            const seed = if (key.target) |t| std.hash.Wyhash.hash(0, t) else 0;
            return std.hash.Wyhash.hash(seed, key.name);
        }

        pub fn eql(_: Context, a: Key, b: Key) bool {
            if (!mem.eql(u8, a.name, b.name)) return false;
            if (a.target) |t| return mem.eql(u8, t, b.target orelse return false);
            return b.target == null;
        }
    };
    entries: std.HashMapUnmanaged(Key, usize, Context, 80) = .empty,
    indexed: usize = 0,

    fn findOrCreate(self: *DepIndex, gpa: Allocator, list: *List, key: Key) Allocator.Error!*Dependency {
        for (list.items[self.indexed..], self.indexed..) |dep, i| {
            const slot = try self.entries.getOrPut(gpa, .{ .name = dep.name, .target = dep.target });
            if (!slot.found_existing) slot.value_ptr.* = i;
        }
        self.indexed = list.items.len;
        const slot = try self.entries.getOrPut(gpa, key);
        if (!slot.found_existing) {
            slot.value_ptr.* = list.items.len;
            try list.append(gpa, .{ .name = key.name, .target = key.target });
            self.indexed += 1;
        }
        return &list.items[slot.value_ptr.*];
    }
};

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
        const k = mem.trim(u8, self.readInlineKey(), blanks);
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
