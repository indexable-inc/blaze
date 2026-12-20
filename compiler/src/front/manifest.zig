//! Zero-dependency `Cargo.toml` package, workspace, target, and dependency parser.
//!
//! Zero-copy slices referencing the input TOML buffer wherever possible.

const std = @import("std");
const Allocator = std.mem.Allocator;

pub const Dependency = struct {
    name: []const u8,
    version: ?[]const u8 = null,
    path: ?[]const u8 = null,
    package: ?[]const u8 = null,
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
    edition_workspace: bool = false,
    rust_version: ?[]const u8 = null,
    rust_version_workspace: bool = false,
    build: ?[]const u8 = null,
    license: ?[]const u8 = null,
    description: ?[]const u8 = null,
};

pub const Manifest = struct {
    package: PackageInfo = .{},
    lib_path: ?[]const u8 = null,
    lib_name: ?[]const u8 = null,
    has_workspace: bool = false,
    workspace_dependencies: std.ArrayListUnmanaged(Dependency) = .empty,
    workspace_edition: ?[]const u8 = null,
    workspace_rust_version: ?[]const u8 = null,
    workspace_members: std.ArrayListUnmanaged([]const u8) = .empty,
    bins: std.ArrayListUnmanaged(TargetEntry) = .empty,
    tests: std.ArrayListUnmanaged(TargetEntry) = .empty,
    dependencies: std.ArrayListUnmanaged(Dependency) = .empty,
    dev_dependencies: std.ArrayListUnmanaged(Dependency) = .empty,
    build_dependencies: std.ArrayListUnmanaged(Dependency) = .empty,

    pub fn deinit(self: *Manifest, gpa: Allocator) void {
        self.workspace_members.deinit(gpa);
        self.workspace_dependencies.deinit(gpa);
        self.bins.deinit(gpa);
        self.tests.deinit(gpa);
        self.dependencies.deinit(gpa);
        self.dev_dependencies.deinit(gpa);
        self.build_dependencies.deinit(gpa);
        self.* = .{};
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
    other,
};

const DepBucket = enum { normal, dev, build, workspace };

pub fn parse(gpa: Allocator, src: []const u8) Allocator.Error!Manifest {
    var m = Manifest{};
    errdefer m.deinit(gpa);

    var cur = TomlCursor{ .src = src, .pos = 0 };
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

            if (is_array_table) {
                if (std.mem.eql(u8, header, "bin")) {
                    section = .bin;
                    try m.bins.append(gpa, .{});
                } else if (std.mem.eql(u8, header, "test")) {
                    section = .test_target;
                    try m.tests.append(gpa, .{});
                } else {
                    section = .other;
                }
            } else if (std.mem.eql(u8, header, "package")) {
                section = .package;
            } else if (std.mem.eql(u8, header, "lib")) {
                section = .lib;
            } else if (std.mem.eql(u8, header, "workspace")) {
                section = .workspace;
                m.has_workspace = true;
            } else if (std.mem.eql(u8, header, "workspace.dependencies")) {
                section = .workspace_dependencies;
                m.has_workspace = true;
            } else if (std.mem.startsWith(u8, header, "workspace.dependencies.")) {
                const dep_name = trimQuotes(header["workspace.dependencies.".len..]);
                m.has_workspace = true;
                section = .dep_subtable;
                active_dep_bucket = .workspace;
                active_dep_index = m.workspace_dependencies.items.len;
                try m.workspace_dependencies.append(gpa, .{ .name = dep_name });
            } else if (std.mem.eql(u8, header, "workspace.package")) {
                m.has_workspace = true;
                section = .workspace_package;
            } else if (std.mem.eql(u8, header, "dependencies")) {
                section = .dependencies;
            } else if (std.mem.eql(u8, header, "dev-dependencies")) {
                section = .dev_dependencies;
            } else if (std.mem.eql(u8, header, "build-dependencies")) {
                section = .build_dependencies;
            } else if (std.mem.startsWith(u8, header, "dependencies.")) {
                const dep_name = trimQuotes(header["dependencies.".len..]);
                section = .dep_subtable;
                active_dep_bucket = .normal;
                active_dep_index = m.dependencies.items.len;
                try m.dependencies.append(gpa, .{ .name = dep_name });
            } else if (std.mem.startsWith(u8, header, "dev-dependencies.")) {
                const dep_name = trimQuotes(header["dev-dependencies.".len..]);
                section = .dep_subtable;
                active_dep_bucket = .dev;
                active_dep_index = m.dev_dependencies.items.len;
                try m.dev_dependencies.append(gpa, .{ .name = dep_name });
            } else if (std.mem.startsWith(u8, header, "build-dependencies.")) {
                const dep_name = trimQuotes(header["build-dependencies.".len..]);
                section = .dep_subtable;
                active_dep_bucket = .build;
                active_dep_index = m.build_dependencies.items.len;
                try m.build_dependencies.append(gpa, .{ .name = dep_name });
            } else if (std.mem.startsWith(u8, header, "target.")) {
                if (std.mem.endsWith(u8, header, ".dependencies") and header.len > "target.".len + ".dependencies".len) {
                    section = .target_dependencies;
                    active_target_cfg = trimQuotes(header["target.".len .. header.len - ".dependencies".len]);
                } else if (std.mem.endsWith(u8, header, ".dev-dependencies") and header.len > "target.".len + ".dev-dependencies".len) {
                    section = .target_dev_dependencies;
                    active_target_cfg = trimQuotes(header["target.".len .. header.len - ".dev-dependencies".len]);
                } else if (std.mem.endsWith(u8, header, ".build-dependencies") and header.len > "target.".len + ".build-dependencies".len) {
                    section = .target_build_dependencies;
                    active_target_cfg = trimQuotes(header["target.".len .. header.len - ".build-dependencies".len]);
                } else {
                    section = .other;
                }
            } else {
                section = .other;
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
            .package => {
                if (std.mem.eql(u8, key, "name")) {
                    m.package.name = cur.readStringValue();
                } else if (std.mem.eql(u8, key, "version")) {
                    m.package.version = cur.readStringValue();
                } else if (std.mem.eql(u8, key, "edition")) {
                    m.package.edition = cur.readStringValue();
                } else if (std.mem.eql(u8, key, "edition.workspace")) {
                    m.package.edition_workspace = cur.readBoolValue();
                } else if (std.mem.eql(u8, key, "rust-version")) {
                    m.package.rust_version = cur.readStringValue();
                } else if (std.mem.eql(u8, key, "rust-version.workspace")) {
                    m.package.rust_version_workspace = cur.readBoolValue();
                } else if (std.mem.eql(u8, key, "build")) {
                    m.package.build = cur.readStringValue();
                } else if (std.mem.eql(u8, key, "license")) {
                    m.package.license = cur.readStringValue();
                } else if (std.mem.eql(u8, key, "description")) {
                    m.package.description = cur.readStringValue();
                } else {
                    cur.skipValue();
                }
            },
            .lib => {
                if (std.mem.eql(u8, key, "name")) {
                    m.lib_name = cur.readStringValue();
                } else if (std.mem.eql(u8, key, "path")) {
                    m.lib_path = cur.readStringValue();
                } else {
                    cur.skipValue();
                }
            },
            .workspace => {
                if (std.mem.eql(u8, key, "members")) {
                    try cur.readStringArray(gpa, &m.workspace_members);
                } else {
                    cur.skipValue();
                }
            },
            .workspace_package => {
                if (std.mem.eql(u8, key, "edition")) {
                    m.workspace_edition = cur.readStringValue();
                } else if (std.mem.eql(u8, key, "rust-version")) {
                    m.workspace_rust_version = cur.readStringValue();
                } else {
                    cur.skipValue();
                }
            },
            .bin => {
                const entry = &m.bins.items[m.bins.items.len - 1];
                if (std.mem.eql(u8, key, "name")) {
                    entry.name = cur.readStringValue();
                } else if (std.mem.eql(u8, key, "path")) {
                    entry.path = cur.readStringValue();
                } else {
                    cur.skipValue();
                }
            },
            .test_target => {
                const entry = &m.tests.items[m.tests.items.len - 1];
                if (std.mem.eql(u8, key, "name")) {
                    entry.name = cur.readStringValue();
                } else if (std.mem.eql(u8, key, "path")) {
                    entry.path = cur.readStringValue();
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
                    applyDepField(dep_ptr, parts.tail, &cur);
                } else {
                    var dep = Dependency{
                        .name = trimQuotes(key),
                        .target = active_target_cfg,
                    };
                    if (cur.peek() == '{') {
                        cur.parseInlineDepTable(&dep);
                    } else if (cur.peek() == '"' or cur.peek() == '\'') {
                        dep.version = cur.readStringValue();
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
                    applyDepField(dep_ptr, key, &cur);
                } else {
                    cur.skipValue();
                }
            },
            else => cur.skipValue(),
        }
    }

    return m;
}

fn applyDepField(dep: *Dependency, key: []const u8, cur: *TomlCursor) void {
    if (std.mem.eql(u8, key, "version")) {
        dep.version = cur.readStringValue();
    } else if (std.mem.eql(u8, key, "path")) {
        dep.path = cur.readStringValue();
    } else if (std.mem.eql(u8, key, "package")) {
        dep.package = cur.readStringValue();
    } else if (std.mem.eql(u8, key, "optional")) {
        dep.optional = cur.readBoolValue();
    } else if (std.mem.eql(u8, key, "workspace")) {
        dep.workspace = cur.readBoolValue();
    } else if (std.mem.eql(u8, key, "default-features")) {
        dep.default_features = cur.readBoolValue();
    } else {
        cur.skipValue();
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

    fn readStringValue(self: *TomlCursor) []const u8 {
        if (self.startsWith("\"\"\"")) {
            self.pos += 3;
            if (self.peek() == '\r') self.pos += 1;
            if (self.peek() == '\n') self.pos += 1;
            const start = self.pos;
            while (!self.eof() and !self.startsWith("\"\"\"")) : (self.pos += 1) {}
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
        const s = self.readStringValue();
        return std.mem.eql(u8, s, "true");
    }

    fn readStringArray(self: *TomlCursor, gpa: Allocator, out: *std.ArrayListUnmanaged([]const u8)) Allocator.Error!void {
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
            const item = self.readStringValue();
            if (item.len > 0) try out.append(gpa, item);
            if (self.pos == before) self.pos += 1;
        }
    }

    fn parseInlineDepTable(self: *TomlCursor, dep: *Dependency) void {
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
                applyDepField(dep, k, self);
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
            _ = self.readStringValue();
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
                    _ = self.readStringValue();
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
