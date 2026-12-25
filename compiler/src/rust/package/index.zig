//! Borrow index bytes. Only selected versions pay to decode dependency lists.
const std = @import("std");
const m = @import("model.zig");
const semver = @import("semver.zig");
const A = std.mem.Allocator;
const S = m.S;
const mem = std.mem;

const Header = struct {
    vers: S,
    yanked: bool,
    rust_version: ?S = null,
    pubtime: ?S = null,
};

// The compact crates.io encoding puts the mandatory fields at opposite ends.
// Other orderings and escaped strings take the general JSON path.
fn takeSuffix(line: *S, comptime suffix: S) bool {
    if (!mem.endsWith(u8, line.*, suffix)) return false;
    line.* = line.*[0 .. line.len - suffix.len];
    return true;
}

fn lastString(line: *S, comptime key: S) ?S {
    if (!mem.endsWith(u8, line.*, "\"")) return null;
    const prefix = ",\"" ++ key ++ "\":\"";
    const rest = line.*[0 .. line.len - 1];
    const start = mem.lastIndexOfScalar(u8, rest, '"') orelse return null;
    if (!mem.endsWith(u8, line.*[0 .. start + 1], prefix)) return null;
    const value = rest[start + 1 ..];
    if (mem.indexOfScalar(u8, value, '\\') != null) return null;
    line.* = line.*[0 .. start + 1 - prefix.len];
    return value;
}

fn compact(line: S) ?Header {
    const prefix = "{\"name\":\"";
    const field = "\",\"vers\":\"";
    if (!mem.startsWith(u8, line, prefix)) return null;
    const at = mem.indexOfScalarPos(u8, line, prefix.len, '"') orelse return null;
    if (!mem.startsWith(u8, line[at..], field)) return null;
    const start = at + field.len;
    const end = mem.indexOfScalarPos(u8, line, start, '"') orelse return null;
    const vers = line[start..end];
    if (mem.indexOfScalar(u8, vers, '\\') != null) return null;
    var tail = line[end..];
    if (!takeSuffix(&tail, "}")) return null;
    _ = takeSuffix(&tail, ",\"v\":2");
    const pubtime = lastString(&tail, "pubtime");
    const rust = lastString(&tail, "rust_version");
    _ = lastString(&tail, "links");
    const yanked = takeSuffix(&tail, ",\"yanked\":true");
    if (!yanked and !takeSuffix(&tail, ",\"yanked\":false")) return null;
    return .{ .vers = vers, .yanked = yanked, .rust_version = rust, .pubtime = pubtime };
}

const Dependency = struct {
    name: S,
    req: S,
    package: ?S = null,
    features: []const S,
    optional: bool,
    default_features: bool,
    target: ?S = null,
    kind: ?S = null,
    registry: ?S = null,
    artifact: ?[]const S = null,

    fn decode(d: Dependency) !m.Dep {
        if (d.registry != null) return error.AlternateRegistry;
        if (d.artifact != null) return error.ArtifactDependency;
        return .{
            .name = d.name,
            .package = d.package orelse d.name,
            .renamed = d.package != null,
            .req = d.req,
            .features = d.features,
            .optional = d.optional,
            .default_features = d.default_features,
            .target = d.target,
            .kind = std.meta.stringToEnum(@FieldType(m.Dep, "kind"), d.kind orelse "normal") orelse
                return error.UnknownDependencyKind,
        };
    }
};

const Features = std.json.ArrayHashMap([]const S);
const Entry = struct {
    name: S,
    vers: S,
    deps: []const Dependency,
    features: Features,
    features2: Features = .{},
    yanked: bool,
    links: ?S = null,
    rust_version: ?S = null,
    pubtime: ?S = null,
    v: u32 = 1,
};

fn same(a: ?S, b: ?S) bool {
    return if (a) |x| mem.eql(u8, x, b orelse return false) else b == null;
}

pub const Record = struct {
    version: semver.Version,
    text: S,
    yanked: bool,
    line: S,
    pubtime: ?S = null,
    rust_version: ?S = null,

    fn higher(_: void, a: Record, b: Record) bool {
        return a.version.order(b.version) == .gt;
    }

    /// Of the archive. A quote inside a string is escaped, so only the key itself matches.
    pub fn checksum(self: Record) !?[32]u8 {
        const key = "\"cksum\":\"";
        const at = (mem.find(u8, self.line, key) orelse return null) + key.len;
        const end = mem.findScalarPos(u8, self.line, at, '"') orelse return error.InvalidRegistryChecksum;
        var out: [32]u8 = undefined;
        if (end - at != 64) return error.InvalidRegistryChecksum;
        _ = std.fmt.hexToBytes(&out, self.line[at..end]) catch return error.InvalidRegistryChecksum;
        return out;
    }

    pub fn package(self: Record, a: A) !m.Package {
        const entry = try std.json.parseFromSliceLeaky(Entry, a, self.line, .{ .ignore_unknown_fields = true });
        if (entry.v != 1 and entry.v != 2) return error.IndexSchemaVersion;
        if (!mem.eql(u8, self.text, entry.vers) or
            self.yanked != entry.yanked or
            !same(self.pubtime, entry.pubtime) or
            !same(self.rust_version, entry.rust_version))
        {
            return error.IndexHeaderMismatch;
        }
        const deps = try a.alloc(m.Dep, entry.deps.len);
        for (entry.deps, deps) |d, *out| out.* = try d.decode();
        const first = entry.features.map;
        const second = entry.features2.map;
        const features = try a.alloc(m.Feature, try std.math.add(usize, first.count(), second.count()));
        var n: usize = 0;
        for (first.keys(), first.values()) |name, values| {
            features[n] = .{
                .name = name,
                .values = if (second.get(name)) |more| try mem.concat(a, S, &.{ values, more }) else values,
            };
            n += 1;
        }
        for (second.keys(), second.values()) |name, values| {
            if (first.contains(name)) continue;
            features[n] = .{ .name = name, .values = values };
            n += 1;
        }
        return .{
            .name = entry.name,
            .version = entry.vers,
            .deps = deps,
            .features = features[0..n],
            .links = entry.links,
            .rust_version = entry.rust_version,
        };
    }
};

pub fn parse(a: A, src: S) ![]const Record {
    if (src.len == 0) return error.EmptyIndex;
    const count = @import("../../accel/sme.zig").count(src, '\n') + @as(
        usize,
        @intFromBool(!mem.endsWith(u8, src, "\n")),
    );
    const records = try a.alloc(Record, count);
    var lines = mem.splitScalar(u8, src, '\n');
    for (records) |*r| {
        const line = mem.trimEnd(u8, lines.next() orelse return error.TruncatedIndex, "\r");
        const h = compact(line) orelse
            try std.json.parseFromSliceLeaky(Header, a, line, .{ .ignore_unknown_fields = true });
        r.* = .{
            .version = try semver.Version.parse(h.vers),
            .text = h.vers,
            .yanked = h.yanked,
            .line = line,
            .pubtime = h.pubtime,
            .rust_version = h.rust_version,
        };
    }
    mem.sortUnstable(Record, records, {}, Record.higher);
    return records;
}

test "rust.package sparse index sorts versions and decodes schema extensions only on demand" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rows = try parse(a,
        \\{"name":"demo","vers":"1.2.0","deps":[],"features":{},"yanked":true}
        \\{"yanked": false, "vers":"1.11.0", "v":3}
        \\{"name":"demo","vers":"1.10.0","deps":[{"name":"a","package":"part","req":"^1","features":[],"default_features":false,"optional":true,"kind":"build","target":"cfg(target_os = \"x\")"}],"features":{"all":["b"]},"features2":{"all":["dep:a"],"other":["a?/b"]},"yanked":false,"links":"x","rust_version":"1.67","pubtime":"2025-01-01T00:00:00Z","v":2}
    );
    try t.expectEqual(3, rows.len);
    try t.expect(rows[2].yanked);
    try t.expectEqualStrings("1.11.0", rows[0].text);
    try t.expectEqualStrings("1.67", rows[1].rust_version.?);
    const p = try rows[1].package(a);
    try t.expectEqualStrings("x", p.links.?);
    try t.expectEqualStrings("part", p.deps[0].package);
    try t.expect(p.deps[0].renamed);
    try t.expectEqualStrings("cfg(target_os = \"x\")", p.deps[0].target.?);
    try t.expect(p.deps[0].kind == .build and !p.deps[0].default_features);
    try t.expectEqual(2, p.features.len);
    try t.expectEqualStrings("dep:a", p.features[0].values[1]);
}

test "rust.package the index gives the checksum of an archive" {
    const t = std.testing;
    const hex = @as([64]u8, @splat('a'));
    for ([_]struct { S, ?anyerror, bool }{
        .{ "{\"cksum\":\"" ++ hex ++ "\"}", null, true },
        .{ "{\"name\":\"\\\"cksum\\\":\\\"\"}", null, false },
        .{ "{\"cksum\":\"ab\"}", error.InvalidRegistryChecksum, false },
    }) |case| {
        const r: Record = .{ .version = undefined, .text = "", .yanked = false, .line = case[0] };
        if (case[1]) |err| {
            try t.expectError(err, r.checksum());
        } else {
            try t.expectEqual(@as(?[32]u8, if (case[2]) @splat(0xaa) else null), try r.checksum());
        }
    }
}
