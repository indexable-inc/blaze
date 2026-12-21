//! What a crate can learn about its own package: `env!` while it compiles, and
//! the environment of its build script and tests. The one list of these names.
const std = @import("std");
const S = []const u8;

const Field = enum { manifest, name, version, authors, description, homepage, repository, license, license_file, rust_version };

/// One value per `Field`, or empty for source outside a package. A plain list,
/// so that `CfgEnv` copies and hashes it like its other lists.
pub const Values = []const S;

/// `package` is a `manifest.PackageInfo`. `manifest_path` must be absolute.
pub fn values(a: std.mem.Allocator, manifest_path: S, package: anytype) !Values {
    const out = try a.alloc(S, @typeInfo(Field).@"enum".field_names.len);
    for (out, 0..) |*value, i| value.* = switch (@as(Field, @fromBackingInt(@intCast(i)))) {
        .manifest => manifest_path,
        inline else => |field| @field(package, @tagName(field)),
    };
    return out;
}

const Key = union(enum) { field: Field, directory, version_part: enum { major, minor, patch, pre } };

pub const keys = std.StaticStringMap(Key).initComptime(.{
    .{ "CARGO_MANIFEST_DIR", Key{ .directory = {} } },
    .{ "CARGO_MANIFEST_PATH", Key{ .field = .manifest } },
    .{ "CARGO_PKG_NAME", Key{ .field = .name } },
    .{ "CARGO_PKG_VERSION", Key{ .field = .version } },
    .{ "CARGO_PKG_VERSION_MAJOR", Key{ .version_part = .major } },
    .{ "CARGO_PKG_VERSION_MINOR", Key{ .version_part = .minor } },
    .{ "CARGO_PKG_VERSION_PATCH", Key{ .version_part = .patch } },
    .{ "CARGO_PKG_VERSION_PRE", Key{ .version_part = .pre } },
    .{ "CARGO_PKG_AUTHORS", Key{ .field = .authors } },
    .{ "CARGO_PKG_DESCRIPTION", Key{ .field = .description } },
    .{ "CARGO_PKG_HOMEPAGE", Key{ .field = .homepage } },
    .{ "CARGO_PKG_REPOSITORY", Key{ .field = .repository } },
    .{ "CARGO_PKG_LICENSE", Key{ .field = .license } },
    .{ "CARGO_PKG_LICENSE_FILE", Key{ .field = .license_file } },
    .{ "CARGO_PKG_RUST_VERSION", Key{ .field = .rust_version } },
});

/// Null outside a package and for names this list does not know. A field the
/// manifest leaves out is the empty string, as in Cargo.
pub fn get(package: Values, name: S) ?S {
    if (package.len == 0) return null;
    return switch (keys.get(name) orelse return null) {
        .field => |field| package[@backingInt(field)],
        .directory => std.fs.path.dirname(package[@backingInt(Field.manifest)]) orelse "",
        .version_part => |part| blk: {
            const full = package[@backingInt(Field.version)];
            const version = full[0 .. std.mem.findScalar(u8, full, '+') orelse full.len];
            const dash = std.mem.findScalar(u8, version, '-');
            if (part == .pre) break :blk if (dash) |i| version[i + 1 ..] else "";
            var parts = std.mem.splitScalar(u8, version[0 .. dash orelse version.len], '.');
            for (0..@backingInt(part)) |_| _ = parts.next();
            break :blk parts.next() orelse "";
        },
    };
}

test "front package variables follow Cargo" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const root = if (@import("builtin").os.tag == .windows) "C:\\w\\app" else "/w/app";
    const path = try std.fs.path.join(arena.allocator(), &.{ root, "Cargo.toml" });
    const package = try values(arena.allocator(), path, @import("manifest.zig").PackageInfo{ .name = "app", .version = "1.20.3-rc.1+build-5", .authors = "A:B" });
    for ([_][2]S{
        .{ "CARGO_MANIFEST_DIR", root },     .{ "CARGO_MANIFEST_PATH", path },
        .{ "CARGO_PKG_NAME", "app" },        .{ "CARGO_PKG_VERSION", "1.20.3-rc.1+build-5" },
        .{ "CARGO_PKG_VERSION_MAJOR", "1" }, .{ "CARGO_PKG_VERSION_MINOR", "20" },
        .{ "CARGO_PKG_VERSION_PATCH", "3" }, .{ "CARGO_PKG_VERSION_PRE", "rc.1" },
        .{ "CARGO_PKG_AUTHORS", "A:B" },     .{ "CARGO_PKG_HOMEPAGE", "" },
    }) |want| try std.testing.expectEqualStrings(want[1], get(package, want[0]).?);
    try std.testing.expect(get(package, "CARGO_PKG_README") == null);
    for (keys.keys()) |key| try std.testing.expect(get(package, key) != null and get(&.{}, key) == null);
}
