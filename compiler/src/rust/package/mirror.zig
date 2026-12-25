//! A mirror of crates.io. The project may name one, and only who runs Blaze can give it an address and a token.
const std = @import("std");
const toml = @import("toml.zig");
const A = std.mem.Allocator;
const S = []const u8;
const fmt = std.fmt.allocPrint;
const mem = std.mem;
const Mirror = @This();

name: S,
base: S,
token: ?S = null,
dl: ?S = null,

fn source(tables: []const toml.Table, name: S) ?toml.Table {
    for (tables) |t| {
        if (t.path.len == 2 and mem.eql(u8, t.path[0], "source") and mem.eql(u8, t.path[1], name)) return t;
    }
    return null;
}

/// The mirror to use, or null for crates.io itself: a project alone cannot send its reader elsewhere, and its build
/// goes on. `note` says why when something is fetched. A folder of sources says the same as crates.io, so it needs no
/// word.
pub fn parse(a: A, bytes: S, online: bool, lookup: anytype, note: *S) !?Mirror {
    if (mem.indexOf(u8, bytes, "replace-with") == null) return null;
    const tables = try toml.parse(a, bytes);
    const original = source(tables, "crates-io") orelse return null;
    const name = original.get("replace-with") orelse return null;
    @import("fetch.zig").validate(name) catch return null;
    const replacement = source(tables, name) orelse return null;
    const registry = replacement.get("registry") orelse return null;
    if (replacement.field("replace-with") != null or
        !mem.startsWith(u8, registry, "sparse+https://") or
        !mem.endsWith(u8, registry, "/"))
    {
        if (online) {
            note.* = try fmt(
                a,
                "The mirror {s} is not used: only a sparse+https:// address that ends in / is. Fetching from crates.io.\n",
                .{name},
            );
        }
        return null;
    }
    const key = try std.ascii.allocUpperString(a, name);
    mem.replaceScalar(u8, key, '-', '_');
    const binding = try std.fmt.allocPrintSentinel(a, "CARGO_REGISTRIES_{s}_INDEX", .{key}, 0);
    if (!mem.eql(u8, lookup(binding) orelse "", registry)) {
        if (online) {
            note.* = try fmt(
                a,
                "The mirror {s} is not used: the project names it, and you have not. If you trust it, set {s} to its address in .cargo/config.toml. Fetching from crates.io.\n",
                .{ name, binding },
            );
        }
        return null;
    }
    const base = registry["sparse+".len..];
    const uri = try std.Uri.parse(base);
    if (uri.host == null or uri.user != null or uri.password != null) return error.InvalidMirror;
    try validatePath(base);
    const token = if (online)
        lookup(try std.fmt.allocPrintSentinel(a, "CARGO_REGISTRIES_{s}_TOKEN", .{key}, 0))
    else
        null;
    if (token) |value| {
        if (value.len == 0 or value.len > 8192) return error.InvalidRegistryToken;
        for (value) |c| if (c < ' ' or c >= 127) return error.InvalidRegistryToken;
    }
    return .{ .name = name, .base = base, .token = token };
}

fn validatePath(uri: S) !void {
    for (uri) |c| {
        if (!std.ascii.isAlphanumeric(c) and mem.indexOfScalar(u8, ":/._-+", c) == null) return error.InvalidMirror;
    }
    var parts = mem.splitScalar(u8, uri, '/');
    while (parts.next()) |part| {
        if (mem.eql(u8, part, ".") or mem.eql(u8, part, "..")) return error.InvalidMirror;
    }
}

pub fn authorize(m: Mirror, uri: S) !void {
    if (!mem.startsWith(u8, uri, m.base)) return error.OutsideMirror;
    try validatePath(uri);
}

pub fn archive(m: Mirror, a: A, name: S, version: S, checksum: S) !S {
    const dl = m.dl orelse return error.MissingMirrorDownload;
    const url = if (mem.indexOfScalar(u8, dl, '{') == null)
        try fmt(a, "{s}/{s}/{s}/download", .{ mem.trimEnd(u8, dl, "/"), name, version })
    else blk: {
        var expanded = dl;
        for ([_][2]S{ .{ "{crate}", name }, .{ "{version}", version }, .{ "{sha256-checksum}", checksum } }) |pair| {
            expanded = try mem.replaceOwned(u8, a, expanded, pair[0], pair[1]);
        }
        break :blk expanded;
    };
    try m.authorize(url);
    return url;
}
