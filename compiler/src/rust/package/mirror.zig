//! The workspace may name a mirror. Only the caller can bind its URL and authorize it.
const std = @import("std");
const toml = @import("toml.zig");
const A = std.mem.Allocator;
const S = []const u8;
const fmt = std.fmt.allocPrint;
const Mirror = @This();

name: S,
base: S,
token: ?S = null,
dl: ?S = null,

fn source(tables: []const toml.Table, name: S) ?toml.Table {
    for (tables) |t| {
        if (t.path.len == 2 and std.mem.eql(u8, t.path[0], "source") and std.mem.eql(u8, t.path[1], name)) return t;
    }
    return null;
}

pub fn parse(a: A, bytes: S, online: bool, lookup: anytype, note: *S) !?Mirror {
    if (std.mem.indexOf(u8, bytes, "replace-with") == null) return null;
    const tables = try toml.parse(a, bytes);
    const original = source(tables, "crates-io") orelse return null;
    const field = original.field("replace-with") orelse return null;
    const name = field.value;
    if (!field.quoted) return error.InvalidSourceReplacement;
    try @import("fetch.zig").validate(name);
    const replacement = source(tables, name) orelse return error.MissingSourceReplacement;
    const registry = replacement.get("registry") orelse return error.UnsupportedSourceReplacement;
    if (replacement.field("replace-with") != null or !std.mem.startsWith(u8, registry, "sparse+https://") or !std.mem.endsWith(u8, registry, "/")) return error.UnsupportedSourceReplacement;
    const base = registry["sparse+".len..];
    const uri = try std.Uri.parse(base);
    if (uri.host == null or uri.user != null or uri.password != null) return error.InvalidMirror;
    try validatePath(base);
    const key = try std.ascii.allocUpperString(a, name);
    std.mem.replaceScalar(u8, key, '-', '_');
    const binding = try std.fmt.allocPrintSentinel(a, "CARGO_REGISTRIES_{s}_INDEX", .{key}, 0);
    if (!std.mem.eql(u8, lookup(binding) orelse "", registry)) {
        note.* = try fmt(a, "Mirror {s} needs an independently verified {s} matching its sparse registry URL.\n", .{ name, binding });
        return error.UnapprovedMirror;
    }
    const token = if (online) lookup(try std.fmt.allocPrintSentinel(a, "CARGO_REGISTRIES_{s}_TOKEN", .{key}, 0)) else null;
    if (token) |value| {
        if (value.len == 0 or value.len > 8192) return error.InvalidRegistryToken;
        for (value) |c| if (c < ' ' or c >= 127) return error.InvalidRegistryToken;
    }
    return .{ .name = name, .base = base, .token = token };
}

fn validatePath(uri: S) !void {
    for (uri) |c| if (!std.ascii.isAlphanumeric(c) and std.mem.indexOfScalar(u8, ":/._-+", c) == null) return error.InvalidMirror;
    var parts = std.mem.splitScalar(u8, uri, '/');
    while (parts.next()) |part| {
        if (std.mem.eql(u8, part, ".") or std.mem.eql(u8, part, "..")) return error.InvalidMirror;
    }
}

pub fn authorize(m: Mirror, uri: S) !void {
    if (!std.mem.startsWith(u8, uri, m.base)) return error.OutsideMirror;
    try validatePath(uri);
}

pub fn archive(m: Mirror, a: A, name: S, version: S, checksum: S) !S {
    const dl = m.dl orelse return error.MissingMirrorDownload;
    const url = if (std.mem.indexOfScalar(u8, dl, '{') == null)
        try fmt(a, "{s}/{s}/{s}/download", .{ std.mem.trimEnd(u8, dl, "/"), name, version })
    else blk: {
        var expanded = dl;
        for ([_][2]S{ .{ "{crate}", name }, .{ "{version}", version }, .{ "{sha256-checksum}", checksum } }) |pair| {
            expanded = try std.mem.replaceOwned(u8, a, expanded, pair[0], pair[1]);
        }
        break :blk expanded;
    };
    try m.authorize(url);
    return url;
}
