//! What an item says, without where it stands: its tokens and the names of the items that it uses. Spaces and plain
//! comments count for nothing, doc comments do. A member stands in it as its name, so an item changes only when it is
//! edited.
const std = @import("std");
const ids = @import("../ids.zig");
const outline = @import("outline.zig");
const Hash = std.crypto.hash.sha2.Sha256;
const A = std.mem.Allocator;
const S = []const u8;

/// Half of a SHA-256.
pub const Digest = [16]u8;
pub const Pair = struct { head: Digest, body: Digest };
pub const UsesOf = struct { head: []const S = &.{}, body: []const S = &.{} };

const Two = struct {
    label: ?u32 = null,
    head: Hash = .init(.{}),
    body: Hash = .init(.{}),

    fn add(h: *Hash, kind: u8, text: S) void {
        var len: [5]u8 = undefined;
        len[0] = kind;
        std.mem.writeInt(u32, len[1..], @intCast(text.len), .little);
        h.update(&len);
        h.update(text);
    }

    fn end(h: *Hash, uses: []const S) Digest {
        for (uses) |x| add(h, 'u', x);
        return h.finalResult()[0..16].*;
    }
};

/// Duplicate candidates only. Keep the ordinary digest for invalidation.
pub fn content(o: *const outline.Outline, own: u32, used: UsesOf) ?Pair {
    const x = o.definitions[own];
    if (x.kind == .mod or x.kind == .use or !o.isSource(x.place.buffer)) return null;
    if (x.kind == .@"fn" and x.extent.body == x.extent.end) return null;
    var two: Two = .{ .label = @backingInt(x.extent.name.unwrap() orelse return null) };
    run(o, &two, own, x.place.buffer, x.extent.first, x.extent.end, x.extent.body);
    return .{ .head = Two.end(&two.head, used.head), .body = Two.end(&two.body, used.body) };
}

/// By definition.
pub fn all(a: A, o: *const outline.Outline, uses: []const UsesOf) ![]const Pair {
    const out = try a.alloc(Pair, o.definitions.len);
    // What a module says inside its own file.
    const files = try a.alloc(ids.Buffer, o.definitions.len);
    defer a.free(files);
    const no_file: ids.Buffer = @fromBackingInt(outline.none);
    @memset(files, no_file);
    for (o.files) |f| {
        const base = o.homes[@backingInt(f.buffer)].base;
        if (o.c.sources()[@backingInt(f.buffer)].from == .file and o.definitions[base].place.buffer != f.buffer) {
            files[base] = f.buffer;
        }
    }
    for (o.definitions, out, uses, files, 0..) |x, *to, used, file, i| {
        var two: Two = .{};
        const own: u32 = @intCast(i);
        run(o, &two, own, x.place.buffer, x.extent.first, x.extent.end, x.extent.body);
        if (file != no_file) run(o, &two, own, file, 0, @intCast(o.c.view(file).tokens.tags.len - 1), outline.none);
        to.* = .{ .head = Two.end(&two.head, used.head), .body = Two.end(&two.body, used.body) };
    }
    return out;
}

fn run(o: *const outline.Outline, two: *Two, own: u32, b: ids.Buffer, first: u32, end: u32, body: u32) void {
    const v = o.c.view(b);
    const source = o.isSource(b);
    var i = first;
    while (i < end) : (i += 1) {
        const n = o.owner(b, i);
        if (n != own) {
            // A member of a member is passed with it.
            const x = o.definitions[n];
            // What a module declares is no part of what its users see of the others.
            Two.add(if (i >= body or o.definitions[own].kind == .mod) &two.body else &two.head, 'm', x.id);
            i = x.extent.end - 1;
            continue;
        }
        const h = if (i >= body) &two.body else &two.head;
        const tag = v.tokens.tags[i];
        if (two.label) |label| {
            if (i == label or tag == .doc_outer or tag == .doc_inner) continue;
        }
        switch (tag) {
            .open_none, .close_none, .eof => {},
            .raw_ident => Two.add(h, 'r', v.word(i)),
            .doc_outer, .doc_inner => Two.add(h, 'd', if (source) o.spelling(b, i) else v.word(i)),
            else => Two.add(h, 't', v.word(i)),
        }
    }
}
