//! What the libraries of this macOS export, read from the shared cache that is mapped into every process. Nothing is
//! loaded and no initializer runs. Only a check reads this: an image does not depend on the system that made it.
const std = @import("std");
const builtin = @import("builtin");
const os = @import("os_fast.zig");
const macho = std.macho;
const A = std.mem.Allocator;
const S = []const u8;

pub const Exports = struct {
    a: A,
    /// By path, a framework also by its path without the version.
    images: std.StringHashMapUnmanaged(*const macho.mach_header_64) = .empty,

    pub fn open(a: A) !Exports {
        if (builtin.os.tag != .macos) @compileError("only macOS has this cache");
        var size: usize = 0;
        const base: [*]const u8 = @ptrCast(os.sharedCacheRange(&size) orelse return error.NoSharedCache);
        const head = base[0..size];
        // The images moved to these fields when the cache was split into files. An older header ends before them.
        const mappings = try word(u32, head, 16);
        if (mappings < 456) return error.UnknownSharedCache;
        const first = try word(u64, head, mappings);
        const table = try word(u32, head, 448);
        const count = try word(u32, head, 452);
        var x: Exports = .{ .a = a };
        try x.images.ensureTotalCapacity(a, count * 2);
        for (0..count) |i| {
            const at = table + i * 32;
            const place = std.math.sub(u64, try word(u64, head, at), first) catch return error.UnknownSharedCache;
            const text = try word(u32, head, at + 24);
            if (place >= size or text >= size) return error.UnknownSharedCache;
            const path = std.mem.sliceTo(head[text..], 0);
            const image: *const macho.mach_header_64 = @ptrCast(@alignCast(base + place));
            if (image.magic != macho.MH_MAGIC_64) return error.UnknownSharedCache;
            x.images.putAssumeCapacity(path, image);
            const versions = "/Versions/";
            if (std.mem.find(u8, path, versions)) |v| if (std.mem.findScalarPos(u8, path, v + versions.len, '/')) |end|
                x.images.putAssumeCapacity(try std.mem.concat(a, u8, &.{ path[0..v], path[end..] }), image);
        }
        return x;
    }

    pub fn has(x: *const Exports, path: S) bool {
        return x.images.contains(path);
    }

    /// `symbol` as the object file spells it. What a library exports of another one counts.
    pub fn exports(x: *const Exports, path: S, symbol: S) !bool {
        var seen: std.AutoHashMapUnmanaged(*const macho.mach_header_64, void) = .empty;
        defer seen.deinit(x.a);
        return x.search(path, symbol, &seen);
    }

    fn search(x: *const Exports, path: S, symbol: S, seen: *std.AutoHashMapUnmanaged(*const macho.mach_header_64, void)) !bool {
        const image = x.images.get(path) orelse return false;
        if ((try seen.getOrPut(x.a, image)).found_existing) return false;
        const base: [*]const u8 = @ptrCast(image);
        const commands = base[@sizeOf(macho.mach_header_64)..][0..image.sizeofcmds];
        var text: u64 = 0;
        var linkedit: ?macho.segment_command_64 = null;
        var trie: ?[2]u32 = null;
        for (0..2) |pass| {
            var at: usize = 0;
            for (0..image.ncmds) |_| {
                const kind = try word(u32, commands, at);
                const size = try word(u32, commands, at + 4);
                if (size < 8 or size > commands.len - at) return error.UnknownSharedCache;
                const c = commands[at..][0..size];
                at += size;
                switch (@as(macho.LC, @fromBackingInt(kind))) {
                    .SEGMENT_64 => if (pass == 0) {
                        const s = std.mem.bytesToValue(macho.segment_command_64, c[0..@sizeOf(macho.segment_command_64)]);
                        const name = std.mem.sliceTo(&s.segname, 0);
                        if (std.mem.eql(u8, name, "__TEXT")) text = s.vmaddr;
                        if (std.mem.eql(u8, name, "__LINKEDIT")) linkedit = s;
                    },
                    .DYLD_EXPORTS_TRIE => trie = .{ try word(u32, c, 8), try word(u32, c, 12) },
                    .DYLD_INFO, .DYLD_INFO_ONLY => trie = .{ try word(u32, c, 40), try word(u32, c, 44) },
                    .REEXPORT_DYLIB => if (pass == 1) {
                        const name = try word(u32, c, 8);
                        if (name >= c.len) return error.UnknownSharedCache;
                        if (try x.search(std.mem.sliceTo(c[name..], 0), symbol, seen)) return true;
                    },
                    else => {},
                }
            }
            if (pass == 1) break;
            const place = trie orelse continue;
            const data = linkedit orelse return error.UnknownSharedCache;
            if (place[1] == 0) continue;
            const from = std.math.sub(u64, data.vmaddr + place[0], data.fileoff + text) catch return error.UnknownSharedCache;
            if (try inTrie(base[from..][0..place[1]], symbol)) return true;
        }
        return false;
    }
};

fn word(comptime T: type, bytes: []const u8, at: usize) error{UnknownSharedCache}!T {
    if (at > bytes.len or bytes.len - at < @sizeOf(T)) return error.UnknownSharedCache;
    return std.mem.readInt(T, bytes[at..][0..@sizeOf(T)], .little);
}

/// Each node: the size of what it says of the name that ends there, that, the number of edges, then for each its text and its node.
fn inTrie(trie: []const u8, symbol: S) error{InvalidExports}!bool {
    var at: usize = 0;
    var rest = symbol;
    // Each step but the first takes at least one byte of the name.
    next: for (0..symbol.len + 1) |_| {
        const here = try number(trie, &at);
        if (rest.len == 0) return here != 0;
        if (here >= trie.len - at) return error.InvalidExports;
        at += here;
        const edges = trie[at];
        at += 1;
        for (0..edges) |_| {
            const end = std.mem.findScalarPos(u8, trie, at, 0) orelse return error.InvalidExports;
            const text = trie[at..end];
            at = end + 1;
            const node = try number(trie, &at);
            if (text.len == 0) return error.InvalidExports;
            if (!std.mem.startsWith(u8, rest, text)) continue;
            rest = rest[text.len..];
            at = node;
            continue :next;
        }
        return false;
    }
    return false;
}

fn number(bytes: []const u8, at: *usize) error{InvalidExports}!usize {
    var value: usize = 0;
    for (0..5) |i| {
        if (at.* >= bytes.len) return error.InvalidExports;
        const byte = bytes[at.*];
        at.* += 1;
        value |= @as(usize, byte & 0x7F) << @intCast(7 * i);
        if (byte < 0x80) return value;
    }
    return error.InvalidExports;
}

test "fast.system_exports finds a name in its library, in what that hands on, and in no other" {
    if (builtin.os.tag != .macos) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const x: Exports = try .open(arena.allocator());
    for ([_]struct { S, S, bool }{
        .{ "/usr/lib/libSystem.B.dylib", "_malloc", true },
        .{ "/usr/lib/libSystem.B.dylib", "_mallo", false },
        .{ "/usr/lib/libSystem.B.dylib", "_iconv", false },
        .{ "/usr/lib/libiconv.2.dylib", "_iconv", true },
        .{ "/usr/lib/libobjc.A.dylib", "_objc_msgSend", true },
        .{ "/usr/lib/libobjc.A.dylib", "_OBJC_CLASS_$_NSObject", true },
        .{ "/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation", "_CFRelease", true },
        .{ "/usr/lib/libnone.dylib", "_malloc", false },
    }) |case| {
        errdefer std.debug.print("{s} {s}\n", .{ case[0], case[1] });
        try std.testing.expectEqual(case[2], try x.exports(case[0], case[1]));
    }
    for ([_][]const u8{ "", "\x00", "\x00\x01a", "\x00\x01a\x00", "\x00\x01\x00\x00", "\x05", "\x80\x80\x80\x80\x80\x80" }) |bad|
        try std.testing.expectError(error.InvalidExports, inTrie(bad, "ab"));
}
