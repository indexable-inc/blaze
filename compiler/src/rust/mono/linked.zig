//! The library that a `#[link]` attribute names, as the image must spell it. Nothing here reads the
//! system: a program for macOS is made on any machine.
const std = @import("std");
const items = @import("../items/mod.zig");
const ids = @import("../ids.zig");
const builtin = @import("../names/builtin.zig");
pub const Target = @import("../../ir/ssa/mod.zig").convention.Target;
const Worker = items.CrateDatabase.Worker;
const S = []const u8;

/// What macOS has besides its frameworks: the name to link by, and the file that it stands for.
const apple = std.StaticStringMap(S).initComptime(.{
    .{ "objc", "libobjc.A" },
    .{ "c++", "libc++.1" },
    .{ "c++abi", "libc++abi" },
    .{ "iconv", "libiconv.2" },
    .{ "charset", "libcharset.1" },
    .{ "z", "libz.1" },
    .{ "bz2", "libbz2.1.0" },
    .{ "compression", "libcompression" },
    .{ "sqlite3", "libsqlite3" },
    .{ "xml2", "libxml2.2" },
    .{ "xslt", "libxslt.1" },
    .{ "exslt", "libexslt.0" },
    .{ "expat", "libexpat.1" },
    .{ "curl", "libcurl.4" },
    .{ "resolv", "libresolv.9" },
    .{ "bsm", "libbsm.0" },
    .{ "pam", "libpam.2" },
    .{ "cups", "libcups.2" },
    .{ "pcap", "libpcap.A" },
    .{ "sandbox", "libsandbox.1" },
    .{ "edit", "libedit.3" },
    .{ "ncurses", "libncurses.5.4" },
    .{ "curses", "libncurses.5.4" },
    .{ "ffi", "libffi" },
});
/// These are parts of the platform's own C library, whose names need no library.
const own = std.StaticStringMap(void).initComptime(.{ .{"c"}, .{"m"}, .{"pthread"}, .{"dl"}, .{"util"}, .{"rt"}, .{"System"}, .{"proc"}, .{"info"} });

/// `kind = "static"` needs the archive that a build script makes, and any other name a library search.
pub fn library(a: std.mem.Allocator, q: *Worker, block: ids.Def, target: ?Target) !?S {
    var result: ?S = null;
    for (q.attrs(block)) |place| {
        const home = q.db.crates[block.crate];
        const tree = &q.src(block, place).tree;
        if (tree.tag(place.node) != .attr) continue;
        const attr = tree.as(.attr, place.node);
        const segments = tree.list(tree.as(.path, attr.path).segments);
        if (segments.len != 1) continue;
        const v = home.view(place.buffer);
        if (!std.mem.eql(u8, v.word(@backingInt(tree.token(segments[0]))), "link")) continue;
        var i = @backingInt(attr.args.start);
        const end = @backingInt(attr.args.end);
        if (end - i < 2 or v.tokens.tags[i] != .l_paren or v.mate[i] + 1 != end) return error.GapLinkedLibrary;
        i += 1;
        var name: ?S = null;
        var kind: enum { dylib, framework } = .dylib;
        while (i + 1 < end) : (i += 4) {
            if (i + 3 >= end or v.tokens.tags[i + 1] != .eq) return error.GapLinkedLibrary;
            const value = try builtin.decode(a, v, i + 2);
            const key = v.word(i);
            if (std.mem.eql(u8, key, "name")) {
                name = value;
            } else if (std.mem.eql(u8, key, "kind")) {
                kind = std.meta.stringToEnum(@TypeOf(kind), value) orelse return error.GapLinkedLibrary;
            } else return error.GapLinkedLibrary;
            if (i + 4 < end and v.tokens.tags[i + 3] != .comma) return error.GapLinkedLibrary;
        }
        const path = try installed(a, name orelse return error.GapLinkedLibrary, kind == .framework, target orelse .apple_arm64) orelse continue;
        // Which of two libraries has a name is known only by reading them.
        if (result != null) return error.GapLinkedLibrary;
        result = path;
    }
    return result;
}

/// Where the library is on the system that runs the program. Null: it is the platform's own.
fn installed(a: std.mem.Allocator, name: S, framework: bool, target: Target) !?S {
    switch (target) {
        .apple_arm64 => {
            if (framework) {
                if (name.len == 0 or std.mem.findAny(u8, name, "/!\x00") != null) return error.GapLinkedLibrary;
                return try std.fmt.allocPrint(a, "/System/Library/Frameworks/{0s}.framework/{0s}", .{name});
            }
            if (own.has(name)) return null;
            return try std.fmt.allocPrint(a, "/usr/lib/{s}.dylib", .{apple.get(name) orelse return error.GapLinkedLibrary});
        },
        .aapcs64, .sysv => return if (!framework and own.has(name)) null else error.GapLinkedLibrary,
        .win64 => return error.GapLinkedLibrary,
    }
}

test "rust.mono every library in the table is one that macOS has" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    const has = @extern(*const fn ([*:0]const u8) callconv(.c) bool, .{ .name = "_dyld_shared_cache_contains_path" });
    for (apple.values()) |file| {
        const path = try std.fmt.allocPrintSentinel(std.testing.allocator, "/usr/lib/{s}.dylib", .{file}, 0);
        defer std.testing.allocator.free(path);
        errdefer std.debug.print("{s}\n", .{path});
        try std.testing.expect(has(path));
    }
}
