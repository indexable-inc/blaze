//! The Apple SDK, which D192 lets a compile for macOS read. It cannot be redistributed, so it is this machine's, and
//! its version and build are what a record holds of it. Only its own directory is granted, only to the C compiler, and
//! only for a compile whose sources name something that Zig's library lacks and the SDK has. The rule reads the text:
//! a header behind an `#ifdef` counts, and nothing is compiled to find out.
const std = @import("std");
const cache = @import("cache.zig");
const Asked = @import("probes.zig").Asked;
const Io = std.Io;
const Dir = Io.Dir;
const S = []const u8;
const A = std.mem.Allocator;
const path = std.fs.path;
const join = path.join;
const ArrayList = std.ArrayList;
const mem = std.mem;

const blanks = " \t";

pub const Sdk = struct {
    /// Canonical.
    dir: S,
    version: S,
    build: S,

    /// The same for one SDK in two places, as Xcode and its command line tools ship it.
    pub fn digest(sdk: Sdk) [32]u8 {
        var h = std.crypto.hash.Blake3.init(.{});
        for ([_]S{ "apple sdk", sdk.version, sdk.build }) |part| cache.add(&h, part);
        return cache.finish(&h);
    }

    /// Those of Zig's library come first, so that a source that needed no SDK compiles as it did.
    pub fn flags(sdk: Sdk, a: A) ![4]S {
        return .{
            "-iframework",
            try join(a, &.{ sdk.dir, frameworks }),
            "-idirafter",
            try join(a, &.{ sdk.dir, "usr/include" }),
        };
    }

    fn has(sdk: Sdk, a: A, io: Io, header: S) !bool {
        const at = try place(a, header);
        return there(io, try join(a, &.{ sdk.dir, "usr/include", header })) or
            (at.len != 0 and there(io, try join(a, &.{ sdk.dir, frameworks, at })));
    }
};

const frameworks = "System/Library/Frameworks";

/// What `probes.Asked.question` holds for the SDK. No question to `rustc` has this digest.
pub const question: [32]u8 = blk: {
    @setEvalBranchQuota(100_000);
    var to: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash("the Apple SDK of this machine", &to, .{});
    break :blk to;
};

/// What a record holds of the SDK that a script's compile read, and of there being none.
pub fn asked(sdk: ?Sdk) Asked {
    return .{ .question = question, .answer = if (sdk) |one| one.digest() else @splat(0) };
}

pub fn among(list: []const Asked) bool {
    for (list) |one| if (mem.eql(u8, &one.question, &question)) return true;
    return false;
}

/// Where a framework keeps `Name/Header.h`. Empty for a header of no framework.
fn place(a: A, header: S) !S {
    const at = mem.findScalar(u8, header, '/') orelse return "";
    return mem.concat(a, u8, &.{ header[0..at], ".framework/Headers", header[at..] });
}

fn there(io: Io, file: S) bool {
    Dir.cwd().access(io, file, .{}) catch return false;
    return true;
}

/// The SDK of the selected developer directory, else of the command line tools. Null when there is none.
pub fn installed(a: A, io: Io) !?Sdk {
    var buffer: [1024]u8 = undefined;
    const selected: S = if (Dir.cwd().readLink(io, "/var/db/xcode_select_link", &buffer)) |n|
        try a.dupe(u8, buffer[0..n])
    else |_|
        "/Applications/Xcode.app/Contents/Developer";
    for ([_]S{ selected, "/Library/Developer/CommandLineTools" }) |developer| {
        for ([_]S{ "Platforms/MacOSX.platform/Developer/SDKs", "SDKs" }) |sdks| {
            const dir = Dir.cwd().realPathFileAlloc(
                io,
                try join(a, &.{ developer, sdks, "MacOSX.sdk" }),
                a,
            ) catch |err| switch (err) {
                error.FileNotFound, error.NotDir => continue,
                else => return err,
            };
            return try read(a, io, dir);
        }
    }
    return null;
}

fn read(a: A, io: Io, dir: S) !Sdk {
    const settings = try Dir.cwd().readFileAlloc(io, try join(a, &.{ dir, "SDKSettings.json" }), a, .limited(4 << 20));
    const version = (std.json.parseFromSliceLeaky(struct { Version: S }, a, settings, .{
        .ignore_unknown_fields = true,
    }) catch return error.CorruptAppleSdk).Version;
    const list = try Dir.cwd().readFileAlloc(
        io,
        try join(a, &.{ dir, "System/Library/CoreServices/SystemVersion.plist" }),
        a,
        .limited(1 << 20),
    );
    const key = "<key>ProductBuildVersion</key>";
    const rest = list[(mem.find(u8, list, key) orelse return error.CorruptAppleSdk) + key.len ..];
    const trimmed = mem.trimStart(u8, rest, " \t\r\n");
    if (!mem.startsWith(u8, trimmed, "<string>")) return error.CorruptAppleSdk;
    const text = trimmed["<string>".len..];
    const build = text[0 .. mem.findScalar(u8, text, '<') orelse return error.CorruptAppleSdk];
    if (version.len == 0 or build.len == 0) return error.CorruptAppleSdk;
    return .{ .dir = dir, .version = version, .build = build };
}

/// Finds what a compile names. One for a script, whose files under `fixed` never change while it runs.
pub const Finder = struct {
    a: A,
    io: Io,
    /// Zig's `lib`.
    zig: S,
    fixed: []const S,
    /// The rest that may be read: what the script wrote.
    out: S,
    sdk: ?Sdk = null,
    looked: bool = false,
    files: std.StringHashMapUnmanaged([]const Named) = .empty,

    const Named = struct { name: S, quoted: bool };

    /// The header or framework for which the compile `args` of `zig cc`, run in `cwd`, needs the SDK. Null when it
    /// needs none, or names only what no SDK has.
    pub fn need(f: *Finder, a: A, cwd: S, args: []const S) !?S {
        return f.needWithStdin(a, cwd, args, null);
    }

    /// As `need`, also inspecting standard input text when the command reads from `-`.
    pub fn needWithStdin(f: *Finder, a: A, cwd: S, args: []const S, stdin_text: ?S) !?S {
        if (!f.looked) {
            f.sdk = try installed(f.a, f.io);
            f.looked = true;
        }
        var dirs: ArrayList(S) = .empty;
        var forced: ArrayList(Named) = .empty;
        var queue: ArrayList(S) = .empty;
        var i: usize = 0;
        const long_include = "--include=";
        while (i < args.len) : (i += 1) {
            const arg = args[i];
            const value: ?S = if (mem.startsWith(u8, arg, long_include))
                if (arg.len > long_include.len) arg[long_include.len..] else null
            else if (mem.eql(u8, arg, "--include")) blk: {
                i += 1;
                break :blk if (i < args.len) args[i] else null;
            } else for ([_]S{ "-isystem", "-iquote", "-idirafter", "-include", "-I" }) |flag| {
                if (!mem.startsWith(u8, arg, flag)) continue;
                if (arg.len != flag.len) break arg[flag.len..];
                i += 1;
                break if (i < args.len) args[i] else null;
            } else null;
            if (value) |text| {
                if (text.len == 0) continue;
                if (mem.startsWith(u8, arg, "-include") or mem.startsWith(u8, arg, "--include")) {
                    try forced.append(a, .{ .name = text, .quoted = true });
                } else try dirs.append(a, try path.resolvePosix(a, &.{ cwd, text }));
            } else if (mem.eql(u8, arg, "-framework")) {
                i += 1;
                if (i < args.len) return args[i];
            } else if (mem.eql(u8, arg, "-o") or mem.eql(u8, arg, "-target") or mem.eql(u8, arg, "-x")) {
                i += 1;
            } else if (arg.len != 0 and arg[0] != '-') {
                for ([_]S{ ".c", ".cc", ".cpp", ".cxx", ".C", ".m", ".mm", ".h", ".hpp" }) |end| {
                    if (mem.endsWith(u8, arg, end)) {
                        try queue.append(a, try path.resolvePosix(a, &.{ cwd, arg }));
                        break;
                    }
                }
            }
        }
        var seen: std.StringHashMapUnmanaged(void) = .empty;
        if (forced.items.len != 0) {
            if (try f.resolveIncludes(a, cwd, dirs.items, &seen, &queue, forced.items)) |header| return header;
        }
        if (stdin_text) |text| {
            if (try f.resolveIncludes(a, cwd, dirs.items, &seen, &queue, try scan(a, text))) |header| return header;
        }
        var at: usize = 0;
        while (at < queue.items.len) : (at += 1) {
            const file = queue.items[at];
            if ((try seen.getOrPut(a, file)).found_existing) continue;
            const list = try f.names(a, file) orelse continue;
            if (try f.resolveIncludes(a, path.dirname(file).?, dirs.items, &seen, &queue, list)) |header| return header;
        }
        return null;
    }

    fn resolveIncludes(
        f: *const Finder,
        a: A,
        base_dir: S,
        dirs: []const S,
        seen: *const std.StringHashMapUnmanaged(void),
        queue: *ArrayList(S),
        list: []const Named,
    ) !?S {
        next: for (list) |named| {
            if (named.quoted) {
                const near = try path.resolvePosix(a, &.{ base_dir, named.name });
                if (seen.contains(near)) continue;
                if (there(f.io, near)) {
                    try queue.append(a, near);
                    continue;
                }
            }
            for (dirs) |dir| {
                const full = try path.resolvePosix(a, &.{ dir, named.name });
                if (!seen.contains(full) and !there(f.io, full)) continue;
                try queue.append(a, full);
                continue :next;
            }
            if (try f.lacks(a, named.name)) return named.name;
        }
        return null;
    }

    /// Whether only the SDK can have it. Without one, any framework of Apple's form might be in it.
    fn lacks(f: *const Finder, a: A, header: S) !bool {
        for ([_]S{ "include", "libc/include/any-darwin-any", "libcxx/include" }) |dir| {
            if (there(f.io, try join(a, &.{ f.zig, dir, header }))) return false;
        }
        return if (f.sdk) |sdk| sdk.has(a, f.io, header) else framework(header);
    }

    /// Null when it cannot be read: the compiler says so, if it asks for it at all.
    fn names(f: *Finder, a: A, file: S) !?[]const Named {
        if (f.files.get(file)) |known| return known;
        // The compiler is confined and this is not, so a link that leads out is not followed here.
        const real = Dir.cwd().realPathFileAlloc(f.io, file, a) catch |err|
            return if (err == error.OutOfMemory) err else null;
        const stays = for (f.fixed) |root| {
            if (inside(root, real) and inside(root, file)) break true;
        } else false;
        if (!stays and !inside(f.out, real)) for (f.fixed) |root| {
            if (inside(root, real)) break;
        } else return null;
        const keep = if (stays) f.a else a;
        const text = Dir.cwd().readFileAlloc(f.io, file, a, .limited(64 << 20)) catch |err|
            return if (err == error.OutOfMemory) err else null;
        const list = try scan(keep, text);
        if (stays) try f.files.put(f.a, try f.a.dupe(u8, file), list);
        return list;
    }

    fn scan(a: A, text: S) ![]const Named {
        var list: ArrayList(Named) = .empty;
        var lines = mem.splitScalar(u8, text, '\n');
        while (lines.next()) |line| {
            var rest = mem.trimStart(u8, line, blanks);
            if (rest.len == 0 or rest[0] != '#') continue;
            rest = mem.trimStart(u8, rest[1..], blanks);
            for ([_]S{ "include_next", "include", "import" }) |word| {
                if (!mem.startsWith(u8, rest, word)) continue;
                try add(a, &list, mem.trimStart(u8, rest[word.len..], blanks));
                break;
            } else {
                const ask = "__has_include(";
                while (mem.find(u8, rest, ask)) |start| {
                    rest = rest[start + ask.len ..];
                    try add(a, &list, mem.trimStart(u8, rest, blanks));
                }
            }
        }
        return list.items;
    }

    fn add(a: A, list: *ArrayList(Named), text: S) !void {
        if (text.len == 0 or (text[0] != '<' and text[0] != '"')) return;
        const quoted = text[0] == '"';
        const end = mem.findScalarPos(u8, text, 1, if (quoted) '"' else '>') orelse return;
        if (end == 1) return;
        try list.append(a, .{ .name = try a.dupe(u8, text[1..end]), .quoted = quoted });
    }
};

fn inside(root: S, file: S) bool {
    return mem.startsWith(u8, file, root) and file.len > root.len and file[root.len] == '/';
}

/// Whether `Name/Header.h` is one of Apple's own, for a machine that has no SDK to look in.
fn framework(header: S) bool {
    const at = mem.findScalar(u8, header, '/') orelse return false;
    for ([_]S{
        "AppKit",     "AudioToolbox",        "AudioUnit",    "Cocoa",
        "CoreAudio",  "CoreFoundation",      "CoreGraphics", "CoreServices",
        "Foundation", "IOKit",               "Metal",        "OpenGL",
        "Security",   "SystemConfiguration",
    }) |name| {
        if (mem.eql(u8, name, header[0..at])) return true;
    }
    return false;
}

test "rust.host a compile asks for the Apple SDK only by a header that Zig's library lacks" {
    // Scripts run confined, which Windows cannot do yet: their paths are always written with `/`.
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_][2]S{
        .{ "zig/include/stddef.h", "" },
        .{ "zig/libc/include/any-darwin-any/stdio.h", "#include <os/log.h>" },
        .{ "sdk/usr/include/stdio.h", "" },
        .{ "sdk/usr/include/os/log.h", "" },
        .{ "sdk/System/Library/Frameworks/Cocoa.framework/Headers/Cocoa.h", "" },
        .{ "sdk/SDKSettings.json", "{\"Version\":\"27.2\",\"Other\":1}" },
        .{
            "sdk/System/Library/CoreServices/SystemVersion.plist",
            "<key>ProductBuildVersion</key>\n\t<string>26B118</string>",
        },
        .{ "src/plain.c", "#include <stdio.h>\n#include <windows.h>\n// <Cocoa/Cocoa.h>\n#include \"own.h\"\n" },
        .{ "src/own.h", "#include <own/deep.h>\n" },
        .{ "src/inc/own/deep.h", "#pragma once\n#include \"plain.h\"\n" },
        .{ "src/far.c", "#include <far.h>\n" },
        .{ "src/inc/far.h", "#ifdef X\n# import <Cocoa/Cocoa.h>\n#endif\n" },
        .{ "src/asks.c", "#if defined(__has_include) && __has_include(<os/log.h>)\n#endif\n" },
    }) |file| {
        try tmp.dir.createDirPath(t.io, path.dirname(file[0]).?);
        try tmp.dir.writeFile(t.io, .{ .sub_path = file[0], .data = file[1] });
    }
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const src = try join(a, &.{ base, "src" });
    const sdk = try read(a, t.io, try join(a, &.{ base, "sdk" }));
    try t.expectEqualStrings("27.2 26B118", try mem.join(a, " ", &.{ sdk.version, sdk.build }));
    try t.expect(!mem.eql(u8, &sdk.digest(), &(Sdk{ .dir = sdk.dir, .version = "27.2", .build = "26B119" }).digest()));
    var f: Finder = .{
        .a = a,
        .io = t.io,
        .zig = try join(a, &.{ base, "zig" }),
        .fixed = &.{src},
        .out = try join(a, &.{ base, "out" }),
        .sdk = sdk,
        .looked = true,
    };
    for ([_]struct { []const S, ?S }{
        .{ &.{ "cc", "-I", "inc", "-c", "plain.c", "-o", "asks.c" }, null },
        .{ &.{ "cc", "-Iinc", "-c", "far.c" }, "Cocoa/Cocoa.h" },
        .{ &.{ "cc", "-c", "far.c" }, null },
        .{ &.{ "cc", "-c", "asks.c" }, "os/log.h" },
        .{ &.{ "cc", "-include", "asks.c", "-c", "plain.c" }, "os/log.h" },
        .{ &.{ "cc", "--include=asks.c", "-c", "plain.c" }, "os/log.h" },
        .{ &.{ "cc", "--include", "asks.c", "-c", "plain.c" }, "os/log.h" },
        .{ &.{ "cc", "-Iinc", "--include=far.h", "-c", "plain.c" }, "Cocoa/Cocoa.h" },
        .{ &.{ "cc", "--include=far.h", "-Iinc", "-c", "plain.c" }, "Cocoa/Cocoa.h" },
        .{ &.{ "cc", "--include=", "-c", "plain.c" }, null },
        .{ &.{ "cc", "x.o", "-framework", "Metal" }, "Metal" },
    }) |case| {
        for (0..2) |_| {
            const found = try f.need(a, src, case[0]);
            if (case[1]) |name| {
                try t.expectEqualStrings(name, found orelse return error.NotFound);
            } else {
                try t.expectEqual(null, found);
            }
        }
    }
    // A file that no grant covers is not read to find out.
    try t.expectEqual(null, try f.need(a, base, &.{ "cc", "-c", "zig/libc/include/any-darwin-any/stdio.h" }));
    try t.expectEqual(
        null,
        try f.need(a, base, &.{ "cc", "--include=zig/libc/include/any-darwin-any/stdio.h", "-c", "src/plain.c" }),
    );
    try t.expectEqual(
        null,
        try f.need(a, base, &.{ "cc", "--include", "zig/libc/include/any-darwin-any/stdio.h", "-c", "src/plain.c" }),
    );
    // Standard input text is scanned the same way, resolving quoted includes against cwd.
    try t.expectEqualStrings(
        "Cocoa/Cocoa.h",
        (try f.needWithStdin(a, src, &.{ "cc", "-E", "-" }, "#include <Cocoa/Cocoa.h>\n")).?,
    );
    try t.expectEqualStrings(
        "Cocoa/Cocoa.h",
        (try f.needWithStdin(a, src, &.{ "cc", "-Iinc", "-E", "-" }, "#include \"far.c\"\n")).?,
    );
    try t.expectEqual(null, try f.needWithStdin(a, src, &.{ "cc", "-E", "-" }, "#include <stdio.h>\n"));
    // Without an SDK the refusal still knows what asked for one.
    f.sdk = null;
    try t.expectEqualStrings("Cocoa/Cocoa.h", (try f.need(a, src, &.{ "cc", "-Iinc", "-c", "far.c" })).?);
}
