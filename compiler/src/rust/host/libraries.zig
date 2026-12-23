//! What `pkg-config` answers. It knows the system libraries of the pinned tool set, which has none yet, and then those
//! of this machine, as D192 lets a compile read the Apple SDK: the driver reads the `.pc` files of pkg-config's default
//! search path (never `PKG_CONFIG_PATH`: no answer depends on the driver's environment), and the script's record holds
//! the digest of each that it asked for, also of one that is not there, so a change of either runs it again.
//! A script that wanted one that is not here may fail for it, and then its refusal names it.
const std = @import("std");
const builtin = @import("builtin");
const Asked = @import("probes.zig").Asked;
const Io = std.Io;
const S = []const u8;
const A = std.mem.Allocator;

const triple = @tagName(builtin.cpu.arch) ++ "-linux-gnu";
/// pkg-config's own default `pc_path` on Debian and its children.
pub const places = [_]S{ "/usr/local/lib/" ++ triple ++ "/pkgconfig", "/usr/local/lib/pkgconfig", "/usr/local/share/pkgconfig", "/usr/lib/" ++ triple ++ "/pkgconfig", "/usr/lib/pkgconfig", "/usr/share/pkgconfig" };
/// What pkg-config leaves out of `--cflags` and `--libs`, and what a compile that read a library here may read after
/// Zig's own headers.
pub const include = [_]S{ "/usr/include/" ++ triple, "/usr/include" };
const lib_dirs = [_]S{ "/usr/lib/" ++ triple, "/lib/" ++ triple, "/usr/lib", "/lib", "/usr/lib64", "/lib64" };

/// A library of this machine and the digest of the `.pc` files that make it. A null `library` is not there.
pub const Found = struct { library: ?Library, digest: [32]u8 };

/// The names of the libraries that `args` ask about, as `answer` reads them.
pub fn asks(a: A, args: []const S) ![]const S {
    var words: std.ArrayList(S) = .empty;
    for (args) |arg| if (!std.mem.startsWith(u8, arg, "-")) {
        var parts = std.mem.tokenizeAny(u8, arg, " ,\t\n");
        while (parts.next()) |part| try words.append(a, part);
    };
    var names: std.ArrayList(S) = .empty;
    var i: usize = 0;
    while (i < words.items.len) : (i += 1) {
        try names.append(a, words.items[i]);
        if (i + 2 < words.items.len and std.mem.findAny(u8, words.items[i + 1], "<>=") == 0) i += 2;
    }
    return names.items;
}

/// `NAME.pc` in the first of `dirs` that has it, with what its `Requires` add.
pub fn machine(a: A, io: Io, dirs: []const S, name: S) !Found {
    var h = std.crypto.hash.Blake3.init(.{});
    h.update("pkg-config of this machine\x00");
    const library = try load(a, io, dirs, name, &h, 0);
    var digest: [32]u8 = undefined;
    h.final(&digest);
    return .{ .library = library, .digest = digest };
}

/// What `probes.Asked.question` holds for `name`: the question is never one that `rustc` is asked.
pub fn question(name: S) [32]u8 {
    var to: [32]u8 = undefined;
    var h = std.crypto.hash.Blake3.init(.{});
    h.update("pkg-config of this machine\x00");
    h.update(name);
    h.final(&to);
    return to;
}

pub fn asked(name: S, found: Found) Asked {
    return .{ .question = question(name), .answer = found.digest };
}

fn load(a: A, io: Io, dirs: []const S, name: S, h: *std.crypto.hash.Blake3, depth: u8) !?Library {
    if (depth > 16) return null;
    const text = for (dirs) |dir| {
        const path = try std.fmt.allocPrint(a, "{s}/{s}.pc", .{ dir, name });
        break Io.Dir.cwd().readFileAlloc(io, path, a, .limited(1 << 20)) catch |err| switch (err) {
            error.FileNotFound, error.NotDir => continue,
            else => return err,
        };
    } else {
        h.update("absent\x00");
        h.update(name);
        return null;
    };
    h.update(name);
    h.update("\x00");
    h.update(text);
    var vars: std.StringHashMapUnmanaged(S) = .empty;
    var lib: Library = .{ .name = name, .version = "" };
    var requires: S = "";
    var lines = std.mem.splitScalar(u8, text, '\n');
    while (lines.next()) |raw| {
        const line = std.mem.trim(u8, raw[0 .. std.mem.findScalar(u8, raw, '#') orelse raw.len], " \t\r");
        const at = std.mem.findAny(u8, line, "=:") orelse continue;
        const key = std.mem.trim(u8, line[0..at], " \t");
        const value = try expand(a, &vars, std.mem.trim(u8, line[at + 1 ..], " \t"));
        if (line[at] == '=') {
            try vars.put(a, key, value);
        } else if (std.mem.eql(u8, key, "Version")) {
            lib.version = value;
        } else if (std.mem.eql(u8, key, "Cflags")) {
            lib.cflags = try drop(a, value, "-I", &include);
        } else if (std.mem.eql(u8, key, "Libs")) {
            lib.libs = try drop(a, value, "-L", &lib_dirs);
        } else if (std.mem.eql(u8, key, "Requires")) {
            requires = value;
        }
    }
    var words = std.mem.tokenizeAny(u8, requires, " ,\t");
    while (words.next()) |word| {
        // `glib-2.0 >= 2.66`: the bound is the script's to check.
        if (std.mem.findAny(u8, word, "<>=!") == 0) {
            _ = words.next();
            continue;
        }
        const more = try load(a, io, dirs, word, h, depth + 1) orelse return null;
        lib.cflags = std.mem.trim(u8, try std.mem.join(a, " ", &.{ lib.cflags, more.cflags }), " ");
        lib.libs = std.mem.trim(u8, try std.mem.join(a, " ", &.{ lib.libs, more.libs }), " ");
    }
    return lib;
}

/// `${name}` by the variables above it.
fn expand(a: A, vars: *const std.StringHashMapUnmanaged(S), text: S) !S {
    var out: std.ArrayList(u8) = .empty;
    var i: usize = 0;
    while (i < text.len) {
        if (std.mem.startsWith(u8, text[i..], "${")) if (std.mem.findScalarPos(u8, text, i, '}')) |end| {
            try out.appendSlice(a, vars.get(text[i + 2 .. end]) orelse "");
            i = end + 1;
            continue;
        };
        try out.append(a, text[i]);
        i += 1;
    }
    return out.items;
}

/// Without `-Ldir` or `-Idir` for the directories that every compile or link has.
fn drop(a: A, flags: S, prefix: S, dirs: []const S) !S {
    var kept: std.ArrayList(S) = .empty;
    var it = std.mem.tokenizeAny(u8, flags, " \t");
    next: while (it.next()) |flag| {
        if (std.mem.startsWith(u8, flag, prefix)) for (dirs) |dir| if (std.mem.eql(u8, flag[prefix.len..], dir)) continue :next;
        try kept.append(a, flag);
    }
    return std.mem.join(a, " ", kept.items);
}

/// A part of the tool set. Its digest covers every field.
pub const Library = struct { name: S, version: S, cflags: S = "", libs: S = "" };

pub const Answer = union(enum) {
    stdout: S,
    /// What is not here, as the script asked for it: `glib-2.0 >= 2.66`.
    missing: S,
    /// Not a question about a library. The script sees a command that failed.
    unknown: S,
};

const Want = struct { name: S, op: S = "", version: S = "" };

pub fn answer(a: A, have: []const Library, args: []const S) !Answer {
    var modversion = false;
    var cflags = false;
    var libs = false;
    var exists = false;
    var least: S = "";
    // A switch that a library here would have to answer.
    var odd: ?S = null;
    var words: std.ArrayList(S) = .empty;
    for (args) |arg| {
        if (!std.mem.startsWith(u8, arg, "-")) {
            // `glib-2.0 >= 2.66` comes as one argument or as three.
            var parts = std.mem.tokenizeAny(u8, arg, " ,\t\n");
            while (parts.next()) |part| try words.append(a, part);
        } else if (std.mem.eql(u8, arg, "--modversion")) {
            modversion = true;
        } else if (std.mem.eql(u8, arg, "--cflags")) {
            cflags = true;
        } else if (std.mem.eql(u8, arg, "--libs")) {
            libs = true;
        } else if (std.mem.eql(u8, arg, "--exists")) {
            exists = true;
        } else if (std.mem.startsWith(u8, arg, "--atleast-version=")) {
            least = arg["--atleast-version=".len..];
            exists = true;
        } else {
            for ([_]S{ "--print-errors", "--short-errors", "--silence-errors", "--static", "--print-system-libs", "--print-system-cflags" }) |known| {
                if (std.mem.eql(u8, arg, known)) break;
            } else odd = arg;
        }
    }
    var wants: std.ArrayList(Want) = .empty;
    var i: usize = 0;
    while (i < words.items.len) {
        const compares = i + 2 < words.items.len and std.mem.findAny(u8, words.items[i + 1], "<>=") == 0;
        if (compares) {
            try wants.append(a, .{ .name = words.items[i], .op = words.items[i + 1], .version = words.items[i + 2] });
            i += 3;
        } else {
            try wants.append(a, if (least.len != 0) .{ .name = words.items[i], .op = ">=", .version = least } else .{ .name = words.items[i] });
            i += 1;
        }
    }
    if (wants.items.len == 0) return .{ .unknown = odd orelse "no library is named" };
    var out: std.ArrayList(S) = .empty;
    var missing: std.ArrayList(S) = .empty;
    for (wants.items) |want| {
        const lib = for (have) |lib| {
            if (std.mem.eql(u8, lib.name, want.name) and satisfies(lib.version, want.op, want.version)) break lib;
        } else {
            try missing.append(a, if (want.op.len == 0) want.name else try std.mem.join(a, " ", &.{ want.name, want.op, want.version }));
            continue;
        };
        if (modversion) try out.append(a, lib.version);
        if (cflags and lib.cflags.len != 0) try out.append(a, lib.cflags);
        if (libs and lib.libs.len != 0) try out.append(a, lib.libs);
    }
    if (missing.items.len != 0) return .{ .missing = try std.mem.join(a, ", ", missing.items) };
    if (odd) |arg| return .{ .unknown = arg };
    if (out.items.len == 0) return .{ .stdout = if (cflags or libs) "\n" else "" };
    return .{ .stdout = try std.mem.concat(a, u8, &.{ try std.mem.join(a, if (modversion) "\n" else " ", out.items), "\n" }) };
}

fn satisfies(version: S, op: S, wanted: S) bool {
    if (op.len == 0) return true;
    const order = compare(version, wanted);
    const Op = enum { @"=", @"==", @"!=", @"<", @"<=", @">", @">=" };
    return switch (std.meta.stringToEnum(Op, op) orelse return false) {
        .@"=", .@"==" => order == .eq,
        .@"!=" => order != .eq,
        .@"<" => order == .lt,
        .@"<=" => order != .gt,
        .@">" => order == .gt,
        .@">=" => order != .lt,
    };
}

/// Number by number, as `2.9` is before `2.66`.
fn compare(x: S, y: S) std.math.Order {
    var xs = std.mem.tokenizeAny(u8, x, ".-_");
    var ys = std.mem.tokenizeAny(u8, y, ".-_");
    while (true) {
        const l = xs.next();
        const r = ys.next();
        if (l == null or r == null) return std.math.order(@intFromBool(l != null), @intFromBool(r != null));
        const order = if (std.fmt.parseInt(u64, l.?, 10)) |n| blk: {
            break :blk std.math.order(n, std.fmt.parseInt(u64, r.?, 10) catch break :blk std.mem.order(u8, l.?, r.?));
        } else |_| std.mem.order(u8, l.?, r.?);
        if (order != .eq) return order;
    }
}

test "rust.host pkg-config knows the tool set's libraries and names what is missing" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const have = [_]Library{.{ .name = "glib-2.0", .version = "2.66.1", .cflags = "-I/g", .libs = "-lglib-2.0" }};
    for ([_]struct { []const S, Answer }{
        .{ &.{ "--libs", "--cflags", "glib-2.0", "glib-2.0 >= 2.9" }, .{ .stdout = "-I/g -lglib-2.0 -I/g -lglib-2.0\n" } },
        .{ &.{ "--modversion", "glib-2.0" }, .{ .stdout = "2.66.1\n" } },
        .{ &.{ "--exists", "glib-2.0", ">=", "2.66" }, .{ .stdout = "" } },
        .{ &.{ "--libs", "glib-2.0 >= 2.70", "gio-2.0" }, .{ .missing = "glib-2.0 >= 2.70, gio-2.0" } },
        .{ &.{ "--atleast-version=3", "glib-2.0" }, .{ .missing = "glib-2.0 >= 3" } },
        .{ &.{"--version"}, .{ .unknown = "--version" } },
        .{ &.{ "--libs-only-L", "glib-2.0" }, .{ .unknown = "--libs-only-L" } },
        .{ &.{ "--variable=prefix", "gio-2.0" }, .{ .missing = "gio-2.0" } },
    }) |case| try std.testing.expectEqualDeep(case[1], try answer(a, &have, case[0]));
}

test "rust.host pkg-config reads this machine's .pc files and records what they said" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "libzip.pc", .data = "prefix=/usr\nlibdir=${prefix}/lib/" ++ triple ++ "\nincludedir=${prefix}/include\n\nName: libzip\nVersion: 1.7.3\nRequires.private: zlib\nRequires: zlib >= 1.2\nLibs: -L${libdir} -lzip\nCflags: -I${includedir} -I${libdir}/libzip/include\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "zlib.pc", .data = "prefix=/usr\nVersion: 1.3\nLibs: -lz\nCflags:\n" });
    const found = try machine(a, t.io, &.{dir}, "libzip");
    const lib = found.library.?;
    try t.expectEqualStrings("1.7.3", lib.version);
    try t.expectEqualStrings("-lzip -lz", lib.libs);
    try t.expectEqualStrings("-I/usr/lib/" ++ triple ++ "/libzip/include", lib.cflags);
    try t.expectEqualDeep(Answer{ .stdout = "1.7.3\n" }, try answer(a, &.{lib}, &.{ "--modversion", "libzip" }));
    // A change of one file it read, and a library that is not there, give other answers.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "zlib.pc", .data = "prefix=/usr\nVersion: 1.3.1\nLibs: -lz\n" });
    try t.expect(!std.mem.eql(u8, &found.digest, &(try machine(a, t.io, &.{dir}, "libzip")).digest));
    const none = try machine(a, t.io, &.{dir}, "oniguruma");
    try t.expectEqual(null, none.library);
    try t.expect(!std.mem.eql(u8, &none.digest, &(try machine(a, t.io, &.{dir}, "icu-uc")).digest));
}
