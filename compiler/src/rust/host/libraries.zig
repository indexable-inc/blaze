//! What `pkg-config` answers. It knows the system libraries of `fast/system_libraries.zig` first, and then on Linux
//! those of this machine, as D192 lets a compile read the Apple SDK: the driver reads the `.pc` files of pkg-config's
//! default search path (never `PKG_CONFIG_PATH`: no answer depends on the driver's environment), and the script's
//! record holds the digest of each that it asked for, also of one that is not there, so a change of either runs it
//! again. A script that wanted one that is not here may fail for it, and then its refusal names it.
const std = @import("std");
const builtin = @import("builtin");
const Asked = @import("probes.zig").Asked;
const system = @import("../../fast/system_libraries.zig");
const Io = std.Io;
const S = []const u8;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;

const blanks = " \t";

const triple = @tagName(builtin.cpu.arch) ++ "-linux-gnu";
/// pkg-config's own default `pc_path` on Debian and its children, and on Fedora, Enterprise Linux and openSUSE, whose
/// 64-bit libraries are in `lib64` while `lib` has the 32-bit ones.
pub const places = [_]S{
    "/usr/local/lib/" ++ triple ++ "/pkgconfig",
    "/usr/local/lib/pkgconfig",
    "/usr/local/share/pkgconfig",
    "/usr/lib/" ++ triple ++ "/pkgconfig",
    "/usr/lib64/pkgconfig",
    "/usr/lib/pkgconfig",
    "/usr/share/pkgconfig",
};
/// What pkg-config leaves out of `--cflags` and `--libs`, and what a compile that read a library here may read after
/// Zig's own headers.
pub const include = [_]S{ "/usr/include/" ++ triple, "/usr/include" };
const lib_dirs = [_]S{ "/usr/lib/" ++ triple, "/lib/" ++ triple, "/usr/lib", "/lib", "/usr/lib64", "/lib64" };

/// A library of this machine and the digest of the `.pc` files that make it. A null `library` is not there.
pub const Found = struct { library: ?Library, digest: [32]u8 };

/// The names of the libraries that `args` ask about, as `answer` reads them.
pub fn asks(a: A, args: []const S) ![]const S {
    const words = try wordsOf(a, args);
    var names: ArrayList(S) = .empty;
    var i: usize = 0;
    while (i < words.len) : (i += 1) {
        try names.append(a, words[i]);
        if (i + 2 < words.len and mem.findAny(u8, words[i + 1], "<>=") == 0) i += 2;
    }
    return names.items;
}

/// pkg-config's options that take a value, which comes after `=` or as the next argument, with the comparison that each
/// version bound makes.
const valued = [_]struct { S, S }{
    .{ "--atleast-version", ">=" }, .{ "--exact-version", "=" },
    .{ "--max-version", "<=" },     .{ "--atleast-pkgconfig-version", "" },
    .{ "--variable", "" },          .{ "--define-variable", "" },
};

const Valued = struct { name: S, op: S, value: S, len: usize };

/// The option at `args[i]` that takes a value, and how many arguments it spans.
fn valuedAt(args: []const S, i: usize) ?Valued {
    for (valued) |v| {
        const name, const op = v;
        if (mem.eql(u8, args[i], name)) {
            return if (i + 1 < args.len) .{ .name = name, .op = op, .value = args[i + 1], .len = 2 } else null;
        }
        if (mem.startsWith(u8, args[i], name) and args[i].len > name.len and args[i][name.len] == '=')
            return .{ .name = name, .op = op, .value = args[i][name.len + 1 ..], .len = 1 };
    }
    return null;
}

/// The words that name libraries and bound their versions, without the values of options: in
/// `--atleast-version 2.9.4 libxml-2.0`, `2.9.4` is no library.
fn wordsOf(a: A, args: []const S) ![]const S {
    var words: ArrayList(S) = .empty;
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        if (valuedAt(args, i)) |v| {
            i += v.len - 1;
        } else if (!mem.startsWith(u8, args[i], "-")) {
            // `glib-2.0 >= 2.66` comes as one argument or as three.
            var parts = mem.tokenizeAny(u8, args[i], " ,\t\n");
            while (parts.next()) |part| try words.append(a, part);
        }
    }
    return words.items;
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

/// Names of libraries must be file names. The script chooses the word, and so does a `Requires`.
fn isFileName(name: S) bool {
    return name.len != 0 and
        name.len < 250 and
        mem.findAny(u8, name, "/\\:\x00") == null and
        !mem.eql(u8, name, ".") and
        !mem.eql(u8, name, "..");
}

/// The `-I` directories of `lib` that the C compiler may read after its answer: those of the system's packages, each
/// by its own path. A variable that a `.pc` never sets is empty, and what is left of `-I${dir}/` is then the root.
pub fn headers(a: A, io: Io, lib: Library) ![]const S {
    var dirs: ArrayList(S) = .empty;
    var flags = mem.tokenizeAny(u8, lib.cflags, blanks);
    while (flags.next()) |flag| {
        if (mem.startsWith(u8, flag, "-I")) {
            const dir = flag[2..];
            if (!mem.startsWith(u8, dir, "/usr/") and !mem.startsWith(u8, dir, "/opt/")) continue;
            const real = Io.Dir.cwd().realPathFileAlloc(io, dir, a) catch |err| switch (err) {
                error.OutOfMemory => return err,
                else => continue,
            };
            // No path with a link, `..` or a slash at its end is its own, so this one lies strictly inside.
            if (mem.eql(u8, dir, real)) try dirs.append(a, dir);
        }
    }
    return dirs.items;
}

/// Those of `dirs` that are there. Debian has a directory of headers for each processor, and Fedora has none; a
/// compiler that is granted a directory that is not there does not start.
pub fn present(a: A, io: Io, dirs: []const S) ![]const S {
    var there: ArrayList(S) = .empty;
    for (dirs) |dir| {
        Io.Dir.cwd().access(io, dir, .{}) catch continue;
        try there.append(a, dir);
    }
    return there.items;
}

fn load(a: A, io: Io, dirs: []const S, name: S, h: *std.crypto.hash.Blake3, depth: u8) !?Library {
    if (depth > 16) return null;
    const text = for (if (isFileName(name)) dirs else &.{}) |dir| {
        const path = try fmt.allocPrint(a, "{s}/{s}.pc", .{ dir, name });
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
    var lines = mem.splitScalar(u8, text, '\n');
    while (lines.next()) |raw| {
        const line = mem.trim(u8, raw[0 .. mem.findScalar(u8, raw, '#') orelse raw.len], " \t\r");
        const at = mem.findAny(u8, line, "=:") orelse continue;
        const key = mem.trim(u8, line[0..at], blanks);
        const value = try expand(a, &vars, mem.trim(u8, line[at + 1 ..], blanks));
        if (line[at] == '=') {
            try vars.put(a, key, value);
        } else if (mem.eql(u8, key, "Version")) {
            lib.version = value;
        } else if (mem.eql(u8, key, "Cflags")) {
            lib.cflags = try drop(a, value, "-I", &include);
        } else if (mem.eql(u8, key, "Libs")) {
            lib.libs = try drop(a, value, "-L", &lib_dirs);
        } else if (mem.eql(u8, key, "Requires")) {
            requires = value;
        }
    }
    var words = mem.tokenizeAny(u8, requires, " ,\t");
    while (words.next()) |word| {
        // `glib-2.0 >= 2.66`: the bound is the script's to check.
        if (mem.findAny(u8, word, "<>=!") == 0) {
            _ = words.next();
            continue;
        }
        const more = try load(a, io, dirs, word, h, depth + 1) orelse return null;
        lib.cflags = mem.trim(u8, try mem.join(a, " ", &.{ lib.cflags, more.cflags }), " ");
        lib.libs = mem.trim(u8, try mem.join(a, " ", &.{ lib.libs, more.libs }), " ");
    }
    return lib;
}

/// `${name}` by the variables above it.
fn expand(a: A, vars: *const std.StringHashMapUnmanaged(S), text: S) !S {
    var out: ArrayList(u8) = .empty;
    var i: usize = 0;
    while (i < text.len) {
        if (mem.startsWith(u8, text[i..], "${")) {
            if (mem.findScalarPos(u8, text, i, '}')) |end| {
                try out.appendSlice(a, vars.get(text[i + 2 .. end]) orelse "");
                i = end + 1;
                continue;
            }
        }
        try out.append(a, text[i]);
        i += 1;
    }
    return out.items;
}

/// Without `-Ldir` or `-Idir` for the directories that every compile or link has.
fn drop(a: A, flags: S, prefix: S, dirs: []const S) !S {
    var kept: ArrayList(S) = .empty;
    var it = mem.tokenizeAny(u8, flags, blanks);
    next: while (it.next()) |flag| {
        if (mem.startsWith(u8, flag, prefix)) for (dirs) |dir| if (mem.eql(u8, flag[prefix.len..], dir)) continue :next;
        try kept.append(a, flag);
    }
    return mem.join(a, " ", kept.items);
}

/// A part of the tool set. Its digest covers every field.
pub const Library = struct { name: S, version: S, cflags: S = "", libs: S = "" };

/// What a program for this system may load.
pub fn of(target: S) []const Library {
    return if (mem.endsWith(u8, target, "-linux-gnu")) &linux else &.{};
}

/// Whether a program for `target`, a Rust target, runs on this machine, so that a library of this machine is one that
/// it may link. The `.pc` files of an x86-64 machine say nothing of a program for aarch64.
pub fn here(target: S) bool {
    return builtin.os.tag == .linux and mem.eql(u8, target, @tagName(builtin.cpu.arch) ++ "-unknown-linux-gnu");
}

/// No row has `cflags`: a program that needs only the file needs no header.
const linux = blk: {
    var rows: [system.table.len]Library = undefined;
    for (&rows, system.table) |*row, l| {
        var libs: S = "-l" ++ l.link;
        for (l.with) |name| libs = libs ++ " -l" ++ name;
        row.* = .{ .name = l.name, .version = l.version, .libs = libs };
    }
    break :blk rows;
};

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
    // `--atleast-version`, `--exact-version` or `--max-version`, which bounds each library named.
    var bound: ?Valued = null;
    // A switch that a library here would have to answer.
    var odd: ?S = null;
    var at: usize = 0;
    while (at < args.len) : (at += 1) {
        const arg = args[at];
        if (valuedAt(args, at)) |v| {
            at += v.len - 1;
            if (v.op.len == 0) {
                odd = v.name;
            } else {
                bound = v;
                exists = true;
            }
        } else if (!mem.startsWith(u8, arg, "-")) {
            continue;
        } else if (mem.eql(u8, arg, "--modversion")) {
            modversion = true;
        } else if (mem.eql(u8, arg, "--cflags")) {
            cflags = true;
        } else if (mem.eql(u8, arg, "--libs")) {
            libs = true;
        } else if (mem.eql(u8, arg, "--exists")) {
            exists = true;
        } else {
            for ([_]S{
                "--print-errors",      "--short-errors",        "--silence-errors", "--static",
                "--print-system-libs", "--print-system-cflags",
            }) |known| {
                if (mem.eql(u8, arg, known)) break;
            } else odd = arg;
        }
    }
    const words = try wordsOf(a, args);
    var wants: ArrayList(Want) = .empty;
    var i: usize = 0;
    while (i < words.len) {
        const compares = i + 2 < words.len and mem.findAny(u8, words[i + 1], "<>=") == 0;
        if (compares) {
            try wants.append(a, .{ .name = words[i], .op = words[i + 1], .version = words[i + 2] });
            i += 3;
        } else {
            try wants.append(
                a,
                if (bound) |b| .{ .name = words[i], .op = b.op, .version = b.value } else .{ .name = words[i] },
            );
            i += 1;
        }
    }
    if (wants.items.len == 0) return .{ .unknown = odd orelse "no library is named" };
    var out: ArrayList(S) = .empty;
    var missing: ArrayList(S) = .empty;
    for (wants.items) |want| {
        const lib = for (have) |lib| {
            if (mem.eql(u8, lib.name, want.name) and satisfies(lib.version, want.op, want.version)) break lib;
        } else {
            try missing.append(
                a,
                if (want.op.len == 0) want.name else try mem.join(a, " ", &.{ want.name, want.op, want.version }),
            );
            continue;
        };
        if (modversion) try out.append(a, lib.version);
        if (cflags and lib.cflags.len != 0) try out.append(a, lib.cflags);
        if (libs and lib.libs.len != 0) try out.append(a, lib.libs);
    }
    if (missing.items.len != 0) return .{ .missing = try mem.join(a, ", ", missing.items) };
    if (odd) |arg| return .{ .unknown = arg };
    if (out.items.len == 0) return .{ .stdout = if (cflags or libs) "\n" else "" };
    return .{ .stdout = try mem.concat(a, u8, &.{ try mem.join(a, if (modversion) "\n" else " ", out.items), "\n" }) };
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
    var xs = mem.tokenizeAny(u8, x, ".-_");
    var ys = mem.tokenizeAny(u8, y, ".-_");
    while (true) {
        const l = xs.next();
        const r = ys.next();
        if (l == null or r == null) return std.math.order(@intFromBool(l != null), @intFromBool(r != null));
        const order = if (fmt.parseInt(u64, l.?, 10)) |n| blk: {
            break :blk std.math.order(n, fmt.parseInt(u64, r.?, 10) catch break :blk mem.order(u8, l.?, r.?));
        } else |_| mem.order(u8, l.?, r.?);
        if (order != .eq) return order;
    }
}

test "rust.host pkg-config knows the tool set's libraries and names what is missing" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const have = [_]Library{.{ .name = "glib-2.0", .version = "2.66.1", .cflags = "-I/g", .libs = "-lglib-2.0" }};
    for ([_]struct { []const S, Answer }{
        .{
            &.{ "--libs", "--cflags", "glib-2.0", "glib-2.0 >= 2.9" },
            .{ .stdout = "-I/g -lglib-2.0 -I/g -lglib-2.0\n" },
        },
        .{ &.{ "--modversion", "glib-2.0" }, .{ .stdout = "2.66.1\n" } },
        .{ &.{ "--exists", "glib-2.0", ">=", "2.66" }, .{ .stdout = "" } },
        .{ &.{ "--libs", "glib-2.0 >= 2.70", "gio-2.0" }, .{ .missing = "glib-2.0 >= 2.70, gio-2.0" } },
        .{ &.{ "--atleast-version=3", "glib-2.0" }, .{ .missing = "glib-2.0 >= 3" } },
        // The value of an option can also be the next argument, which names no library.
        .{ &.{ "--atleast-version", "2.9.4", "glib-2.0" }, .{ .stdout = "" } },
        .{ &.{ "--atleast-version", "3", "glib-2.0" }, .{ .missing = "glib-2.0 >= 3" } },
        .{ &.{ "--exact-version", "2.66.1", "glib-2.0" }, .{ .stdout = "" } },
        .{ &.{ "--max-version=2.60", "glib-2.0" }, .{ .missing = "glib-2.0 <= 2.60" } },
        .{ &.{ "--variable", "prefix", "glib-2.0" }, .{ .unknown = "--variable" } },
        .{ &.{"--atleast-version"}, .{ .unknown = "--atleast-version" } },
        .{ &.{"--version"}, .{ .unknown = "--version" } },
        .{ &.{ "--libs-only-L", "glib-2.0" }, .{ .unknown = "--libs-only-L" } },
        .{ &.{ "--variable=prefix", "gio-2.0" }, .{ .missing = "gio-2.0" } },
    }) |case| try testing.expectEqualDeep(case[1], try answer(a, &have, case[0]));
    // What the driver looks up is what `answer` reads.
    for ([_]struct { []const S, []const S }{
        .{ &.{ "--atleast-version", "2.9.4", "libxml-2.0" }, &.{"libxml-2.0"} },
        .{ &.{ "--libs", "glib-2.0 >= 2.9", "gio-2.0", "--max-version=3" }, &.{ "glib-2.0", "gio-2.0" } },
    }) |case| try testing.expectEqualDeep(case[1], try asks(a, case[0]));
}

test "rust.host pkg-config reads this machine's .pc files and records what they said" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "libzip.pc",
        .data = "prefix=/usr\nlibdir=${prefix}/lib/" ++
            triple ++
            "\nincludedir=${prefix}/include\n\nName: libzip\nVersion: 1.7.3\nRequires.private: zlib\nRequires: zlib >= 1.2\nLibs: -L${libdir} -lzip\nCflags: -I${includedir} -I${libdir}/libzip/include\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "zlib.pc", .data = "prefix=/usr\nVersion: 1.3\nLibs: -lz\nCflags:\n" });
    const found = try machine(a, t.io, &.{dir}, "libzip");
    const lib = found.library.?;
    try t.expectEqualStrings("1.7.3", lib.version);
    try t.expectEqualStrings("-lzip -lz", lib.libs);
    try t.expectEqualStrings("-I/usr/lib/" ++ triple ++ "/libzip/include", lib.cflags);
    try t.expectEqualDeep(Answer{ .stdout = "1.7.3\n" }, try answer(a, &.{lib}, &.{ "--modversion", "libzip" }));
    // A change of one file it read, and a library that is not there, give other answers.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "zlib.pc", .data = "prefix=/usr\nVersion: 1.3.1\nLibs: -lz\n" });
    try t.expect(!mem.eql(u8, &found.digest, &(try machine(a, t.io, &.{dir}, "libzip")).digest));
    const none = try machine(a, t.io, &.{dir}, "oniguruma");
    try t.expectEqual(null, none.library);
    try t.expect(!mem.eql(u8, &none.digest, &(try machine(a, t.io, &.{dir}, "icu-uc")).digest));
}

test "rust.host pkg-config takes only a file name for the name of a library, also from another library" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "places");
    try tmp.dir.createDirPath(t.io, "out");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/x.pc", .data = "Version: 1\nCflags: -I/usr\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "places/x.pc", .data = "Version: 1\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "places/asks.pc", .data = "Version: 1\nRequires: ../out/x\n" });
    const dirs = [_]S{try std.fs.path.join(a, &.{ root, "places" })};
    try t.expect((try machine(a, t.io, &dirs, "x")).library != null);
    const own = try std.fs.path.join(a, &.{ root, "out", "x" });
    for ([_]S{
        "../out/x", "./x",                      own,     "",
        ".",        "..",                       "x\x00", "..\\out\\x",
        "C:x",      &@as([300]u8, @splat('x')), "asks",
    }) |name| {
        try t.expectEqual(null, (try machine(a, t.io, &dirs, name)).library);
    }
}

test "rust.host pkg-config lets the C compiler read only directories of the system's packages" {
    const t = testing;
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "open.pc",
        .data = "Version: 1\nCflags: -I${sysroot}/ -I/ -I/usr -I/usr/ -I/usr/../etc -I/opt -I/etc -I/home -I. -I -I/usr/lib/ -I/usr/lib/../lib -I/usr/none-of-it -I/usr/lib\n",
    });
    const lib = (try machine(a, t.io, &.{root}, "open")).library.?;
    try t.expectEqualDeep(&[_]S{"/usr/lib"}, try headers(a, t.io, lib));
    const absent = try std.fs.path.join(a, &.{ root, "absent" });
    try t.expectEqualDeep(&[_]S{root}, try present(a, t.io, &.{ absent, root }));
    const mine = try fmt.allocPrint(a, "-I{s}", .{root});
    if (!mem.startsWith(u8, root, "/usr/") and !mem.startsWith(u8, root, "/opt/"))
        try t.expectEqual(0, (try headers(a, t.io, .{ .name = "x", .version = "1", .cflags = mine })).len);
}

test "rust.host pkg-config answers for Linux alone what every promised system has" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const have = of("aarch64-unknown-linux-gnu");
    for ([_]struct { []const S, Answer }{
        .{ &.{ "--libs", "--cflags", "alsa" }, .{ .stdout = "-lasound\n" } },
        .{ &.{ "--modversion", "alsa" }, .{ .stdout = "1.2.6.1\n" } },
        .{ &.{ "--libs", "x11-xcb", "xi >= 1.7" }, .{ .stdout = "-lX11-xcb -lX11 -lxcb -lXi\n" } },
        .{ &.{ "--libs", "alsa >= 1.2.9" }, .{ .missing = "alsa >= 1.2.9" } },
        .{ &.{ "--libs", "alsa", "jack" }, .{ .missing = "jack" } },
    }) |case| try testing.expectEqualDeep(case[1], try answer(a, have, case[0]));
    for ([_]S{ "aarch64-apple-darwin", "x86_64-pc-windows-msvc", "x86_64-unknown-linux-musl" }) |target| {
        try testing.expectEqualDeep(Answer{ .missing = "alsa" }, try answer(a, of(target), &.{ "--libs", "alsa" }));
    }
}

test "rust.host pkg-config asks this machine only for a program that runs on it" {
    const t = testing;
    try t.expectEqual(builtin.os.tag == .linux, here(@tagName(builtin.cpu.arch) ++ "-unknown-linux-gnu"));
    const other = if (builtin.cpu.arch == .x86_64) "aarch64-unknown-linux-gnu" else "x86_64-unknown-linux-gnu";
    for ([_]S{
        other,                   "x86_64-unknown-linux-musl", "aarch64-apple-darwin",
        "x86_64-pc-windows-gnu", "wasm32-unknown-unknown",
    }) |target| {
        try t.expect(!here(target));
    }
}
