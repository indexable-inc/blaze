//! What `pkg-config` answers. It knows the system libraries of `fast/system_libraries.zig`, and never those of the
//! machine. A script that wanted one that is not here may fail for it, and then its refusal names it.
const std = @import("std");
const system = @import("../../fast/system_libraries.zig");
const S = []const u8;
const A = std.mem.Allocator;

/// A part of the tool set. Its digest covers every field.
pub const Library = struct { name: S, version: S, cflags: S = "", libs: S = "" };

/// What a program for this system may load.
pub fn of(target: S) []const Library {
    return if (std.mem.endsWith(u8, target, "-linux-gnu")) &linux else &.{};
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

test "rust.host pkg-config answers for Linux alone what every promised system has" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const have = of("aarch64-unknown-linux-gnu");
    for ([_]struct { []const S, Answer }{
        .{ &.{ "--libs", "--cflags", "alsa" }, .{ .stdout = "-lasound\n" } },
        .{ &.{ "--modversion", "alsa" }, .{ .stdout = "1.2.6.1\n" } },
        .{ &.{ "--libs", "x11-xcb", "xi >= 1.7" }, .{ .stdout = "-lX11-xcb -lX11 -lxcb -lXi\n" } },
        .{ &.{ "--libs", "alsa >= 1.2.9" }, .{ .missing = "alsa >= 1.2.9" } },
        .{ &.{ "--libs", "alsa", "jack" }, .{ .missing = "jack" } },
    }) |case| try std.testing.expectEqualDeep(case[1], try answer(a, have, case[0]));
    for ([_]S{ "aarch64-apple-darwin", "x86_64-pc-windows-msvc", "x86_64-unknown-linux-musl" }) |target| {
        try std.testing.expectEqualDeep(Answer{ .missing = "alsa" }, try answer(a, of(target), &.{ "--libs", "alsa" }));
    }
}
