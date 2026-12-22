//! Which C toolchain commands a build script gets, and how each becomes a call
//! of the pinned Zig. The confinement bounds what a call can reach. This list
//! keeps out what would change the tool itself, and a flag that nobody looked
//! at is refused by name: a script takes a failed status for an answer.
const std = @import("std");
const S = []const u8;
const A = std.mem.Allocator;

/// Names that the shim is installed under besides `rustc`. Clang is what answers to all of them.
pub const names = [_]S{ "cc", "c++", "clang", "clang++", "gcc", "g++", "ar", "ranlib" };

/// One command as the shim wrote it down. The script can write anything here.
/// `files` are those that a `rustc` command names.
pub const Request = struct { program: S, cwd: S, args: []const S, files: []const @import("probes.zig").File = &.{} };

pub const Call = struct {
    /// `TARGET` of the script.
    target: S,
    source: S,
    out: S,
    /// Stands for /dev/null, which Zig cannot replace by its output.
    nowhere: S,
};

pub const Refused = error{ OutOfMemory, UnknownNativeTool, UnsupportedNativeFlag, UnsupportedNativeTarget, InvalidNativeArgument, NativeOutputOutsideOutDir };

/// What follows `zig`. `why` names the argument of a refusal.
pub fn argv(a: A, call: Call, r: Request, why: *S) Refused![]const S {
    why.* = r.program;
    const index = for (names, 0..) |name, i| {
        if (std.mem.eql(u8, name, r.program)) break i;
    } else return error.UnknownNativeTool;
    for (r.args) |arg| {
        why.* = arg;
        // The tool would read more arguments from a file that nobody checked.
        if (std.mem.findScalar(u8, arg, 0) != null or std.mem.startsWith(u8, arg, "@")) return error.InvalidNativeArgument;
    }
    return switch (index) {
        0, 2, 4 => compiler(a, "cc", call, r, why),
        1, 3, 5 => compiler(a, "c++", call, r, why),
        6, 7 => archiver(a, names[index], call, r, why),
        else => unreachable,
    };
}

fn starts(arg: S, list: []const S) ?S {
    for (list) |prefix| if (std.mem.startsWith(u8, arg, prefix)) return prefix;
    return null;
}

fn equals(arg: S, list: []const S) bool {
    for (list) |item| if (std.mem.eql(u8, arg, item)) return true;
    return false;
}

fn compiler(a: A, mode: S, call: Call, r: Request, why: *S) Refused![]const S {
    var target = call.target;
    var version: S = "";
    var out: std.ArrayList(S) = .empty;
    var i: usize = 0;
    while (i < r.args.len) : (i += 1) {
        const arg = r.args[i];
        why.* = arg;
        // A command line names the target in clang's words, and Zig has its own.
        if (equals(arg, &.{ "-target", "--target", "-arch" })) {
            i += 1;
            if (i == r.args.len) return error.InvalidNativeArgument;
            why.* = r.args[i];
            if (std.mem.eql(u8, arg, "-arch")) {
                const same: S = if (std.mem.startsWith(u8, target, "aarch64-") or std.mem.startsWith(u8, target, "arm64")) "arm64" else "x86_64";
                if (!std.mem.eql(u8, r.args[i], same)) return error.UnsupportedNativeTarget;
            } else target = r.args[i];
        } else if (starts(arg, &.{"--target="})) |prefix| {
            target = arg[prefix.len..];
        } else if (starts(arg, &.{ "-mmacosx-version-min=", "-mmacos-version-min=" })) |prefix| {
            version = arg[prefix.len..];
        } else if (starts(arg, &.{"-o"}) != null) {
            i += @intFromBool(arg.len == 2);
            if (i == r.args.len) return error.InvalidNativeArgument;
            why.* = r.args[i];
            const name = if (arg.len == 2) r.args[i] else arg[2..];
            const to = if (std.mem.eql(u8, name, "/dev/null")) call.nowhere else name;
            if (to.ptr != call.nowhere.ptr and !try within(a, call.out, r.cwd, to)) return error.NativeOutputOutsideOutDir;
            try out.appendSlice(a, &.{ "-o", to });
        } else if (equals(arg, &.{ "-I", "-isystem", "-iquote", "-idirafter", "-include", "-imacros", "-x", "-MF", "-MT", "-MQ", "-D", "-U", "-L" })) {
            i += 1;
            if (i == r.args.len) return error.InvalidNativeArgument;
            try out.appendSlice(a, &.{ arg, r.args[i] });
        } else if (equals(arg, &.{ "-c", "-E", "-S", "-w", "-pipe", "-pthread", "-nostdinc", "-nostdinc++", "-nostdlibinc", "-nostdlib", "-MD", "-MMD", "-MP", "-MG", "-M", "-MM", "-v", "-?", "--version", "-dumpversion", "-dumpmachine", "-dM", "-P", "-C", "-ansi", "-pedantic", "-pedantic-errors", "-Wa,--noexecstack", "-Wa,-mbranches-within-32B-boundaries", "-static", "-xassembler-with-cpp", "-xc", "-xc++", "-xobjective-c", "-xobjective-c++", "-z relro", "-z now", "-z noexecstack" }) or (arg.len != 0 and arg[0] != '-')) {
            try out.append(a, arg);
        } else {
            // Each names a program, a plugin, or a second set of flags.
            if (starts(arg, &.{ "-Wl,", "-Wa,", "-Wp,", "-fplugin", "-fpass-plugin", "-fuse-ld", "-fmodule", "-fprofile", "-fsanitize-", "-fcrash", "-ftrain", "-fembed", "-mllvm", "-mlinker" }) != null) return error.UnsupportedNativeFlag;
            if (starts(arg, &.{ "-O", "-W", "-f", "-m", "-g", "-std=", "-stdlib=", "-D", "-U", "-I", "-isystem", "-include", "-l", "-L" }) == null) return error.UnsupportedNativeFlag;
            try out.append(a, arg);
        }
    }
    why.* = target;
    // With a target alone Zig prints it and then builds a program in the package.
    for (r.args) |arg| if (std.mem.eql(u8, arg, "--version")) return a.dupe(S, &.{ mode, "-target", try zigTarget(a, target, version), "--version", "-E" });
    var args: std.ArrayList(S) = .empty;
    try args.appendSlice(a, &.{
        mode,
        "-target",
        try zigTarget(a, target, version),
        // Zig turns it on, and clang does not.
        "-fno-sanitize=undefined",
        // Two runs in two directories give the same bytes.
        try std.mem.concat(a, u8, &.{ "-ffile-prefix-map=", call.out, "=out" }),
        try std.mem.concat(a, u8, &.{ "-ffile-prefix-map=", call.source, "=src" }),
    });
    try args.appendSlice(a, out.items);
    return args.items;
}

fn archiver(a: A, mode: S, call: Call, r: Request, why: *S) Refused![]const S {
    var args: std.ArrayList(S) = .empty;
    try args.append(a, mode);
    var files = r.args;
    if (std.mem.eql(u8, mode, "ar")) {
        if (files.len == 0) return error.InvalidNativeArgument;
        why.* = files[0];
        if (std.mem.eql(u8, files[0], "--version")) return a.dupe(S, &.{ "ar", "--version" });
        for (std.mem.trimStart(u8, files[0], "-")) |c| if (std.mem.findScalar(u8, "rcqsuvDUS", c) == null) return error.UnsupportedNativeFlag;
        try args.append(a, files[0]);
        files = files[1..];
    }
    for (files, 0..) |file, i| {
        why.* = file;
        if (file.len == 0 or file[0] == '-') return error.UnsupportedNativeFlag;
        if (i == 0 and !try within(a, call.out, r.cwd, file)) return error.NativeOutputOutsideOutDir;
        try args.append(a, file);
    }
    return args.items;
}

fn within(a: A, root: S, cwd: S, path: S) error{OutOfMemory}!bool {
    const full = try std.fs.path.resolvePosix(a, &.{ cwd, path });
    return std.mem.startsWith(u8, full, root) and full.len > root.len and full[root.len] == '/';
}

/// Only targets whose headers the pinned Zig brings with it.
fn zigTarget(a: A, triple: S, version: S) Refused!S {
    var parts = std.mem.splitScalar(u8, triple, '-');
    const arch = parts.first();
    const cpu: S = if (equals(arch, &.{ "aarch64", "arm64" })) "aarch64" else if (std.mem.eql(u8, arch, "x86_64")) "x86_64" else return error.UnsupportedNativeTarget;
    if (!std.mem.eql(u8, parts.next() orelse "", "apple")) return error.UnsupportedNativeTarget;
    const os = parts.next() orelse "";
    const prefix = starts(os, &.{ "darwin", "macosx", "macos" }) orelse return error.UnsupportedNativeTarget;
    if (parts.next() != null) return error.UnsupportedNativeTarget;
    // A number after darwin counts kernels, not releases.
    const release = if (version.len != 0) version else if (std.mem.eql(u8, prefix, "darwin")) "" else os[prefix.len..];
    for (release) |c| if (!std.ascii.isDigit(c) and c != '.') return error.UnsupportedNativeTarget;
    return std.mem.concat(a, u8, &.{ cpu, "-macos", if (release.len == 0) "" else ".", release });
}

test "rust.host native tool passes known flags in Zig's words and refuses the rest" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const t = std.testing;
    const call: Call = .{ .target = "aarch64-apple-darwin", .source = "/s", .out = "/o", .nowhere = "/n" };
    const head = "-fno-sanitize=undefined -ffile-prefix-map=/o=out -ffile-prefix-map=/s=src";
    const good = [_]struct { S, S, S }{
        .{ "cc", "-O3 -I include -include/s/x.h -DX=1 --target=arm64-apple-macosx -mmacosx-version-min=11.0 -c a.c -o /o/a.o", "cc -target aarch64-macos.11.0 " ++ head ++ " -O3 -I include -include/s/x.h -DX=1 -c a.c -o /o/a.o" },
        .{ "clang++", "-arch arm64 -std=c++17 -E x.cc", "c++ -target aarch64-macos " ++ head ++ " -std=c++17 -E x.cc" },
        .{ "cc", "--target=x86_64-apple-macosx10.12 -c a.c", "cc -target x86_64-macos.10.12 " ++ head ++ " -c a.c" },
        .{ "cc", "-c a.c -o /dev/null", "cc -target aarch64-macos " ++ head ++ " -c a.c -o /n" },
        .{ "cc", "-c a.c -o/o/a.o", "cc -target aarch64-macos " ++ head ++ " -c a.c -o /o/a.o" },
        .{ "cc", "-static -xobjective-c -fobjc-exceptions -c a.m", "cc -target aarch64-macos " ++ head ++ " -static -xobjective-c -fobjc-exceptions -c a.m" },
        .{ "cc", "--version", "cc -target aarch64-macos --version -E" },
        .{ "ar", "cqD /o/liba.a /o/a.o", "ar cqD /o/liba.a /o/a.o" },
        .{ "ranlib", "/o/liba.a", "ranlib /o/liba.a" },
    };
    var why: S = "";
    for (good) |case| {
        const args = try argv(a, call, .{ .program = case[0], .cwd = "/s", .args = try words(a, case[1]) }, &why);
        try t.expectEqualStrings(case[2], try std.mem.join(a, " ", args));
    }
    const bad = [_]struct { S, S, anyerror }{
        .{ "ld", "", error.UnknownNativeTool },
        .{ "cc", "@flags", error.InvalidNativeArgument },
        .{ "cc", "-c a.c -o ../o/../s/a.o", error.NativeOutputOutsideOutDir },
        .{ "cc", "-c a.c -o/s/a.o", error.NativeOutputOutsideOutDir },
        .{ "cc", "-c a.c -o /out/a.o", error.NativeOutputOutsideOutDir },
        .{ "ar", "cq liba.a a.o", error.NativeOutputOutsideOutDir },
        .{ "ar", "x /o/liba.a", error.UnsupportedNativeFlag },
        .{ "cc", "--target=wasm32-unknown-unknown -c a.c", error.UnsupportedNativeTarget },
        .{ "cc", "-arch x86_64 -c a.c", error.UnsupportedNativeTarget },
        .{ "cc", "-c -", error.UnsupportedNativeFlag },
    };
    for (bad) |case| try t.expectError(case[2], argv(a, call, .{ .program = case[0], .cwd = "/s", .args = try words(a, case[1]) }, &why));
    for ([_]S{ "-fplugin=x.so", "-Xclang", "-B/bin", "--sysroot=/", "-Wl,-x", "-mllvm", "-fuse-ld=/bin/sh", "-specs=x", "--config=x" }) |flag| {
        try t.expectError(error.UnsupportedNativeFlag, argv(a, call, .{ .program = "cc", .cwd = "/s", .args = &.{ flag, "-c", "a.c" } }, &why));
        try t.expectEqualStrings(flag, why);
    }
}

fn words(a: A, text: S) ![]const S {
    var out: std.ArrayList(S) = .empty;
    var it = std.mem.tokenizeScalar(u8, text, ' ');
    while (it.next()) |word| try out.append(a, word);
    return out.items;
}
