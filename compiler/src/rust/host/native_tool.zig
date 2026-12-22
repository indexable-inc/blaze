//! The worker grants two driver entry points, never the Zig binary or PATH.
//! The broker runs argv inside confinement. This module performs no execution.
const std = @import("std");
const Env = @import("../package/model.zig").Env;
const S = []const u8;
const A = std.mem.Allocator;

pub const Language = enum { c, cpp };
pub const Mode = enum { link, object, preprocess };

pub const Request = struct {
    language: Language,
    mode: Mode,
    input: S,
    output: S,
    depfile: S,
    flags: []const S = &.{},
};

/// The installer supplies the measured digest of the immutable tool tree
/// (driver, libraries, wrappers and sysroot), independent of the expected pin.
pub const Grant = struct {
    pin: [32]u8,
    measured: [32]u8,
    zig: S,
    cc: S,
    cxx: S,
    sysroot: S,
    rust_target: S,
    zig_target: S,

    fn validate(g: Grant) !void {
        if (!std.mem.eql(u8, &g.pin, &g.measured)) return error.NativeToolPinMismatch;
        for ([_]S{ g.zig, g.cc, g.cxx, g.sysroot }) |path| try absolute(path);
        if (std.mem.eql(u8, g.cc, g.cxx) or std.mem.eql(u8, g.cc, g.zig) or std.mem.eql(u8, g.cxx, g.zig)) return error.NativeToolAlias;
        for ([_]S{ g.rust_target, g.zig_target }) |target| {
            if (target.len == 0 or target[0] == '-') return error.InvalidNativeTarget;
            for (target) |c| if (!std.ascii.isAlphanumeric(c) and std.mem.findScalar(u8, "_-.", c) == null) return error.InvalidNativeTarget;
        }
    }

    pub fn environment(g: Grant, a: A, host: S, target: S) ![]const Env {
        try g.validate();
        if (!std.mem.eql(u8, target, g.rust_target)) return error.NativeToolTargetMismatch;
        const scope: S = if (std.mem.eql(u8, host, target)) "HOST" else "TARGET";
        const suffix = try std.mem.replaceOwned(u8, a, target, "-", "_");
        var out: std.ArrayList(Env) = .empty;
        for ([_]S{ "CC", "CXX" }, [_]S{ g.cc, g.cxx }) |key, path| {
            try out.append(a, .{ .name = key, .value = path });
            try out.append(a, .{ .name = try std.fmt.allocPrint(a, "{s}_{s}", .{ scope, key }), .value = path });
            try out.append(a, .{ .name = try std.fmt.allocPrint(a, "{s}_{s}", .{ key, target }), .value = path });
            if (!std.mem.eql(u8, target, suffix)) try out.append(a, .{ .name = try std.fmt.allocPrint(a, "{s}_{s}", .{ key, suffix }), .value = path });
        }
        return out.items;
    }
};

fn absolute(path: S) !void {
    if (path.len < 2 or path[0] != '/' or std.mem.findScalar(u8, path, 0) != null) return error.InvalidNativePath;
    var it = std.mem.splitScalar(u8, path[1..], '/');
    while (it.next()) |part| {
        if (part.len == 0 or std.mem.eql(u8, part, ".") or std.mem.eql(u8, part, "..")) return error.InvalidNativePath;
    }
}

/// The broker resolves input and output paths against its grants before calling.
/// Link probes use the driver's own linker selection on every target.
pub fn argv(a: A, grant: ?Grant, r: Request) ![]const S {
    const g = grant orelse return error.NativeToolNotGranted;
    try g.validate();
    if (!std.mem.eql(u8, r.input, "-")) try absolute(r.input);
    try absolute(r.output);
    try absolute(r.depfile);
    var args: std.ArrayList(S) = .empty;
    try args.appendSlice(a, &.{ g.zig, if (r.language == .c) "cc" else "c++", "-target", g.zig_target, "--sysroot", g.sysroot, "-MD", "-MF", r.depfile });
    switch (r.mode) {
        .link => {},
        .object => try args.append(a, "-c"),
        .preprocess => try args.append(a, "-E"),
    }
    next: for (r.flags) |arg| {
        if (std.mem.findScalar(u8, arg, 0) != null) return error.InvalidNativeArgument;
        for ([_]S{ "-O0", "-O1", "-O2", "-O3", "-Os", "-Oz", "-g", "-fPIC", "-Wall", "-Wextra", "-Werror", "-Wno-unused-parameter" }) |allowed| {
            if (std.mem.eql(u8, arg, allowed)) {
                try args.append(a, arg);
                continue :next;
            }
        }
        for ([_]S{ "-D", "-U", "-std=" }) |prefix| {
            if (arg.len > prefix.len and std.mem.startsWith(u8, arg, prefix)) {
                try args.append(a, arg);
                continue :next;
            }
        }
        return error.UnsupportedNativeFlag;
    }
    try args.appendSlice(a, &.{ "-x", if (r.language == .c) "c" else "c++", r.input, "-o", r.output });
    return args.items;
}

/// Record keys only. Callers resolve actual reads beneath the immutable root
/// separately, since lexical normalization cannot enforce symlink confinement.
pub fn headerKey(a: A, root: S, path: S) !S {
    try absolute(root);
    if (!std.mem.startsWith(u8, path, root) or path.len <= root.len or path[root.len] != '/') return error.HeaderOutsideSysroot;
    if (std.mem.findScalar(u8, path, 0) != null) return error.InvalidNativePath;
    const relative = path[root.len + 1 ..];
    const buf = try a.alloc(u8, relative.len);
    errdefer a.free(buf);
    var n: usize = 0;
    var parts = std.mem.tokenizeScalar(u8, relative, '/');
    while (parts.next()) |part| {
        if (std.mem.eql(u8, part, ".")) continue;
        if (std.mem.eql(u8, part, "..")) {
            if (n == 0) return error.HeaderOutsideSysroot;
            n = std.mem.findScalarLast(u8, buf[0..n], '/') orelse 0;
            continue;
        }
        if (n != 0) {
            buf[n] = '/';
            n += 1;
        }
        @memcpy(buf[n..][0..part.len], part);
        n += part.len;
    }
    if (n == 0) return error.EmptyNativeHeader;
    return a.realloc(buf, n);
}

test "rust.host native tool plans C link, Linux C++ headers and host macro dependency" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const mac = "aarch64-apple-darwin";
    const linux = "aarch64-unknown-linux-gnu";
    const cases = [_]struct { program: S, language: Language, mode: Mode, target: S, key: S, flags: []const S }{
        .{ .program = "int main(void) {return 0;}", .language = .c, .mode = .link, .target = mac, .key = "CC", .flags = &.{ "-O3", "-Wno-unused-parameter" } },
        .{ .program = "#include <vector>\nint f(){return std::vector<int>{5}.front();}", .language = .cpp, .mode = .object, .target = linux, .key = "TARGET_CXX", .flags = &.{"-std=c++17"} },
        .{ .program = "int add(int n){return n+1;}", .language = .c, .mode = .object, .target = mac, .key = "CC_aarch64_apple_darwin", .flags = &.{"-fPIC"} },
    };
    for (cases) |c| {
        var g: Grant = .{
            .pin = @splat(1),
            .measured = @splat(1),
            .zig = "/tools/zig",
            .cc = "/proxy/cc",
            .cxx = "/proxy/c++",
            .sysroot = "/usr",
            .rust_target = c.target,
            .zig_target = if (std.mem.eql(u8, c.target, mac)) "aarch64-macos" else "aarch64-linux-gnu",
        };
        const env = try g.environment(a, mac, c.target);
        for (env) |entry| {
            if (std.mem.eql(u8, entry.name, c.key)) {
                try std.testing.expectEqualStrings(if (c.language == .c) g.cc else g.cxx, entry.value);
                break;
            }
        } else return error.MissingCompiler;
        var r = Request{ .language = c.language, .mode = c.mode, .input = "-", .output = "/out/test", .depfile = "/out/test.d", .flags = c.flags };
        const args = try argv(a, g, r);
        try std.testing.expectEqualStrings(g.zig, args[0]);
        try std.testing.expectEqualStrings(if (c.language == .c) "cc" else "c++", args[1]);
        try std.testing.expectEqualStrings(g.zig_target, args[3]);
        try std.testing.expectEqualStrings(g.sysroot, args[5]);
        try std.testing.expectEqualStrings(r.depfile, args[8]);
        try std.testing.expectEqual(std.mem.startsWith(u8, c.program, "int main"), !std.mem.eql(u8, args[9], "-c"));
        for (args) |arg| try std.testing.expect(!std.mem.startsWith(u8, arg, "-fuse-ld="));
        if (@import("builtin").os.tag == .macos) if (std.testing.environ.getPosix("BLAZE_HOST_FIXTURE")) |root| {
            var actual = g;
            actual.zig = std.testing.environ.getPosix("BLAZE_HOST_ZIG") orelse return error.MissingFixtureCompiler;
            actual.sysroot = std.testing.environ.getPosix(if (c.language == .cpp) "BLAZE_HOST_LIBC" else "BLAZE_HOST_SDK") orelse return error.MissingFixtureSysroot;
            const io = std.testing.io;
            const dir = std.Io.Dir.cwd();
            var request = r;
            request.input = try std.fs.path.join(a, &.{ root, c.key });
            request.output = try std.mem.concat(a, u8, &.{ request.input, ".bin" });
            request.depfile = try std.mem.concat(a, u8, &.{ request.input, ".d" });
            try dir.writeFile(io, .{ .sub_path = request.input, .data = c.program, .flags = .{ .exclusive = true } });
            const run = try std.process.run(a, io, .{ .argv = try argv(a, actual, request) });
            if (!run.term.success()) {
                std.debug.print("native driver {s} {s}\n", .{ c.key, run.stderr });
                return error.FixtureCompileFailed;
            }
            const output = try dir.readFileAlloc(io, request.output, a, .limited(8 << 20));
            try std.testing.expect(std.mem.startsWith(u8, output, if (c.language == .cpp) "\x7fELF" else "\xcf\xfa\xed\xfe"));
            const dependencies = try dir.readFileAlloc(io, request.depfile, a, .limited(4 << 20));
            try std.testing.expect(std.mem.find(u8, dependencies, request.input) != null);
            if (c.language == .cpp) try std.testing.expect(std.mem.find(u8, dependencies, "/vector") != null);
        };
        try std.testing.expectError(error.NativeToolNotGranted, argv(a, null, r));
        r.flags = &.{"@options"};
        try std.testing.expectError(error.UnsupportedNativeFlag, argv(a, g, r));
        g.measured[0] = 2;
        try std.testing.expectError(error.NativeToolPinMismatch, argv(a, g, r));
    }
    try std.testing.expectEqualStrings("include/aarch64-linux-gnu/c++/13/bits/c++allocator.h", try headerKey(a, "/usr", "/usr/lib/gcc/aarch64-linux-gnu/13/../../../../include/aarch64-linux-gnu/c++/13/bits/c++allocator.h"));
    for ([_]S{ "/usr2/h", "/usr/../usr/h", "/usr/lib/../../h", "include/h" }) |path| try std.testing.expectError(error.HeaderOutsideSysroot, headerKey(a, "/usr", path));
}
