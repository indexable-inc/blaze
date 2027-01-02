//! Runs one build script, macro program or C compiler on Windows inside an AppContainer with job limits.
//! Matches the command-line contract and status codes of `linux_worker.zig`.
const std = @import("std");
const builtin = @import("builtin");
const windows_box = @import("windows_box.zig");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;
const process = std.process;
const ascii = std.ascii;

/// As in `linux_worker.zig` and `worker.c`.
pub const Status = enum(u8) {
    done = 0,
    arguments = 64,
    preparation = 65,
    directory = 66,
    confinement = 67,
    variable = 68,
    image = 69,
    entry = 70,
    supervisor = 71,
    failed = 72,
    clock = 73,
    memory = 74,
    busy = 75,
    processes = 76,
    tool_killed = 77,
    processor = 78,
    file_size = 79,
};

const max_processes: u64 = 1024;

const Job = struct {
    limits: windows_box.HostLimits,
    image: S,
    args: []const S,
    cwd: S,
    out: S,
    env: process.Environ.Map,
    read: []const S,
    shared_read: []const S,
    write: []const S,
    starts: ?[]const S,
    allow_starts_dirs: ?[]const S,
    stdin_file: ?S = null,
};

pub fn main(init: process.Init) u8 {
    if (builtin.os.tag != .windows) @compileError("windows_worker is for Windows");
    const a = init.arena.allocator();
    const args = init.minimal.args.toSlice(a) catch return @backingInt(Status.preparation);
    const job = parse(a, args, init.environ_map) catch |err| {
        std.debug.print("{t}\n", .{err});
        return @backingInt(switch (err) {
            error.HostArguments => Status.arguments,
            error.HostVariable => .variable,
            error.HostLibrary => .entry,
            error.OutOfMemory => .preparation,
        });
    };
    const code = windows_box.run(a, init.io, .{
        .program = job.image,
        .args = job.args,
        .cwd = job.cwd,
        .env = &job.env,
        .read = job.read,
        .shared_read = job.shared_read,
        .write = job.write,
        .starts = job.starts,
        .allow_starts_dirs = job.allow_starts_dirs,
        .limits = job.limits,
        .stdin_file = job.stdin_file,
        .null_stdin = job.stdin_file == null,
    }) catch |err| {
        std.debug.print("{t}\n", .{err});
        return @backingInt(switch (err) {
            error.ConfinementFailed => Status.confinement,
            error.OutOfMemory, error.InvalidWtf8 => .preparation,
        });
    };
    if (code == 0) {
        const over = exceedsFileLimit(a, init.io, job.out, job.limits.file) catch |err| {
            std.debug.print("{t}\n", .{err});
            return @backingInt(Status.supervisor);
        };
        if (over) return @backingInt(Status.file_size);
    }
    return @intCast(@min(code, 255));
}

fn exceedsFileLimit(a: A, io: Io, out: S, max_bytes: u64) !bool {
    var dir = try Io.Dir.cwd().openDir(io, out, .{ .iterate = true });
    defer dir.close(io);
    var walk = try dir.walk(a);
    defer walk.deinit();
    while (try walk.next(io)) |entry| {
        if (entry.kind != .file) continue;
        const info = try dir.statFile(io, entry.path, .{ .follow_symlinks = false });
        if (info.size > max_bytes) return true;
    }
    return false;
}

fn insideStore(store: S, path: S) bool {
    const root = mem.trimEnd(u8, store, "/\\");
    if (root.len == 0 or !fs.path.isAbsolute(path) or !fs.path.isAbsolute(store)) return false;
    if (path.len <= root.len) return false;
    if (!ascii.startsWithIgnoreCase(path, root)) return false;
    if (!fs.path.isSep(path[root.len])) return false;
    var it = mem.splitAny(u8, path[root.len + 1 ..], "/\\");
    while (it.next()) |part| {
        if (part.len == 0 or mem.eql(u8, part, ".") or mem.eql(u8, part, "..")) return false;
    }
    return true;
}

fn validHome(path: S) bool {
    if (!fs.path.isAbsolute(path)) return false;
    if (fs.path.isSep(path[path.len - 1])) return false;
    const disk = fs.path.diskDesignatorWindows(path);
    const tail = path[disk.len..];
    if (tail.len < 2 or !fs.path.isSep(tail[0])) return false;
    var parts = mem.splitAny(u8, tail[1..], "/\\");
    while (parts.next()) |part| {
        if (part.len == 0 or mem.eql(u8, part, ".") or mem.eql(u8, part, "..")) return false;
    }
    return true;
}

fn pathCharEq(a: u8, b: u8) bool {
    if (fs.path.isSep(a) and fs.path.isSep(b)) return true;
    return ascii.toLower(a) == ascii.toLower(b);
}

fn samePath(a: S, b: S) bool {
    if (a.len != b.len) return false;
    for (a, b) |ca, cb| if (!pathCharEq(ca, cb)) return false;
    return true;
}

fn isUnderPath(path: S, base: S) bool {
    if (path.len <= base.len) return false;
    for (path[0..base.len], base) |ca, cb| if (!pathCharEq(ca, cb)) return false;
    return fs.path.isSep(path[base.len]);
}

fn overlaps(x: S, y: S) bool {
    return samePath(x, y) or isUnderPath(x, y) or isUnderPath(y, x);
}

fn parse(a: A, args: []const [:0]const u8, parent_env: *const process.Environ.Map) !Job {
    if (args.len < 5) return error.HostArguments;
    var numbers: [6]u64 = undefined;
    var it = mem.splitScalar(u8, args[1], ',');
    for (&numbers) |*n| {
        n.* = fmt.parseInt(u64, it.next() orelse return error.HostArguments, 10) catch return error.HostArguments;
    }
    if (it.next() != null) return error.HostArguments;
    if (numbers[0] == 0 or numbers[5] == 0 or numbers[5] > max_processes) return error.HostArguments;
    const image: S = args[2];
    const source: S = args[3];
    const out: S = args[4];
    var rest = args[5..];

    var read: ArrayList(S) = .empty;
    var write: ArrayList(S) = .empty;
    try read.append(a, source);
    try write.append(a, out);

    var limits: windows_box.HostLimits = .{
        .cpu = numbers[0],
        .file = numbers[1],
        .wall = numbers[2],
        .all = numbers[3],
        .memory = numbers[4],
        .processes = @intCast(numbers[5]),
    };
    var cwd: S = source;
    var starts: ?[]const S = null;
    var allow_starts_dirs: ?ArrayList(S) = null;
    var library_path: ?S = null;
    var shims_dir: ?S = null;
    var tools_dir: ?S = null;
    var tool_store: ?S = null;
    var home_dir: ?S = null;
    var stdin_file: ?S = null;

    if (rest.len > 2 and is(rest[0], "+tool")) {
        limits.tool = true;
        const store: S = rest[1];
        tool_store = store;
        cwd = rest[2];
        try write.append(a, store);
        starts = try a.dupe(S, &.{image});
        rest = rest[3..];
        if (rest.len > 0 and is(rest[0], "+stdin")) {
            if (rest.len < 2 or !insideStore(store, rest[1])) return error.HostArguments;
            stdin_file = rest[1];
            rest = rest[2..];
        }
        if (rest.len > 0 and rest[0].len > 0 and rest[0][0] == '+') return error.HostArguments;
    } else if (rest.len > 0 and is(rest[0], "+exec")) {
        rest = rest[1..];
        if (rest.len > 1 and is(rest[0], "+library")) {
            library_path = rest[1];
            try read.append(a, rest[1]);
            rest = rest[2..];
            if (rest.len > 0 and is(rest[0], "+tools")) return error.HostArguments;
        }
        if (rest.len > 2 and is(rest[0], "+tools")) {
            const shims: S = rest[1];
            const broker: S = rest[2];
            const ask_dir = try fs.path.join(a, &.{ broker, "ask" });
            const answer_dir = try fs.path.join(a, &.{ broker, "answer" });
            limits.ask_dir = ask_dir;
            shims_dir = shims;
            tools_dir = broker;
            try read.append(a, shims);
            try read.append(a, answer_dir);
            try write.append(a, ask_dir);
            var allowed: ArrayList(S) = .empty;
            try allowed.appendSlice(a, &.{ shims, out });
            rest = rest[3..];
            while (rest.len != 0 and is(rest[0], "+exec-read")) {
                if (rest.len < 2 or !fs.path.isAbsolute(rest[1])) return error.HostArguments;
                try read.append(a, rest[1]);
                try allowed.append(a, rest[1]);
                rest = rest[2..];
            }
            allow_starts_dirs = allowed;
        }
        if (rest.len != 0 and is(rest[0], "+home")) {
            if (rest.len < 2 or !validHome(rest[1])) return error.HostArguments;
            const dir: S = rest[1];
            for (read.items) |p| if (overlaps(dir, p)) return error.HostArguments;
            for (write.items) |p| if (overlaps(dir, p)) return error.HostArguments;
            if (overlaps(dir, image)) return error.HostArguments;
            if (library_path) |p| if (overlaps(dir, p)) return error.HostArguments;
            if (shims_dir) |p| if (overlaps(dir, p)) return error.HostArguments;
            if (tools_dir) |p| if (overlaps(dir, p)) return error.HostArguments;
            home_dir = dir;
            try write.append(a, dir);
            rest = rest[2..];
        }
    } else return error.HostLibrary;
    if (rest.len != 0 and (is(rest[0], "+exec") or is(rest[0], "+tools") or is(rest[0], "+library") or
        is(rest[0], "+exec-read") or is(rest[0], "+home")))
    {
        return error.HostArguments;
    }

    while (rest.len != 0 and fs.path.isAbsolute(rest[0])) : (rest = rest[1..]) {
        if (home_dir) |dir| if (overlaps(dir, rest[0])) return error.HostArguments;
        try read.append(a, rest[0]);
    }
    if (rest.len != 0 and (is(rest[0], "+exec-read") or is(rest[0], "+home"))) return error.HostArguments;

    var env: process.Environ.Map = .init(a);
    while (rest.len != 0 and !(limits.tool and is(rest[0], "--"))) : (rest = rest[1..]) {
        try setVar(&env, rest[0]);
    }
    if (!limits.tool) {
        try env.put("CARGO_MANIFEST_DIR", source);
        try env.put("OUT_DIR", out);
        if (home_dir) |dir| {
            try env.put("HOME", dir);
            try env.put("USERPROFILE", dir);
            try env.put("LOCALAPPDATA", try fs.path.join(a, &.{ dir, "local" }));
            try env.put("XDG_CACHE_HOME", try fs.path.join(a, &.{ dir, "cache" }));
        }
    }
    if (tools_dir) |broker| {
        try env.put("BLAZE_TOOLS", broker);
    }
    // Windows CreateProcessW fails with ERROR_ENVVAR_NOT_FOUND (203) for AppContainer children without LOCALAPPDATA.
    if (env.get("LOCALAPPDATA") == null) {
        try env.put("LOCALAPPDATA", try fs.path.join(a, &.{ tool_store orelse out, "local" }));
    }
    for ([_]S{ "SystemRoot", "WINDIR" }) |name| {
        if (env.get(name) == null) {
            if (parent_env.get(name)) |val| try env.put(name, val);
        }
    }

    var child_args: []const S = &.{};
    var shared_read: ArrayList(S) = .empty;
    if (limits.tool) {
        if (env.get("ZIG_LIB_DIR")) |zig_lib| {
            var kept: ArrayList(S) = .empty;
            for (read.items) |p| {
                if (ascii.eqlIgnoreCase(p, zig_lib)) {
                    try shared_read.append(a, p);
                } else {
                    try kept.append(a, p);
                }
            }
            read = kept;
        }
        if (rest.len == 0) return error.HostArguments;
        // Skip the leading "--" delimiter so the tool's argv[0] (e.g. "cc") becomes Zig's first argument.
        rest = rest[1..];
        const words = try a.alloc(S, rest.len);
        for (words, rest) |*to, word| to.* = word;
        child_args = words;
    }

    return .{
        .limits = limits,
        .image = image,
        .args = child_args,
        .cwd = cwd,
        .out = out,
        .env = env,
        .read = read.items,
        .shared_read = shared_read.items,
        .write = write.items,
        .starts = starts,
        .allow_starts_dirs = if (allow_starts_dirs) |allowed| allowed.items else null,
        .stdin_file = stdin_file,
    };
}

fn is(word: S, option: S) bool {
    return mem.eql(u8, word, option);
}

fn setVar(env: *process.Environ.Map, pair: S) !void {
    const end = mem.findScalar(u8, pair, '=') orelse return error.HostVariable;
    const name = pair[0..end];
    if (name.len == 0 or
        ascii.startsWithIgnoreCase(name, "LD_") or
        ascii.startsWithIgnoreCase(name, "DYLD_"))
    {
        return error.HostVariable;
    }
    try env.put(name, pair[end + 1 ..]);
}

test "rust.host windows worker parses script, macro, and tool invocations" {
    if (builtin.os.tag != .windows) return error.SkipZigTest;
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var parent: process.Environ.Map = .init(a);
    try parent.put("SystemRoot", "C:\\Windows");
    try parent.put("WINDIR", "C:\\Windows");
    try parent.put("LOCALAPPDATA", "C:\\Users\\secret\\AppData\\Local");
    try parent.put("USERPROFILE", "C:\\Users\\secret");

    const script = try parse(a, &.{
        "worker.exe",
        "120,67108864,180000000000,3600000000000,268435456,16",
        "C:\\bin\\script.exe",
        "C:\\ws\\pkg",
        "C:\\ws\\out",
        "+exec",
        "+tools",
        "C:\\store\\bin",
        "C:\\ws\\out.tools",
        "+exec-read",
        "C:\\ws\\tool-dep",
        "C:\\ws\\dep",
        "FOO=bar",
    }, &parent);
    try t.expect(!script.limits.tool);
    try t.expectEqual(16, script.limits.processes);
    try t.expectEqualStrings("C:\\ws\\pkg", script.cwd);
    try t.expectEqualStrings("C:\\ws\\out.tools\\ask", script.limits.ask_dir.?);
    try t.expectEqualStrings("C:\\ws\\out.tools", script.env.get("BLAZE_TOOLS").?);
    try t.expectEqualStrings("C:\\ws\\pkg", script.env.get("CARGO_MANIFEST_DIR").?);
    try t.expectEqualStrings("C:\\ws\\out", script.env.get("OUT_DIR").?);
    try t.expectEqualStrings("bar", script.env.get("FOO").?);
    try t.expectEqualStrings("C:\\Windows", script.env.get("SystemRoot").?);
    try t.expectEqualStrings("C:\\ws\\out\\local", script.env.get("LOCALAPPDATA").?);
    try t.expectEqual(null, script.env.get("USERPROFILE"));
    try t.expectEqual(5, script.read.len);
    try t.expectEqual(2, script.write.len);
    try t.expectEqual(3, script.allow_starts_dirs.?.len);
    try t.expectEqualStrings("C:\\ws\\tool-dep", script.allow_starts_dirs.?[2]);
    try t.expectEqual(null, script.starts);

    const macro = try parse(a, &.{
        "worker.exe",
        "120,67108864,180000000000,3600000000000,536870912,16",
        "C:\\bin\\macro.exe",
        "C:\\ws\\m",
        "C:\\ws\\mout",
        "+exec",
        "+library",
        "C:\\bin\\blaze-macro-host.dll",
        "A=1",
    }, &parent);
    try t.expectEqual(2, macro.read.len);
    try t.expectEqualStrings("C:\\bin\\blaze-macro-host.dll", macro.read[1]);
    try t.expectEqual(null, macro.allow_starts_dirs);
    try t.expectEqual(null, macro.starts);

    const tool = try parse(a, &.{
        "worker.exe",
        "600,1073741824,600000000000,600000000000,4294967296,256",
        "C:\\zig\\zig.exe",
        "C:\\ws\\pkg",
        "C:\\ws\\out",
        "+tool",
        "C:\\cache",
        "C:\\ws\\pkg",
        "+stdin",
        "C:\\cache\\stdin",
        "C:\\ws\\dep",
        "C:\\zig\\lib",
        "ZIG_LIB_DIR=C:\\zig\\lib",
        "--",
        "cc",
        "-c",
        "a.c",
    }, &parent);
    try t.expect(tool.limits.tool);
    try t.expectEqual(256, tool.limits.processes);
    try t.expectEqualStrings("C:\\ws\\pkg", tool.cwd);
    try t.expectEqualStrings("C:\\zig\\zig.exe", tool.starts.?[0]);
    try t.expectEqualStrings("C:\\cache\\stdin", tool.stdin_file.?);
    try t.expectEqual(2, tool.write.len);
    try t.expectEqualStrings("C:\\cache", tool.write[1]);
    try t.expectEqual(2, tool.read.len);
    try t.expectEqualStrings("C:\\ws\\pkg", tool.read[0]);
    try t.expectEqualStrings("C:\\ws\\dep", tool.read[1]);
    try t.expectEqual(1, tool.shared_read.len);
    try t.expectEqualStrings("C:\\zig\\lib", tool.shared_read[0]);
    try t.expectEqual(3, tool.args.len);
    try t.expectEqualStrings("cc", tool.args[0]);
    try t.expectEqual(null, tool.env.get("OUT_DIR"));
    try t.expectEqualStrings("C:\\cache\\local", tool.env.get("LOCALAPPDATA").?);

    try t.expectError(error.HostArguments, parse(a, &.{
        "worker.exe",
        "0,67108864,180000000000,3600000000000,268435456,16",
        "C:\\bin\\script.exe",
        "C:\\ws\\pkg",
        "C:\\ws\\out",
        "+exec",
    }, &parent));
    try t.expectError(error.HostArguments, parse(a, &.{
        "worker.exe",
        "120,67108864,180000000000,3600000000000,268435456,0",
        "C:\\bin\\script.exe",
        "C:\\ws\\pkg",
        "C:\\ws\\out",
        "+exec",
    }, &parent));
    try t.expectError(error.HostArguments, parse(a, &.{
        "worker.exe",
        "120,67108864,180000000000,3600000000000,268435456,1025",
        "C:\\bin\\script.exe",
        "C:\\ws\\pkg",
        "C:\\ws\\out",
        "+exec",
    }, &parent));
    try t.expectError(error.HostArguments, parse(a, &.{
        "worker.exe",
        "600,1073741824,600000000000,600000000000,4294967296,256",
        "C:\\zig\\zig.exe",
        "C:\\ws\\pkg",
        "C:\\ws\\out",
        "+tool",
        "C:\\cache",
        "C:\\ws\\pkg",
        "+stdin",
        "C:\\cache\\..\\secret",
        "--",
        "cc",
    }, &parent));
    for ([_][:0]const u8{ "C:\\cache\\.", "C:\\cache\\\\stdin", "C:\\cache\\" }) |bad_stdin| {
        try t.expectError(error.HostArguments, parse(a, &.{
            "worker.exe",
            "600,1073741824,600000000000,600000000000,4294967296,256",
            "C:\\zig\\zig.exe",
            "C:\\ws\\pkg",
            "C:\\ws\\out",
            "+tool",
            "C:\\cache",
            "C:\\ws\\pkg",
            "+stdin",
            bad_stdin,
            "--",
            "cc",
        }, &parent));
    }
    try t.expectError(error.HostVariable, parse(a, &.{
        "worker.exe",
        "120,67108864,180000000000,3600000000000,268435456,16",
        "C:\\bin\\script.exe",
        "C:\\ws\\pkg",
        "C:\\ws\\out",
        "+exec",
        "ld_preload=x",
    }, &parent));

    const with_home = try parse(a, &.{
        "worker.exe",
        "120,67108864,180000000000,3600000000000,268435456,16",
        "C:\\bin\\script.exe",
        "C:\\ws\\pkg",
        "C:\\ws\\out",
        "+exec",
        "+tools",
        "C:\\store\\bin",
        "C:\\ws\\out.tools",
        "+home",
        "C:\\ws\\out.home",
        "C:\\ws\\dep",
        "HOME=C:\\host\\should-override",
        "USERPROFILE=C:\\host\\should-override",
        "LOCALAPPDATA=C:\\host\\should-override",
        "XDG_CACHE_HOME=C:\\host\\cache",
    }, &parent);
    try t.expectEqualStrings("C:\\ws\\out.home", with_home.env.get("HOME").?);
    try t.expectEqualStrings("C:\\ws\\out.home", with_home.env.get("USERPROFILE").?);
    try t.expectEqualStrings("C:\\ws\\out.home\\local", with_home.env.get("LOCALAPPDATA").?);
    try t.expectEqualStrings("C:\\ws\\out.home\\cache", with_home.env.get("XDG_CACHE_HOME").?);
    try t.expectEqual(3, with_home.write.len);
    try t.expectEqualStrings("C:\\ws\\out.home", with_home.write[2]);
    try t.expectEqual(2, with_home.allow_starts_dirs.?.len);

    const bad_home = [_][]const [:0]const u8{
        &.{ "worker.exe", "1,1,1,1,1,16", "C:\\bin\\s.exe", "C:\\ws\\a", "C:\\ws\\out", "+exec", "+home" },
        &.{ "worker.exe", "1,1,1,1,1,16", "C:\\bin\\s.exe", "C:\\ws\\a", "C:\\ws\\out", "+exec", "+home", "rel" },
        &.{ "worker.exe", "1,1,1,1,1,16", "C:\\bin\\s.exe", "C:\\ws\\a", "C:\\ws\\out", "+exec", "+home", "C:\\" },
        &.{
            "worker.exe", "1,1,1,1,1,16", "C:\\bin\\s.exe", "C:\\ws\\a", "C:\\ws\\out", "+exec",
            "+home",      "C:\\ws\\h\\",
        },
        &.{
            "worker.exe", "1,1,1,1,1,16",  "C:\\bin\\s.exe", "C:\\ws\\a", "C:\\ws\\out", "+exec",
            "+home",      "C:\\ws\\..\\h",
        },
        &.{
            "worker.exe", "1,1,1,1,1,16", "C:\\bin\\s.exe", "C:\\ws\\a", "C:\\ws\\out", "+exec",
            "+home",      "C:\\ws\\out",
        },
        &.{
            "worker.exe", "1,1,1,1,1,16", "C:\\bin\\s.exe",   "C:\\ws\\a", "C:\\ws\\out",
            "+exec",      "+home",        "C:\\ws\\OUT\\sub",
        },
        &.{ "worker.exe", "1,1,1,1,1,16", "C:\\bin\\s.exe", "C:\\ws\\a", "C:\\ws\\out", "+exec", "+home", "C:\\ws\\a" },
        &.{
            "worker.exe", "1,1,1,1,1,16",   "C:\\bin\\s.exe", "C:\\ws\\a", "C:\\ws\\out", "+exec",
            "+home",      "C:\\bin\\s.exe",
        },
        &.{
            "worker.exe", "1,1,1,1,1,16", "C:\\bin\\s.exe", "C:\\ws\\a", "C:\\ws\\out", "+exec",
            "+home",      "C:\\ws\\h",    "C:\\ws\\h",
        },
        &.{
            "worker.exe", "1,1,1,1,1,16", "C:\\bin\\s.exe", "C:\\ws\\a", "C:\\ws\\out", "+tool",
            "C:\\c",      "C:\\ws\\a",    "+home",          "C:\\ws\\h", "--",          "cc",
        },
        &.{
            "worker.exe",  "1,1,1,1,1,16", "C:\\bin\\s.exe", "C:\\ws\\a", "C:\\ws\\out", "+exec",
            "C:\\ws\\dep", "+home",        "C:\\ws\\h",
        },
        &.{
            "worker.exe",  "1,1,1,1,1,16", "C:\\bin\\s.exe",   "C:\\ws\\a", "C:\\ws\\out", "+exec",
            "C:\\ws\\dep", "+exec-read",   "C:\\ws\\tool-dep",
        },
    };
    for (bad_home) |argv| try t.expectError(error.HostArguments, parse(a, argv, &parent));
}
