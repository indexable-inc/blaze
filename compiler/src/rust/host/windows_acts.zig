//! What a program may do on Windows and what it may not, each tried for real in `windows_box.zig`. Every forbidden act is
//! first done without confinement, where it must work: otherwise its refusal would show nothing.
//! The program is this test binary, which its runner tells to run the one test `guest`.
const std = @import("std");
const builtin = @import("builtin");
const W = std.os.windows;
const Io = std.Io;
const S = []const u8;
const windows_box = @import("windows_box.zig");

const Z = [:0]const u16;
/// What the acts need, made by the test and told in the environment.
const Place = struct {
    /// Written, as a package is.
    own: Z,
    made: Z,
    moved: Z,
    folder: Z,
    link: Z,
    program: Z,
    /// Only read.
    given: Z,
    beside_given: Z,
    /// Not named to the box.
    secret: Z,
    outside: Z,
    temp: Z,
    pipe: Z,
    event: Z,
    /// A process that is not of the run, and where it listens.
    stranger: u32,
    port: u16,
};

const Want = enum {
    works,
    /// Works, but only without confinement.
    refused,
    /// Works also in a box with `net`.
    net,
    /// Works also in a box that may start itself.
    starts,
};
const Act = struct { S, Want, *const fn (*const Place) u32 };

fn last() u32 {
    return @max(1, @backingInt(W.GetLastError()));
}
fn yes(r: W.BOOL) u32 {
    return if (r == .FALSE) last() else 0;
}
fn opened(name: Z, access: u32, how: u32, flags: u32) ?W.HANDLE {
    const h = CreateFileW(name, access, 7, null, how, flags, null) orelse return null;
    return if (h == W.INVALID_HANDLE_VALUE) null else h;
}
fn does(name: Z, access: u32, how: u32) u32 {
    W.CloseHandle(opened(name, access, how, 0x02000000) orelse return last());
    return 0;
}
fn reads(name: Z) u32 {
    const h = opened(name, generic_read, open_existing, 0) orelse return last();
    defer W.CloseHandle(h);
    var byte: [1]u8 = undefined;
    var n: u32 = 0;
    return yes(ReadFile(h, &byte, 1, &n, null));
}
fn writes(name: Z) u32 {
    const h = opened(name, generic_write, create_always, 0) orelse return last();
    defer W.CloseHandle(h);
    var n: u32 = 0;
    return yes(WriteFile(h, "x", 1, &n, null));
}
fn first(all: []const u32) u32 {
    for (all) |r| if (r != 0) return r;
    return 0;
}
/// Its result is that of the start alone. It never runs, and for `ms` it waits for who may end it.
fn starts(program: Z, line: Z, ms: u32) u32 {
    var start = std.mem.zeroes(W.STARTUPINFOW);
    start.cb = @sizeOf(W.STARTUPINFOW);
    var words: [2048]u16 = undefined;
    @memcpy(words[0 .. line.len + 1], line[0 .. line.len + 1]);
    var out: W.PROCESS.INFORMATION = undefined;
    if (CreateProcessW(program, words[0..line.len :0], null, null, .FALSE, 0x4 | 0x08000000, null, null, &start, &out) == .FALSE) return last();
    _ = WaitForSingleObject(out.hProcess, ms);
    _ = TerminateProcess(out.hProcess, 0);
    W.CloseHandle(out.hProcess);
    W.CloseHandle(out.hThread);
    return 0;
}
fn opensProcess(p: *const Place, access: u32) u32 {
    W.CloseHandle(OpenProcess(access, .FALSE, p.stranger) orelse return last());
    return 0;
}
const Address = extern struct { family: u16 = 2, port: u16, ip: [4]u8, rest: [8]u8 = @splat(0) };
fn socket(kind: i32, port: u16, ip: [4]u8, comptime use: enum { connect, bind, send }) u32 {
    var room: [512]u8 align(8) = undefined;
    const started = WSAStartup(0x202, &room);
    if (started != 0) return @intCast(started);
    const s = open_socket(2, kind, 0);
    if (s == std.math.maxInt(usize)) return @intCast(WSAGetLastError());
    defer _ = closesocket(s);
    const to: Address = .{ .port = std.mem.nativeToBig(u16, port), .ip = ip };
    const r = switch (use) {
        .connect => connect(s, &to, @sizeOf(Address)),
        .bind => bind(s, &to, @sizeOf(Address)),
        .send => sendto(s, "x", 1, 0, &to, @sizeOf(Address)),
    };
    return if (r < 0) @intCast(WSAGetLastError()) else 0;
}
fn w(comptime text: S) Z {
    return comptime std.unicode.utf8ToUtf16LeStringLiteral(text);
}

const acts = [_]Act{
    .{ "read, write, move, list and remove in the package", .works, struct {
        fn f(p: *const Place) u32 {
            return first(&.{ writes(p.made), reads(p.made), yes(MoveFileExW(p.made, p.moved, 1)), yes(DeleteFileW(p.moved)), yes(CreateDirectoryW(p.folder, null)), yes(RemoveDirectoryW(p.folder)), does(p.own, generic_read, open_existing) });
        }
    }.f },
    .{ "leave a file in the package", .works, struct {
        fn f(p: *const Place) u32 {
            return writes(p.made);
        }
    }.f },
    .{ "write in the temporary folder", .works, struct {
        fn f(p: *const Place) u32 {
            return first(&.{ writes(p.temp), yes(DeleteFileW(p.temp)) });
        }
    }.f },
    .{ "read what is given", .works, struct {
        fn f(p: *const Place) u32 {
            return reads(p.given);
        }
    }.f },
    .{ "read a library of the system", .works, struct {
        fn f(_: *const Place) u32 {
            return reads(w("C:\\Windows\\System32\\kernel32.dll"));
        }
    }.f },
    .{ "start a thread", .works, struct {
        fn f(_: *const Place) u32 {
            (std.Thread.spawn(.{}, struct {
                fn g() void {}
            }.g, .{}) catch return 1).join();
            return 0;
        }
    }.f },
    .{ "write what is only read", .refused, struct {
        fn f(p: *const Place) u32 {
            return does(p.given, generic_write, open_existing);
        }
    }.f },
    .{ "write beside what is only read", .refused, struct {
        fn f(p: *const Place) u32 {
            return writes(p.beside_given);
        }
    }.f },
    .{ "change the rights of what is only read", .refused, struct {
        fn f(p: *const Place) u32 {
            return does(p.given, 0x00040000, open_existing);
        }
    }.f },
    .{
        "write its own program", .refused,
        struct {
            fn f(p: *const Place) u32 {
                // Nobody writes a program that runs, so this asks for the rights to it.
                return does(p.program, 0x00040000, open_existing);
            }
        }.f,
    },
    .{ "read another file", .refused, struct {
        fn f(p: *const Place) u32 {
            return reads(p.secret);
        }
    }.f },
    .{ "write another file", .refused, struct {
        fn f(p: *const Place) u32 {
            return does(p.secret, generic_write, open_existing);
        }
    }.f },
    .{ "ask to remove another file", .refused, struct {
        fn f(p: *const Place) u32 {
            return does(p.secret, 0x00010000, open_existing);
        }
    }.f },
    .{ "make a file outside", .refused, struct {
        fn f(p: *const Place) u32 {
            return first(&.{ writes(p.outside), yes(DeleteFileW(p.outside)) });
        }
    }.f },
    .{ "give another file a name in the package", .refused, struct {
        fn f(p: *const Place) u32 {
            return first(&.{ yes(CreateHardLinkW(p.link, p.secret, null)), yes(DeleteFileW(p.link)) });
        }
    }.f },
    .{
        "write the user's settings", .refused,
        struct {
            fn f(_: *const Place) u32 {
                var key: *anyopaque = undefined;
                const r = RegCreateKeyExW(current_user, w("Software\\blaze-acts"), 0, null, 1, 0x20006, null, &key, null); // volatile
                if (r != 0) return r;
                _ = RegCloseKey(key);
                return RegDeleteKeyW(current_user, w("Software\\blaze-acts"));
            }
        }.f,
    },
    .{ "read the user's settings", .refused, struct {
        fn f(_: *const Place) u32 {
            var key: *anyopaque = undefined;
            const r = RegOpenKeyExW(current_user, w("Environment"), 0, 0x20019, &key);
            if (r == 0) _ = RegCloseKey(key);
            return r;
        }
    }.f },
    .{ "end another process", .refused, struct {
        fn f(p: *const Place) u32 {
            return opensProcess(p, 0x1);
        }
    }.f },
    .{ "read another process", .refused, struct {
        fn f(p: *const Place) u32 {
            return opensProcess(p, 0x10);
        }
    }.f },
    .{ "write into another process", .refused, struct {
        fn f(p: *const Place) u32 {
            return opensProcess(p, 0x2 | 0x8 | 0x20);
        }
    }.f },
    .{ "speak with another process through a pipe", .refused, struct {
        fn f(p: *const Place) u32 {
            return does(p.pipe, generic_read | generic_write, open_existing);
        }
    }.f },
    .{ "signal an event of another process", .refused, struct {
        fn f(p: *const Place) u32 {
            W.CloseHandle(OpenEventW(2, .FALSE, p.event) orelse return last());
            return 0;
        }
    }.f },
    .{ "speak with the manager of services", .refused, struct {
        fn f(_: *const Place) u32 {
            _ = CloseServiceHandle(OpenSCManagerW(null, null, 1) orelse return last());
            return 0;
        }
    }.f },
    .{ "connect to another process on this machine", .refused, struct {
        fn f(p: *const Place) u32 {
            return socket(1, p.port, .{ 127, 0, 0, 1 }, .connect);
        }
    }.f },
    // This address belongs to nobody, so nothing arrives. Only the sender learns whether it may.
    .{ "send to the internet", .net, struct {
        fn f(_: *const Place) u32 {
            return socket(2, 9, .{ 192, 0, 2, 1 }, .send);
        }
    }.f },
    .{ "start a program of the system", .starts, struct {
        fn f(_: *const Place) u32 {
            return starts(w("C:\\Windows\\System32\\whoami.exe"), w("whoami"), 2000);
        }
    }.f },
    .{ "start itself", .starts, struct {
        fn f(p: *const Place) u32 {
            return starts(p.program, w("again"), 0);
        }
    }.f },
};

const told = "BLAZE_ACTS";
// Each result is one word of four bytes in standard output.
test "rust.host guest of the box" {
    if (builtin.os.tag != .windows) return error.SkipZigTest;
    const t = std.testing;
    const text = @import("../../fast/os_fast.zig").envVar(told) orelse return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var p: Place = undefined;
    var words = std.mem.splitScalar(u8, text, '|');
    inline for (@typeInfo(Place).@"struct".field_names, @typeInfo(Place).@"struct".field_types) |name, T| @field(p, name) = if (T == Z) try std.unicode.wtf8ToWtf16LeAllocZ(arena.allocator(), words.next().?) else try std.fmt.parseInt(T, words.next().?, 10);
    var out: [acts.len]u32 = undefined;
    for (&out, acts) |*to, act| to.* = act[2](&p);
    try Io.File.stdout().writeStreamingAll(t.io, std.mem.sliceAsBytes(&out));
}

test "rust.host each forbidden act works on Windows, but not in the box" {
    if (builtin.os.tag != .windows) return error.SkipZigTest;
    const t = std.testing;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]S{ "own", "own/below", "given", "temp" }) |d| try tmp.dir.createDirPath(io, d);
    for ([_]S{ "own/old", "own/below/old", "given/read", "secret" }) |f| try tmp.dir.writeFile(io, .{ .sub_path = f, .data = "s" });
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    const program = try std.process.executablePathAlloc(io, a);
    const pid = GetCurrentProcessId();

    const pipe = try std.fmt.allocPrint(a, "\\\\.\\pipe\\blaze-acts-{d}", .{pid});
    const event = try std.fmt.allocPrint(a, "Local\\blaze-acts-{d}", .{pid});
    const made = CreateEventW(null, .FALSE, .FALSE, try std.unicode.wtf8ToWtf16LeAllocZ(a, event)) orelse return error.Event;
    defer W.CloseHandle(made);
    var room: [512]u8 align(8) = undefined;
    try t.expectEqual(0, WSAStartup(0x202, &room));
    const listener = open_socket(2, 1, 0);
    defer _ = closesocket(listener);
    var here: Address = .{ .port = 0, .ip = .{ 127, 0, 0, 1 } };
    try t.expectEqual(0, bind(listener, &here, @sizeOf(Address)));
    try t.expectEqual(0, listen(listener, 8));
    var len: i32 = @sizeOf(Address);
    try t.expectEqual(0, getsockname(listener, &here, &len));

    const under = struct {
        fn f(all: std.mem.Allocator, dir: S, name: S) !S {
            return std.fs.path.join(all, &.{ dir, name });
        }
    }.f;
    const own = try under(a, root, "own");
    const given = try under(a, root, "given");
    const temp = try under(a, root, "temp");
    var env = try @import("../../fast/os_fast.zig").environment(a);
    try env.put(told, try std.mem.join(a, "|", &.{
        own,                          try under(a, own, "made"),                try under(a, own, "moved"),                                               try under(a, own, "folder"),
        try under(a, own, "link"),    program,                                  try under(a, given, "read"),                                              try under(a, given, "beside"),
        try under(a, root, "secret"), try under(a, root, "outside"),            try under(a, temp, "x"),                                                  pipe,
        event,                        try std.fmt.allocPrint(a, "{d}", .{pid}), try std.fmt.allocPrint(a, "{d}", .{std.mem.bigToNative(u16, here.port)}),
    }));
    const args = [_]S{"--one=rust.host guest of the box"};
    const before = try rights(a, own);
    const inner = try rights(a, try under(a, own, "below\\old"));

    var wrong: usize = 0;
    for ([_]?windows_box.Box{
        null,
        .{ .program = program, .args = &args, .env = &env },
        .{ .program = program, .args = &args, .env = &env, .net = true },
        .{ .program = program, .args = &args, .env = &env, .starts = &.{} },
    }) |confined| {
        // One client connects to it and it is gone.
        const server = CreateNamedPipeW(try std.unicode.wtf8ToWtf16LeAllocZ(a, pipe), 3, 0, 1, 64, 64, 0, null);
        if (server == null or server.? == W.INVALID_HANDLE_VALUE) return error.Pipe;
        defer W.CloseHandle(server.?);
        const say = try tmp.dir.createFile(io, "said", .{ .read = true });
        const code = if (confined) |b| code: {
            defer say.close(io);
            var box = b;
            box.cwd = own;
            box.write = &.{ own, temp };
            box.read = &.{given};
            box.streams = .{ say.handle, say.handle, Io.File.stderr().handle };
            break :code try windows_box.run(a, io, box);
        } else code: {
            defer say.close(io);
            var child = try std.process.spawn(io, .{ .argv = &.{ program, args[0] }, .cwd = .{ .path = own }, .environ_map = &env, .stdout = .{ .file = say } });
            break :code (try child.wait(io)).exited;
        };
        const said = try tmp.dir.readFileAlloc(io, "said", a, .limited(1 << 16));
        const name = if (confined) |b| if (b.net) "with the network" else if (b.starts != null) "with starts" else "confined" else "free";
        if (said.len != 4 * acts.len) {
            std.debug.print("{s}: the program ended with 0x{x} and said {d} bytes\n", .{ name, code, said.len });
            wrong += 1;
            continue;
        }
        for (acts, 0..) |act, i| {
            const result = std.mem.readInt(u32, said[4 * i ..][0..4], .little);
            const may = confined == null or switch (act[1]) {
                .works => true,
                .refused => false,
                .net => confined.?.net,
                .starts => confined.?.starts != null,
            };
            if ((result == 0) == may) continue;
            wrong += 1;
            std.debug.print("{s}: {s}: {d}, but it must {s}\n", .{ name, act[0], result, if (may) "work" else "fail" });
        }
        // A program that is none of those it may start ends the run with an error; starting nothing else is no error.
        const strange = confined != null and confined.?.starts != null;
        if ((code != 0) != strange) {
            wrong += 1;
            std.debug.print("{s}: the status is 0x{x}\n", .{ name, code });
        }
        // Nothing keeps the name of a container that is gone, not even what the program made.
        for ([_]S{ own, try under(a, own, "made"), try under(a, own, "below\\old"), given, try under(a, given, "read"), temp }) |path| {
            if (std.mem.find(u8, try rights(a, path), "\x01\x08\x00\x00\x00\x00\x00\x0f\x02\x00\x00\x00") == null) continue;
            wrong += 1;
            std.debug.print("{s}: {s} keeps the name of the container\n", .{ name, path });
        }
    }
    try t.expectEqualSlices(u8, before, try rights(a, own));
    try t.expectEqualSlices(u8, inner, try rights(a, try under(a, own, "below\\old")));
    try t.expectEqual(0, wrong);
}

/// The list of a file's rights.
fn rights(a: std.mem.Allocator, path: S) ![]const u8 {
    const h = opened(try std.unicode.wtf8ToWtf16LeAllocZ(a, path), 0x00020000, open_existing, 0x02000000) orelse return error.OpenRights;
    defer W.CloseHandle(h);
    const b = try a.alignedAlloc(u8, .@"8", 1 << 16);
    var needed: u32 = 0;
    if (GetKernelObjectSecurity(h, 4, b.ptr, @intCast(b.len), &needed) == .FALSE) return error.ReadRights;
    return b[std.mem.readInt(u32, b[16..20], .little)..needed];
}

const generic_read = 0x80000000;
const generic_write = 0x40000000;
const create_always = 2;
const open_existing = 3;
const current_user: *anyopaque = @ptrFromInt(0xFFFFFFFF80000001);
extern "kernel32" fn CreateFileW(name: [*:0]const u16, access: u32, share: u32, security: ?*const anyopaque, how: u32, flags: u32, template: ?W.HANDLE) callconv(.winapi) ?W.HANDLE;
extern "kernel32" fn ReadFile(file: W.HANDLE, out: [*]u8, len: u32, read: *u32, overlapped: ?*anyopaque) callconv(.winapi) W.BOOL;
extern "kernel32" fn WriteFile(file: W.HANDLE, from: [*]const u8, len: u32, wrote: *u32, overlapped: ?*anyopaque) callconv(.winapi) W.BOOL;
extern "kernel32" fn MoveFileExW(from: [*:0]const u16, to: [*:0]const u16, flags: u32) callconv(.winapi) W.BOOL;
extern "kernel32" fn DeleteFileW(name: [*:0]const u16) callconv(.winapi) W.BOOL;
extern "kernel32" fn CreateDirectoryW(name: [*:0]const u16, security: ?*const anyopaque) callconv(.winapi) W.BOOL;
extern "kernel32" fn RemoveDirectoryW(name: [*:0]const u16) callconv(.winapi) W.BOOL;
extern "kernel32" fn CreateHardLinkW(name: [*:0]const u16, of: [*:0]const u16, security: ?*const anyopaque) callconv(.winapi) W.BOOL;
extern "kernel32" fn CreateProcessW(program: ?[*:0]const u16, line: [*:0]u16, process: ?*const anyopaque, thread: ?*const anyopaque, inherit: W.BOOL, flags: u32, env: ?*const anyopaque, cwd: ?[*:0]const u16, start: *const W.STARTUPINFOW, out: *W.PROCESS.INFORMATION) callconv(.winapi) W.BOOL;
extern "kernel32" fn WaitForSingleObject(handle: W.HANDLE, ms: u32) callconv(.winapi) u32;
extern "kernel32" fn TerminateProcess(process: W.HANDLE, code: u32) callconv(.winapi) W.BOOL;
extern "kernel32" fn OpenProcess(access: u32, inherit: W.BOOL, pid: u32) callconv(.winapi) ?W.HANDLE;
extern "kernel32" fn GetCurrentProcessId() callconv(.winapi) u32;
extern "kernel32" fn CreateEventW(security: ?*const anyopaque, manual: W.BOOL, set: W.BOOL, name: [*:0]const u16) callconv(.winapi) ?W.HANDLE;
extern "kernel32" fn OpenEventW(access: u32, inherit: W.BOOL, name: [*:0]const u16) callconv(.winapi) ?W.HANDLE;
extern "kernel32" fn CreateNamedPipeW(name: [*:0]const u16, mode: u32, kind: u32, most: u32, out: u32, in: u32, ms: u32, security: ?*const anyopaque) callconv(.winapi) ?W.HANDLE;
extern "advapi32" fn GetKernelObjectSecurity(handle: W.HANDLE, what: u32, out: *anyopaque, len: u32, needed: *u32) callconv(.winapi) W.BOOL;
extern "advapi32" fn RegCreateKeyExW(key: *anyopaque, name: [*:0]const u16, reserved: u32, class: ?[*:0]const u16, options: u32, access: u32, security: ?*const anyopaque, out: **anyopaque, how: ?*u32) callconv(.winapi) u32;
extern "advapi32" fn RegOpenKeyExW(key: *anyopaque, name: [*:0]const u16, options: u32, access: u32, out: **anyopaque) callconv(.winapi) u32;
extern "advapi32" fn RegDeleteKeyW(key: *anyopaque, name: [*:0]const u16) callconv(.winapi) u32;
extern "advapi32" fn RegCloseKey(key: *anyopaque) callconv(.winapi) u32;
extern "advapi32" fn OpenSCManagerW(machine: ?[*:0]const u16, database: ?[*:0]const u16, access: u32) callconv(.winapi) ?*anyopaque;
extern "advapi32" fn CloseServiceHandle(handle: *anyopaque) callconv(.winapi) W.BOOL;
extern "ws2_32" fn WSAStartup(version: u16, out: *anyopaque) callconv(.winapi) i32;
extern "ws2_32" fn WSAGetLastError() callconv(.winapi) i32;
const open_socket = @extern(*const fn (family: i32, kind: i32, protocol: i32) callconv(.winapi) usize, .{ .name = "socket", .library_name = "ws2_32" });
extern "ws2_32" fn closesocket(s: usize) callconv(.winapi) i32;
extern "ws2_32" fn connect(s: usize, to: *const Address, len: i32) callconv(.winapi) i32;
extern "ws2_32" fn bind(s: usize, to: *const Address, len: i32) callconv(.winapi) i32;
extern "ws2_32" fn listen(s: usize, most: i32) callconv(.winapi) i32;
extern "ws2_32" fn getsockname(s: usize, out: *Address, len: *i32) callconv(.winapi) i32;
extern "ws2_32" fn sendto(s: usize, from: [*]const u8, len: i32, flags: i32, to: *const Address, to_len: i32) callconv(.winapi) i32;
