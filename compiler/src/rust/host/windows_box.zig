//! Runs one program of a package on Windows so that it reaches only what it is given. It is in an AppContainer with a new
//! random name, which no file and no other process knows: Windows then opens for it only what names that container, or all
//! of them, as the system's own files do. The names are put on the granted folders before it starts and taken off after it
//! ended. A job counts its processes and ends them all. Nothing is installed: Windows never hears the name otherwise.
//! `windows_acts.zig` tries each forbidden act for real.
const std = @import("std");
const builtin = @import("builtin");
const W = std.os.windows;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;

pub const Box = struct {
    /// All paths are canonical, and a folder may also be a file.
    program: S,
    args: []const S,
    /// Null: where this process is.
    cwd: ?S = null,
    env: *const std.process.Environ.Map,
    read: []const S = &.{},
    write: []const S = &.{},
    /// The internet and the local network. Windows gives no container the addresses of this machine.
    net: bool = false,
    /// What it may start beside itself. Null: no process at all.
    starts: ?[]const S = null,
    /// Null: those of this process.
    streams: ?[3]W.HANDLE = null,
};

pub const Error = error{ ConfinementFailed, OutOfMemory, InvalidWtf8, NameTooLong };

/// What the program or, for one that Windows ended, the system said about its end.
pub fn run(a: A, io: Io, box: Box) !u32 {
    if (builtin.os.tag != .windows) @compileError("windows_box is for Windows");
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const scratch = arena.allocator();
    const sid = Sid.container(io);
    var given: Grants = .{ .a = scratch, .io = io, .sid = &sid };
    // The program may have ended the run with an error, but its names go in any case.
    errdefer given.back() catch {};
    try given.give(box.program, .read);
    for (box.read) |p| try given.give(p, .read);
    for (box.write) |p| try given.give(p, .write);
    if (box.starts) |all| for (all) |p| try given.give(p, .read);
    const code = try supervise(scratch, box, &sid);
    try given.back();
    return code;
}

/// A security identifier as Windows keeps it.
const Sid = struct {
    bytes: [68]u8 align(4) = @splat(0),
    len: usize,

    fn of(parts: []const u32) Sid {
        var s: Sid = .{ .len = 8 + 4 * parts.len };
        s.bytes[0] = 1;
        s.bytes[1] = @intCast(parts.len);
        s.bytes[7] = 15; // the authority of app packages
        for (parts, 0..) |p, i| std.mem.writeInt(u32, s.bytes[8 + 4 * i ..][0..4], p, .little);
        return s;
    }
    fn container(io: Io) Sid {
        var parts: [8]u32 = undefined;
        io.random(std.mem.sliceAsBytes(&parts));
        parts[0] = 2;
        return .of(&parts);
    }
    /// As `DeriveCapabilitySidsFromName` has it.
    fn capability(comptime name: S) Sid {
        var wide: [2 * name.len]u8 = undefined;
        for (name, 0..) |c, i| wide[2 * i ..][0..2].* = .{ std.ascii.toUpper(c), 0 };
        var digest: [32]u8 = undefined;
        std.crypto.hash.sha2.Sha256.hash(&wide, &digest, .{});
        var parts: [10]u32 = undefined;
        parts[0..2].* = .{ 3, 1024 };
        for (parts[2..], 0..) |*p, i| p.* = std.mem.readInt(u32, digest[4 * i ..][0..4], .little);
        return .of(&parts);
    }
    fn slice(s: *const Sid) []const u8 {
        return s.bytes[0..s.len];
    }
};

const Entry = struct {
    flags: u8 = 0,
    mask: u32,

    const objects = 1;
    const folders = 2;
    const below_only = 8;
    const all_below = objects | folders;
};
const read_mask = 0x1200A9; // FILE_GENERIC_READ and FILE_GENERIC_EXECUTE
const write_mask = read_mask | 0x120116 | 0x40; // FILE_GENERIC_WRITE and FILE_DELETE_CHILD
const delete = 0x10000;

/// A descriptor with only the list of `old`, a self-relative one, without what names `sid` and with `add` before all else.
/// Null when there is no list, so that nothing is refused to anybody, and when nothing changes.
fn relisted(a: A, old: []const u8, sid: []const u8, add: []const Entry) !?[]align(8) u8 {
    const present = 0x4;
    const control = word(u16, old, 2) orelse return error.InvalidDescriptor;
    const at = word(u32, old, 16) orelse return error.InvalidDescriptor;
    if (control & present == 0 or at == 0) return null;
    if (at > old.len) return error.InvalidDescriptor;
    const list = old[at..];
    const size = word(u16, list, 2) orelse return error.InvalidDescriptor;
    const count = word(u16, list, 4) orelse return error.InvalidDescriptor;
    if (size < 8 or size > list.len) return error.InvalidDescriptor;
    var out: std.ArrayList(u8) = .empty;
    const header = 20;
    try out.appendNTimes(a, 0, header + 8);
    var n: u16 = @intCast(add.len);
    for (add) |e| {
        const from = out.items.len;
        try out.appendNTimes(a, 0, 8 + sid.len);
        const b = out.items[from..];
        b[1] = e.flags;
        std.mem.writeInt(u16, b[2..4], @intCast(b.len), .little);
        std.mem.writeInt(u32, b[4..8], e.mask, .little);
        @memcpy(b[8..], sid);
    }
    var pos: usize = 8;
    var dropped = false;
    for (0..count) |_| {
        const len = word(u16, list[0..size], pos + 2) orelse return error.InvalidDescriptor;
        if (len < 4 or len % 4 != 0 or len > size - pos) return error.InvalidDescriptor;
        const one = list[pos..][0..len];
        pos += len;
        if (one[0] == 0 and one.len == 8 + sid.len and std.mem.eql(u8, one[8..], sid)) {
            dropped = true;
            continue;
        }
        try out.appendSlice(a, one);
        n += 1;
    }
    if (!dropped and add.len == 0) return null;
    const b = out.items;
    b[0] = 1;
    // SE_SELF_RELATIVE and what was so before: protected against its folder, or taken from it, which a request must repeat.
    const inherited = 0x400;
    std.mem.writeInt(u16, b[2..4], 0x8000 | present | (control & (0x1000 | inherited)) | if (control & inherited != 0) @as(u16, 0x100) else 0, .little);
    std.mem.writeInt(u32, b[16..20], header, .little);
    b[header] = list[0];
    std.mem.writeInt(u16, b[header + 2 ..][0..2], std.math.cast(u16, b.len - header) orelse return error.ListTooLong, .little);
    std.mem.writeInt(u16, b[header + 4 ..][0..2], n, .little);
    const aligned = try a.alignedAlloc(u8, .@"8", b.len);
    @memcpy(aligned, b);
    return aligned;
}
fn word(comptime T: type, b: []const u8, at: usize) ?T {
    return if (at + @sizeOf(T) > b.len) null else std.mem.readInt(T, b[at..][0..@sizeOf(T)], .little);
}

const Grants = struct {
    a: A,
    io: Io,
    sid: *const Sid,
    roots: std.ArrayList(S) = .empty,

    const Right = enum { read, write };

    fn give(g: *Grants, path: S, right: Right) !void {
        // Even half of it is taken back.
        try g.roots.append(g.a, path);
        try g.visit(path, right);
    }

    fn back(g: *Grants) !void {
        while (g.roots.pop()) |path| try g.visit(path, null);
    }

    /// Null takes back.
    fn visit(g: *Grants, path: S, right: ?Right) !void {
        const wide = try wideZ(g.a, try std.mem.concat(g.a, u8, &.{ if (std.mem.startsWith(u8, path, "\\\\")) "" else "\\\\?\\", path }));
        const root = CreateFileW(wide, access, share, null, 3, 0x02000000 | 0x00200000, null) // OPEN_EXISTING, BACKUP_SEMANTICS, OPEN_REPARSE_POINT
            orelse return failed("open a granted folder", path);
        if (root == W.INVALID_HANDLE_VALUE) {
            // It removed what it was given.
            if (right == null and (W.GetLastError() == .FILE_NOT_FOUND or W.GetLastError() == .PATH_NOT_FOUND)) return;
            return failed("open a granted folder", path);
        }
        const held = g.lock();
        defer unlock(held);
        try g.below(root, path, right, true);
    }

    /// Two commands that change one list at a time would each lose what the other wrote.
    fn lock(_: *Grants) ?W.HANDLE {
        const m = CreateMutexW(null, .FALSE, std.unicode.utf8ToUtf16LeStringLiteral("Local\\blaze-grants")) orelse return null;
        _ = WaitForSingleObject(m, infinite);
        return m;
    }
    fn unlock(held: ?W.HANDLE) void {
        const m = held orelse return;
        _ = ReleaseMutex(m);
        W.CloseHandle(m);
    }

    /// Closes `handle`. Every entry is opened from its folder's handle, never through a link, so that nothing that a
    /// program put there leads to another place.
    fn below(g: *Grants, handle: W.HANDLE, path: S, right: ?Right, root: bool) !void {
        defer W.CloseHandle(handle);
        var info: FileInformation = undefined;
        if (GetFileInformationByHandle(handle, &info) == .FALSE) return failed("look at", path);
        const reparse = 0x400;
        const directory = 0x10;
        if (info.attributes & reparse != 0) return;
        const folder = info.attributes & directory != 0;
        try g.set(handle, path, right, folder, root);
        if (!folder) return;
        const dir: Io.Dir = .{ .handle = handle };
        var it = dir.iterate();
        while (it.next(g.io) catch |err| {
            std.debug.print("blaze: list {s}: {t}\n", .{ path, err });
            return error.ConfinementFailed;
        }) |entry| {
            const wide = try std.unicode.wtf8ToWtf16LeAlloc(g.a, entry.name);
            defer g.a.free(wide);
            var name: W.UNICODE_STRING = .{ .Length = @intCast(2 * wide.len), .MaximumLength = @intCast(2 * wide.len), .Buffer = wide.ptr };
            const attributes: W.OBJECT.ATTRIBUTES = .{ .RootDirectory = handle, .ObjectName = &name };
            var status: W.IO_STATUS_BLOCK = undefined;
            var child: W.HANDLE = undefined;
            // SYNCHRONOUS_IO_NONALERT, OPEN_FOR_BACKUP_INTENT, OPEN_REPARSE_POINT
            const opened = NtOpenFile(&child, access, &attributes, &status, share, 0x20 | 0x4000 | 0x200000);
            switch (opened) {
                .SUCCESS => {},
                // Another program removed it since, or is about to.
                .OBJECT_NAME_NOT_FOUND, .DELETE_PENDING => continue,
                else => {
                    std.debug.print("blaze: open {s}\\{s} to {s} the program: {t}\n", .{ path, entry.name, if (right == null) "close it to" else "give it to", opened });
                    return error.ConfinementFailed;
                },
            }
            try g.below(child, entry.name, right, false);
        }
    }

    fn set(g: *Grants, handle: W.HANDLE, path: S, right: ?Right, folder: bool, root: bool) !void {
        const list = 4; // DACL_SECURITY_INFORMATION
        var small: [2048]u8 align(8) = undefined;
        var old: []align(8) u8 = &small;
        defer if (old.ptr != &small) g.a.free(old);
        var needed: u32 = 0;
        var status = NtQuerySecurityObject(handle, list, old.ptr, @intCast(old.len), &needed);
        if (status == .BUFFER_TOO_SMALL) {
            old = try g.a.alignedAlloc(u8, .@"8", needed);
            status = NtQuerySecurityObject(handle, list, old.ptr, needed, &needed);
        }
        if (status != .SUCCESS) return refusedBy("read the rights of", path, status);
        const mask: u32 = if (right == .write) write_mask else read_mask;
        const own: u32 = if (right == .write) delete else 0;
        // It cannot delete the granted folder itself, only what is in it.
        const add: []const Entry = if (right == null) &.{} else if (!folder) &.{.{ .mask = mask | own }} else if (!root) &.{.{ .flags = Entry.all_below, .mask = mask | own }} else &.{ .{ .mask = mask }, .{ .flags = Entry.all_below | Entry.below_only, .mask = mask | own } };
        const new = relisted(g.a, old[0..needed], g.sid.slice(), add) catch |err| {
            if (err == error.OutOfMemory) return error.OutOfMemory;
            std.debug.print("blaze: the rights of {s}: {t}\n", .{ path, err });
            return error.ConfinementFailed;
        } orelse return;
        defer g.a.free(new);
        status = NtSetSecurityObject(handle, list, new.ptr);
        if (status != .SUCCESS) return refusedBy("change the rights of", path, status);
    }
    const access = 0x00020000 | 0x00040000 | 0x00100000 | 0x80 | 0x1; // READ_CONTROL, WRITE_DAC, SYNCHRONIZE, READ_ATTRIBUTES, LIST_DIRECTORY
    const share = 7;
};

fn failed(what: S, of: S) error{ConfinementFailed} {
    const code = @backingInt(W.GetLastError());
    std.debug.print("blaze: {s} {s}: Windows says {d}\n", .{ what, of, code });
    return error.ConfinementFailed;
}
fn refusedBy(what: S, of: S, status: W.NTSTATUS) error{ConfinementFailed} {
    std.debug.print("blaze: {s} {s}: Windows says 0x{x}\n", .{ what, of, @backingInt(status) });
    return error.ConfinementFailed;
}

fn wideZ(a: A, text: S) ![:0]u16 {
    return std.unicode.wtf8ToWtf16LeAllocZ(a, text);
}

fn supervise(a: A, box: Box, sid: *const Sid) !u32 {
    const job = CreateJobObjectW(null, null) orelse return failed("make a job for", box.program);
    defer W.CloseHandle(job);
    var limits: ExtendedLimits = .{};
    limits.basic.flags = 0x8 | 0x2000 | 0x400; // ACTIVE_PROCESS, KILL_ON_JOB_CLOSE, DIE_ON_UNHANDLED_EXCEPTION
    // One that starts others without end fills no machine.
    limits.basic.processes = if (box.starts == null) 1 else 256;
    if (SetInformationJobObject(job, 9, &limits, @sizeOf(ExtendedLimits)) == .FALSE) return failed("limit", box.program);
    // Windows of others, the clipboard, global atoms, settings, the desktop and the end of the session.
    const surface: u32 = 0xFF;
    if (SetInformationJobObject(job, 4, &surface, 4) == .FALSE) return failed("limit", box.program);

    var streams: [3]Stream = @splat(.{});
    defer for (&streams) |*s| s.close();
    for (&streams, 0..) |*s, i| try s.open(i, if (box.streams) |given| given[i] else null);
    var handles: [3]W.HANDLE = undefined;
    for (&handles, streams) |*to, s| to.* = s.theirs.?;

    const capabilities = comptime [_]Sid{ .of(&.{ 3, 1 }), .of(&.{ 3, 2 }), .of(&.{ 3, 3 }) };
    // What sockets ask the registry for.
    const more = [_]Sid{ .capability("registryRead"), .capability("lpacCryptoServices"), .capability("lpacIdentityServices"), .capability("lpacInstrumentation") };
    var given: [capabilities.len + more.len]Capability = undefined;
    for (given[0..capabilities.len], &capabilities) |*to, *s| to.* = .{ .sid = &s.bytes };
    for (given[capabilities.len..], &more) |*to, *s| to.* = .{ .sid = &s.bytes };
    const security: Capabilities = .{ .container = &sid.bytes, .list = &given, .count = if (box.net) given.len else 0 };
    // Else it would have all that Windows gives to every container.
    const policy: u32 = 1;
    var size: usize = 0;
    _ = InitializeProcThreadAttributeList(null, 4, 0, &size);
    const list = try a.alignedAlloc(u8, .@"16", size);
    if (InitializeProcThreadAttributeList(list.ptr, 4, 0, &size) == .FALSE) return failed("prepare", box.program);
    defer DeleteProcThreadAttributeList(list.ptr);
    for ([_]struct { usize, *const anyopaque, usize }{
        .{ 0x20009, &security, @sizeOf(Capabilities) },
        .{ 0x2000D, @ptrCast(&job), @sizeOf(W.HANDLE) },
        .{ 0x2000F, &policy, 4 },
        .{ 0x20002, @ptrCast(&handles), @sizeOf(@TypeOf(handles)) },
    }) |x| if (UpdateProcThreadAttribute(list.ptr, 0, x[0], x[1], x[2], null, null) == .FALSE) return failed("prepare", box.program);

    var start: StartupInfo = .{ .attributes = list.ptr };
    start.base.dwFlags = W.STARTF_USESTDHANDLES;
    start.base.hStdInput = handles[0];
    start.base.hStdOutput = handles[1];
    start.base.hStdError = handles[2];
    const block = try box.env.createWindowsBlock(a, .{});
    var process: W.PROCESS.INFORMATION = undefined;
    // SUSPENDED, UNICODE_ENVIRONMENT, EXTENDED_STARTUPINFO. What it starts shares a console that nobody sees; alone it has none.
    const console: u32 = if (box.starts == null) 0x8 else 0x08000000;
    if (CreateProcessW(try wideZ(a, box.program), try commandLine(a, box.program, box.args), null, null, .TRUE, 0x4 | 0x400 | 0x80000 | console, block.slice.ptr, if (box.cwd) |p| try wideZ(a, p) else null, &start, &process) == .FALSE) return failed("start", box.program);
    defer W.CloseHandle(process.hProcess);
    defer W.CloseHandle(process.hThread);
    // The program has not begun, and ends with the job when this fails.
    for (&streams) |*s| try s.started();

    var watch: Watch = .{ .a = a, .job = job, .box = &box };
    if (box.starts != null) try watch.begin();
    interrupted.store(job, .seq_cst);
    _ = SetConsoleCtrlHandler(interrupt, .TRUE);
    defer {
        _ = SetConsoleCtrlHandler(interrupt, .FALSE);
        interrupted.store(null, .seq_cst);
    }
    if (ResumeThread(process.hThread) == std.math.maxInt(u32)) return failed("start", box.program);
    if (WaitForSingleObject(process.hProcess, infinite) != 0) return failed("wait for", box.program);
    var code: u32 = 0;
    if (GetExitCodeProcess(process.hProcess, &code) == .FALSE) return failed("ask how it ended:", box.program);
    // What it started ends with it, and holds none of its files when their names are taken off.
    _ = TerminateJobObject(job, 1);
    while (true) {
        var now: Accounting = undefined;
        if (QueryInformationJobObject(job, 1, &now, @sizeOf(Accounting), null) == .FALSE) return failed("end what was started by", box.program);
        if (now.active == 0) break;
        Sleep(1);
    }
    watch.end();
    for (&streams) |*s| s.drain();
    if (watch.stranger) |name| {
        std.debug.print("blaze: {s} started {s}, which is no program of its package\n", .{ box.program, name });
        return if (code == 0) 1 else code;
    }
    return code;
}

/// Ends each process that is none of those that the program may start. Windows says it when the process is made, so one
/// can have begun; it is as confined as the program. One that ended before anybody looked goes unseen.
const Watch = struct {
    a: A,
    job: W.HANDLE,
    box: *const Box,
    port: ?W.HANDLE = null,
    thread: ?std.Thread = null,
    stranger: ?S = null,

    fn begin(w: *Watch) !void {
        w.port = CreateIoCompletionPort(W.INVALID_HANDLE_VALUE, null, 0, 1) orelse return failed("watch", w.box.program);
        const associated: extern struct { key: usize, port: W.HANDLE } = .{ .key = 1, .port = w.port.? };
        if (SetInformationJobObject(w.job, 7, &associated, @sizeOf(@TypeOf(associated))) == .FALSE) return failed("watch", w.box.program);
        w.thread = std.Thread.spawn(.{}, loop, .{w}) catch return failed("watch", w.box.program);
    }
    fn end(w: *Watch) void {
        const port = w.port orelse return;
        if (w.thread) |t| {
            _ = PostQueuedCompletionStatus(port, 0, 0, null);
            t.join();
        }
        W.CloseHandle(port);
    }
    fn loop(w: *Watch) void {
        const made = 6; // JOB_OBJECT_MSG_NEW_PROCESS
        while (true) {
            var message: u32 = 0;
            var key: usize = 0;
            var about: usize = 0;
            if (GetQueuedCompletionStatus(w.port.?, &message, &key, &about, infinite) == .FALSE or key == 0) return;
            if (message == made) w.judge(@truncate(about));
        }
    }
    fn judge(w: *Watch, pid: u32) void {
        // TERMINATE and QUERY_LIMITED_INFORMATION. One that ended already is gone.
        const process = OpenProcess(0x1 | 0x1000, .FALSE, pid) orelse return;
        defer W.CloseHandle(process);
        var wide: [W.PATH_MAX_WIDE]u16 = undefined;
        var len: u32 = wide.len;
        var text: [3 * W.PATH_MAX_WIDE]u8 = undefined;
        const name = if (QueryFullProcessImageNameW(process, 0, &wide, &len) == .FALSE) "a program without a name" else text[0..std.unicode.wtf16LeToWtf8(&text, wide[0..len])];
        if (std.ascii.eqlIgnoreCase(name, w.box.program)) return;
        for (w.box.starts.?) |p| if (std.ascii.eqlIgnoreCase(name, p)) return;
        // The system starts it for a program without a console.
        if (std.ascii.endsWithIgnoreCase(name, "\\System32\\conhost.exe")) return;
        _ = TerminateProcess(process, 1);
        if (w.stranger == null) w.stranger = w.a.dupe(u8, name) catch "another program";
    }
};

var interrupted: std.atomic.Value(?W.HANDLE) = .init(null);
/// Ctrl-C ends the program and not this one, which has names to take off.
fn interrupt(_: u32) callconv(.winapi) W.BOOL {
    const job = interrupted.load(.seq_cst) orelse return .FALSE;
    _ = TerminateJobObject(job, 0xC000013A);
    return .TRUE;
}

/// One of the program's three streams. It never gets a console of the user: with one it could type into it, and the
/// shell would read that after it ended. This process carries the bytes between the two.
const Stream = struct {
    theirs: ?W.HANDLE = null,
    ours: ?W.HANDLE = null,
    console: ?W.HANDLE = null,
    input: bool = false,
    carried: bool = false,
    thread: ?std.Thread = null,

    fn open(s: *Stream, i: usize, given: ?W.HANDLE) !void {
        s.input = i == 0;
        const own = given orelse GetStdHandle(@as(u32, 0) -% 10 -% @as(u32, @intCast(i)));
        var mode: u32 = undefined;
        if (own == null or own.? == W.INVALID_HANDLE_VALUE) {
            const inherit: W.SECURITY_ATTRIBUTES = .{ .nLength = @sizeOf(W.SECURITY_ATTRIBUTES), .lpSecurityDescriptor = null, .bInheritHandle = .TRUE };
            const nothing = CreateFileW(std.unicode.utf8ToUtf16LeStringLiteral("NUL"), 0xC0000000, 3, &inherit, 3, 0, null);
            if (nothing == null or nothing.? == W.INVALID_HANDLE_VALUE) return failed("open", "NUL");
            s.theirs = nothing;
        } else if (GetConsoleMode(own.?, &mode) != .FALSE) {
            var pipe: [2]W.HANDLE = undefined;
            if (CreatePipe(&pipe[0], &pipe[1], null, 0) == .FALSE) return failed("make", "a pipe");
            s.theirs = pipe[@intFromBool(!s.input)];
            s.ours = pipe[@intFromBool(s.input)];
            if (SetHandleInformation(s.theirs.?, 1, 1) == .FALSE) return failed("pass on", "a pipe");
            s.console = own;
        } else {
            const same = 2;
            if (DuplicateHandle(GetCurrentProcess(), own.?, GetCurrentProcess(), &s.theirs, 0, .TRUE, same) == .FALSE) return failed("pass on", "a stream");
        }
    }
    /// The program has its end now. A pipe that this process holds too would never end.
    fn started(s: *Stream) !void {
        W.CloseHandle(s.theirs.?);
        s.theirs = null;
        const console = s.console orelse return;
        const both = .{ console, s.ours.? };
        s.thread = (if (s.input) std.Thread.spawn(.{}, type_, both) else std.Thread.spawn(.{}, show, both)) catch return failed("carry", "a stream");
    }
    fn show(console: W.HANDLE, from: W.HANDLE) void {
        // The bytes are UTF-8, which a console takes only when told so.
        const before = GetConsoleOutputCP();
        _ = SetConsoleOutputCP(65001);
        defer _ = SetConsoleOutputCP(before);
        var bytes: [4096]u8 = undefined;
        while (true) {
            var n: u32 = 0;
            if (ReadFile(from, &bytes, bytes.len, &n, null) == .FALSE or n == 0) return;
            if (!put(console, bytes[0..n])) return;
        }
    }
    fn type_(console: W.HANDLE, to: W.HANDLE) void {
        defer W.CloseHandle(to);
        var wide: [1024]u16 = undefined;
        var bytes: [3 * wide.len]u8 = undefined;
        while (true) {
            var n: u32 = 0;
            const end = 0x1A; // Ctrl-Z
            if (ReadConsoleW(console, &wide, wide.len, &n, null) == .FALSE or n == 0 or wide[0] == end) return;
            if (!put(to, bytes[0..std.unicode.wtf16LeToWtf8(&bytes, wide[0..n])])) return;
        }
    }
    fn put(to: W.HANDLE, bytes: []const u8) bool {
        var done: u32 = 0;
        while (done < bytes.len) {
            var wrote: u32 = 0;
            if (WriteFile(to, bytes[done..].ptr, @intCast(bytes.len - done), &wrote, null) == .FALSE) return false;
            done += wrote;
        }
        return true;
    }
    /// The rest of what the program said.
    fn drain(s: *Stream) void {
        const t = s.thread orelse return;
        s.carried = true;
        // It may wait for a line that nobody types.
        if (s.input) while (WaitForSingleObject(t.getHandle(), 10) != 0) {
            _ = CancelSynchronousIo(t.getHandle());
        };
        t.join();
        s.thread = null;
    }
    fn close(s: *Stream) void {
        if (s.theirs) |h| W.CloseHandle(h);
        s.drain();
        // Who types ends the program's input itself.
        if (s.ours) |h| if (!s.input or !s.carried) W.CloseHandle(h);
    }
};

/// Quotes each word in the way that `CommandLineToArgvW` and Rust's std take apart.
fn commandLine(a: A, program: S, args: []const S) ![:0]u16 {
    var out: std.ArrayList(u8) = .empty;
    try out.print(a, "\"{s}\"", .{program});
    for (args) |arg| {
        try out.append(a, ' ');
        const plain = arg.len != 0 and std.mem.findAny(u8, arg, " \t\n\r\x0b\"") == null;
        if (plain) {
            try out.appendSlice(a, arg);
            continue;
        }
        try out.append(a, '"');
        var slashes: usize = 0;
        for (arg) |c| {
            if (c == '"') try out.appendNTimes(a, '\\', slashes + 1);
            slashes = if (c == '\\') slashes + 1 else 0;
            try out.append(a, c);
        }
        try out.appendNTimes(a, '\\', slashes);
        try out.append(a, '"');
    }
    return wideZ(a, out.items);
}

const infinite = std.math.maxInt(u32);
const Capability = extern struct { sid: *const anyopaque, attributes: u32 = 4 }; // enabled
const Capabilities = extern struct { container: *const anyopaque, list: [*]const Capability, count: u32, reserved: u32 = 0 };
const BasicLimits = extern struct { process_time: i64 = 0, job_time: i64 = 0, flags: u32 = 0, least: usize = 0, most: usize = 0, processes: u32 = 0, affinity: usize = 0, priority: u32 = 0, scheduling: u32 = 0 };
const ExtendedLimits = extern struct { basic: BasicLimits = .{}, io: [6]u64 = @splat(0), process_memory: usize = 0, job_memory: usize = 0, peak_process: usize = 0, peak_job: usize = 0 };
const Accounting = extern struct { user: i64, kernel: i64, period_user: i64, period_kernel: i64, faults: u32, total: u32, active: u32, ended: u32 };
const FileInformation = extern struct { attributes: u32, times: [6]u32, volume: u32, size: [2]u32, links: u32, index: [2]u32 };
const StartupInfo = extern struct { base: W.STARTUPINFOW = blk: {
    var s = std.mem.zeroes(W.STARTUPINFOW);
    s.cb = @sizeOf(StartupInfo);
    break :blk s;
}, attributes: *anyopaque };

extern "ntdll" fn NtOpenFile(handle: *W.HANDLE, access: u32, attributes: *const W.OBJECT.ATTRIBUTES, status: *W.IO_STATUS_BLOCK, share: u32, options: u32) callconv(.winapi) W.NTSTATUS;
extern "ntdll" fn NtQuerySecurityObject(handle: W.HANDLE, what: u32, out: ?*anyopaque, len: u32, needed: *u32) callconv(.winapi) W.NTSTATUS;
extern "ntdll" fn NtSetSecurityObject(handle: W.HANDLE, what: u32, from: *const anyopaque) callconv(.winapi) W.NTSTATUS;
extern "kernel32" fn CreateFileW(name: [*:0]const u16, access: u32, share: u32, security: ?*const W.SECURITY_ATTRIBUTES, how: u32, flags: u32, template: ?W.HANDLE) callconv(.winapi) ?W.HANDLE;
extern "kernel32" fn GetFileInformationByHandle(file: W.HANDLE, out: *FileInformation) callconv(.winapi) W.BOOL;
extern "kernel32" fn CreateMutexW(security: ?*const W.SECURITY_ATTRIBUTES, own: W.BOOL, name: [*:0]const u16) callconv(.winapi) ?W.HANDLE;
extern "kernel32" fn ReleaseMutex(mutex: W.HANDLE) callconv(.winapi) W.BOOL;
extern "kernel32" fn WaitForSingleObject(handle: W.HANDLE, ms: u32) callconv(.winapi) u32;
extern "kernel32" fn CreateJobObjectW(security: ?*const W.SECURITY_ATTRIBUTES, name: ?[*:0]const u16) callconv(.winapi) ?W.HANDLE;
extern "kernel32" fn SetInformationJobObject(job: W.HANDLE, what: u32, info: *const anyopaque, len: u32) callconv(.winapi) W.BOOL;
extern "kernel32" fn QueryInformationJobObject(job: W.HANDLE, what: u32, info: *anyopaque, len: u32, needed: ?*u32) callconv(.winapi) W.BOOL;
extern "kernel32" fn TerminateJobObject(job: W.HANDLE, code: u32) callconv(.winapi) W.BOOL;
extern "kernel32" fn InitializeProcThreadAttributeList(list: ?*anyopaque, count: u32, flags: u32, size: *usize) callconv(.winapi) W.BOOL;
extern "kernel32" fn UpdateProcThreadAttribute(list: *anyopaque, flags: u32, attribute: usize, value: *const anyopaque, size: usize, old: ?*anyopaque, old_size: ?*usize) callconv(.winapi) W.BOOL;
extern "kernel32" fn DeleteProcThreadAttributeList(list: *anyopaque) callconv(.winapi) void;
extern "kernel32" fn CreateProcessW(program: ?[*:0]const u16, line: [*:0]u16, process: ?*const W.SECURITY_ATTRIBUTES, thread: ?*const W.SECURITY_ATTRIBUTES, inherit: W.BOOL, flags: u32, env: ?*const anyopaque, cwd: ?[*:0]const u16, start: *const StartupInfo, out: *W.PROCESS.INFORMATION) callconv(.winapi) W.BOOL;
extern "kernel32" fn ResumeThread(thread: W.HANDLE) callconv(.winapi) u32;
extern "kernel32" fn GetExitCodeProcess(process: W.HANDLE, code: *u32) callconv(.winapi) W.BOOL;
extern "kernel32" fn OpenProcess(access: u32, inherit: W.BOOL, pid: u32) callconv(.winapi) ?W.HANDLE;
extern "kernel32" fn TerminateProcess(process: W.HANDLE, code: u32) callconv(.winapi) W.BOOL;
extern "kernel32" fn QueryFullProcessImageNameW(process: W.HANDLE, flags: u32, out: [*]u16, len: *u32) callconv(.winapi) W.BOOL;
extern "kernel32" fn CreateIoCompletionPort(file: W.HANDLE, port: ?W.HANDLE, key: usize, threads: u32) callconv(.winapi) ?W.HANDLE;
extern "kernel32" fn GetQueuedCompletionStatus(port: W.HANDLE, bytes: *u32, key: *usize, overlapped: *usize, ms: u32) callconv(.winapi) W.BOOL;
extern "kernel32" fn PostQueuedCompletionStatus(port: W.HANDLE, bytes: u32, key: usize, overlapped: ?*anyopaque) callconv(.winapi) W.BOOL;
extern "kernel32" fn SetConsoleCtrlHandler(handler: *const fn (u32) callconv(.winapi) W.BOOL, add: W.BOOL) callconv(.winapi) W.BOOL;
extern "kernel32" fn GetStdHandle(which: u32) callconv(.winapi) ?W.HANDLE;
extern "kernel32" fn GetConsoleMode(handle: W.HANDLE, mode: *u32) callconv(.winapi) W.BOOL;
extern "kernel32" fn CreatePipe(read: *W.HANDLE, write: *W.HANDLE, security: ?*const W.SECURITY_ATTRIBUTES, size: u32) callconv(.winapi) W.BOOL;
extern "kernel32" fn SetHandleInformation(handle: W.HANDLE, mask: u32, flags: u32) callconv(.winapi) W.BOOL;
extern "kernel32" fn DuplicateHandle(from: W.HANDLE, handle: W.HANDLE, to: W.HANDLE, out: *?W.HANDLE, access: u32, inherit: W.BOOL, options: u32) callconv(.winapi) W.BOOL;
extern "kernel32" fn GetCurrentProcess() callconv(.winapi) W.HANDLE;
extern "kernel32" fn ReadFile(file: W.HANDLE, out: [*]u8, len: u32, read: *u32, overlapped: ?*anyopaque) callconv(.winapi) W.BOOL;
extern "kernel32" fn WriteFile(file: W.HANDLE, from: [*]const u8, len: u32, wrote: *u32, overlapped: ?*anyopaque) callconv(.winapi) W.BOOL;
extern "kernel32" fn ReadConsoleW(console: W.HANDLE, out: [*]u16, len: u32, read: *u32, control: ?*anyopaque) callconv(.winapi) W.BOOL;
extern "kernel32" fn GetConsoleOutputCP() callconv(.winapi) u32;
extern "kernel32" fn SetConsoleOutputCP(page: u32) callconv(.winapi) W.BOOL;
extern "kernel32" fn CancelSynchronousIo(thread: W.HANDLE) callconv(.winapi) W.BOOL;
extern "kernel32" fn Sleep(ms: u32) callconv(.winapi) void;

test "rust.host a container is named first in a list of rights, and leaves it as it was" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const sid = Sid.of(&.{ 2, 7, 8, 9 });
    // One entry for everyone, taken from the folder above.
    const everyone = "\x01\x01\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00";
    const entry = "\x00\x10\x14\x00\xff\x01\x1f\x00" ++ everyone;
    const old = "\x01\x00\x04\x84" ++ "\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00" ++ "\x14\x00\x00\x00" ++ "\x02\x00\x1c\x00\x01\x00\x00\x00" ++ entry;
    try t.expectEqual(null, try relisted(a, old, sid.slice(), &.{}));
    const given = (try relisted(a, old, sid.slice(), &.{ .{ .mask = read_mask }, .{ .flags = 11, .mask = write_mask } })).?;
    try t.expectEqual(3, word(u16, given, 24).?);
    try t.expectEqual(given.len - 20, word(u16, given, 22).?);
    try t.expectEqual(0x8504, word(u16, given, 2).?);
    try t.expectEqualSlices(u8, sid.slice(), given[36..][0..sid.len]);
    try t.expectEqual(11, given[28 + 8 + sid.len + 1]);
    try t.expectEqualSlices(u8, entry, given[given.len - entry.len ..]);
    const back = (try relisted(a, given, sid.slice(), &.{})).?;
    try t.expectEqualSlices(u8, old[20..], back[20..]);
    try t.expectError(error.InvalidDescriptor, relisted(a, given[0 .. given.len - 1], sid.slice(), &.{}));
    // From Windows' own `DeriveCapabilitySidsFromName`.
    const registry: Sid = .capability("registryRead");
    try t.expectEqual(1065365936, word(u32, registry.slice(), 16).?);
}

test "rust.host words of a Windows command line stay words" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const line = try commandLine(a, "C:\\a b\\p.exe", &.{ "one", "", "two words", "a\\\\b", "q\"q", "end \\", "s\\\"" });
    try t.expectEqualStrings("\"C:\\a b\\p.exe\" one \"\" \"two words\" a\\\\b \"q\\\"q\" \"end \\\\\" \"s\\\\\\\"\"", try std.unicode.wtf16LeToWtf8Alloc(a, line));
}
