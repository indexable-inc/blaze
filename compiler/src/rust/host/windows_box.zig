//! Runs one program of a package on Windows so that it reaches only what it is given. It is in an AppContainer with a
//! new random name, which no file and no other process knows: Windows then opens for it only what names that container,
//! or all of them, as the system's own files do. The names are put on the granted folders before it starts and taken
//! off after it ended. A job counts its processes and ends them all. Windows starts nothing in a container without a
//! profile: a key of the registry and a folder below AppData\Local\Packages, where it also points TEMP. Both are gone
//! afterwards. When this process is killed, they stay, and so do the names. `windows_acts.zig` tries each forbidden act
//! for real.
const std = @import("std");
const builtin = @import("builtin");
const W = std.os.windows;
const os_fast = @import("../../fast/os_fast.zig");
const Win = os_fast.Win;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const Thread = std.Thread;
const ascii = std.ascii;
const debug = std.debug;
const mem = std.mem;
const unicode = std.unicode;
const math = std.math;
const time = std.time;

const max_job_ticks: u64 = math.maxInt(i64);

pub const HostLimits = struct {
    /// Seconds of processor time across the job.
    cpu: u64,
    /// Bytes allowed for a single written file.
    file: u64,
    /// Nanoseconds idle without CPU work or active tool requests.
    wall: u64,
    /// Nanoseconds of total wall clock time.
    all: u64,
    /// Bytes of committed memory allowed across the job.
    memory: u64,
    /// Maximum concurrent processes allowed in the job (`1..=1024`).
    processes: u32 = 16,
    /// True for the pinned C compiler tool rather than a guest script or macro.
    tool: bool = false,
    /// Broker ask directory whose `.json` files pause idle countdown.
    ask_dir: ?S = null,
};

pub const Box = struct {
    /// All paths are canonical, and a folder may also be a file.
    program: S,
    args: []const S,
    /// Null: where this process is.
    cwd: ?S = null,
    env: *const std.process.Environ.Map,
    read: []const S = &.{},
    /// Read-only directories granted via a persistent shared capability (e.g. `zig/lib`).
    shared_read: []const S = &.{},
    write: []const S = &.{},
    /// The internet and the local network. Windows gives no container the addresses of this machine.
    /// With this or with `starts` it can also read the registry, the user's part too: Windows has no smaller right that
    /// opens a socket or starts a process.
    net: bool = false,
    /// What it may start beside itself. Null: no process at all.
    starts: ?[]const S = null,
    /// Directories under which it may start child programs (already granted in `read` or `write`).
    allow_starts_dirs: ?[]const S = null,
    /// Optional job limits and supervisor status mapping matching `linux_worker.zig`.
    limits: ?HostLimits = null,
    /// Optional file opened read-only as standard input (for tool invocations).
    stdin_file: ?S = null,
    /// Redirect standard input to `NUL`.
    null_stdin: bool = false,
    /// Null: that of this process.
    streams: [3]?W.HANDLE = @splat(null),
    /// What it prints goes nowhere.
    quiet: bool = false,
};

pub const Error = error{ ConfinementFailed, OutOfMemory, InvalidWtf8, NameTooLong };

/// What the program or, for one that Windows ended, the system said about its end.
pub fn run(a: A, io: Io, box: Box) !u32 {
    if (builtin.os.tag != .windows) @compileError("windows_box is for Windows");
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const scratch = arena.allocator();
    const container: Container = try .init(scratch, io);
    defer container.deinit();
    const sid = container.sid;
    var given: Grants = .{ .a = scratch, .io = io, .sid = &sid };
    // `back` says itself what failed, and the first error is the one to return.
    errdefer given.back() catch {};
    try given.give(box.program, .read);
    if (box.shared_read.len != 0) {
        if (box.limits) |l| {
            if (l.tool) {
                if (std.fs.path.dirname(box.program)) |parent| try given.giveShared(parent, false);
            }
        }
    }
    for (box.read) |p| try given.give(p, .read);
    for (box.shared_read) |p| try given.giveShared(p, true);
    for (box.write) |p| try given.give(p, .write);
    if (box.starts) |all| for (all) |p| try given.give(p, .read);
    const code = try supervise(scratch, io, box, &sid);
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
        for (parts, 0..) |p, i| mem.writeInt(u32, s.bytes[8 + 4 * i ..][0..4], p, .little);
        return s;
    }

    /// As `DeriveCapabilitySidsFromName` has it.
    fn capability(comptime name: S) Sid {
        if (@inComptime()) @setEvalBranchQuota(10_000);
        var wide: [2 * name.len]u8 = undefined;
        for (name, 0..) |c, i| wide[2 * i ..][0..2].* = .{ ascii.toUpper(c), 0 };
        var digest: [32]u8 = undefined;
        std.crypto.hash.sha2.Sha256.hash(&wide, &digest, .{});
        var parts: [10]u32 = undefined;
        parts[0..2].* = .{ 3, 1024 };
        for (parts[2..], 0..) |*p, i| p.* = mem.readInt(u32, digest[4 * i ..][0..4], .little);
        return .of(&parts);
    }

    fn slice(s: *const Sid) []const u8 {
        return s.bytes[0..s.len];
    }
};

const Container = struct {
    name: [:0]const u16,
    sid: Sid,

    fn init(a: A, io: Io) !Container {
        var random: [16]u8 = undefined;
        io.random(&random);
        const name = try wideZ(a, try mem.concat(a, u8, &.{ "blaze.", &std.fmt.bytesToHex(random, .lower) }));
        var made: [*]const u8 = undefined;
        const result = Win.CreateAppContainerProfile(name, name, name, null, 0, &made);
        if (result < 0) {
            debug.print("blaze: make a container: Windows says 0x{x}\n", .{@as(u32, @bitCast(result))});
            return error.ConfinementFailed;
        }
        defer _ = Win.FreeSid(made);
        var c: Container = .{ .name = name, .sid = .{ .len = 8 + 4 * @as(usize, made[1]) } };
        @memcpy(c.sid.bytes[0..c.sid.len], made);
        return c;
    }

    fn deinit(c: Container) void {
        const result = Win.DeleteAppContainerProfile(c.name);
        if (result < 0) {
            debug.print("blaze: the container {f} stays: Windows says 0x{x}\n", .{
                unicode.fmtUtf16Le(c.name),
                @as(u32, @bitCast(result)),
            });
        }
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
const shared_read_cap: Sid = .capability("blaze.shared.read");

fn hasAllowAce(old: []const u8, sid: []const u8, mask: u32) bool {
    const present = 0x4;
    const control = word(u16, old, 2) orelse return false;
    const at = word(u32, old, 16) orelse return false;
    if (control & present == 0 or at == 0 or at > old.len) return false;
    const list = old[at..];
    const size = word(u16, list, 2) orelse return false;
    const count = word(u16, list, 4) orelse return false;
    if (size < 8 or size > list.len) return false;
    var pos: usize = 8;
    for (0..count) |_| {
        const len = word(u16, list[0..size], pos + 2) orelse return false;
        if (len < 4 or len % 4 != 0 or len > size - pos) return false;
        const one = list[pos..][0..len];
        pos += len;
        if (one[0] == 0 and one.len == 8 + sid.len and mem.eql(u8, one[8..], sid)) {
            if (((word(u32, one, 4) orelse 0) & mask) == mask) return true;
        }
    }
    return false;
}

/// A descriptor with only the list of `old`, a self-relative one, without what names `sid` and with `add` before all
/// else. Null when there is no list, so that nothing is refused to anybody, and when nothing changes.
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
        mem.writeInt(u16, b[2..4], @intCast(b.len), .little);
        mem.writeInt(u32, b[4..8], e.mask, .little);
        @memcpy(b[8..], sid);
    }
    var pos: usize = 8;
    var dropped = false;
    for (0..count) |_| {
        const len = word(u16, list[0..size], pos + 2) orelse return error.InvalidDescriptor;
        if (len < 4 or len % 4 != 0 or len > size - pos) return error.InvalidDescriptor;
        const one = list[pos..][0..len];
        pos += len;
        if (one[0] == 0 and one.len == 8 + sid.len and mem.eql(u8, one[8..], sid)) {
            dropped = true;
            continue;
        }
        try out.appendSlice(a, one);
        n += 1;
    }
    if (!dropped and add.len == 0) return null;
    const b = out.items;
    b[0] = 1;
    // SE_SELF_RELATIVE and what was so before: protected against its folder, or taken from it, which a request must
    // repeat.
    const inherited = 0x400;
    mem.writeInt(
        u16,
        b[2..4],
        0x8000 | present | (control & (0x1000 | inherited)) | if (control & inherited != 0) @as(u16, 0x100) else 0,
        .little,
    );
    mem.writeInt(u32, b[16..20], header, .little);
    b[header] = list[0];
    mem.writeInt(
        u16,
        b[header + 2 ..][0..2],
        math.cast(u16, b.len - header) orelse return error.ListTooLong,
        .little,
    );
    mem.writeInt(u16, b[header + 4 ..][0..2], n, .little);
    const aligned = try a.alignedAlloc(u8, .@"8", b.len);
    @memcpy(aligned, b);
    return aligned;
}

fn word(comptime T: type, b: []const u8, at: usize) ?T {
    return if (at + @sizeOf(T) > b.len) null else mem.readInt(T, b[at..][0..@sizeOf(T)], .little);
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

    const Dacl = struct { buf: []align(8) u8, len: u32 };

    fn openGrantRoot(g: *Grants, path: S, allow_missing: bool) !?W.HANDLE {
        const wide = try wideZ(
            g.a,
            try mem.concat(g.a, u8, &.{ if (mem.startsWith(u8, path, "\\\\")) "" else "\\\\?\\", path }),
        );
        // OPEN_EXISTING, BACKUP_SEMANTICS, OPEN_REPARSE_POINT
        const root = Win.CreateFileW(wide, access, share, null, 3, 0x02000000 | 0x00200000, null) orelse
            return failed("open a granted folder", path);
        if (root == W.INVALID_HANDLE_VALUE) {
            if (allow_missing and
                (W.GetLastError() == .FILE_NOT_FOUND or W.GetLastError() == .PATH_NOT_FOUND))
            {
                return null;
            }
            return failed("open a granted folder", path);
        }
        return root;
    }

    fn readDacl(g: *Grants, handle: W.HANDLE, path: S, small: []align(8) u8) !Dacl {
        const list = 4; // DACL_SECURITY_INFORMATION
        var old: []align(8) u8 = small;
        errdefer if (old.ptr != small.ptr) g.a.free(old);
        var needed: u32 = 0;
        var status = Win.NtQuerySecurityObject(handle, list, old.ptr, @intCast(old.len), &needed);
        if (status == .BUFFER_TOO_SMALL) {
            old = try g.a.alignedAlloc(u8, .@"8", needed);
            status = Win.NtQuerySecurityObject(handle, list, old.ptr, needed, &needed);
        }
        if (status != .SUCCESS) return refusedBy("read the rights of", path, status);
        return .{ .buf = old, .len = needed };
    }

    /// Stamps `shared_read_cap` once onto a large immutable tree (recursive) or a single directory entry
    /// (non-recursive, such as `zig.exe`'s parent). For recursive walks the root ACE is written last as the commit
    /// mark so subsequent tool runs return in O(1) without walking the tree again.
    fn giveShared(g: *Grants, path: S, recursive: bool) !void {
        const root = (try g.openGrantRoot(path, false)).?;
        const held = g.lock();
        defer unlock(held);
        const shared_sid = shared_read_cap.slice();
        if (try g.hasRootAllowAce(root, path, shared_sid, read_mask)) {
            W.CloseHandle(root);
            return;
        }
        if (recursive) {
            try g.belowWith(root, path, .read, true, shared_sid, true);
        } else {
            defer W.CloseHandle(root);
            // `folder = false` stamps a non-inheriting read ACE on this directory only (no child inheritance).
            try g.setWith(root, path, .read, false, true, shared_sid);
        }
    }

    fn hasRootAllowAce(g: *Grants, handle: W.HANDLE, path: S, sid: []const u8, mask: u32) !bool {
        var small: [2048]u8 align(8) = undefined;
        const dacl = try g.readDacl(handle, path, &small);
        defer if (dacl.buf.ptr != &small) g.a.free(dacl.buf);
        return hasAllowAce(dacl.buf[0..dacl.len], sid, mask);
    }

    fn back(g: *Grants) !void {
        var bad = false;
        // One that fails says so itself, and the others still go.
        while (g.roots.pop()) |path| g.visit(path, null) catch {
            bad = true;
        };
        if (bad) return error.ConfinementFailed;
    }

    /// Null takes back.
    fn visit(g: *Grants, path: S, right: ?Right) !void {
        const root = try g.openGrantRoot(path, right == null) orelse return;
        const held = g.lock();
        defer unlock(held);
        try g.belowWith(root, path, right, true, g.sid.slice(), false);
    }

    /// Two commands that change one list at a time would each lose what the other wrote.
    fn lock(_: *Grants) ?W.HANDLE {
        const m = Win.CreateMutexW(null, .FALSE, unicode.utf8ToUtf16LeStringLiteral("Local\\blaze-grants")) orelse
            return null;
        _ = Win.WaitForSingleObject(m, infinite);
        return m;
    }

    fn unlock(held: ?W.HANDLE) void {
        const m = held orelse return;
        _ = Win.ReleaseMutex(m);
        W.CloseHandle(m);
    }

    /// Closes `handle`. Every entry is opened from its folder's handle, never through a link, so that nothing that a
    /// program put there leads to another place.
    fn belowWith(
        g: *Grants,
        handle: W.HANDLE,
        path: S,
        right: ?Right,
        root: bool,
        sid: []const u8,
        root_last: bool,
    ) !void {
        defer W.CloseHandle(handle);
        var info: FileInformation = undefined;
        if (Win.GetFileInformationByHandle(handle, &info) == .FALSE) return failed("look at", path);
        const reparse = 0x400;
        const directory = 0x10;
        if (info.attributes & reparse != 0) return;
        const folder = info.attributes & directory != 0;
        const defer_root = root_last and root and folder;
        if (!defer_root) try g.setWith(handle, path, right, folder, root, sid);
        if (!folder) return;
        const dir: Io.Dir = .{ .handle = handle };
        var it = dir.iterate();
        while (it.next(g.io) catch |err| {
            debug.print("blaze: list {s}: {t}\n", .{ path, err });
            return error.ConfinementFailed;
        }) |entry| {
            const wide = try unicode.wtf8ToWtf16LeAlloc(g.a, entry.name);
            defer g.a.free(wide);
            var name: W.UNICODE_STRING = .{
                .Length = @intCast(2 * wide.len),
                .MaximumLength = @intCast(2 * wide.len),
                .Buffer = wide.ptr,
            };
            const attributes: W.OBJECT.ATTRIBUTES = .{ .RootDirectory = handle, .ObjectName = &name };
            var status: W.IO_STATUS_BLOCK = undefined;
            var child: W.HANDLE = undefined;
            // SYNCHRONOUS_IO_NONALERT, OPEN_FOR_BACKUP_INTENT, OPEN_REPARSE_POINT
            const opened = Win.NtOpenFile(&child, access, &attributes, &status, share, 0x20 | 0x4000 | 0x200000);
            switch (opened) {
                .SUCCESS => {},
                // Another program removed it since, or is about to.
                .OBJECT_NAME_NOT_FOUND, .DELETE_PENDING => continue,
                else => {
                    debug.print("blaze: open {s}\\{s} to {s} the program: {t}\n", .{
                        path,
                        entry.name,
                        if (right == null) "close it to" else "give it to",
                        opened,
                    });
                    return error.ConfinementFailed;
                },
            }
            try g.belowWith(child, entry.name, right, false, sid, false);
        }
        if (defer_root) try g.setWith(handle, path, right, folder, root, sid);
    }

    fn setWith(g: *Grants, handle: W.HANDLE, path: S, right: ?Right, folder: bool, root: bool, sid: []const u8) !void {
        const list = 4; // DACL_SECURITY_INFORMATION
        var small: [2048]u8 align(8) = undefined;
        const dacl = try g.readDacl(handle, path, &small);
        defer if (dacl.buf.ptr != &small) g.a.free(dacl.buf);
        const mask: u32 = if (right == .write) write_mask else read_mask;
        const own: u32 = if (right == .write) delete else 0;
        // It cannot delete the granted folder itself, only what is in it.
        const add: []const Entry = if (right == null)
            &.{}
        else if (!folder)
            &.{.{ .mask = mask | own }}
        else if (!root)
            &.{.{ .flags = Entry.all_below, .mask = mask | own }}
        else
            &.{ .{ .mask = mask }, .{ .flags = Entry.all_below | Entry.below_only, .mask = mask | own } };
        const new = relisted(g.a, dacl.buf[0..dacl.len], sid, add) catch |err| {
            if (err == error.OutOfMemory) return error.OutOfMemory;
            debug.print("blaze: the rights of {s}: {t}\n", .{ path, err });
            return error.ConfinementFailed;
        } orelse return;
        defer g.a.free(new);
        const status = Win.NtSetSecurityObject(handle, list, new.ptr);
        if (status != .SUCCESS) return refusedBy("change the rights of", path, status);
    }

    // READ_CONTROL, WRITE_DAC, SYNCHRONIZE, READ_ATTRIBUTES, LIST_DIRECTORY
    const access = 0x00020000 | 0x00040000 | 0x00100000 | 0x80 | 0x1;
    const share = 7;
};

fn failed(what: S, of: S) error{ConfinementFailed} {
    const code = @backingInt(W.GetLastError());
    debug.print("blaze: {s} {s}: Windows says {d}\n", .{ what, of, code });
    return error.ConfinementFailed;
}

fn refusedBy(what: S, of: S, status: W.NTSTATUS) error{ConfinementFailed} {
    debug.print("blaze: {s} {s}: Windows says 0x{x}\n", .{ what, of, @backingInt(status) });
    return error.ConfinementFailed;
}

fn wideZ(a: A, text: S) ![:0]u16 {
    return unicode.wtf8ToWtf16LeAllocZ(a, text);
}

fn supervise(a: A, io: Io, box: Box, sid: *const Sid) !u32 {
    const can_spawn = box.starts != null or box.allow_starts_dirs != null;
    const job = Win.CreateJobObjectW(null, null) orelse return failed("make a job for", box.program);
    defer W.CloseHandle(job);
    var limits: ExtendedLimits = .{};
    limits.basic.flags = 0x8 | 0x2000 | 0x400; // ACTIVE_PROCESS, KILL_ON_JOB_CLOSE, DIE_ON_UNHANDLED_EXCEPTION
    // One that starts others without end fills no machine.
    limits.basic.processes = if (!can_spawn) 1 else if (box.limits) |l| l.processes else 256;
    if (box.limits) |l| {
        limits.basic.flags |= 0x4 | 0x200; // JOB_TIME, JOB_MEMORY
        const cpu_ticks = math.mul(u64, l.cpu +| 1, 10_000_000) catch max_job_ticks;
        limits.basic.job_time = @intCast(@min(cpu_ticks, max_job_ticks));
        limits.job_memory = @intCast(@min(l.memory, math.maxInt(usize)));
    }
    if (Win.SetInformationJobObject(job, 9, &limits, @sizeOf(ExtendedLimits)) == .FALSE) {
        return failed("limit", box.program);
    }
    // Windows of others, the clipboard, global atoms, settings, the desktop and the end of the session.
    const surface: u32 = 0xFF;
    if (Win.SetInformationJobObject(job, 4, &surface, 4) == .FALSE) return failed("limit", box.program);

    var stdin_handle: ?W.HANDLE = null;
    defer if (stdin_handle) |h| W.CloseHandle(h);
    if (box.stdin_file) |path| {
        const wide = try wideZ(
            a,
            try mem.concat(a, u8, &.{ if (mem.startsWith(u8, path, "\\\\")) "" else "\\\\?\\", path }),
        );
        const inherit: W.SECURITY_ATTRIBUTES = .{
            .nLength = @sizeOf(W.SECURITY_ATTRIBUTES),
            .lpSecurityDescriptor = null,
            .bInheritHandle = .TRUE,
        };
        // FILE_FLAG_OPEN_REPARSE_POINT (0x00200000) mirrors O_NOFOLLOW on Linux.
        const h = Win.CreateFileW(wide, 0x80000000, 1, &inherit, 3, 0x00200000, null);
        if (h == null or h.? == W.INVALID_HANDLE_VALUE) return failed("open", path);
        stdin_handle = h;
        var info: FileInformation = undefined;
        if (Win.GetFileInformationByHandle(h.?, &info) == .FALSE) return failed("look at", path);
        if ((info.attributes & 0x400) != 0 or (info.attributes & 0x10) != 0) {
            debug.print("blaze: {s} is a link or folder, not a regular stdin file\n", .{path});
            return error.ConfinementFailed;
        }
    }
    var streams: [3]Stream = @splat(.{});
    defer for (&streams) |*s| s.close();
    for (&streams, 0..) |*s, i| {
        const given = if (i == 0 and stdin_handle != null) stdin_handle else box.streams[i];
        const nowhere = (box.quiet and i != 0) or (box.null_stdin and i == 0 and stdin_handle == null);
        try s.open(i, given, nowhere);
    }
    var handles: [3]W.HANDLE = undefined;
    for (&handles, streams) |*to, s| to.* = s.theirs.?;

    // Without the first Windows opens no socket and starts no process here. The next two are those of Windows' own TLS.
    const capabilities = [_]Sid{
        .capability("registryRead"), .capability("lpacCryptoServices"), .capability("lpacIdentityServices"),
        .of(&.{ 3, 1 }),             .of(&.{ 3, 2 }),                   .of(&.{ 3, 3 }),
    };
    var given: [capabilities.len + 1]Capability = undefined;
    for (given[0..capabilities.len], &capabilities) |*to, *s| to.* = .{ .sid = &s.bytes };
    var count: u32 = if (box.net) capabilities.len else if (can_spawn) 1 else 0;
    if (box.shared_read.len != 0) {
        given[count] = .{ .sid = &shared_read_cap.bytes };
        count += 1;
    }
    const security: Capabilities = .{
        .container = &sid.bytes,
        .list = if (count == 0) null else &given,
        .count = count,
    };
    // Else it would have all that Windows gives to every container.
    const policy: u32 = 1;
    var size: usize = 0;
    _ = Win.InitializeProcThreadAttributeList(null, 4, 0, &size);
    const list = try a.alignedAlloc(u8, .@"16", size);
    if (Win.InitializeProcThreadAttributeList(list.ptr, 4, 0, &size) == .FALSE) return failed("prepare", box.program);
    defer Win.DeleteProcThreadAttributeList(list.ptr);
    for ([_]struct { usize, *const anyopaque, usize }{
        .{ 0x20009, &security, @sizeOf(Capabilities) },
        .{ 0x2000D, @ptrCast(&job), @sizeOf(W.HANDLE) },
        .{ 0x2000F, &policy, 4 },
        .{ 0x20002, @ptrCast(&handles), @sizeOf(@TypeOf(handles)) },
    }) |x| {
        if (Win.UpdateProcThreadAttribute(list.ptr, 0, x[0], x[1], x[2], null, null) == .FALSE) {
            return failed("prepare", box.program);
        }
    }

    var start: StartupInfo = .{ .attributes = list.ptr };
    start.base.dwFlags = W.STARTF_USESTDHANDLES;
    start.base.hStdInput = handles[0];
    start.base.hStdOutput = handles[1];
    start.base.hStdError = handles[2];
    const block = try box.env.createWindowsBlock(a, .{});
    var process: W.PROCESS.INFORMATION = undefined;
    // SUSPENDED, UNICODE_ENVIRONMENT, EXTENDED_STARTUPINFO. What it starts shares a console that nobody sees; alone it
    // has none.
    const console: u32 = if (!can_spawn) 0x8 else 0x08000000;
    if (Win.CreateProcessW(
        try wideZ(a, box.program),
        try commandLine(a, box.program, box.args),
        null,
        null,
        .TRUE,
        0x4 | 0x400 | 0x80000 | console,
        block.slice.ptr,
        if (box.cwd) |p| try wideZ(a, p) else null,
        &start,
        &process,
    ) == .FALSE) {
        return failed("start", box.program);
    }
    defer W.CloseHandle(process.hProcess);
    defer W.CloseHandle(process.hThread);
    errdefer _ = Win.TerminateJobObject(job, 1);
    // The program has not begun, and ends with the job when this fails.
    for (&streams) |*s| try s.started();

    var watch: Watch = .{ .a = a, .job = job, .box = &box };
    defer watch.end();
    if (can_spawn) try watch.begin();
    interrupted.store(job, .seq_cst);
    _ = Win.SetConsoleCtrlHandler(interrupt, .TRUE);
    defer {
        _ = Win.SetConsoleCtrlHandler(interrupt, .FALSE);
        interrupted.store(null, .seq_cst);
    }
    if (Win.ResumeThread(process.hThread) == math.maxInt(u32)) return failed("start", box.program);
    var measured: LimitWait = .{};
    if (box.limits) |l| {
        measured = try waitWithLimits(io, job, process.hProcess, box.program, l);
    } else if (Win.WaitForSingleObject(process.hProcess, infinite) != 0) return failed("wait for", box.program);

    var code: u32 = 0;
    if (measured.status == null) {
        if (Win.GetExitCodeProcess(process.hProcess, &code) == .FALSE) return failed("ask how it ended:", box.program);
        if (box.limits != null) {
            var acc: Accounting = undefined;
            if (Win.QueryInformationJobObject(job, 1, &acc, @sizeOf(Accounting), null) != .FALSE) {
                const ticks: i64 = @max(0, acc.user + acc.kernel);
                measured.cpu_ns = @max(measured.cpu_ns, @as(u64, @intCast(ticks)) * 100);
            }
            var ext: ExtendedLimits = .{};
            if (Win.QueryInformationJobObject(job, 9, &ext, @sizeOf(ExtendedLimits), null) != .FALSE) {
                measured.peak_job = @max(measured.peak_job, ext.peak_job);
            }
        }
    }
    // What it started ends with it, and holds none of its files when their names are taken off.
    _ = Win.TerminateJobObject(job, 1);
    while (true) {
        var now: Accounting = undefined;
        if (Win.QueryInformationJobObject(job, 1, &now, @sizeOf(Accounting), null) == .FALSE) {
            return failed("end what was started by", box.program);
        }
        if (now.active == 0) break;
        Win.Sleep(1);
    }
    watch.end();
    for (&streams) |*s| s.drain();
    if (watch.stranger) |name| {
        debug.print("blaze: {s} started {s}, which is no program of its package\n", .{ box.program, name });
        if (box.limits != null) return 72;
        return if (code == 0) 1 else code;
    }
    if (box.limits) |l| {
        if (measured.status) |status| return status;
        if (l.cpu > 0 and measured.cpu_ns / time.ns_per_s >= l.cpu) return 78;
        if (code == 0xC000012D or code == 0xC0000017 or measured.peak_job > l.memory) return 74;
        if (l.tool and code >= 0xC0000000) return 77;
        return if (code == 0) 0 else 72;
    }
    return code;
}

const LimitWait = struct { status: ?u32 = null, cpu_ns: u64 = 0, peak_job: usize = 0 };

fn waitWithLimits(io: Io, job: W.HANDLE, proc: W.HANDLE, program: S, l: HostLimits) !LimitWait {
    var out: LimitWait = .{};
    const start_ns = Win.GetTickCount64() * time.ns_per_ms;
    var second_ns = start_ns;
    var used_cpu_ns: u64 = 0;
    var idle_ns: u64 = 0;
    var tools_active = false;
    // Terminates when the process exits, CPU/memory limits fire, or idle/total wall clocks exceed `l`.
    while (true) {
        const wait_res = Win.WaitForSingleObject(proc, 50);
        if (wait_res == 0) break;
        if (wait_res != 258) return failed("wait for", program);
        var acc: Accounting = undefined;
        if (Win.QueryInformationJobObject(job, 1, &acc, @sizeOf(Accounting), null) == .FALSE) {
            return failed("measure", program);
        }
        const ticks: i64 = @max(0, acc.user + acc.kernel);
        out.cpu_ns = @max(used_cpu_ns, @as(u64, @intCast(ticks)) * 100);
        if (l.cpu > 0 and out.cpu_ns / time.ns_per_s >= l.cpu) {
            out.status = 78;
            break;
        }
        var ext: ExtendedLimits = .{};
        if (Win.QueryInformationJobObject(job, 9, &ext, @sizeOf(ExtendedLimits), null) == .FALSE) {
            return failed("measure", program);
        }
        out.peak_job = ext.peak_job;
        if (out.peak_job > l.memory) {
            out.status = 74;
            break;
        }
        if (l.ask_dir) |ask| tools_active = tools_active or asking(io, ask);
        const now_ns = Win.GetTickCount64() * time.ns_per_ms;
        if (now_ns - second_ns >= time.ns_per_s) {
            if (!tools_active and out.cpu_ns - used_cpu_ns < (now_ns - second_ns) / 100) {
                idle_ns += now_ns - second_ns;
            }
            second_ns = now_ns;
            used_cpu_ns = out.cpu_ns;
            tools_active = false;
        }
        if (idle_ns > l.wall or now_ns - start_ns > l.all) {
            out.status = 73;
            break;
        }
    }
    return out;
}

fn asking(io: Io, path: S) bool {
    var dir = Io.Dir.cwd().openDir(io, path, .{ .iterate = true }) catch return false;
    defer dir.close(io);
    var it = dir.iterate();
    while (it.next(io) catch return false) |entry| {
        if (mem.endsWith(u8, entry.name, ".json")) return true;
    }
    return false;
}

fn pathSep(c: u8) bool {
    return c == '\\' or c == '/';
}

fn isUnderAllowedDir(name: S, dir: S) bool {
    const root = mem.trimEnd(u8, dir, "/\\");
    if (root.len == 0 or name.len <= root.len) return false;
    for (root, name[0..root.len]) |dc, nc| {
        if (pathSep(dc) and pathSep(nc)) continue;
        if (ascii.toLower(dc) != ascii.toLower(nc)) return false;
    }
    return pathSep(name[root.len]);
}

/// Ends each process that is none of those that the program may start. Windows says it when the process is made, so one
/// can have begun; it is as confined as the program. One that ended before anybody looked goes unseen.
const Watch = struct {
    a: A,
    job: W.HANDLE,
    box: *const Box,
    port: ?W.HANDLE = null,
    thread: ?Thread = null,
    stranger: ?S = null,

    fn begin(w: *Watch) !void {
        w.port = Win.CreateIoCompletionPort(W.INVALID_HANDLE_VALUE, null, 0, 1) orelse
            return failed("watch", w.box.program);
        const associated: extern struct { key: usize, port: W.HANDLE } = .{ .key = 1, .port = w.port.? };
        if (Win.SetInformationJobObject(w.job, 7, &associated, @sizeOf(@TypeOf(associated))) == .FALSE) {
            return failed("watch", w.box.program);
        }
        w.thread = Thread.spawn(.{}, loop, .{w}) catch return failed("watch", w.box.program);
    }

    fn end(w: *Watch) void {
        const port = w.port orelse return;
        w.port = null;
        if (w.thread) |t| {
            w.thread = null;
            _ = Win.PostQueuedCompletionStatus(port, 0, 0, null);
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
            if (Win.GetQueuedCompletionStatus(w.port.?, &message, &key, &about, infinite) == .FALSE or key == 0) return;
            if (message == made) w.judge(@truncate(about));
        }
    }

    fn judge(w: *Watch, pid: u32) void {
        // TERMINATE and QUERY_LIMITED_INFORMATION. One that ended already is gone.
        const process = Win.OpenProcess(0x1 | 0x1000, .FALSE, pid) orelse return;
        defer W.CloseHandle(process);
        var wide: [W.PATH_MAX_WIDE]u16 = undefined;
        var len: u32 = wide.len;
        var text: [3 * W.PATH_MAX_WIDE]u8 = undefined;
        const name = if (Win.QueryFullProcessImageNameW(process, 0, &wide, &len) == .FALSE)
            "a program without a name"
        else
            text[0..unicode.wtf16LeToWtf8(&text, wide[0..len])];
        if (ascii.eqlIgnoreCase(name, w.box.program)) return;
        if (w.box.starts) |starts| {
            for (starts) |p| if (ascii.eqlIgnoreCase(name, p)) return;
        }
        if (w.box.allow_starts_dirs) |dirs| {
            for (dirs) |d| if (isUnderAllowedDir(name, d)) return;
        }
        // The system starts it for a program without a console.
        if (ascii.endsWithIgnoreCase(name, "\\System32\\conhost.exe")) return;
        _ = Win.TerminateProcess(process, 1);
        if (w.stranger == null) w.stranger = w.a.dupe(u8, name) catch "another program";
    }
};

var interrupted: std.atomic.Value(?W.HANDLE) = .init(null);

/// Ctrl-C ends the program and not this one, which has names to take off.
fn interrupt(_: u32) callconv(.winapi) W.BOOL {
    const job = interrupted.load(.seq_cst) orelse return .FALSE;
    _ = Win.TerminateJobObject(job, 0xC000013A);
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
    thread: ?Thread = null,

    fn open(s: *Stream, i: usize, given: ?W.HANDLE, nowhere: bool) !void {
        s.input = i == 0;
        const own = given orelse Win.GetStdHandle(@as(u32, 0) -% 10 -% @as(u32, @intCast(i)));
        var mode: u32 = undefined;
        if (nowhere or own == null or own.? == W.INVALID_HANDLE_VALUE) {
            const inherit: W.SECURITY_ATTRIBUTES = .{
                .nLength = @sizeOf(W.SECURITY_ATTRIBUTES),
                .lpSecurityDescriptor = null,
                .bInheritHandle = .TRUE,
            };
            const nothing = Win.CreateFileW(
                unicode.utf8ToUtf16LeStringLiteral("NUL"),
                0xC0000000,
                3,
                &inherit,
                3,
                0,
                null,
            );
            if (nothing == null or nothing.? == W.INVALID_HANDLE_VALUE) return failed("open", "NUL");
            s.theirs = nothing;
        } else if (Win.GetConsoleMode(own.?, &mode) != .FALSE) {
            var pipe: [2]W.HANDLE = undefined;
            if (Win.CreatePipe(&pipe[0], &pipe[1], null, 0) == .FALSE) return failed("make", "a pipe");
            s.theirs = pipe[@intFromBool(!s.input)];
            s.ours = pipe[@intFromBool(s.input)];
            if (Win.SetHandleInformation(s.theirs.?, 1, 1) == .FALSE) return failed("pass on", "a pipe");
            s.console = own;
        } else {
            const same = 2;
            if (Win.DuplicateHandle(
                Win.GetCurrentProcess(),
                own.?,
                Win.GetCurrentProcess(),
                &s.theirs,
                0,
                .TRUE,
                same,
            ) == .FALSE) {
                return failed("pass on", "a stream");
            }
        }
    }

    /// The program has its end now. A pipe that this process holds too would never end.
    fn started(s: *Stream) !void {
        W.CloseHandle(s.theirs.?);
        s.theirs = null;
        const console = s.console orelse return;
        const both = .{ console, s.ours.? };
        s.thread = (if (s.input) Thread.spawn(.{}, type_, both) else Thread.spawn(.{}, show, both)) catch
            return failed("carry", "a stream");
    }

    fn show(console: W.HANDLE, from: W.HANDLE) void {
        // The bytes are UTF-8, which a console takes only when told so.
        const before = Win.GetConsoleOutputCP();
        _ = Win.SetConsoleOutputCP(65001);
        defer _ = Win.SetConsoleOutputCP(before);
        var bytes: [4096]u8 = undefined;
        while (true) {
            var n: u32 = 0;
            if (Win.ReadFile(from, &bytes, bytes.len, &n, null) == .FALSE or n == 0) return;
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
            if (Win.ReadConsoleW(console, &wide, wide.len, &n, null) == .FALSE or n == 0 or wide[0] == end) return;
            if (!put(to, bytes[0..unicode.wtf16LeToWtf8(&bytes, wide[0..n])])) return;
        }
    }

    fn put(to: W.HANDLE, bytes: []const u8) bool {
        var done: u32 = 0;
        while (done < bytes.len) {
            var wrote: u32 = 0;
            if (Win.WriteFile(to, bytes[done..].ptr, @intCast(bytes.len - done), &wrote, null) == .FALSE) return false;
            done += wrote;
        }
        return true;
    }

    /// The rest of what the program said.
    fn drain(s: *Stream) void {
        const t = s.thread orelse return;
        s.carried = true;
        // It may wait for a line that nobody types.
        if (s.input) {
            while (Win.WaitForSingleObject(t.getHandle(), 10) != 0) {
                _ = Win.CancelSynchronousIo(t.getHandle());
            }
        }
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
        const plain = arg.len != 0 and mem.findAny(u8, arg, " \t\n\r\x0b\"") == null;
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

const infinite = math.maxInt(u32);
const Capability = extern struct { sid: *const anyopaque, attributes: u32 = 4 }; // enabled
const Capabilities = extern struct {
    container: *const anyopaque,
    list: ?[*]const Capability,
    count: u32,
    reserved: u32 = 0,
};
const BasicLimits = extern struct {
    process_time: i64 = 0,
    job_time: i64 = 0,
    flags: u32 = 0,
    least: usize = 0,
    most: usize = 0,
    processes: u32 = 0,
    affinity: usize = 0,
    priority: u32 = 0,
    scheduling: u32 = 0,
};
const ExtendedLimits = extern struct {
    basic: BasicLimits = .{},
    io: [6]u64 = @splat(0),
    process_memory: usize = 0,
    job_memory: usize = 0,
    peak_process: usize = 0,
    peak_job: usize = 0,
};
const Accounting = extern struct {
    user: i64,
    kernel: i64,
    period_user: i64,
    period_kernel: i64,
    faults: u32,
    total: u32,
    active: u32,
    ended: u32,
};
const FileInformation = extern struct {
    attributes: u32,
    times: [6]u32,
    volume: u32,
    size: [2]u32,
    links: u32,
    index: [2]u32,
};
const StartupInfo = extern struct { base: W.STARTUPINFOW = blk: {
    var s = mem.zeroes(W.STARTUPINFOW);
    s.cb = @sizeOf(StartupInfo);
    break :blk s;
}, attributes: *anyopaque };

test "rust.host a container is named first in a list of rights, and leaves it as it was" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const sid = Sid.of(&.{ 2, 7, 8, 9 });
    // One entry for everyone, taken from the folder above.
    const everyone = "\x01\x01\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00";
    const entry = "\x00\x10\x14\x00\xff\x01\x1f\x00" ++ everyone;
    const old = "\x01\x00\x04\x84" ++
        "\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00" ++
        "\x14\x00\x00\x00" ++
        "\x02\x00\x1c\x00\x01\x00\x00\x00" ++
        entry;
    try t.expectEqual(null, try relisted(a, old, sid.slice(), &.{}));
    const given = (try relisted(
        a,
        old,
        sid.slice(),
        &.{ .{ .mask = read_mask }, .{ .flags = 11, .mask = write_mask } },
    )).?;
    try t.expectEqual(3, word(u16, given, 24).?);
    try t.expectEqual(given.len - 20, word(u16, given, 22).?);
    try t.expectEqual(0x8504, word(u16, given, 2).?);
    try t.expectEqualSlices(u8, sid.slice(), given[36..][0..sid.len]);
    try t.expectEqual(11, given[28 + 8 + sid.len + 1]);
    try t.expectEqualSlices(u8, entry, given[given.len - entry.len ..]);
    const back = (try relisted(a, given, sid.slice(), &.{})).?;
    try t.expectEqualSlices(u8, old[20..], back[20..]);
    try t.expect(!hasAllowAce(old, shared_read_cap.slice(), read_mask));
    const shared_dacl = (try relisted(a, old, shared_read_cap.slice(), &.{.{ .mask = read_mask }})).?;
    try t.expect(hasAllowAce(shared_dacl, shared_read_cap.slice(), read_mask));
    try t.expect(!hasAllowAce(shared_dacl, shared_read_cap.slice(), write_mask));
    const shared_back = (try relisted(a, shared_dacl, shared_read_cap.slice(), &.{})).?;
    try t.expect(!hasAllowAce(shared_back, shared_read_cap.slice(), read_mask));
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
    const line = try commandLine(
        a,
        "C:\\a b\\p.exe",
        &.{ "one", "", "two words", "a\\\\b", "q\"q", "end \\", "s\\\"" },
    );
    try t.expectEqualStrings(
        "\"C:\\a b\\p.exe\" one \"\" \"two words\" a\\\\b \"q\\\"q\" \"end \\\\\" \"s\\\\\\\"\"",
        try unicode.wtf16LeToWtf8Alloc(a, line),
    );
}

test "rust.host allow_starts_dirs normalizes separators and rejects sibling prefixes" {
    const t = std.testing;
    try t.expect(isUnderAllowedDir("C:\\a.exe", "C:\\"));
    try t.expect(isUnderAllowedDir("C:\\a.exe", "C:/"));
    try t.expect(isUnderAllowedDir("C:\\foo\\a.exe", "C:\\foo"));
    try t.expect(isUnderAllowedDir("C:\\foo\\sub\\a.exe", "C:/foo/"));
    try t.expect(isUnderAllowedDir("C:\\FOO\\a.exe", "c:/foo"));
    try t.expect(!isUnderAllowedDir("C:\\foobar\\a.exe", "C:\\foo"));
    try t.expect(!isUnderAllowedDir("C:\\foobar\\a.exe", "C:/foo/"));
    try t.expect(!isUnderAllowedDir("C:\\foo", "C:\\foo"));
    try t.expect(!isUnderAllowedDir("D:\\a.exe", "C:\\"));
    try t.expect(!isUnderAllowedDir("C:\\a.exe", "/"));
    try t.expect(!isUnderAllowedDir("C:\\a.exe", ""));
}
