//! Native store operations. Probe once per process, negotiate filesystem
//! support separately on each volume.
const std = @import("std");
const os = @import("builtin").os.tag;
const Io = std.Io;
const L = std.os.linux;
const W = std.os.windows;
const Bytes = []const u8;
pub const mmap = std.posix.mmap;
pub const munmap = std.posix.munmap;
pub const msync = std.c.msync;
pub const getenv = std.c.getenv;
const heap = std.heap;
const mem = std.mem;
const posix = std.posix;
const unicode = std.unicode;
pub extern "c" fn pthread_fchdir_np(fd: c_int) c_int;
pub const PeerId = if (os == .windows) u32 else std.c.uid_t;
pub extern "c" fn getpeereid(fd: c_int, euid: *PeerId, egid: *PeerId) c_int;
/// For the test that holds the instruction for a square root against them.
pub extern "c" fn sqrt(x: f64) f64;
pub extern "c" fn sqrtf(x: f32) f32;

const Mapping = []align(heap.page_size_min) const u8;

pub fn releaseMapping(mapping: Mapping) void {
    if (os == .windows) heap.page_allocator.free(mapping) else munmap(mapping);
}

pub fn mapReadOnly(file: Io.File, io: Io, size: usize) !Mapping {
    if (os != .windows) return mmap(null, size, .{ .READ = true }, .{ .TYPE = .PRIVATE }, file.handle, 0);
    const data = try heap.page_allocator.alignedAlloc(u8, .fromByteUnits(heap.page_size_min), size);
    errdefer heap.page_allocator.free(data);
    const n = try file.readPositionalAll(io, data, 0);
    if (n != size) return error.TruncatedObject;
    return data;
}

pub fn readSource(dir: Io.Dir, io: Io, alloc: mem.Allocator, path: Bytes) ![]u8 {
    return dir.readFileAlloc(io, path, alloc, .limited(32 * 1024 * 1024));
}

pub fn lookupEnv(environ: std.process.Environ, comptime name: [:0]const u8) ?Bytes {
    if (os != .windows) return environ.getPosix(name) orelse envVar(name);
    return if (comptime mem.eql(u8, name, "HOME")) home() else envVar(name);
}

pub fn envVar(name: [*:0]const u8) ?Bytes {
    return mem.span(getenv(name) orelse return null);
}

/// The user's folder.
pub fn home() ?Bytes {
    return envVar("HOME") orelse if (os == .windows) envVar("USERPROFILE") else null;
}

/// This process's own.
pub fn environment(a: mem.Allocator) !std.process.Environ.Map {
    const own: std.process.Environ = .{
        .block = if (os == .windows) .global else .{ .slice = @ptrCast(mem.span(std.c.environ)) },
    };
    return own.createMap(a);
}

/// Linux opens non-iterable directories with O_PATH. Such a descriptor
/// supports relative lookup but fsync returns EBADF. Open the same directory
/// for reading through the caller's handle, even if it was renamed.
pub fn syncDirectory(io: Io, dir: Io.Dir) !void {
    const parent = if (os == .linux) try dir.openDir(io, ".", .{ .iterate = true }) else dir;
    defer if (os == .linux) parent.close(io);
    const file: Io.File = .{ .handle = parent.handle, .flags = .{ .nonblocking = false } };
    try file.sync(io);
}

pub const Entry = struct {
    name: Bytes,
    kind: Io.File.Kind,
    size: u64,
    mtime_ns: i128,
    ctime_ns: i128 = 0,
    inode: ?Io.File.INode = null,
};

fn read(comptime T: type, b: Bytes, offset: usize) T {
    return mem.readInt(T, b[offset..][0..@sizeOf(T)], .little);
}

pub const OsCaps = struct {
    linux_major: u16 = 0,
    linux_minor: u16 = 0,
    io_uring_sqpoll: bool = false,
    futex_waitv: bool = false,
    landlock_v5: bool = false,
    io_uring_cbpf_filter: bool = false,
    io_uring_non_circular: bool = false,
    rseq_slice_ext: bool = false,
    openat2_emptypath: bool = false,
    create_io_ring: bool = false,
    nt_query: ?*anyopaque = null,
    copy_file2: ?*anyopaque = null,

    fn probe() error{}!OsCaps {
        var c: OsCaps = .{};
        if (os == .windows) {
            c.create_io_ring = moduleSymbol("kernelbase.dll", "CreateIoRing") != null;
            c.nt_query = moduleSymbol("ntdll.dll", "NtQueryDirectoryFileEx");
            c.copy_file2 = moduleSymbol("kernelbase.dll", "CopyFile2");
        }
        if (os == .linux) linuxProbe(&c);
        return c;
    }
};

var features: @import("sync.zig").Once(OsCaps) = .{};

pub fn caps() *const OsCaps {
    return features.get(OsCaps.probe) catch unreachable;
}

fn metadata(io: Io, dir: Io.Dir, name: Bytes) !Entry {
    if (os == .linux) if (linuxMetadata(dir, name)) |s| return s;
    const s = try dir.statFile(io, name, .{ .follow_symlinks = false });
    return .{
        .name = name,
        .kind = s.kind,
        .size = s.size,
        .mtime_ns = s.mtime.nanoseconds,
        .ctime_ns = s.ctime.nanoseconds,
        .inode = @intCast(s.inode),
    };
}

// sys/attr.h: RETURNED_ATTRS, FILEID, CHGTIME, MODTIME, OBJTYPE, NAME
// and FILE_DATALENGTH. Packed fields have only 4-byte alignment.
const AttrList = extern struct {
    count: u16 = 5,
    reserved: u16 = 0,
    common: u32 = 0x82000c09,
    volume: u32 = 0,
    directory: u32 = 0,
    file: u32 = 0x200,
    fork: u32 = 0,
};
extern "c" fn getattrlistbulk(fd: c_int, attrs: *AttrList, buf: [*]u8, len: usize, options: u64) c_int;

fn timestamp(b: Bytes, offset: usize) i128 {
    return @as(i128, read(i64, b, offset)) * 1_000_000_000 + read(i64, b, offset + 8);
}

fn darwinEntry(io: Io, dir: Io.Dir, b: Bytes) !Entry {
    // attrreference_t offsets start at the reference after length and attribute_set_t.
    if (b.len < 32 or read(u32, b, 4) & 1 == 0) return error.InvalidDirectoryRecord;
    const start = @as(usize, 24) + read(u32, b, 24);
    const n = read(u32, b, 28);
    if (n == 0 or start + n > b.len or b[start + n - 1] != 0) return error.InvalidDirectoryRecord;
    const name = b[start .. start + n - 1];
    if (read(u32, b, 4) != (AttrList{}).common or b.len < 76) return metadata(io, dir, name);
    const kind: Io.File.Kind = switch (read(u32, b, 32)) {
        1 => .file,
        2 => .directory,
        5 => .sym_link,
        else => .unknown,
    };
    const data = read(u32, b, 16) & 0x200 != 0;
    if ((data and b.len < 84) or (!data and kind == .file)) return metadata(io, dir, name);
    return .{
        .name = name,
        .kind = kind,
        .size = if (data) read(u64, b, 76) else 0,
        .mtime_ns = timestamp(b, 36),
        .ctime_ns = timestamp(b, 52),
        .inode = read(u64, b, 68),
    };
}

/// Requires a freshly opened iterable directory. Names expire at callback
/// return. Retry only before delivery, so no callback can be replayed.
/// Returns the number of native bulk reads including EOF, or zero for iteration.
pub fn bulkScanDir(io: Io, dir: Io.Dir, ctx: anytype, comptime visit: fn (@TypeOf(ctx), Entry) anyerror!void) !usize {
    if (os == .macos) {
        var buf: [65536]u8 align(8) = undefined;
        var calls: usize = 0;
        var attrs: AttrList = .{};
        while (true) {
            const count = getattrlistbulk(dir.handle, &attrs, &buf, buf.len, 0);
            if (count < 0) {
                if (posix.errno(count) == .INTR) continue;
                if (calls == 0) break;
                return error.DirectoryReadFailed;
            }
            calls += 1;
            if (count == 0) return calls;
            var rest: Bytes = &buf;
            for (0..@intCast(count)) |_| {
                if (rest.len < 4) return error.InvalidDirectoryRecord;
                const n = read(u32, rest, 0);
                if (n > rest.len) return error.InvalidDirectoryRecord;
                try visit(ctx, try darwinEntry(io, dir, rest[0..n]));
                rest = rest[n..];
            }
        }
    }
    if (os == .windows) if (try windowsScan(dir, ctx, visit)) |n| return n;
    var it = dir.iterate();
    while (try it.next(io)) |e| try visit(ctx, try metadata(io, dir, e.name));
    return 0;
}

// Both LP64 statvfs ABIs start with two unsigned longs. Darwin's block
// and inode counters are 32-bit even on arm64. Linux adds six spare ints.
pub const Disk = struct {
    const Count = if (os == .macos) u32 else u64;
    pub const Stat = extern struct {
        bsize: u64,
        frsize: u64,
        blocks: Count,
        bfree: Count,
        bavail: Count,
        files: Count,
        ffree: Count,
        favail: Count,
        fsid: u64,
        flags: u64,
        namemax: u64,
        spare: [6]c_int,
    };
    pub extern "c" fn fstatvfs(fd: c_int, stat: *Stat) c_int;
    pub extern "c" fn getiopolicy_np(kind: c_int, scope: c_int) c_int;
    pub extern "c" fn setiopolicy_np(kind: c_int, scope: c_int, policy: c_int) c_int;
    const win = std.os.windows;
    pub extern "kernel32" fn GetDiskFreeSpaceExW(
        path: [*:0]const u16,
        available: *u64,
        total: *u64,
        free: ?*u64,
    ) callconv(.winapi) win.BOOL;
};

pub const Win = struct {
    const Handle = W.HANDLE;
    pub extern "kernel32" fn CreateFileW(
        [*:0]const u16,
        u32,
        u32,
        ?*const anyopaque,
        u32,
        u32,
        ?Handle,
    ) callconv(.winapi) ?Handle;
    pub extern "kernel32" fn CloseHandle(Handle) callconv(.winapi) i32;
    pub extern "kernel32" fn GetVolumeInformationByHandleW(
        Handle,
        ?[*]u16,
        u32,
        ?*u32,
        ?*u32,
        ?*u32,
        [*]u16,
        u32,
    ) callconv(.winapi) i32;
    pub extern "kernel32" fn DeviceIoControl(
        Handle,
        u32,
        ?*const anyopaque,
        u32,
        ?*anyopaque,
        u32,
        *u32,
        ?*anyopaque,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn GetModuleHandleW(name: [*:0]const u16) callconv(.winapi) ?Handle;
    pub extern "kernel32" fn GetProcAddress(module: Handle, name: [*:0]const u8) callconv(.winapi) ?*anyopaque;
    pub extern "kernel32" fn CreateFileMappingW(
        file: Handle,
        attrs: ?*anyopaque,
        protect: u32,
        high: u32,
        low: u32,
        name: ?[*:0]const u16,
    ) callconv(.winapi) ?Handle;
    pub extern "kernel32" fn VirtualFree(address: [*]u8, size: usize, flags: u32) callconv(.winapi) i32;
    pub extern "kernel32" fn UnmapViewOfFile(address: [*]u8) callconv(.winapi) i32;
    pub extern "kernel32" fn TlsAlloc() callconv(.winapi) u32;
    pub extern "kernel32" fn TlsFree(u32) callconv(.winapi) i32;
    pub extern "kernel32" fn TlsSetValue(u32, ?*anyopaque) callconv(.winapi) i32;
    pub extern "kernel32" fn OpenProcess(access: u32, inherit: W.BOOL, pid: u32) callconv(.winapi) ?Handle;
    pub extern "kernel32" fn ReadFile(
        file: W.HANDLE,
        out: [*]u8,
        len: u32,
        read: *u32,
        overlapped: ?*anyopaque,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn WriteFile(
        file: W.HANDLE,
        from: [*]const u8,
        len: u32,
        wrote: *u32,
        overlapped: ?*anyopaque,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn MoveFileExW(from: [*:0]const u16, to: [*:0]const u16, flags: u32) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn DeleteFileW(name: [*:0]const u16) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn CreateDirectoryW(
        name: [*:0]const u16,
        security: ?*const anyopaque,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn RemoveDirectoryW(name: [*:0]const u16) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn CreateHardLinkW(
        name: [*:0]const u16,
        of: [*:0]const u16,
        security: ?*const anyopaque,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn CreateProcessW(
        program: ?[*:0]const u16,
        line: [*:0]u16,
        process: ?*const anyopaque,
        thread: ?*const anyopaque,
        inherit: W.BOOL,
        flags: u32,
        env: ?*const anyopaque,
        cwd: ?[*:0]const u16,
        start: *const anyopaque,
        out: *W.PROCESS.INFORMATION,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn WaitForSingleObject(handle: W.HANDLE, ms: u32) callconv(.winapi) u32;
    pub extern "kernel32" fn TerminateProcess(process: W.HANDLE, code: u32) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn GetCurrentProcessId() callconv(.winapi) u32;
    pub extern "kernel32" fn CreateEventW(
        security: ?*const anyopaque,
        manual: W.BOOL,
        set: W.BOOL,
        name: [*:0]const u16,
    ) callconv(.winapi) ?W.HANDLE;
    pub extern "kernel32" fn OpenEventW(access: u32, inherit: W.BOOL, name: [*:0]const u16) callconv(.winapi) ?W.HANDLE;
    pub extern "kernel32" fn CreateNamedPipeW(
        name: [*:0]const u16,
        mode: u32,
        kind: u32,
        most: u32,
        out: u32,
        in: u32,
        ms: u32,
        security: ?*const anyopaque,
    ) callconv(.winapi) ?W.HANDLE;
    pub extern "advapi32" fn GetKernelObjectSecurity(
        handle: W.HANDLE,
        what: u32,
        out: *anyopaque,
        len: u32,
        needed: *u32,
    ) callconv(.winapi) W.BOOL;
    pub extern "advapi32" fn RegCreateKeyExW(
        key: *anyopaque,
        name: [*:0]const u16,
        reserved: u32,
        class: ?[*:0]const u16,
        options: u32,
        access: u32,
        security: ?*const anyopaque,
        out: **anyopaque,
        how: ?*u32,
    ) callconv(.winapi) u32;
    pub extern "advapi32" fn RegOpenKeyExW(
        key: *anyopaque,
        name: [*:0]const u16,
        options: u32,
        access: u32,
        out: **anyopaque,
    ) callconv(.winapi) u32;
    pub extern "advapi32" fn RegDeleteKeyW(key: *anyopaque, name: [*:0]const u16) callconv(.winapi) u32;
    pub extern "advapi32" fn RegCloseKey(key: *anyopaque) callconv(.winapi) u32;
    pub extern "advapi32" fn OpenSCManagerW(
        machine: ?[*:0]const u16,
        database: ?[*:0]const u16,
        access: u32,
    ) callconv(.winapi) ?*anyopaque;
    pub extern "advapi32" fn CloseServiceHandle(handle: *anyopaque) callconv(.winapi) W.BOOL;
    pub extern "ws2_32" fn WSAStartup(version: u16, out: *anyopaque) callconv(.winapi) i32;
    pub extern "ws2_32" fn WSAGetLastError() callconv(.winapi) i32;
    pub extern "ws2_32" fn closesocket(s: usize) callconv(.winapi) i32;
    pub extern "ws2_32" fn connect(s: usize, to: *const anyopaque, len: i32) callconv(.winapi) i32;
    pub extern "ws2_32" fn bind(s: usize, to: *const anyopaque, len: i32) callconv(.winapi) i32;
    pub extern "ws2_32" fn listen(s: usize, most: i32) callconv(.winapi) i32;
    pub extern "ws2_32" fn getsockname(s: usize, out: *anyopaque, len: *i32) callconv(.winapi) i32;
    pub extern "ws2_32" fn sendto(
        s: usize,
        from: [*]const u8,
        len: i32,
        flags: i32,
        to: *const anyopaque,
        to_len: i32,
    ) callconv(.winapi) i32;
    pub extern "ntdll" fn NtOpenFile(
        handle: *W.HANDLE,
        access: u32,
        attributes: *const W.OBJECT.ATTRIBUTES,
        status: *W.IO_STATUS_BLOCK,
        share: u32,
        options: u32,
    ) callconv(.winapi) W.NTSTATUS;
    pub extern "ntdll" fn NtQuerySecurityObject(
        handle: W.HANDLE,
        what: u32,
        out: ?*anyopaque,
        len: u32,
        needed: *u32,
    ) callconv(.winapi) W.NTSTATUS;
    pub extern "ntdll" fn NtSetSecurityObject(
        handle: W.HANDLE,
        what: u32,
        from: *const anyopaque,
    ) callconv(.winapi) W.NTSTATUS;
    pub extern "kernel32" fn GetFileInformationByHandle(file: W.HANDLE, out: *anyopaque) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn CreateMutexW(
        security: ?*const anyopaque,
        own: W.BOOL,
        name: [*:0]const u16,
    ) callconv(.winapi) ?W.HANDLE;
    pub extern "kernel32" fn ReleaseMutex(mutex: W.HANDLE) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn CreateJobObjectW(
        security: ?*const anyopaque,
        name: ?[*:0]const u16,
    ) callconv(.winapi) ?W.HANDLE;
    pub extern "kernel32" fn SetInformationJobObject(
        job: W.HANDLE,
        what: u32,
        info: *const anyopaque,
        len: u32,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn QueryInformationJobObject(
        job: W.HANDLE,
        what: u32,
        info: *anyopaque,
        len: u32,
        needed: ?*u32,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn TerminateJobObject(job: W.HANDLE, code: u32) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn InitializeProcThreadAttributeList(
        list: ?*anyopaque,
        count: u32,
        flags: u32,
        size: *usize,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn UpdateProcThreadAttribute(
        list: *anyopaque,
        flags: u32,
        attribute: usize,
        value: *const anyopaque,
        size: usize,
        old: ?*anyopaque,
        old_size: ?*usize,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn DeleteProcThreadAttributeList(list: *anyopaque) callconv(.winapi) void;
    pub extern "kernel32" fn ResumeThread(thread: W.HANDLE) callconv(.winapi) u32;
    pub extern "kernel32" fn GetExitCodeProcess(process: W.HANDLE, code: *u32) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn QueryFullProcessImageNameW(
        process: W.HANDLE,
        flags: u32,
        out: [*]u16,
        len: *u32,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn CreateIoCompletionPort(
        file: W.HANDLE,
        port: ?W.HANDLE,
        key: usize,
        threads: u32,
    ) callconv(.winapi) ?W.HANDLE;
    pub extern "kernel32" fn GetQueuedCompletionStatus(
        port: W.HANDLE,
        bytes: *u32,
        key: *usize,
        overlapped: *usize,
        ms: u32,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn PostQueuedCompletionStatus(
        port: W.HANDLE,
        bytes: u32,
        key: usize,
        overlapped: ?*anyopaque,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn SetConsoleCtrlHandler(
        handler: *const fn (u32) callconv(.winapi) W.BOOL,
        add: W.BOOL,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn GetStdHandle(which: u32) callconv(.winapi) ?W.HANDLE;
    pub extern "kernel32" fn GetConsoleMode(handle: W.HANDLE, mode: *u32) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn CreatePipe(
        read: *W.HANDLE,
        write: *W.HANDLE,
        security: ?*const anyopaque,
        size: u32,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn SetHandleInformation(handle: W.HANDLE, mask: u32, flags: u32) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn DuplicateHandle(
        from: W.HANDLE,
        handle: W.HANDLE,
        to: W.HANDLE,
        out: *?W.HANDLE,
        access: u32,
        inherit: W.BOOL,
        options: u32,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn GetCurrentProcess() callconv(.winapi) W.HANDLE;
    pub extern "kernel32" fn ReadConsoleW(
        console: W.HANDLE,
        out: [*]u16,
        len: u32,
        read: *u32,
        control: ?*anyopaque,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn GetConsoleOutputCP() callconv(.winapi) u32;
    pub extern "kernel32" fn SetConsoleOutputCP(page: u32) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn CancelSynchronousIo(thread: W.HANDLE) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn Sleep(ms: u32) callconv(.winapi) void;
    pub extern "kernel32" fn GetModuleHandleExW(
        flags: u32,
        name: ?*const anyopaque,
        module: *?Handle,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn VirtualQuery(
        address: ?*const anyopaque,
        buffer: *anyopaque,
        length: usize,
    ) callconv(.winapi) usize;
    pub extern "kernel32" fn GetEnvironmentVariableW(
        name: [*:0]const u16,
        buffer: ?[*]u16,
        size: u32,
    ) callconv(.winapi) u32;
    pub extern "kernel32" fn SetEnvironmentVariableW(
        name: [*:0]const u16,
        value: ?[*:0]const u16,
    ) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn SetStdHandle(which: u32, handle: Handle) callconv(.winapi) W.BOOL;
    pub extern "kernel32" fn GetTickCount64() callconv(.winapi) u64;
    pub const open_socket = @extern(*const fn (
        family: i32,
        kind: i32,
        protocol: i32,
    ) callconv(.winapi) usize, .{ .name = "socket", .library_name = "ws2_32" });
    pub extern "userenv" fn CreateAppContainerProfile(
        name: [*:0]const u16,
        shown: [*:0]const u16,
        about: [*:0]const u16,
        capabilities: ?*const anyopaque,
        count: u32,
        sid: *[*]const u8,
    ) callconv(.winapi) i32;
    pub extern "userenv" fn DeleteAppContainerProfile(name: [*:0]const u16) callconv(.winapi) i32;
    pub extern "advapi32" fn FreeSid(sid: [*]const u8) callconv(.winapi) ?*anyopaque;
};

// Darwin statfs64 has 72 bytes before f_fstypename, Linux starts with
// a native word. Reserve aligned space for either complete structure.
pub const FsStats = extern struct {
    word: usize,
    tail: [4096]u8,
};
// On x86-64 macOS the plain names fill the older structure, whose type name is elsewhere.
const stats_suffix = if (@import("builtin").os.tag == .macos and @import("builtin").cpu.arch == .x86_64)
    "$INODE64"
else
    "";
pub const statfs = @extern(*const fn (
    [*:0]const u8,
    *FsStats,
) callconv(.c) c_int, .{ .name = "statfs" ++ stats_suffix });
pub const fstatfs = @extern(*const fn (c_int, *FsStats) callconv(.c) c_int, .{ .name = "fstatfs" ++ stats_suffix });
pub extern "c" fn realpath(name: [*:0]const u8, out: ?[*]u8) ?[*:0]u8;
/// Linux only.
pub extern "c" fn sbrk(more: isize) *anyopaque;
pub extern "c" fn setenv(name: [*:0]const u8, value: [*:0]const u8, replace: c_int) c_int;
pub extern "c" fn unsetenv(name: [*:0]const u8) c_int;
pub extern "c" fn renamex_np(a: [*:0]const u8, b: [*:0]const u8, flags: c_uint) c_int;
extern "c" fn clonefile([*:0]const u8, [*:0]const u8, u32) c_int;

fn buffered(io: Io, input: Io.File, output: Io.File, offset: u64) !void {
    var pos = offset;
    var buf: [65536]u8 = undefined;
    while (true) {
        const n = try input.readPositional(io, &.{&buf}, pos);
        if (n == 0) return;
        try output.writePositionalAll(io, buf[0..n], pos);
        pos += n;
    }
}

/// Destination is a new private sibling. Publication belongs to the caller.
pub fn cloneOrCopyFile(io: Io, src: Bytes, dst: Bytes) !void {
    _ = try cloneOrCopyFileWithStats(io, src, dst);
}

/// Returns true only for a Darwin clonefile, the operation counted by Mach-O delta stats.
pub fn cloneOrCopyFileWithStats(io: Io, src: Bytes, dst: Bytes) !bool {
    if (mem.indexOfScalar(u8, src, 0) != null or mem.indexOfScalar(u8, dst, 0) != null) return error.InvalidPath;
    if (os == .linux) {
        try linuxCopy(io, src, dst);
    } else if (os == .windows) {
        try windowsClone(io, src, dst);
    } else {
        if (os == .macos) {
            const from = try posix.toPosixPath(src);
            const to = try posix.toPosixPath(dst);
            switch (posix.errno(clonefile(&from, &to, 0))) {
                .SUCCESS => return true,
                .EXIST => return error.PathAlreadyExists,
                .XDEV, .OPNOTSUPP, .NOSYS, .INVAL => {},
                else => return error.CloneFailed,
            }
        }
        const dir = Io.Dir.cwd();
        try dir.copyFile(src, dir, dst, io, .{ .replace = false });
    }
    return false;
}

/// Windows only: an export of a module this process has already loaded.
pub fn moduleSymbol(comptime dll: Bytes, name: [*:0]const u8) ?*anyopaque {
    const module = Win.GetModuleHandleW(unicode.utf8ToUtf16LeStringLiteral(dll)) orelse return null;
    return Win.GetProcAddress(module, name);
}

// The iterable directory is synchronous, as required by Io.Threaded.
// Only switch enumerators before delivering the first batch.
fn windowsScan(dir: Io.Dir, ctx: anytype, comptime visit: fn (@TypeOf(ctx), Entry) anyerror!void) !?usize {
    const Query = *const fn (
        W.HANDLE,
        ?W.HANDLE,
        ?*anyopaque,
        ?*anyopaque,
        *W.IO_STATUS_BLOCK,
        *anyopaque,
        u32,
        W.FILE.INFORMATION_CLASS,
        u32,
        ?*W.UNICODE_STRING,
    ) callconv(.winapi) W.NTSTATUS;
    const query: Query = @ptrCast(caps().nt_query orelse return null);
    var buf: [64 * 1024]u8 align(8) = undefined;
    var calls: usize = 0;
    while (true) {
        var iosb: W.IO_STATUS_BLOCK = undefined;
        calls += 1;
        switch (query(
            dir.handle,
            null,
            null,
            null,
            &iosb,
            &buf,
            buf.len,
            .IdBothDirectory,
            @intFromBool(calls == 1),
            null,
        )) {
            .SUCCESS => {},
            .NO_MORE_FILES, .NO_SUCH_FILE => return calls,
            .ACCESS_DENIED => return error.AccessDenied,
            else => |status| return if (calls == 1) null else W.unexpectedStatus(status),
        }
        if (iosb.Information > buf.len) return error.BadDirectoryRecord;
        var row: Bytes = buf[0..iosb.Information];
        while (true) {
            // FILE_ID_BOTH_DIR_INFORMATION: FileId at 96, FileName at 104.
            if (row.len < 104) return error.BadDirectoryRecord;
            const next = read(u32, row, 0);
            const end = if (next == 0) row.len else next;
            const n = read(u32, row, 60);
            if (end > row.len or end < 104 or n > end - 104 or n == 0 or (n | next) & 1 != 0) {
                return error.BadDirectoryRecord;
            }
            const wide: [*]const u16 = @ptrCast(@alignCast(row[104..].ptr));
            var storage: [Io.Dir.max_name_bytes]u8 = undefined;
            const units = wide[0 .. n / 2];
            if (unicode.calcWtf8Len(units) > storage.len) return error.NameTooLong;
            const name = storage[0..unicode.wtf16LeToWtf8(&storage, units)];
            if (!mem.eql(u8, name, ".") and !mem.eql(u8, name, "..")) {
                const attrs = read(u32, row, 56);
                try visit(ctx, .{
                    .name = name,
                    .kind = if (attrs & 0x400 != 0) .sym_link else if (attrs & 0x10 != 0) .directory else .file,
                    .inode = read(i64, row, 96),
                    .size = read(u64, row, 40),
                    .mtime_ns = W.fromSysTime(read(i64, row, 24)).nanoseconds,
                    .ctime_ns = W.fromSysTime(read(i64, row, 32)).nanoseconds,
                });
            }
            if (next == 0) break;
            row = row[next..];
        }
    }
}

fn windowsClone(io: Io, src: Bytes, dst: Bytes) !void {
    const dir = Io.Dir.cwd();
    {
        const input = try dir.openFile(io, src, .{});
        defer input.close(io);
        const size = try input.length(io);
        const output = try dir.createFile(io, dst, .{ .exclusive = true, .read = true });
        errdefer dir.deleteFile(io, dst) catch |err|
            std.log.err("remove partial clone {s}: {s}", .{ dst, @errorName(err) });
        defer output.close(io);
        if (size == 0) return;
        // ReFS requires an allocated destination range and cluster-aligned
        // extents. Clone whole clusters and copy the unaligned tail.
        const count = mem.alignBackward(u64, size, 65536);
        const Extents = extern struct { source: W.HANDLE, from: u64 = 0, to: u64 = 0, count: u64 };
        const request = Extents{ .source = input.handle, .count = count };
        if (count != 0) {
            if (output.setLength(io, count)) {
                const result = try io.operate(.{ .device_io_control = .{
                    .file = output,
                    .code = @bitCast(@as(u32, 0x00098344)),
                    .in = mem.asBytes(&request),
                } });
                if (result.device_io_control.u.Status == .SUCCESS) return buffered(io, input, output, count);
            } else |err| switch (err) {
                error.Canceled => return err,
                else => {}, // A volume unable to extend may still support an exact-size copy.
            }
        }
    }
    try dir.deleteFile(io, dst);
    if (caps().copy_file2) |addr| {
        const Params = extern struct {
            size: u32 = @sizeOf(@This()),
            flags: u32 = 1,
            cancel: ?*i32 = null,
            callback: ?*anyopaque = null,
            context: ?*anyopaque = null,
        };
        const copy: *const fn ([*:0]const u16, [*:0]const u16, *const Params) callconv(.winapi) i32 = @ptrCast(addr);
        const a = heap.page_allocator;
        const from = try unicode.wtf8ToWtf16LeAllocZ(a, src);
        defer a.free(from);
        const to = try unicode.wtf8ToWtf16LeAllocZ(a, dst);
        defer a.free(to);
        if (copy(from, to, &.{}) >= 0) return; // COPY_FILE_FAIL_IF_EXISTS
    }
    try dir.copyFile(src, dir, dst, io, .{ .replace = false });
}

// Linux UAPI. Never weaken RESOLVE_BENEATH on a failed lookup. Empty
// path means reopen the base descriptor, not the current directory.
pub fn openBeneath(base: L.fd_t, path: [:0]const u8) !L.fd_t {
    if (mem.findScalar(u8, path, 0) != null) return error.InvalidPath;
    const empty_path = 1 << 26;
    const flags: u32 = @bitCast(L.O{ .CLOEXEC = true });
    const how = [3]u64{ flags | (if (path.len == 0) @as(u32, empty_path) else 0), 0, 0x08 };
    const r = L.syscall4(
        .openat2,
        @bitCast(@as(isize, base)),
        @intFromPtr(path.ptr),
        @intFromPtr(&how),
        @sizeOf(@TypeOf(how)),
    );
    return switch (L.errno(r)) {
        .SUCCESS => @intCast(r),
        .NOSYS, .INVAL => error.Unsupported,
        .XDEV => error.PathOutsideRoot,
        .NOENT => error.FileNotFound,
        .ACCES, .PERM => error.AccessDenied,
        else => |e| posix.unexpectedErrno(e),
    };
}

fn probeRing(flags: u32, c: *OsCaps) bool {
    var p = mem.zeroes(L.io_uring_params);
    p.flags = flags;
    const fd = L.io_uring_setup(2, &p);
    if (L.errno(fd) != .SUCCESS) return false;
    defer _ = L.close(@intCast(fd));
    // REGISTER_BPF_FILTER with one unreadable argument reaches copy_from_user
    // only if the opcode exists. No filter is installed on this ephemeral ring.
    if (c.linux_major >= 7 and !c.io_uring_cbpf_filter)
        c.io_uring_cbpf_filter = L.errno(L.syscall4(.io_uring_register, fd, 37, 0, 1)) == .FAULT;
    return true;
}

fn linuxProbe(c: *OsCaps) void {
    var uts: L.utsname = undefined;
    if (L.errno(L.uname(&uts)) != .SUCCESS) return;
    var parts = mem.tokenizeAny(u8, mem.sliceTo(&uts.release, 0), ".-");
    c.linux_major = std.fmt.parseInt(u16, parts.next() orelse return, 10) catch return;
    c.linux_minor = std.fmt.parseInt(u16, parts.next() orelse return, 10) catch return;
    const version = @as(u32, c.linux_major) << 16 | c.linux_minor;
    if (version >= 0x50001) c.io_uring_sqpoll = probeRing(L.IORING_SETUP_SQPOLL, c);
    if (version >= 0x50010) c.futex_waitv = L.errno(L.syscall5(.futex_waitv, 0, 0, 0, 0, 0)) == .INVAL;
    if (version >= 0x6000a) {
        const abi = L.syscall3(.landlock_create_ruleset, 0, 0, 1);
        c.landlock_v5 = L.errno(abi) == .SUCCESS and abi >= 5;
    }
    if (version < 0x70000) return;
    // SQ_REWIND requires NO_SQARRAY and cannot be combined with SQPOLL.
    c.io_uring_non_circular = probeRing((1 << 20) | (1 << 16), c);
    if (!c.io_uring_non_circular and !c.io_uring_sqpoll) _ = probeRing(0, c);
    c.rseq_slice_ext = L.errno(L.syscall5(.prctl, 79, 1, 0, 0, 0)) == .SUCCESS;
    if (version < 0x70002) return;
    const base = openBeneath(L.AT.FDCWD, ".") catch return;
    defer _ = L.close(base);
    const again = openBeneath(base, "") catch return;
    _ = L.close(again);
    c.openat2_emptypath = true;
}

fn linuxMetadata(dir: Io.Dir, name: Bytes) ?Entry {
    const path = posix.toPosixPath(name) catch return null;
    var s: L.Statx = undefined;
    if (L.errno(L.statx(dir.handle, &path, L.AT.SYMLINK_NOFOLLOW, .BASIC_STATS, &s)) != .SUCCESS) return null;
    if (!s.mask.TYPE or !s.mask.SIZE or !s.mask.CTIME or !s.mask.MTIME or !s.mask.INO) return null;
    return .{
        .name = name,
        .size = s.size,
        .inode = s.ino,
        .kind = switch (s.mode & L.S.IFMT) {
            L.S.IFDIR => .directory,
            L.S.IFREG => .file,
            L.S.IFLNK => .sym_link,
            else => return null,
        },
        .mtime_ns = @as(i128, s.mtime.sec) * 1_000_000_000 + s.mtime.nsec,
        .ctime_ns = @as(i128, s.ctime.sec) * 1_000_000_000 + s.ctime.nsec,
    };
}

fn linuxCopy(io: Io, src: Bytes, dst: Bytes) !void {
    const dir = Io.Dir.cwd();
    const input = try dir.openFile(io, src, .{});
    defer input.close(io);
    const output = try dir.createFile(io, dst, .{ .exclusive = true, .permissions = (try input.stat(io)).permissions });
    errdefer dir.deleteFile(io, dst) catch |err| std.log.err("cleanup {s}: {t}", .{ dst, err });
    defer output.close(io);
    if (L.errno(L.ioctl(output.handle, 0x40049409, @intCast(input.handle))) == .SUCCESS) return;
    var pos: u64 = 0;
    while (true) {
        const n = L.copy_file_range(input.handle, null, output.handle, null, 1 << 30, 0);
        switch (L.errno(n)) {
            .SUCCESS => if (n == 0) return else {
                pos += n;
            },
            .INTR => continue,
            else => return buffered(io, input, output, pos),
        }
    }
}

// Executable pages use VirtualFree on Windows and munmap on POSIX.
pub const unmapPages = std.heap.PageAllocator.unmap;
pub const pread = std.c.pread;
pub const pwrite = std.c.pwrite;
pub const mprotect = std.c.mprotect;
pub extern "c" fn sandbox_init(profile_text: [*:0]const u8, flags: u64, message: ?*?[*:0]u8) c_int;
/// macOS only.
pub const counters = struct {
    pub const cpi = 1;
    /// PROC_PIDTHREADCOUNTS of XNU's proc_info: by the core's performance level.
    pub const thread_counts = 34;
    pub const ThreadCounts = extern struct {
        len: u16 = 0,
        reserved: [3]u16 = @splat(0),
        levels: [4]extern struct {
            instructions: u64 = 0,
            cycles: u64 = 0,
            user: u64 = 0,
            system: u64 = 0,
            energy: u64 = 0,
        } = @splat(.{}),
    };
    /// PROC_PIDTHREADID64INFO of libproc.h. A thread that could run, but has no core, is in state 1 too.
    pub const thread_info = 15;
    pub const ThreadInfo = extern struct {
        user: u64 = 0,
        system: u64 = 0,
        usage: i32 = 0,
        policy: i32 = 0,
        state: i32 = 0,
        flags: i32 = 0,
        sleep: i32 = 0,
        priority: [3]i32 = @splat(0),
        name: [64]u8 = @splat(0),
    };
    pub const running = 1;
    pub extern "c" fn proc_pidinfo(pid: c_int, flavor: c_int, arg: u64, out: *anyopaque, size: c_int) c_int;
    pub extern "c" fn thread_selfcounts(kind: c_int, out: *[2]u64, size: usize) c_int;
    /// rusage_info_v4; v4 is the first with instructions.
    pub const Usage = extern struct { uuid: [16]u8, before: [29]u64, instructions: u64, cycles: u64, after: [4]u64 };
    pub extern "c" fn proc_pid_rusage(pid: c_int, flavor: c_int, out: *Usage) c_int;
};
pub extern "c" fn clock_gettime_nsec_np(clock: std.c.clockid_t) u64;
pub extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
pub extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;
/// posix_spawn of Linux libc, which std lacks.
pub const Spawn = struct {
    pub const close = std.c.close;
    pub const pid_t = c_int;
    // Linux libc spawn.h uses the same storage on musl and glibc.
    pub const posix_spawn_file_actions_t = extern struct { size: [2]c_int, actions: ?*anyopaque, padding: [16]c_int };
    pub extern "c" fn posix_spawn_file_actions_init(*posix_spawn_file_actions_t) c_int;
    pub extern "c" fn posix_spawn_file_actions_destroy(*posix_spawn_file_actions_t) c_int;
    pub extern "c" fn posix_spawn_file_actions_adddup2(*posix_spawn_file_actions_t, c_int, c_int) c_int;
    pub extern "c" fn posix_spawn(
        *pid_t,
        [*:0]const u8,
        *posix_spawn_file_actions_t,
        ?*anyopaque,
        [*]const ?[*:0]const u8,
        [*]const ?[*:0]const u8,
    ) c_int;
};

// Type checks never link, so an undefined import would only show up on a Windows machine.
pub const dlsym = if (os == .windows) @compileError("Windows has no dlsym; use moduleSymbol") else struct {
    extern "c" fn dlsym(handle: ?*anyopaque, symbol: [*:0]const u8) ?*anyopaque;
}.dlsym;
pub const sharedCacheRange = if (os != .macos) @compileError("only macOS has a shared cache") else struct {
    extern "c" fn _dyld_get_shared_cache_range(size: *usize) ?*const anyopaque;
}._dyld_get_shared_cache_range;
pub extern "c" fn sysctlbyname(
    name: [*:0]const u8,
    oldp: ?*anyopaque,
    oldlenp: *usize,
    newp: ?*const anyopaque,
    newlen: usize,
) c_int;
/// `which` 0 is a process, and `who` 0 is this one. Every program that it starts inherits the priority.
pub extern "c" fn getpriority(which: c_int, who: c_uint) c_int;
pub extern "c" fn setpriority(which: c_int, who: c_uint, priority: c_int) c_int;
pub extern "c" fn siglongjmp(*[32]u64, c_int) noreturn;
pub extern "c" fn posix_spawn(
    pid: *c_int,
    path: [*:0]const u8,
    actions: ?*anyopaque,
    attr: ?*anyopaque,
    argv: [*]const ?[*:0]const u8,
    envp: [*]const ?[*:0]const u8,
) c_int;
pub extern "c" fn waitpid(pid: c_int, status: *c_int, options: c_int) c_int;

/// A negative NT timeout is a relative interval in 100 ns units.
/// The ARM guest reserves one zero-filled, four-byte word for an unfair
/// lock. A pthread_mutex_t would overlap the next global on Linux.
const GuestLock = struct {
    comptime {
        if (@sizeOf(Io.Mutex) != 4 or @alignOf(Io.Mutex) > 4) @compileError("guest lock layout mismatch");
    }

    fn acquire(m: *Io.Mutex) callconv(.c) void {
        m.lockUncancelable(Io.Threaded.global_single_threaded.io());
    }

    fn release(m: *Io.Mutex) callconv(.c) void {
        m.unlock(Io.Threaded.global_single_threaded.io());
    }
};

fn guestMemoryBarrier() callconv(.c) void {
    asm volatile ("dmb ish" ::: .{ .memory = true });
}

// ChannelCtrl stores a Darwin ABI mutex and condition in the guest image.
// Only ETIMEDOUT is a nonzero success case in its timed wait protocol.
fn guestTimedWait(
    cond: *std.c.pthread_cond_t,
    mutex: *std.c.pthread_mutex_t,
    until: *const std.c.timespec,
) callconv(.c) c_int {
    comptime {
        if (@sizeOf(std.c.pthread_mutex_t) > 64 or @sizeOf(std.c.pthread_cond_t) > 48)
            @compileError("guest channel synchronization layout mismatch");
    }
    const rc = std.c.pthread_cond_timedwait(cond, mutex, until);
    return if (rc == .TIMEDOUT) 60 else if (rc == .SUCCESS) 0 else -1;
}

/// Darwin synchronization primitives in the AArch64 guest ABI. Linux libc
/// provides the remaining guest imports, including the pthread TLS calls.
pub fn linuxGuestSymbol(name: Bytes) ?usize {
    if (os != .linux or @import("builtin").cpu.arch != .aarch64) return null;
    if (mem.eql(u8, name, "pthread_cond_timedwait")) return @intFromPtr(&guestTimedWait);
    if (mem.eql(u8, name, "OSMemoryBarrier")) return @intFromPtr(&guestMemoryBarrier);
    if (mem.eql(u8, name, "os_unfair_lock_lock")) return @intFromPtr(&GuestLock.acquire);
    if (mem.eql(u8, name, "os_unfair_lock_unlock")) return @intFromPtr(&GuestLock.release);
    return null;
}

pub const CellTimer = extern struct { interval: std.c.timeval, value: std.c.timeval };
pub extern "c" fn setitimer(which: c_int, timer: *const CellTimer, previous: ?*CellTimer) c_int;
pub extern "c" fn fflush(stream: ?*std.c.FILE) c_int;
pub extern "c" fn sandbox_check(pid: c_int, operation: [*:0]const u8, flags: c_int, ...) c_int;
pub extern "c" const SANDBOX_CHECK_NO_REPORT: c_int;
