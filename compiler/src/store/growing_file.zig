//! A file that is written where it lies: what is added are pages of the file itself, so no second copy of them is in
//! the memory of the process or passes through a write. It has its name only after `publish`.
//! Not for Windows, whose images nobody maps yet.
const std = @import("std");
const publication = @import("publication.zig");
const os = @import("builtin").os.tag;
const Io = std.Io;
const page = std.heap.page_size_max;
const posix = std.posix;

pub const Growing = struct {
    io: Io,
    atomic: Io.File.Atomic,
    memory: []align(std.heap.page_size_min) u8 = &.{},
    len: usize = 0,

    pub const Error = error{ NoSpaceLeft, NoPreallocation } || Io.File.SetLengthError || posix.MMapError;

    /// `expected` is what the file will hold, if known: growing past it maps all of it again.
    pub fn init(
        io: Io,
        dir: Io.Dir,
        path: []const u8,
        expected: usize,
    ) (Error || Io.Dir.CreateFileAtomicError)!Growing {
        if (os == .windows) return error.NoPreallocation;
        var self: Growing = .{
            .io = io,
            .atomic = try dir.createFileAtomic(io, path, .{ .replace = true, .permissions = .fromMode(0o600) }),
        };
        errdefer self.deinit();
        // The one it comes with is only for writing, which a mapping refuses.
        const file = self.atomic.dir.openFile(io, &std.fmt.hex(self.atomic.file_basename_hex), .{
            .mode = .read_write,
        }) catch return error.AccessDenied;
        self.atomic.file.close(io);
        self.atomic.file = file;
        if (expected != 0) try self.reserve(expected);
        return self;
    }

    pub fn deinit(self: *Growing) void {
        self.unmap();
        self.atomic.deinit(self.io);
    }

    fn unmap(self: *Growing) void {
        if (os != .windows and self.memory.len != 0) posix.munmap(self.memory);
        self.memory = &.{};
    }

    /// Valid until something is added.
    pub fn bytes(self: *const Growing) []u8 {
        return self.memory[0..self.len];
    }

    /// Room for `n` bytes, which are zeros. Returns where they are.
    pub fn add(self: *Growing, n: usize, alignment: usize) Error!usize {
        const at = std.mem.alignForward(usize, self.len, alignment);
        const end = std.math.add(usize, at, n) catch return error.FileTooBig;
        if (end > self.memory.len) try self.reserve(@max(end, 2 * self.memory.len, 1 << 16));
        self.len = end;
        return at;
    }

    fn reserve(self: *Growing, size: usize) Error!void {
        if (os == .windows) return error.NoPreallocation;
        const old = self.memory.len;
        const new = std.mem.alignForward(usize, size, page);
        // Without its blocks, a full disk would end the process at a write to the memory.
        try allocate(self.atomic.file.handle, old, new - old);
        try self.atomic.file.setLength(self.io, new);
        self.unmap();
        self.memory = try posix.mmap(
            null,
            new,
            .{ .READ = true, .WRITE = true },
            .{ .TYPE = .SHARED },
            self.atomic.file.handle,
            0,
        );
    }

    /// Gives the file its name. A reader sees the old one or the whole new one, whatever ends this process or the
    /// machine.
    pub fn publish(self: *Growing) !void {
        if (os == .windows) return error.NoPreallocation;
        // On Darwin a barrier does not take along what only the memory has.
        if (self.memory.len != 0) try posix.msync(self.memory, posix.MSF.ASYNC);
        self.unmap();
        try self.atomic.file.setLength(self.io, self.len);
        try publication.replace(self.io, &self.atomic, true);
    }
};

/// The disk has room for `n` more bytes of a file that has `old`.
fn allocate(fd: posix.fd_t, old: usize, n: usize) Growing.Error!void {
    if (os == .linux) {
        const linux = std.os.linux;
        while (true) switch (linux.errno(linux.fallocate(fd, 0, @intCast(old), @intCast(n)))) {
            .SUCCESS => return,
            .INTR => {},
            .NOSPC, .DQUOT => return error.NoSpaceLeft,
            .FBIG => return error.FileTooBig,
            .IO => return error.InputOutput,
            .OPNOTSUPP, .NOSYS => return error.NoPreallocation,
            else => |err| return posix.unexpectedErrno(err),
        };
    }
    if (os != .macos) return error.NoPreallocation;
    // `fstore_t` of the system.
    const Store = extern struct { flags: c_uint, mode: c_int, offset: i64, length: i64, allocated: i64 = 0 };
    const all = 4;
    const from_end = 3;
    var store: Store = .{ .flags = all, .mode = from_end, .offset = 0, .length = @intCast(n) };
    while (true) switch (posix.errno(std.c.fcntl(fd, std.c.F.PREALLOCATE, &store))) {
        .SUCCESS => return,
        .INTR => {},
        .NOSPC, .DQUOT => return error.NoSpaceLeft,
        .FBIG => return error.FileTooBig,
        .IO => return error.InputOutput,
        .OPNOTSUPP, .INVAL, .NOTTY => return error.NoPreallocation,
        else => |err| return posix.unexpectedErrno(err),
    };
}

test "store.growing_file what is added is in the file that gets the name" {
    if (os == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_]usize{ 0, 1, 1 << 20 }) |expected| {
        var file: Growing = try .init(t.io, tmp.dir, "f", expected);
        defer file.deinit();
        for (1..400) |i| {
            const at = try file.add(i, 8);
            try t.expect(at % 8 == 0 and std.mem.allEqual(u8, file.bytes()[at..], 0));
            @memset(file.bytes()[at..], @truncate(i));
        }
        const want = try t.allocator.dupe(u8, file.bytes());
        defer t.allocator.free(want);
        try file.publish();
        const got = try tmp.dir.readFileAlloc(t.io, "f", t.allocator, .unlimited);
        defer t.allocator.free(got);
        try t.expectEqualSlices(u8, want, got);
    }
}
