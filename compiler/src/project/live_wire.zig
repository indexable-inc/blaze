//! Local pipes. All integers are little endian. One outstanding request.
const std = @import("std");
const c = std.c;
const mem = std.mem;
pub const Slot = struct { id: u32, size: usize, alignment: usize };
pub const Limits = struct {
    cpu_ms: u32 = 1000,
    wall_ms: u32 = 0,
    memory: u64 = 1024 * 1024 * 1024,
    output: u32 = 1 << 20,
};
pub const Op = enum(u8) { run, undo, state, quit, trial, commit, cancel, watch };
pub const Status = enum(u8) {
    ok,
    panic_cell,
    crash,
    cpu,
    output_limit,
    empty,
    module,
    slots,
    memory,
    threads,
    system,
    broken_frame,
    prepared,
    cancelled,
    piece,
};
pub const max_slots = 4096;
// The report and captured streams share one budget.
pub const max_output = 64 << 20;
pub const max_frame = max_output + 20 * max_slots + 4096;
pub const max_samples = 256;
pub const Reply = struct {
    // Signed byte displacements from this cell's entry, in little endian.
    samples: []const u8 = "",
    status: Status,
    shown: []const u8 = "",
    output: []const u8 = "",
    stderr: []const u8 = "",
    code: u32 = 0,
    signal: ?u32 = null,
    exit_status: ?u8 = null,
    depth: u32 = 0,
    memory: u64 = 0,
    slots: []const Slot = &.{},
};

pub fn write(fd: c_int, data: []const u8) !void {
    var rest = data;
    while (rest.len != 0) {
        const n = if (fd == 1) c.write(fd, rest.ptr, rest.len) else c.send(fd, rest.ptr, rest.len, c.MSG.NOSIGNAL);
        if (n < 0 and c.errno(n) == .INTR) continue;
        if (n <= 0) return error.HostPipe;
        rest = rest[@intCast(n)..];
    }
}

pub fn read(fd: c_int, data: []u8) !bool {
    var rest = data;
    while (rest.len != 0) {
        const n = c.read(fd, rest.ptr, rest.len);
        if (n < 0 and c.errno(n) == .INTR) continue;
        if (n == 0 and rest.len == data.len) return false;
        if (n <= 0) return error.HostFrame;
        rest = rest[@intCast(n)..];
    }
    return true;
}

pub const Frame = struct {
    bytes: [max_frame]u8 = undefined,
    pos: usize = 0,
    len: usize = 0,

    pub fn send(f: *Frame, fd: c_int) !void {
        var prefix: [4]u8 = undefined;
        mem.writeInt(u32, &prefix, @intCast(f.len), .little);
        try write(fd, &prefix);
        try write(fd, f.bytes[0..f.len]);
    }

    pub fn receive(f: *Frame, fd: c_int) !bool {
        var prefix: [4]u8 = undefined;
        if (!try read(fd, &prefix)) return false;
        f.pos = 0;
        f.len = mem.readInt(u32, &prefix, .little);
        if (f.len == 0 or f.len > max_frame or !try read(fd, f.bytes[0..f.len])) return error.HostFrame;
        return true;
    }

    pub fn finish(f: *Frame) !void {
        if (f.pos != f.len) return error.HostFrame;
    }

    fn take(f: *Frame, n: usize) ![]u8 {
        if (n > f.len - f.pos) return error.HostFrame;
        f.pos += n;
        return f.bytes[f.pos - n .. f.pos];
    }

    pub fn get(f: *Frame, comptime T: type) !T {
        return mem.readInt(T, (try f.take(@sizeOf(T)))[0..@sizeOf(T)], .little);
    }

    pub fn tag(f: *Frame, comptime T: type) !T {
        const n = try f.get(u8);
        if (n >= @typeInfo(T).@"enum".field_names.len) return error.HostFrame;
        return @fromBackingInt(n);
    }

    pub fn string(f: *Frame) ![]const u8 {
        return f.take(try f.get(u32));
    }

    pub fn slots(f: *Frame, buf: []Slot) ![]Slot {
        const count = try f.get(u32);
        if (count > buf.len) return error.HostFrame;
        for (buf[0..count]) |*s| s.* = .{ .id = try f.get(u32), .size = try f.get(u64), .alignment = try f.get(u64) };
        return buf[0..count];
    }

    pub fn put(f: *Frame, comptime T: type, value: T) !void {
        if (@sizeOf(T) > max_frame - f.len) return error.HostFrame;
        mem.writeInt(T, f.bytes[f.len..][0..@sizeOf(T)], value, .little);
        f.len += @sizeOf(T);
    }

    pub fn putString(f: *Frame, s: []const u8) !void {
        if (s.len > max_frame) return error.HostFrame;
        try f.put(u32, @intCast(s.len));
        if (s.len > max_frame - f.len) return error.HostFrame;
        @memcpy(f.bytes[f.len..][0..s.len], s);
        f.len += s.len;
    }

    pub fn putSlots(f: *Frame, items: []const Slot) !void {
        if (items.len > max_slots) return error.HostFrame;
        try f.put(u32, @intCast(items.len));
        for (items) |s| {
            try f.put(u32, s.id);
            try f.put(u64, s.size);
            try f.put(u64, s.alignment);
        }
    }

    pub fn reply(f: *Frame, r: Reply) !void {
        if (r.shown.len > max_output or
            r.output.len > max_output - r.shown.len or
            r.stderr.len > max_output - r.shown.len - r.output.len)
        {
            return error.HostFrame;
        }
        f.len = 0;
        try f.put(u8, @backingInt(r.status));
        try f.put(u32, r.depth);
        try f.put(u64, r.memory);
        try f.putSlots(r.slots);
        try f.put(u32, r.code);
        try f.put(u32, r.signal orelse 0);
        try f.put(u16, if (r.exit_status) |n| n else 256);
        if (r.samples.len > max_samples * 4 or r.samples.len % 4 != 0) return error.HostFrame;
        try f.putString(r.samples);
        // Reusing the request buffer for large replies would dirty those
        // pages in every fork, retaining a second copy in each undo state.
        try f.put(u32, @intCast(r.shown.len));
        var prefix: [4]u8 = undefined;
        mem.writeInt(u32, &prefix, @intCast(f.len + r.shown.len + 8 + r.output.len + r.stderr.len), .little);
        try write(1, &prefix);
        try write(1, f.bytes[0..f.len]);
        try write(1, r.shown);
        for ([_][]const u8{ r.output, r.stderr }) |stream| {
            mem.writeInt(u32, &prefix, @intCast(stream.len), .little);
            try write(1, &prefix);
            try write(1, stream);
        }
    }
};
