//! One compiler history paired with one confined process history.
const std = @import("std");
const live = @import("../project/live_session.zig");
const client = @import("../project/live_client.zig");
const confined = @import("../project/confined.zig");
const commands = @import("../project/commands.zig");
const Rows = @import("../project/rows.zig").Rows;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const backing = std.heap.page_allocator;
pub const supported = @import("../codegen/executable.zig").Target.host == .aarch64_macos;

pub const Runtime = struct {
    active: ?*Active = null,
    replay: bool = false,
    requester: ?c_int = null,

    pub fn open(self: *Runtime, io: Io, options: commands.RunOptions) !?*Active {
        if (!supported or self.replay) return null;
        if (self.active == null) self.active = try Active.start(io, options);
        if (self.active) |active| active.host.requester = self.requester;
        return self.active;
    }

    pub fn deinit(self: *Runtime) void {
        if (supported) if (self.active) |active| active.close();
        self.active = null;
    }
};

fn remove(io: Io, dir: S) void {
    Io.Dir.cwd().deleteTree(io, dir) catch |err| std.debug.print("could not remove {s} ({t})\n", .{ dir, err });
}

fn finish(host: *client.Client) void {
    const code = host.close() catch |err| {
        std.debug.print("live host close failed ({t})\n", .{err});
        return;
    };
    if (code != 0) std.debug.print("live host exited with {d}\n", .{code});
}

pub const Active = struct {
    arena: std.heap.ArenaAllocator,
    compiler: live.Session,
    host: client.Client,
    ready: ?live.Ready = null,

    fn start(io: Io, options: commands.RunOptions) !*Active {
        const self = try backing.create(Active);
        errdefer backing.destroy(self);
        self.arena = .init(backing);
        errdefer self.arena.deinit();
        const a = self.arena.allocator();
        const root = try std.fs.path.join(a, &.{ try commands.userHome(), ".blaze" });
        try Io.Dir.cwd().createDirPath(io, root);
        var id: [16]u8 = undefined;
        try io.randomSecure(&id);
        const dir = try std.fs.path.join(a, &.{ root, &std.fmt.bytesToHex(id, .lower) });
        try Io.Dir.cwd().createDir(io, dir, .fromMode(0o700));
        errdefer remove(io, dir);
        self.compiler = .{ .backing = backing, .io = io, .dir = dir, .cli = true };
        self.ready = null;
        const read = try std.mem.concat(a, S, &.{ &.{ ".", dir }, options.read });
        const exe = try std.process.executablePathAlloc(io, a);
        self.host = client.Client.start(a, io, .{
            .package = null,
            .protected = root,
            .quiet = true,
            .read = read,
            .write = options.write,
            .net = options.net,
            .env = options.env,
        }, exe) catch |err| {
            if (err == error.ProtectedGrant or err == error.OutOfMemory) return err;
            return error.LiveUnavailable;
        };
        errdefer _ = self.host.close() catch |err| std.debug.print("host cleanup failed ({t})\n", .{err});
        const state = self.host.state() catch return error.LiveUnavailable;
        if (state.status != .ok) return error.LiveUnavailable;
        return self;
    }

    fn close(self: *Active) void {
        finish(&self.host);
        self.compiler.deinit();
        remove(self.compiler.io, self.compiler.dir);
        self.arena.deinit();
        backing.destroy(self);
    }

    pub fn abandon(self: *Active) void {
        self.ready = null;
        self.compiler.abandon();
    }

    pub fn check(self: *Active, expr: S, w: *Io.Writer, rows: *Rows) !u8 {
        self.compiler.rows = rows;
        switch (try self.compiler.add(expr)) {
            .ready => |ready| {
                self.ready = ready;
                return 0;
            },
            .faults => |faults| {
                for (faults) |fault| {
                    try w.print("error in cell {d}", .{fault.cell});
                    if (fault.cell == self.compiler.count() + 1) {
                        const prefix = expr[0..@min(expr.len, fault.offset orelse 0)];
                        const line_start = if (std.mem.lastIndexOfScalar(u8, prefix, '\n')) |at| at + 1 else 0;
                        try w.print(" --> cell:{d}:{d}", .{ 1 + std.mem.countScalar(u8, prefix, '\n'), prefix.len - line_start + 1 });
                    } else if (fault.offset) |offset| try w.print(" byte {d}", .{offset});
                    if (fault.related) |other| try w.print(" (see cell {d})", .{other});
                    try w.print(": {s}\n", .{fault.message});
                }
                return 1;
            },
        }
    }

    pub fn undo(self: *Active) !bool {
        if (!supported) return error.LiveUnavailable;
        const reply = try self.host.undo();
        if (reply.status == .empty and self.compiler.depth == 0) return false;
        if (reply.status != .ok or !self.compiler.undo() or reply.depth != self.compiler.depth) return error.HostFrame;
        return true;
    }

    pub fn run(self: *Active, seconds: u32) !client.Reply {
        if (!supported) return error.LiveUnavailable;
        const proposal = self.ready orelse return error.InvalidSession;
        const slots = try proposal.slotsFor(client.Slot, self.host.slots);
        const ms = seconds *| 1000;
        const reply = try self.host.run(proposal.path, slots, .{ .cpu_ms = ms, .wall_ms = ms, .output = 64 << 20 });
        if (reply.status == .ok) self.compiler.commit();
        if (reply.depth != self.compiler.depth) return error.HostFrame;
        return reply;
    }
};
