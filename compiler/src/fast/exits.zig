//! For tests: how a program that was run must have ended.
const std = @import("std");
const builtin = @import("builtin");
const A = std.mem.Allocator;

/// A program that a signal ended runs once more, traced, to name the instruction.
pub fn expect(a: A, path: []const u8, arguments: []const []const u8, term: std.process.Child.Term, code: u8) !void {
    if (builtin.os.tag == .linux and term == .signal) try fault(a, path, arguments);
    try std.testing.expectEqual(std.process.Child.Term{ .exited = code }, term);
}

fn fault(a: A, path: []const u8, arguments: []const []const u8) !void {
    const linux = std.os.linux;
    const argv = try a.allocSentinel(?[*:0]const u8, arguments.len + 1, null);
    argv[0] = try a.dupeSentinel(u8, path, 0);
    for (argv[1..], arguments) |*to, from| to.* = try a.dupeSentinel(u8, from, 0);
    const forked = linux.fork();
    if (forked == 0) {
        // Only system calls: the other threads of this process are gone. The test's own output is not the program's.
        const nothing: i32 = @intCast(linux.open("/dev/null", .{ .ACCMODE = .WRONLY }, 0));
        _ = linux.dup2(nothing, 1);
        _ = linux.dup2(nothing, 2);
        _ = linux.ptrace(linux.PTRACE.TRACEME, 0, 0, 0, 0);
        _ = linux.execve(argv[0].?, argv.ptr, &[_:null]?[*:0]const u8{});
        linux.exit_group(127);
    }
    if (linux.errno(forked) != .SUCCESS) return error.CannotTrace;
    const pid: linux.pid_t = @intCast(forked);
    while (true) {
        var status: i32 = 0;
        switch (linux.errno(linux.waitpid(pid, &status, 0))) {
            .SUCCESS => {},
            .INTR => continue,
            else => return error.CannotTrace,
        }
        if (status & 0xff != 0x7f) return std.debug.print("{s}: status {x} when traced\n", .{ path, status });
        const signal: usize = @intCast((status >> 8) & 0xff);
        // The start of the program stops it too.
        if (signal != @backingInt(linux.SIG.TRAP)) {
            var registers: [64]u64 = @splat(0);
            var vector: std.posix.iovec = .{ .base = @ptrCast(&registers), .len = @sizeOf(@TypeOf(registers)) };
            const general = 1;
            _ = linux.ptrace(linux.PTRACE.GETREGSET, pid, general, @intFromPtr(&vector), 0);
            var info: [16]u64 = @splat(0);
            _ = linux.ptrace(linux.PTRACE.GETSIGINFO, pid, 0, @intFromPtr(&info), 0);
            const pc, const sp = switch (builtin.cpu.arch) {
                .x86_64 => .{ registers[16], registers[19] },
                .aarch64 => .{ registers[32], registers[31] },
                else => return error.CannotTrace,
            };
            std.debug.print("{s}: signal {d} at pc {x}, address {x}, sp {x}\n", .{ path, signal, pc, info[2], sp });
        }
        _ = linux.ptrace(linux.PTRACE.CONT, pid, 0, if (signal == @backingInt(linux.SIG.TRAP)) 0 else signal, 0);
    }
}
