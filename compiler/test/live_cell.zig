//! Separate libraries keep the test independent of the compiler's cell emitter.
const std = @import("std");
const which = @import("fixture").which;

const Report = extern struct { ptr: [*]u8, capacity: usize, len: usize };
const Counter = extern struct { address: usize, value: u8 };

fn block(_: ?*anyopaque) callconv(.c) ?*anyopaque {
    while (true) _ = std.c.poll(&.{}, 0, -1);
}

export fn cell(slots: [*]const [*]u8, report: *Report) callconv(.c) u32 {
    const addr = @intFromPtr(slots[0]);
    if (addr % 64 != 0 or report.capacity < 1) return 1;
    const counter: *Counter = @ptrCast(@alignCast(slots[0]));
    if (which == .first) counter.* = .{ .address = addr, .value = 'A' };
    if (counter.address != addr) return 1;
    if (which != .first) counter.value +%= 1;
    switch (which) {
        .first, .increment => {},
        .fail => {
            report.ptr[0] = counter.value;
            report.len = 1;
            return 3;
        },
        .crash => {
            const marker = "did: PermissionDenied\n";
            if (std.c.write(1, marker, marker.len) != marker.len) return 1;
            if (std.c.write(2, "half", 4) != 4) return 1;
            if (std.c.write(1, "\xc3", 1) != 1) return 1;
            if (std.c.write(1, "\xa9", 1) != 1) return 1;
            @breakpoint();
        },
        .loop => while (true) asm volatile (""),
        .killed => {
            _ = std.c.kill(std.c.getpid(), .KILL);
            return 1;
        },
        .forks => {
            if (std.c.fork() == 0) std.c._exit(1);
        },
        .threads => {
            var thread: std.c.pthread_t = undefined;
            if (std.c.pthread_create(&thread, null, block, null) != .SUCCESS) return 1;
        },
    }
    if (std.c.write(1, "log", 3) != 3) return 1;
    report.ptr[0] = counter.value;
    report.len = 1;
    return 0;
}
