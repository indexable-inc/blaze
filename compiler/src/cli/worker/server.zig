const std = @import("std");
const wire = @import("protocol.zig");
const channel = @import("client.zig").channel;
const mem = std.mem;

fn reply(code: wire.Code, index: u32) !void {
    try channel.write(mem.asBytes(&wire.Reply{ .code = @backingInt(code), .index = index }));
}

pub fn serve() !void {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var header: wire.Header = undefined;
    try channel.read(mem.asBytes(&header));
    const kind = header.validate() catch return reply(.invalid_image, 0);
    const bytes = try a.alloc(u8, @intCast(header.len));
    try channel.read(bytes);
    header.check(bytes) catch return reply(.invalid_image, 0);
    if (comptime !@import("../../codegen/jit.zig").arm_host) return reply(.unsupported, 0);
    switch (kind) {
        .sandbox => {
            const result = @import("sandbox.zig").execute(a, bytes) catch |err|
                return reply(switch (@as(anyerror, err)) {
                    error.SandboxFailed => .sandbox_failed,
                    error.JitLoadFailed => .load_failed,
                    error.JitExecutionFailed => .execution_failed,
                    error.OutputCaptureFailed => .capture_failed,
                    error.GuestFailed => .guest_failed,
                    else => .invalid_image,
                }, 0);
            try channel.write(mem.asBytes(&wire.Reply{
                .code = @backingInt(wire.Code.result),
                .value = result.value,
                .len = result.stdout.len,
            }));
            try channel.write(result.stdout);
        },
        .tests => {
            const loaded = @import("image.zig").load(a, bytes) catch |err|
                return reply(
                    if (@as(anyerror, err) == error.UnresolvedExternSymbol) .load_failed else .invalid_image,
                    0,
                );
            try reply(.ready, 0);
            while (true) {
                var index: u32 = undefined;
                try channel.read(mem.asBytes(&index));
                if (index >= loaded.ids.len) return reply(.invalid_image, index);
                const outcome = loaded.arena.callTest(loaded.ids[index]) catch return reply(.execution_failed, index);
                try reply(switch (outcome) {
                    .passed => .passed,
                    .panicked => .panicked,
                }, index);
            }
        },
    }
}
