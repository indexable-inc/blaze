const std = @import("std");
const wire = @import("protocol.zig");
const box = @import("sandbox.zig");
const mem = std.mem;
pub const channel = if (@import("builtin").os.tag == .windows) @import("windows.zig") else @import("transport.zig");
const Process = channel.Process;

fn start(kind: wire.Kind, bytes: []const u8) !Process {
    const header = try wire.Header.init(kind, bytes);
    var p = try Process.start();
    errdefer p.deinit();
    try p.send(mem.asBytes(&header));
    try p.send(bytes);
    return p;
}

pub fn sandbox(a: mem.Allocator, request: box.Request) !box.Result {
    const bytes = try box.encode(a, request);
    defer a.free(bytes);
    var p = try start(.sandbox, bytes);
    defer p.deinit();
    var r: wire.Reply = undefined;
    try p.receive(mem.asBytes(&r), 5000);
    if (try r.status() != .result or r.index != 0 or (request == .env and (r.len > box.env_limit or r.value > 255))) {
        return error.InvalidWorkerReply;
    }
    const out = try a.alloc(u8, @intCast(r.len));
    errdefer a.free(out);
    try p.receive(out, 5000);
    return .{ .value = r.value, .stdout = out };
}

test "main.worker answers in order, and a crash or hang ends only its own process" {
    const jit = @import("../../codegen/jit.zig");
    if (comptime !jit.arm_host or @import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const image = @import("image.zig");
    const ssa = @import("../../ir/ssa/mod.zig");
    var scratch = std.heap.ArenaAllocator.init(t.allocator);
    defer scratch.deinit();
    const a = scratch.allocator();
    const Body = enum { pass, panic, fault, hang };
    var module: ssa.Module = .{};
    var ids: [4]u32 = undefined;
    for (std.enums.values(Body), &ids) |body, *id| {
        var b = try ssa.SsaBuilder.init(a, @tagName(body), &.{}, .void);
        const block = try b.createBlock();
        b.switchToBlock(block);
        switch (body) {
            .pass => try b.ret(null),
            .panic => {
                const target = try b.constTyped(.ptr, @intFromPtr(&jit.blazeTestPanicUnwind));
                _ = try b.callIndirect(target, .void, &.{try b.constU64(7)});
                try b.ret(null);
            },
            .fault => {
                try b.store64(try b.constTyped(.ptr, 8), try b.constU64(1), 0);
                try b.ret(null);
            },
            .hang => try b.jump(block),
        }
        try b.sealBlock(block);
        id.* = try module.addFunction(a, try b.finish());
    }
    const code = try image.compile(a, &module);
    const bytes = try image.encode(a, &code, &ids, 0, 0);
    for ([_]Body{ .fault, .hang }) |last| {
        var p = try start(.tests, bytes);
        defer p.deinit();
        var r: wire.Reply = undefined;
        try p.receive(mem.asBytes(&r), 5000);
        try t.expectEqual(.ready, try r.status());
        for ([_]Body{ .pass, .panic, .pass }) |body| {
            const index: u32 = @backingInt(body);
            try p.send(mem.asBytes(&index));
            try p.receive(mem.asBytes(&r), 5000);
            try t.expectEqual(index, r.index);
            try t.expectEqual(@as(wire.Code, if (body == .pass) .passed else .panicked), try r.status());
        }
        const index: u32 = @backingInt(last);
        try p.send(mem.asBytes(&index));
        if (last == .hang) {
            try t.expectError(error.Timeout, p.receive(mem.asBytes(&r), 100));
        } else try t.expectError(error.Disconnected, p.receive(mem.asBytes(&r), 5000));
    }
}
