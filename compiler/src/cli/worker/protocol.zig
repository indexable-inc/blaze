const std = @import("std");
pub const Kind = enum(u32) { tests, sandbox };
pub const Header = extern struct {
    magic: u32 = 0x31575a42,
    kind: u32,
    len: u64,
    checksum: u64,

    pub fn init(kind: Kind, bytes: []const u8) !Header {
        const h: Header = .{ .kind = @backingInt(kind), .len = bytes.len, .checksum = std.hash.Wyhash.hash(0, bytes) };
        _ = try h.validate();
        return h;
    }

    pub fn validate(self: Header) !Kind {
        if (self.magic != 0x31575a42 or self.len == 0 or self.len > std.math.maxInt(u32)) {
            return error.InvalidWorkerImage;
        }
        return std.enums.fromInt(Kind, self.kind) orelse error.InvalidWorkerImage;
    }

    pub fn check(self: Header, bytes: []const u8) !void {
        if (self.len != bytes.len or self.checksum != std.hash.Wyhash.hash(0, bytes)) return error.InvalidWorkerImage;
    }
};
pub const Code = enum(u32) {
    ready,
    passed,
    panicked,
    result,
    invalid_image,
    sandbox_failed,
    load_failed,
    execution_failed,
    capture_failed,
    guest_failed,
    unsupported,
};
pub const Reply = extern struct {
    code: u32,
    index: u32 = 0,
    value: u64 = 0,
    len: u64 = 0,

    pub fn status(self: Reply) !Code {
        const c = std.enums.fromInt(Code, self.code) orelse return error.InvalidWorkerReply;
        if (c != .result and (self.len != 0 or self.value != 0)) return error.InvalidWorkerReply;
        if (self.len > 1 << 20) return error.InvalidWorkerReply;
        return switch (c) {
            .ready, .passed, .panicked, .result => c,
            .invalid_image => error.InvalidWorkerImage,
            .sandbox_failed => error.SandboxFailed,
            .load_failed => error.JitLoadFailed,
            .execution_failed => error.JitExecutionFailed,
            .capture_failed => error.OutputCaptureFailed,
            .guest_failed => error.GuestFailed,
            .unsupported => error.UnsupportedPlatform,
        };
    }
};

test "main.worker rejects truncated or corrupt frames and invalid verdicts" {
    const h = try Header.init(.tests, "abc");
    try std.testing.expectError(error.InvalidWorkerImage, h.check("ab"));
    try std.testing.expectError(error.InvalidWorkerImage, h.check("abd"));
    try std.testing.expectError(error.InvalidWorkerReply, (Reply{ .code = 99 }).status());
}
