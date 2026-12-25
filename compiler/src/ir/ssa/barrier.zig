const std = @import("std");

/// `aux` of an `atomic_fence`: an instruction without results that everything around it must stay around.
/// Zero is a full fence.
pub const Barrier = packed struct(u32) {
    kind: Kind = .full,
    /// The operand that the instruction encodes: the domain of a barrier, the number of a hint.
    option: u8 = 0,
    zero: u16 = 0,

    pub const Kind = enum(u8) { full, compiler, dmb, dsb, isb, hint, pause, lfence, mfence, sfence, breakpoint };

    /// Null for bits that no barrier has.
    pub fn decode(aux: u32) ?Barrier {
        const kind = std.enums.fromInt(Kind, @as(u8, @truncate(aux))) orelse return null;
        const b: Barrier = .{ .kind = kind, .option = @truncate(aux >> 8) };
        return if (aux >> 16 == 0 and b.option < @max(1, options(kind))) b else null;
    }

    /// How many options the instruction has. Zero means that it takes no operand.
    pub fn options(kind: Kind) u8 {
        for (rows) |r| {
            if (r.kind == kind) switch (r.code) {
                .aarch64 => |c| return c.options,
                .x86_64 => {},
            };
        }
        return 0;
    }

    /// Null where the instruction is another processor's.
    pub fn aarch64(b: Barrier) ?u32 {
        for (rows) |r| {
            if (r.kind == b.kind) switch (r.code) {
                .aarch64 => |c| return c.word | @as(u32, b.option) << c.shift,
                .x86_64 => {},
            };
        }
        return null;
    }

    pub fn x86_64(b: Barrier) ?[]const u8 {
        for (rows) |r| {
            if (r.kind == b.kind) switch (r.code) {
                .aarch64 => {},
                .x86_64 => |bytes| return bytes,
            };
        }
        return null;
    }

    /// `link` is the name under which the library declares the instruction, if it declares it.
    pub const Row = struct {
        kind: Kind,
        link: ?[]const u8,
        code: union(enum) { aarch64: struct { word: u32, shift: u5, options: u8 }, x86_64: []const u8 },
    };
    pub const rows = [_]Row{
        .{
            .kind = .dmb,
            .link = "llvm.aarch64.dmb",
            .code = .{ .aarch64 = .{ .word = 0xD503_30BF, .shift = 8, .options = 16 } },
        },
        .{
            .kind = .dsb,
            .link = "llvm.aarch64.dsb",
            .code = .{ .aarch64 = .{ .word = 0xD503_309F, .shift = 8, .options = 16 } },
        },
        .{
            .kind = .isb,
            .link = "llvm.aarch64.isb",
            .code = .{ .aarch64 = .{ .word = 0xD503_30DF, .shift = 8, .options = 16 } },
        },
        // Up to SEVL. Some later hints change registers, which the allocator would have to know.
        .{
            .kind = .hint,
            .link = "llvm.aarch64.hint",
            .code = .{ .aarch64 = .{ .word = 0xD503_201F, .shift = 5, .options = 6 } },
        },
        .{ .kind = .pause, .link = "llvm.x86.sse2.pause", .code = .{ .x86_64 = &.{ 0xf3, 0x90 } } },
        .{ .kind = .lfence, .link = "llvm.x86.sse2.lfence", .code = .{ .x86_64 = &.{ 0x0f, 0xae, 0xe8 } } },
        .{ .kind = .mfence, .link = "llvm.x86.sse2.mfence", .code = .{ .x86_64 = &.{ 0x0f, 0xae, 0xf0 } } },
        .{ .kind = .sfence, .link = "llvm.x86.sse.sfence", .code = .{ .x86_64 = &.{ 0x0f, 0xae, 0xf8 } } },
        // The library promises these two. A debugger that goes on goes on behind them.
        .{
            .kind = .breakpoint,
            .link = null,
            .code = .{ .aarch64 = .{ .word = 0xD43E_0000, .shift = 0, .options = 0 } },
        },
        .{ .kind = .breakpoint, .link = null, .code = .{ .x86_64 = &.{0xcc} } },
    };
};
