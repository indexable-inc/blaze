//! Shared generic AArch64 leaves. T supplies data only. Use plain data
//! with initialized padding: equality compares the entire representation.
const std = @import("std");
const builtin = @import("builtin");

pub const LayoutDict = extern struct {
    size: u32,
    align_: u32,
    stride: u32,
    flags: u32,

    pub const FLAG_POD: u32 = 1 << 0;
    pub const FLAG_HAS_PADDING: u32 = 1 << 1;

    pub fn of(comptime T: type) LayoutDict {
        const sz: u32 = @intCast(@sizeOf(T));
        const al: u32 = @intCast(@alignOf(T));
        const st: u32 = if (sz == 0) 0 else (sz + al - 1) & ~(al - 1);
        return .{
            .size = sz,
            .align_ = al,
            .stride = st,
            .flags = FLAG_POD | (if (st > sz) FLAG_HAS_PADDING else 0),
        };
    }
};

comptime {
    std.debug.assert(@sizeOf(LayoutDict) == 16);
    std.debug.assert(@offsetOf(LayoutDict, "size") == 0);
    std.debug.assert(@offsetOf(LayoutDict, "align_") == 4);
    std.debug.assert(@offsetOf(LayoutDict, "stride") == 8);
    std.debug.assert(@offsetOf(LayoutDict, "flags") == 12);
}

const Words = std.ArrayList(u32);

/// Two passes over a comptime instruction stream. Labels occupy no space.
const AsmBuilder = struct {
    const Label = enum { words, tail, bytes, done, outer, next, found, missing };
    const Inst = union(enum) {
        label: Label,
        word: u32,
        branch: struct { opcode: u32, target: Label },
    };

    fn count(comptime stream: []const Inst) usize {
        var n: usize = 0;
        for (stream) |inst| {
            if (inst != .label) n += 1;
        }
        return n;
    }

    fn assemble(comptime stream: []const Inst) [count(stream)]u32 {
        @setEvalBranchQuota(5000);
        const label_count = @as(usize, @intFromEnum(Label.missing)) + 1;
        var labels: [label_count]?usize = @splat(null);
        var code: [count(stream)]u32 = undefined;
        var pc: usize = 0;
        for (stream) |inst| switch (inst) {
            .label => |name| {
                const slot = &labels[@intFromEnum(name)];
                if (slot.* != null) @compileError("duplicate label");
                slot.* = pc;
            },
            .word, .branch => pc += 1,
        };
        pc = 0;
        for (stream) |inst| {
            code[pc] = switch (inst) {
                .label => continue,
                .word => |bits| bits,
                .branch => |b| blk: {
                    const target = labels[@intFromEnum(b.target)] orelse @compileError("unbound label");
                    if (target >= code.len) @compileError("branch outside routine");
                    // Offsets count words from the branch instruction itself.
                    const delta = @as(i32, @intCast(target)) - @as(i32, @intCast(pc));
                    if (b.opcode == 0x14000000) {
                        const imm: i26 = @intCast(delta);
                        break :blk b.opcode | @as(u26, @bitCast(imm));
                    }
                    const imm: i19 = @intCast(delta);
                    break :blk b.opcode | (@as(u32, @as(u19, @bitCast(imm))) << 5);
                },
            };
            pc += 1;
        }
        return code;
    }
};

fn word(value: u32) AsmBuilder.Inst {
    return .{ .word = value };
}

fn label(name: AsmBuilder.Label) AsmBuilder.Inst {
    return .{ .label = name };
}

fn branch(opcode: u32, target: AsmBuilder.Label) AsmBuilder.Inst {
    return .{ .branch = .{ .opcode = opcode, .target = target } };
}

pub fn emitGenericSwap(allocator: std.mem.Allocator, out: *Words) !void {
    const code = comptime AsmBuilder.assemble(&.{
        word(0xb9400009), // ldr w9, [x0]
        label(.words),
        word(0xf100213f), // cmp x9, #8
        branch(0x54000003, .tail), // b.lo
        word(0xf940002a), // ldr x10, [x1]
        word(0xf940004b), // ldr x11, [x2]
        word(0xf900002b), // str x11, [x1]
        word(0xf900004a), // str x10, [x2]
        word(0x91002021), // add x1, x1, #8
        word(0x91002042), // add x2, x2, #8
        word(0xd1002129), // sub x9, x9, #8
        branch(0x14000000, .words), // b
        label(.tail),
        branch(0xb4000009, .done), // cbz x9
        label(.bytes),
        word(0x3940002a), // ldrb w10, [x1]
        word(0x3940004b), // ldrb w11, [x2]
        word(0x3900002b), // strb w11, [x1]
        word(0x3900004a), // strb w10, [x2]
        word(0x91000421), // add x1, x1, #1
        word(0x91000442), // add x2, x2, #1
        word(0xd1000529), // sub x9, x9, #1
        branch(0xb5000009, .bytes), // cbnz x9
        label(.done),
        word(0xd65f03c0), // ret
    });
    try out.appendSlice(allocator, &code);
}

pub fn emitGenericSliceCopy(allocator: std.mem.Allocator, out: *Words) !void {
    const code = comptime AsmBuilder.assemble(&.{
        word(0xb9400809), // ldr w9, [x0, #8]
        word(0x9b037d29), // mul x9, x9, x3
        label(.words),
        word(0xf100213f), // cmp x9, #8
        branch(0x54000003, .tail), // b.lo
        word(0xf940004a), // ldr x10, [x2]
        word(0xf900002a), // str x10, [x1]
        word(0x91002021), // add x1, x1, #8
        word(0x91002042), // add x2, x2, #8
        word(0xd1002129), // sub x9, x9, #8
        branch(0x14000000, .words), // b
        label(.tail),
        branch(0xb4000009, .done), // cbz x9
        label(.bytes),
        word(0x3940004a), // ldrb w10, [x2]
        word(0x3900002a), // strb w10, [x1]
        word(0x91000421), // add x1, x1, #1
        word(0x91000442), // add x2, x2, #1
        word(0xd1000529), // sub x9, x9, #1
        branch(0xb5000009, .bytes), // cbnz x9
        label(.done),
        word(0xd65f03c0), // ret
    });
    try out.appendSlice(allocator, &code);
}

pub fn emitGenericFindEq(allocator: std.mem.Allocator, out: *Words) !void {
    const code = comptime AsmBuilder.assemble(&.{
        word(0xb9400009), // ldr w9, [x0]
        word(0xb940080a), // ldr w10, [x0, #8]
        word(0xd280000b), // mov x11, #0
        label(.outer),
        word(0xeb02017f), // cmp x11, x2
        branch(0x54000002, .missing), // b.hs
        word(0xaa0103ec), // mov x12, x1
        word(0xaa0303ed), // mov x13, x3
        word(0xaa0903ee), // mov x14, x9
        label(.words),
        word(0xf10021df), // cmp x14, #8
        branch(0x54000003, .bytes), // b.lo
        word(0xf940018f), // ldr x15, [x12]
        word(0xf94001a4), // ldr x4, [x13]
        word(0xeb0401ff), // cmp x15, x4
        branch(0x54000001, .next), // b.ne
        word(0x9100218c), // add x12, x12, #8
        word(0x910021ad), // add x13, x13, #8
        word(0xd10021ce), // sub x14, x14, #8
        branch(0x14000000, .words), // b
        label(.bytes),
        branch(0xb400000e, .found), // cbz x14
        word(0x3940018f), // ldrb w15, [x12]
        word(0x394001a4), // ldrb w4, [x13]
        word(0x6b0401ff), // cmp w15, w4
        branch(0x54000001, .next), // b.ne
        word(0x9100058c), // add x12, x12, #1
        word(0x910005ad), // add x13, x13, #1
        word(0xd10005ce), // sub x14, x14, #1
        branch(0x14000000, .bytes), // b
        label(.next),
        word(0x8b0a0021), // add x1, x1, x10
        word(0x9100056b), // add x11, x11, #1
        branch(0x14000000, .outer), // b
        label(.found),
        word(0xaa0b03e0), // mov x0, x11
        word(0xd65f03c0), // ret
        label(.missing),
        word(0x92800000), // movn x0, #0
        word(0xd65f03c0), // ret
    });
    try out.appendSlice(allocator, &code);
}

extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;

/// Owns one mapping. Stop all calls before deinit and never free a copy.
pub const GenericRuntime = struct {
    slab: []align(std.heap.page_size_min) u8,
    routines_compiled: u32 = 3,
    total_code_bytes: usize,
    swap_fn: *const fn (*const LayoutDict, *anyopaque, *anyopaque) callconv(.c) void,
    slice_copy_fn: *const fn (*const LayoutDict, *anyopaque, *const anyopaque, usize) callconv(.c) void,
    find_eq_fn: *const fn (*const LayoutDict, *const anyopaque, usize, *const anyopaque) callconv(.c) isize,

    pub fn init(allocator: std.mem.Allocator) !GenericRuntime {
        if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64)
            return error.UnsupportedPlatform;

        var code: Words = .empty;
        defer code.deinit(allocator);
        try emitGenericSwap(allocator, &code);
        const copy_offset = code.items.len * @sizeOf(u32);
        try emitGenericSliceCopy(allocator, &code);
        const find_offset = code.items.len * @sizeOf(u32);
        try emitGenericFindEq(allocator, &code);

        const bytes = std.mem.sliceAsBytes(code.items);
        const slab = try std.posix.mmap(
            null,
            bytes.len,
            .{ .READ = true, .WRITE = true, .EXEC = true },
            .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .JIT = true },
            -1,
            0,
        );
        {
            pthread_jit_write_protect_np(0);
            defer pthread_jit_write_protect_np(1);
            @memcpy(slab[0..bytes.len], bytes);
        }
        sys_icache_invalidate(slab.ptr, bytes.len);
        return .{
            .slab = slab,
            .total_code_bytes = bytes.len,
            .swap_fn = @ptrCast(slab.ptr),
            .slice_copy_fn = @ptrCast(@alignCast(slab.ptr + copy_offset)),
            .find_eq_fn = @ptrCast(@alignCast(slab.ptr + find_offset)),
        };
    }

    pub fn deinit(self: *GenericRuntime) void {
        std.posix.munmap(self.slab);
        self.* = undefined;
    }

    /// Objects may be identical or disjoint.
    pub fn swap(self: *const GenericRuntime, comptime T: type, a: *T, b: *T) void {
        const dict = comptime LayoutDict.of(T);
        self.swap_fn(&dict, @ptrCast(a), @ptrCast(b));
    }

    /// Copy src into the prefix of dst. The ranges must be disjoint.
    pub fn sliceCopy(self: *const GenericRuntime, comptime T: type, dst: []T, src: []const T) void {
        const dict = comptime LayoutDict.of(T);
        std.debug.assert(dst.len >= src.len);
        self.slice_copy_fn(&dict, @ptrCast(dst.ptr), @ptrCast(src.ptr), src.len);
    }

    /// First bitwise match, or -1. Every zero-sized element matches.
    pub fn findEq(self: *const GenericRuntime, comptime T: type, haystack: []const T, needle: *const T) isize {
        const dict = comptime LayoutDict.of(T);
        return self.find_eq_fn(&dict, @ptrCast(haystack.ptr), haystack.len, @ptrCast(needle));
    }
};
