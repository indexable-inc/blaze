//! One patch writer owns the table. RX callers only access immutable entry
//! pointers and the code itself. Join all callers before unmapping the image.
const std = @import("std");
const builtin = @import("builtin");

extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;
extern "c" fn clock_gettime_nsec_np(clock: std.c.clockid_t) u64;

pub const NOP_INST: u32 = 0xD503_201F;

pub fn encodeB(from_pc: usize, to_pc: usize) !u32 {
    if ((from_pc | to_pc) & 3 != 0) return error.Unaligned;
    const delta = @as(i128, to_pc) - @as(i128, from_pc);
    if (delta < -0x8000000 or delta >= 0x8000000) return error.OutOfRange;
    const imm: i26 = @intCast(delta >> 2);
    return @as(u32, 0x1400_0000) | @as(u26, @bitCast(imm));
}

pub const PatchSite = struct {
    patch_pc: usize,
    slow_deopt_pc: usize,
    armed: bool = true,
    trip_count: u64 = 0,
};

const site_count = 2;
pub const PatchSiteTable = struct {
    sites: [site_count]PatchSite,
};

pub const Result = extern struct { value: u64, deopts: u64 };
const VTable = extern struct { op: usize };
const Entry = *const fn (u64, *const anyopaque) callconv(.c) Result;

// Every loop has the same register assignment and tail. The local BLR
// target touches only x0. Preserve the incoming LR in x4 across BLR.
// x0 = sum, x1 = slow iterations, x2 = remaining, x3 = context.
const header = [_]u32{
    0xaa0003e2, // mov x2,x0
    0xaa0103e3, // mov x3,x1
    0xaa1f03e0, // mov x0,xzr
    0xaa1f03e1, // mov x1,xzr
    0xaa1e03e4, // mov x4,x30
};
const fast_op = 0x91000c00; // add x0,x0,#3
const slow_ops = [_]u32{
    0x91001c00, // add x0,x0,#7
    0x91000421, // add x1,x1,#1
};
const Kind = enum { patch, compare, indirect };
const loop_index = header.len + 1;

fn rel19(comptime base: u32, comptime from: usize, comptime to: usize) u32 {
    const disp: i19 = @as(comptime_int, to) - @as(comptime_int, from);
    return base | (@as(u32, @as(u19, @bitCast(disp))) << 5);
}

fn Image(comptime kind: Kind, comptime guards: usize) type {
    return struct {
        const body_len = switch (kind) {
            .patch => guards + 1,
            .compare => guards * 3 + 1,
            .indirect => 2,
        };
        const tail = loop_index + body_len;
        const extra = tail + 3;
        const body = blk: {
            var buf: [body_len]u32 = undefined;
            switch (kind) {
                .patch => {
                    for (0..guards) |i| buf[i] = NOP_INST;
                    buf[guards] = fast_op;
                },
                .compare => {
                    for (0..guards) |i| {
                        buf[i * 3 + 0] = 0xf9400065 | (@as(u32, i) << 10); // ldr x5,[x3,#i*8]
                        buf[i * 3 + 1] = 0xf10000bf; // cmp x5,#0
                        buf[i * 3 + 2] = rel19(0x54000001, loop_index + i * 3 + 2, extra); // b.ne slow
                    }
                    buf[guards * 3] = fast_op;
                },
                .indirect => {
                    buf[0] = 0xf9400065; // ldr x5,[x3]
                    buf[1] = 0xd63f00a0; // blr x5
                },
            }
            break :blk buf;
        };
        const words = header ++ [_]u32{
            rel19(0xb4000002, header.len, tail + 2), // cbz x2,exit
        } ++ body ++ [_]u32{
            0xf1000442, // subs x2,x2,#1
            rel19(0x54000001, tail + 1, loop_index), // b.ne loop
            0xd65f0080, // ret x4
        } ++ (if (kind == .indirect)
            [_]u32{ fast_op, 0xd65f03c0 } // ret x30
        else
            slow_ops ++ [_]u32{encodeB((extra + slow_ops.len) * 4, tail * 4) catch unreachable});
    };
}

const Patch = Image(.patch, 1);
const Compare = Image(.compare, 1);
const Indirect = Image(.indirect, 1);
const Patch4 = Image(.patch, 4);
const Compare4 = Image(.compare, 4);
const compare_offset = site_count * Patch.words.len;
const indirect_offset = compare_offset + Compare.words.len;
const patch4_offset = indirect_offset + Indirect.words.len;
const compare4_offset = patch4_offset + Patch4.words.len;
const word_count = compare4_offset + Compare4.words.len;

pub const Guards = struct {
    mapping: []align(std.heap.page_size_min) u8,
    table: PatchSiteTable,
    vtable: VTable,

    pub fn init() !Guards {
        if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos) return error.UnsupportedTarget;
        const size = std.mem.alignForward(usize, word_count * 4, std.heap.pageSize());
        const mem = try std.posix.mmap(null, size, .{ .READ = true, .WRITE = true, .EXEC = true }, .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .JIT = true }, -1, 0);
        const code: *[word_count]u32 = @ptrCast(mem.ptr);
        var table: PatchSiteTable = undefined;
        pthread_jit_write_protect_np(0);
        for (&table.sites, 0..) |*site, i| {
            const start = i * Patch.words.len;
            @memcpy(code[start..][0..Patch.words.len], &Patch.words);
            site.* = .{
                .patch_pc = @intFromPtr(&code[start + loop_index]),
                .slow_deopt_pc = @intFromPtr(&code[start + Patch.extra]),
            };
        }
        @memcpy(code[compare_offset..indirect_offset], &Compare.words);
        @memcpy(code[indirect_offset..patch4_offset], &Indirect.words);
        @memcpy(code[patch4_offset..compare4_offset], &Patch4.words);
        @memcpy(code[compare4_offset..word_count], &Compare4.words);
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(mem.ptr, word_count * 4);
        return .{
            .mapping = mem,
            .table = table,
            .vtable = .{ .op = @intFromPtr(&code[indirect_offset + Indirect.extra]) },
        };
    }

    pub fn deinit(self: *Guards) void {
        std.posix.munmap(self.mapping);
        self.* = undefined;
    }

    pub fn armGuard(self: *Guards, id: usize) !u64 {
        return self.setArmed(id, true);
    }

    pub fn tripGuard(self: *Guards, id: usize) !u64 {
        return self.setArmed(id, false);
    }

    fn setArmed(self: *Guards, id: usize, armed: bool) !u64 {
        if (id >= site_count) return error.InvalidSite;
        const site = &self.table.sites[id];
        if (site.armed == armed) return 0;
        const ptr: *u32 = @ptrFromInt(site.patch_pc);
        const word = if (armed) NOP_INST else try encodeB(site.patch_pc, site.slow_deopt_pc);
        const start = clock_gettime_nsec_np(.UPTIME_RAW);
        // CMODX permits either instruction while this aligned store propagates.
        pthread_jit_write_protect_np(0);
        @atomicStore(u32, ptr, word, .release);
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(@ptrCast(ptr), 4);
        const elapsed = clock_gettime_nsec_np(.UPTIME_RAW) - start;
        site.armed = armed;
        if (!armed) site.trip_count +|= 1;
        return elapsed;
    }

    fn entry(self: *const Guards, index: usize) Entry {
        return @ptrFromInt(@intFromPtr(self.mapping.ptr) + 4 * index);
    }

    pub fn nop(self: *const Guards, id: usize, n: u64) Result {
        if (id >= site_count) @panic("invalid guard entry");
        return self.entry(id * Patch.words.len)(n, &self.vtable);
    }

    pub fn branch(self: *const Guards, n: u64, slow: bool) Result {
        const flag: u64 = @intFromBool(slow);
        return self.entry(compare_offset)(n, &flag);
    }

    pub fn indirect(self: *const Guards, n: u64) Result {
        return self.entry(indirect_offset)(n, &self.vtable);
    }

    pub fn nopMulti4(self: *const Guards, n: u64) Result {
        return self.entry(patch4_offset)(n, &self.vtable);
    }

    pub fn branchMulti4(self: *const Guards, n: u64, flags: *const [4]u64) Result {
        return self.entry(compare4_offset)(n, flags);
    }
};
