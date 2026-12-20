//! Native Apple Silicon `MAP_JIT` W^X Lazy-JIT Runner.
//!
//! Allocates ONE shared page-aligned `MAP_JIT` RWX arena, toggles Apple Silicon W^X
//! protection via `pthread_jit_write_protect_np(0/1)`, batch-stamps compiled AArch64
//! code + embedded rodata, flushes the instruction cache via `sys_icache_invalidate`,
//! and invokes compiled functions directly in-process in microseconds.

const std = @import("std");
const builtin = @import("builtin");
const Allocator = std.mem.Allocator;
const aarch64 = @import("aarch64.zig");
const ssa = @import("../ir/ssa.zig");

const FnId = ssa.FnId;
const CompiledModule = aarch64.CompiledModule;

extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;

pub const JitError = error{
    EmptyImage,
    FnOutOfBounds,
    OutOfMemory,
} || std.posix.MMapError || std.process.ProtectMemoryError;

pub const JitArena = struct {
    mem: []align(std.heap.page_size_min) u8,
    fn_byte_offsets: []u32,
    code_bytes: usize,
    allocator: Allocator,

    /// Batch-stamps an entire `CompiledModule` (all functions + embedded rodata)
    /// into ONE shared Apple Silicon `MAP_JIT` arena.
    pub fn load(allocator: Allocator, compiled: *const CompiledModule) JitError!JitArena {
        const raw_bytes = compiled.asBytes();
        if (raw_bytes.len == 0) return error.EmptyImage;

        const page_size: usize = std.heap.pageSize();
        const mapped_len = (raw_bytes.len + page_size - 1) & ~(page_size - 1);

        const is_darwin = comptime builtin.os.tag.isDarwin();
        const mem = try std.posix.mmap(
            null,
            mapped_len,
            if (is_darwin)
                .{ .READ = true, .WRITE = true, .EXEC = true }
            else
                .{ .READ = true, .WRITE = true },
            if (is_darwin)
                .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .JIT = true }
            else
                .{ .TYPE = .PRIVATE, .ANONYMOUS = true },
            -1,
            0,
        );
        errdefer std.posix.munmap(mem);

        const offsets = try allocator.dupe(u32, compiled.fn_byte_offsets.items);
        errdefer allocator.free(offsets);

        // Enforce strict W^X on every platform:
        // - Darwin AArch64: MAP_JIT + pthread_jit_write_protect_np(0/1) + sys_icache_invalidate
        // - Non-Darwin: map RW -> stamp -> protectMemory(.{ .read = true, .execute = true }) + icache sync
        if (is_darwin and builtin.cpu.arch == .aarch64) {
            pthread_jit_write_protect_np(0);
            @memcpy(mem[0..raw_bytes.len], raw_bytes);
            pthread_jit_write_protect_np(1);
            sys_icache_invalidate(mem.ptr, raw_bytes.len);
        } else {
            @memcpy(mem[0..raw_bytes.len], raw_bytes);
            try std.process.protectMemory(mem, .{ .read = true, .execute = true });
            if (builtin.cpu.arch == .aarch64) {
                // Architectural AArch64 data/instruction cache synchronization using exact
                // CTR_EL0 minimum line sizes (handles 32B, 64B, and 128B cores safely).
                const ctr_el0 = asm ("mrs %[ret], ctr_el0"
                    : [ret] "=r" (-> u64),
                );
                const dline_bytes: usize = @as(usize, 4) << @as(u6, @truncate((ctr_el0 >> 16) & 0xF));
                const iline_bytes: usize = @as(usize, 4) << @as(u6, @truncate(ctr_el0 & 0xF));

                const start_addr: usize = @intFromPtr(mem.ptr);
                const end_addr: usize = start_addr + raw_bytes.len;
                var addr: usize = start_addr & ~(dline_bytes - 1);
                while (addr < end_addr) : (addr += dline_bytes) {
                    asm volatile ("dc cvau, %[p]"
                        :
                        : [p] "r" (addr),
                    );
                }
                asm volatile ("dsb ish");
                addr = start_addr & ~(iline_bytes - 1);
                while (addr < end_addr) : (addr += iline_bytes) {
                    asm volatile ("ic ivau, %[p]"
                        :
                        : [p] "r" (addr),
                    );
                }
                asm volatile ("dsb ish\nisb");
            }
        }

        return .{
            .mem = mem,
            .fn_byte_offsets = offsets,
            .code_bytes = @as(usize, compiled.code_words) * 4,
            .allocator = allocator,
        };
    }

    pub fn deinit(self: *JitArena) void {
        std.posix.munmap(self.mem);
        self.allocator.free(self.fn_byte_offsets);
        self.mem = &.{};
        self.fn_byte_offsets = &.{};
    }

    /// Returns a typed C-ABI function pointer to `fn_id` inside the live JIT arena.
    pub fn getFn(self: *const JitArena, comptime FnType: type, fn_id: FnId) JitError!FnType {
        if (fn_id >= self.fn_byte_offsets.len) return error.FnOutOfBounds;
        const off = self.fn_byte_offsets[fn_id];
        const addr: usize = @intFromPtr(self.mem.ptr) + off;
        return @ptrFromInt(addr);
    }

    pub fn call0(self: *const JitArena, fn_id: FnId) JitError!u64 {
        const f = try self.getFn(*const fn () callconv(.c) u64, fn_id);
        return f();
    }

    pub fn call1(self: *const JitArena, fn_id: FnId, a0: u64) JitError!u64 {
        const f = try self.getFn(*const fn (u64) callconv(.c) u64, fn_id);
        return f(a0);
    }

    pub fn call2(self: *const JitArena, fn_id: FnId, a0: u64, a1: u64) JitError!u64 {
        const f = try self.getFn(*const fn (u64, u64) callconv(.c) u64, fn_id);
        return f(a0, a1);
    }

    pub fn call3(self: *const JitArena, fn_id: FnId, a0: u64, a1: u64, a2: u64) JitError!u64 {
        const f = try self.getFn(*const fn (u64, u64, u64) callconv(.c) u64, fn_id);
        return f(a0, a1, a2);
    }
};
