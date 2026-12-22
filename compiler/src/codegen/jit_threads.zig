//! The thread-locals of a JIT image. Generated code calls a thunk at the end of the image, which
//! reads one word of the thread's own memory and returns the thread's block. Only a thread's first
//! use leaves generated code.
//! A block lives as long as the image, not as its thread: destructors that the program registered
//! for the end of the thread may still use it, and nothing says which of them runs last.
const std = @import("std");
const builtin = @import("builtin");
const ssa = @import("../ir/ssa/mod.zig");
const enc = @import("aarch64/enc.zig");
const Allocator = std.mem.Allocator;
const arm = builtin.cpu.arch == .aarch64;
const darwin = builtin.os.tag.isDarwin();
const windows = builtin.os.tag == .windows;
const supported = (arm or builtin.cpu.arch == .x86_64) and (darwin or builtin.os.tag == .linux or (windows and !arm));

pub const Error = error{ TooManyThreadLocalImages, UnsupportedThreadLocal, OutOfMemory };
pub const thunk_len = 80;

const kernel32 = struct {
    extern "kernel32" fn TlsAlloc() callconv(.winapi) u32;
    extern "kernel32" fn TlsFree(u32) callconv(.winapi) i32;
    extern "kernel32" fn TlsSetValue(u32, ?*anyopaque) callconv(.winapi) i32;
};

/// A word per thread for each image. Darwin and Windows clear a key in every thread when it is deleted.
/// Linux keeps no such word at a place that generated code could know, so this executable owns some:
/// its own thread-locals lie at one distance from the thread pointer in all threads. Nothing can clear
/// those, so each says which image filled it.
const Cell = extern struct { block: ?[*]u8 = null, owner: u32 = 0 };
const cell_count = 64;
threadlocal var cells: [cell_count]Cell = @splat(.{});
var cells_lock: Lock = .{};
var cells_taken: u64 = 0;
var last_owner: u32 = 0;
const Lock = @import("../fast/sync.zig").Lock;

pub const Blocks = struct {
    /// The start of every block, in the globals of the image. Zeros follow it.
    template: []const u8,
    size: usize,
    alignment: std.mem.Alignment,
    key: u32,
    /// Which image a cell belongs to. Never zero, and never used twice.
    owner: u32,
    lock: Lock = .{},
    /// From an allocator that every thread may use: the one that loads the image need not be.
    all: std.ArrayList([*]u8) = .empty,

    const gpa = std.heap.smp_allocator;

    pub fn create(threads: ssa.Threads, globals: []const u8) Error!*Blocks {
        if (!supported) return error.UnsupportedThreadLocal;
        const self = try gpa.create(Blocks);
        errdefer gpa.destroy(self);
        self.* = .{
            .template = globals[threads.at..],
            .size = @max(threads.size, 1),
            .alignment = .fromByteUnits(threads.alignment),
            .key = undefined,
            .owner = 0,
        };
        if (comptime darwin) {
            var key: std.c.pthread_key_t = undefined;
            if (std.c.pthread_key_create(&key, null) != .SUCCESS) return error.TooManyThreadLocalImages;
            self.key = @intCast(key);
        } else if (comptime windows) {
            const key = kernel32.TlsAlloc();
            if (key == std.math.maxInt(u32)) return error.TooManyThreadLocalImages;
            // Later keys are behind a pointer that a thread may not have yet.
            if (key >= 64) {
                _ = kernel32.TlsFree(key);
                return error.TooManyThreadLocalImages;
            }
            self.key = key;
        } else {
            cells_lock.lock();
            defer cells_lock.unlock();
            const free = @ctz(~cells_taken);
            // The thunk compares with a signed 32-bit immediate.
            if (free == cell_count or last_owner == std.math.maxInt(i32)) return error.TooManyThreadLocalImages;
            cells_taken |= @as(u64, 1) << @intCast(free);
            last_owner += 1;
            self.key = free;
            self.owner = last_owner;
        }
        return self;
    }

    /// No thread runs code of the image any more.
    pub fn destroy(self: *Blocks) void {
        if (comptime !supported) return;
        if (comptime darwin) {
            _ = std.c.pthread_key_delete(self.key);
        } else if (comptime windows) {
            _ = kernel32.TlsFree(self.key);
        } else {
            cells_lock.lock();
            defer cells_lock.unlock();
            cells_taken &= ~(@as(u64, 1) << @intCast(self.key));
        }
        for (self.all.items) |block| gpa.rawFree(block[0..self.size], self.alignment, @returnAddress());
        self.all.deinit(gpa);
        gpa.destroy(self);
    }

    /// The thread has no block yet. Generated code cannot take an error, and the systems' loaders
    /// also end the program here.
    fn grow(self: *Blocks) callconv(.c) [*]u8 {
        const block = self.make() catch {
            std.debug.print("blaze run: no memory for the thread-locals of a new thread\n", .{});
            std.process.exit(101);
        };
        if (comptime darwin) {
            if (std.c.pthread_setspecific(self.key, block) != 0) std.process.exit(101);
        } else if (comptime windows) {
            if (kernel32.TlsSetValue(self.key, block) == 0) std.process.exit(101);
        } else cells[self.key] = .{ .block = block, .owner = self.owner };
        return block;
    }

    fn make(self: *Blocks) Allocator.Error![*]u8 {
        const block = gpa.rawAlloc(self.size, self.alignment, @returnAddress()) orelse return error.OutOfMemory;
        errdefer gpa.rawFree(block[0..self.size], self.alignment, @returnAddress());
        @memcpy(block[0..self.template.len], self.template);
        @memset(block[self.template.len..self.size], 0);
        self.lock.lock();
        defer self.lock.unlock();
        try self.all.append(gpa, block);
        return block;
    }

    /// Returns the block in the result register, and changes nothing else that `thread_addr` promises to keep.
    pub fn thunk(self: *const Blocks, out: *[thunk_len]u8) Error!void {
        if (comptime !supported) return error.UnsupportedThreadLocal;
        const slow = @intFromPtr(&blaze_thread_block);
        var w = std.Io.Writer.fixed(out);
        (if (comptime arm) self.thunkArm(&w, slow) else self.thunkX86(&w, slow)) catch |err| switch (err) {
            error.UnsupportedThreadLocal => return error.UnsupportedThreadLocal,
            // `thunk_len` holds the longest form.
            error.WriteFailed => unreachable,
        };
        @memset(out[w.end..], 0);
    }

    fn cellOffset(self: *const Blocks, thread: usize) i64 {
        return @bitCast(@intFromPtr(&cells[self.key]) -% thread);
    }

    const ThunkError = std.Io.Writer.Error || error{UnsupportedThreadLocal};
    fn thunkArm(self: *const Blocks, w: *std.Io.Writer, slow: usize) ThunkError!void {
        const mrs_x17: u32 = if (darwin) 0xD53BD071 else 0xD53BD051; // tpidrro_el0, tpidr_el0
        try w.writeInt(u32, mrs_x17, .little);
        if (comptime darwin) {
            for ([_]u32{
                0x927DF231, // and x17, x17, #~7: the low bits number the processor
                0xF9400220 | (std.math.cast(u12, self.key) orelse return error.UnsupportedThreadLocal) * @as(u32, 1 << 10), // ldr x0, [x17, #key * 8]
                enc.cbz(0, 2),
                enc.RET,
            }) |word| try w.writeInt(u32, word, .little);
        } else {
            const thread = asm ("mrs %[ret], tpidr_el0"
                : [ret] "=r" (-> usize),
            );
            const at = std.math.cast(u32, self.cellOffset(thread)) orelse return error.UnsupportedThreadLocal;
            for ([_]u32{
                enc.movz(16, @truncate(at), 0),
                enc.movk(16, @truncate(at >> 16), 1),
                enc.addRegLsl(17, 17, 16, 0),
                0xA9404620, // ldp x0, x17, [x17]
                enc.movz(16, @truncate(self.owner), 0),
                enc.movk(16, @truncate(self.owner >> 16), 1),
                0x6B10023F, // cmp w17, w16
                enc.bCond(.ne, 2),
                enc.RET,
            }) |word| try w.writeInt(u32, word, .little);
        }
        for ([_]u5{ 0, 16 }, [_]usize{ @intFromPtr(self), slow }) |rd, value| {
            try w.writeInt(u32, enc.movz(rd, @truncate(value), 0), .little);
            inline for (1..4) |k| try w.writeInt(u32, enc.movk(rd, @truncate(value >> (16 * k)), k), .little);
        }
        try w.writeInt(u32, enc.br(16), .little);
    }

    fn thunkX86(self: *const Blocks, w: *std.Io.Writer, slow: usize) ThunkError!void {
        if (comptime builtin.os.tag == .linux) {
            const thread = asm ("movq %%fs:0, %[ret]"
                : [ret] "=r" (-> usize),
            );
            const at = std.math.cast(i32, self.cellOffset(thread)) orelse return error.UnsupportedThreadLocal;
            try w.writeAll("\x64\x48\x8b\x04\x25"); // mov rax, fs:[at]
            try w.writeInt(i32, at, .little);
            try w.writeAll("\x64\x81\x3c\x25"); // cmp dword fs:[at + 8], owner
            try w.writeInt(i32, at + @offsetOf(Cell, "owner"), .little);
            try w.writeInt(u32, self.owner, .little);
            try w.writeAll("\x75\x01\xc3"); // jne +1; ret
        } else {
            // Darwin's keys start at gs:0, Windows keeps the first 64 inside the thread's block.
            try w.writeAll("\x65\x48\x8b\x04\x25"); // mov rax, gs:[...]
            try w.writeInt(u32, (if (windows) @as(u32, 0x1480) else 0) + self.key * 8, .little);
            try w.writeAll("\x48\x85\xc0\x74\x01\xc3"); // test rax, rax; jz +1; ret
        }
        try w.writeAll("\x48\xb8"); // mov rax, self
        try w.writeInt(u64, @intFromPtr(self), .little);
        try w.writeAll("\x48\xb9"); // mov rcx, slow
        try w.writeInt(u64, slow, .little);
        try w.writeAll("\xff\xe1"); // jmp rcx
    }
};

/// Takes the image's `Blocks` in the result register. The caller's live values are in registers that
/// an ordinary call may change, so all of them are kept.
extern fn blaze_thread_block() callconv(.c) void;
comptime {
    if (supported) {
        @export(&Blocks.grow, .{ .name = "blaze_thread_grow" });
        const p = if (darwin) "_" else "";
        asm (".text\n.p2align 4\n.globl " ++ p ++ "blaze_thread_block\n" ++ p ++ "blaze_thread_block:\n" ++ if (arm)
                \\ stp x29, x30, [sp, #-400]!
                \\ mov x29, sp
                \\ stp x1, x2, [sp, #16]
                \\ stp x3, x4, [sp, #32]
                \\ stp x5, x6, [sp, #48]
                \\ stp x7, x8, [sp, #64]
                \\ stp x9, x10, [sp, #80]
                \\ stp x11, x12, [sp, #96]
                \\ stp x13, x14, [sp, #112]
                \\ str x15, [sp, #128]
                \\ stp q0, q1, [sp, #144]
                \\ stp q2, q3, [sp, #176]
                \\ stp q4, q5, [sp, #208]
                \\ stp q6, q7, [sp, #240]
                \\ stp q8, q9, [sp, #272]
                \\ stp q10, q11, [sp, #304]
                \\ stp q12, q13, [sp, #336]
                \\ stp q14, q15, [sp, #368]
                \\
            ++ " bl " ++ p ++ "blaze_thread_grow\n" ++
                \\ ldp q14, q15, [sp, #368]
                \\ ldp q12, q13, [sp, #336]
                \\ ldp q10, q11, [sp, #304]
                \\ ldp q8, q9, [sp, #272]
                \\ ldp q6, q7, [sp, #240]
                \\ ldp q4, q5, [sp, #208]
                \\ ldp q2, q3, [sp, #176]
                \\ ldp q0, q1, [sp, #144]
                \\ ldr x15, [sp, #128]
                \\ ldp x13, x14, [sp, #112]
                \\ ldp x11, x12, [sp, #96]
                \\ ldp x9, x10, [sp, #80]
                \\ ldp x7, x8, [sp, #64]
                \\ ldp x5, x6, [sp, #48]
                \\ ldp x3, x4, [sp, #32]
                \\ ldp x1, x2, [sp, #16]
                \\ ldp x29, x30, [sp], #400
                \\ ret
            else
                // The image may be entered with a stack that is aligned for nothing. Windows wants 32 bytes of home space.
                " pushq %rbp\n movq %rsp, %rbp\n" ++ x86Gp("pushq", .{ "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11" }) ++
                    " subq $304, %rsp\n andq $-16, %rsp\n" ++ x86Vectors(true) ++
                    (if (windows) " movq %rax, %rcx\n" else " movq %rax, %rdi\n") ++
                    " callq " ++ p ++ "blaze_thread_grow\n" ++ x86Vectors(false) ++
                    " leaq -56(%rbp), %rsp\n" ++ x86Gp("popq", .{ "r11", "r10", "r9", "r8", "rdi", "rsi", "rdx" }) ++
                    " popq %rbp\n retq\n");
    }
}

fn x86Gp(comptime op: []const u8, comptime names: anytype) []const u8 {
    comptime var out: []const u8 = "";
    inline for (names) |name| out = out ++ " " ++ op ++ " %" ++ name ++ "\n";
    return out;
}
fn x86Vectors(comptime save: bool) []const u8 {
    @setEvalBranchQuota(100_000);
    comptime var out: []const u8 = "";
    inline for (0..16) |k| {
        const slot = std.fmt.comptimePrint("{d}(%rsp)", .{32 + 16 * k});
        const vector = std.fmt.comptimePrint("%xmm{d}", .{k});
        out = out ++ " movups " ++ (if (save) vector ++ ", " ++ slot else slot ++ ", " ++ vector) ++ "\n";
    }
    return out;
}
