//! Single-owner batch API for AArch64 SFI words. Borrow immutable images
//! until completion. The daemon must serialize changes to signal dispositions.
const std = @import("std");
const p = std.posix;
const c = std.c;
const sfi = @import("inproc_sfi_exec.zig");
const supported = @import("in_daemon_sfi.zig").supported;
const now = @import("platform.zig").now;

pub const TestEntry = []const u32;
pub const Outcome = enum { passed, failed, trapped, timeout };
pub const BatchReport = struct {
    allocator: std.mem.Allocator,
    outcomes: []Outcome,
    total_ns: u64,
    pub fn deinit(self: BatchReport) void {
        self.allocator.free(self.outcomes);
    }
};

const Jump = [32]u64;
extern "c" fn siglongjmp(*Jump, c_int) noreturn;
extern "c" fn pthread_jit_write_protect_np(c_int) void;
extern "c" fn sys_icache_invalidate(*anyopaque, usize) void;
extern fn blaze_batch_call(*Jump, usize, *sfi.SfiHostCtx, usize, u64, *u64) c_int;

// Keep returns-twice semantics entirely outside Zig's optimizer. Save
// entry, context, base, deadline and result pointer across sigsetjmp.
comptime {
    if (supported) asm (
        \\.text
        \\.p2align 2
        \\.globl _blaze_batch_call
        \\_blaze_batch_call:
        \\stp x29, x30, [sp, #-64]!
        \\mov x29, sp
        \\stp x1, x2, [sp, #16]
        \\stp x3, x4, [sp, #32]
        \\str x5, [sp, #48]
        \\mov w1, #1
        \\bl _sigsetjmp
        \\cbnz w0, 1f
        \\ldp x0, x1, [sp, #16]
        \\ldp x2, x3, [sp, #32]
        \\bl _blaze_sfi_enter
        \\ldr x9, [sp, #48]
        \\str x0, [x9]
        \\mov w0, #0
        \\1:
        \\ldp x29, x30, [sp], #64
        \\ret
    );
}

const Recovery = struct { jump: Jump align(16) = undefined, start: usize, len: usize };
threadlocal var current: ?*Recovery = null;
const signals = [_]p.SIG{ .SEGV, .BUS, .ILL, .TRAP };
var previous: [signals.len]p.Sigaction = undefined;
var busy = std.atomic.Value(bool).init(false);

fn fault(sig: p.SIG, info: *const p.siginfo_t, raw: ?*anyopaque) callconv(.c) void {
    const slot: *volatile ?*Recovery = &current;
    if (slot.*) |r| {
        if (std.debug.cpu_context.fromPosixSignalContext(raw)) |ctx| {
            if (ctx.pc -% r.start < r.len) siglongjmp(&r.jump, 1);
        }
    }
    for (signals, previous) |s, old| {
        if (s != sig) continue;
        if (old.handler.handler == p.SIG.IGN) return;
        if (old.handler.handler == p.SIG.DFL) {
            p.sigaction(sig, &old, null);
            _ = c.raise(sig);
            return;
        }
        if (old.flags & p.SA.SIGINFO != 0) old.handler.sigaction.?(sig, info, raw) else old.handler.handler.?(sig);
        return;
    }
}

const leave = 0xd61f0300;
const trap = 0xd4200000;
const size = 65536;

// Snapshot before verification. BRK is terminal like BR x24. No host
// calls: the deadline thunks own x25 and x30. x27 is read-only.
fn prepare(engine: *sfi.SfiEngine, words: TestEntry) !usize {
    if (words.len > engine.staging.len) return error.ImageTooLarge;
    const buf = &engine.staging;
    var breaks = std.StaticBitSet(size / 4).empty;
    for (words, 0..) |w, i| {
        if (w == 0xd63f0320 or w == 0xd61f02e0 or w & 0xffc003ff == 0xf100037b) return error.ReservedGate;
        if (w == trap) breaks.set(i);
        buf[i] = if (w == trap) leave else w;
    }
    try sfi.verifySfiStrict(buf[0..words.len]);
    var end = words.len;
    for (0..words.len) |i| {
        if (breaks.isSet(i)) buf[i] = trap;
        const w = buf[i];
        const direct = w & 0xfc000000 == 0x14000000;
        if (!direct and w & 0x7e000000 != 0x34000000 and w & 0xff000010 != 0x54000000) continue;
        const delta: i32 = if (direct) @as(i26, @truncate(@as(i32, @bitCast(w)))) else @as(i19, @truncate(@as(i32, @bitCast(w)) >> 5));
        if (delta > 0) continue;
        if (end + 7 > buf.len) return error.ImageTooLarge;
        const forward: u32 = @intCast(end - i);
        buf[i] = if (direct) 0x14000000 | forward else (w & 0xff00001f) | (forward << 5);
        const back: u32 = @bitCast(delta - @as(i32, @intCast(forward)) - 6);
        buf[end..][0..7].* = .{
            0xd53b421e, // mrs x30, nzcv
            0xd53be059, // mrs x25, cntvct_el0
            0xeb1b033f, // cmp x25, x27
            0x54000043, // b.lo +8
            0xd61f02e0, // br x23 (timeout)
            0xd51b421e, // msr nzcv, x30
            0x14000000 | (back & 0x03ffffff),
        };
        end += 7;
    }
    const bytes = std.mem.sliceAsBytes(buf[0..end]);
    pthread_jit_write_protect_np(0);
    @memcpy(engine.code[0..bytes.len], bytes);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(engine.code.ptr, bytes.len);
    return bytes.len;
}

fn ticks() u64 {
    return asm volatile ("mrs %[v], cntvct_el0"
        : [v] "=r" (-> u64),
    );
}

fn execute(engine: *sfi.SfiEngine, words: TestEntry, ms: u32) !Outcome {
    const len = try prepare(engine, words);
    const base = engine.ctx.guest_base;
    // MADV_FREE alone permits stale reads until reclamation. Clear all
    // four writable pages, including on the first run after a fault.
    @memset(base[0..size], 0);
    if (c.madvise(@ptrCast(@alignCast(base)), size, c.MADV.FREE) != 0) return error.ResetFailed;
    engine.ctx.fuel_exhausted = 0;
    var frame = Recovery{ .start = @intFromPtr(engine.code.ptr), .len = len };
    const slot: *volatile ?*Recovery = &current;
    slot.* = &frame;
    defer slot.* = null;
    const hz = asm volatile ("mrs %[v], cntfrq_el0"
        : [v] "=r" (-> u64),
    );
    const deadline = ticks() + hz * ms / 1000;
    var result: u64 = undefined;
    if (blaze_batch_call(&frame.jump, frame.start, &engine.ctx, @intFromPtr(base), deadline, &result) != 0) return .trapped;
    if (engine.ctx.fuel_exhausted != 0 or ticks() >= deadline) return .timeout;
    return if (result == 0) .passed else .failed;
}

fn sync(rc: c.E) void {
    std.debug.assert(rc == .SUCCESS);
}

const lanes = 2;
const Worker = struct {
    engine: sfi.SfiEngine,
    thread: std.Thread = undefined,
    mutex: c.pthread_mutex_t = .{},
    ready: c.pthread_cond_t = .{},
    state: enum { idle, running, stop } = .idle,
    tests: []const TestEntry = undefined,
    outcomes: []Outcome = undefined,
    ms: u32 = undefined,
    failure: ?anyerror = null,
    index: usize,

    fn start(self: *Worker, index: usize) !void {
        self.* = .{ .engine = try sfi.SfiEngine.init(), .index = index };
        errdefer self.engine.deinit();
        const page = std.heap.pageSize();
        const slab = self.engine.slab;
        if (c.mprotect(@ptrCast(@alignCast(slab.ptr)), page, .{}) != 0 or
            c.mprotect(@ptrCast(@alignCast(slab.ptr + size)), page, .{ .READ = true, .WRITE = true }) != 0) return error.GuardFailed;
        self.engine.ctx.guest_base = slab.ptr + page;
        self.thread = try std.Thread.spawn(.{}, work, .{self});
    }
    fn stop(self: *Worker) void {
        sync(c.pthread_mutex_lock(&self.mutex));
        self.state = .stop;
        sync(c.pthread_cond_signal(&self.ready));
        sync(c.pthread_mutex_unlock(&self.mutex));
        self.thread.join();
        sync(c.pthread_cond_destroy(&self.ready));
        sync(c.pthread_mutex_destroy(&self.mutex));
        self.engine.deinit();
    }
    fn work(self: *Worker) void {
        var mask = p.sigemptyset();
        for (signals) |sig| p.sigaddset(&mask, sig);
        var inherited: p.sigset_t = undefined;
        const rc = c.pthread_sigmask(p.SIG.UNBLOCK, &mask, &inherited);
        sync(c.pthread_mutex_lock(&self.mutex));
        defer sync(c.pthread_mutex_unlock(&self.mutex));
        while (true) {
            while (self.state == .idle) sync(c.pthread_cond_wait(&self.ready, &self.mutex));
            if (self.state == .stop) return;
            if (rc != 0) {
                self.failure = error.SignalMaskFailed;
                self.state = .idle;
                sync(c.pthread_cond_signal(&self.ready));
                continue;
            }
            var i = self.index;
            while (i < self.tests.len) : (i += lanes) {
                self.outcomes[i] = execute(&self.engine, self.tests[i], self.ms) catch |err| {
                    self.failure = err;
                    break;
                };
            }
            self.state = .idle;
            sync(c.pthread_cond_signal(&self.ready));
        }
    }
};

pub const SfiTestPool = struct {
    allocator: std.mem.Allocator,
    workers: *[lanes]Worker,

    pub fn init(allocator: std.mem.Allocator) !SfiTestPool {
        if (!supported) return error.UnsupportedPlatform;
        const workers = try allocator.create([lanes]Worker);
        errdefer allocator.destroy(workers);
        var started: usize = 0;
        errdefer for (workers[0..started]) |*w| w.stop();
        for (workers, 0..) |*w, i| {
            try w.start(i);
            started += 1;
        }
        return .{ .allocator = allocator, .workers = workers };
    }
    pub fn deinit(self: *SfiTestPool) void {
        if (!supported) return;
        for (self.workers) |*w| w.stop();
        self.allocator.destroy(self.workers);
    }
    pub fn runBatch(self: *SfiTestPool, tests: []const TestEntry, watchdog_ms: u32) !BatchReport {
        if (!supported) return error.UnsupportedPlatform;
        if (watchdog_ms == 0) return error.InvalidWatchdog;
        if (busy.swap(true, .acq_rel)) return error.RunnerBusy;
        defer busy.store(false, .release);
        const begin = now();
        const outcomes = try self.allocator.alloc(Outcome, tests.len);
        errdefer self.allocator.free(outcomes);
        for (signals, &previous) |sig, *old| p.sigaction(sig, null, old);
        for (signals) |sig| p.sigaction(sig, &.{ .handler = .{ .sigaction = fault }, .mask = p.sigemptyset(), .flags = p.SA.SIGINFO }, null);
        defer for (signals, &previous) |sig, *old| p.sigaction(sig, old, null);
        for (self.workers) |*w| {
            sync(c.pthread_mutex_lock(&w.mutex));
            w.tests = tests;
            w.outcomes = outcomes;
            w.ms = @min(5000, watchdog_ms);
            w.failure = null;
            w.state = .running;
            sync(c.pthread_cond_signal(&w.ready));
            sync(c.pthread_mutex_unlock(&w.mutex));
        }
        for (self.workers) |*w| {
            sync(c.pthread_mutex_lock(&w.mutex));
            while (w.state == .running) sync(c.pthread_cond_wait(&w.ready, &w.mutex));
            sync(c.pthread_mutex_unlock(&w.mutex));
        }
        for (self.workers) |*w| if (w.failure) |err| return err;
        return .{ .allocator = self.allocator, .outcomes = outcomes, .total_ns = now() - begin };
    }
};
