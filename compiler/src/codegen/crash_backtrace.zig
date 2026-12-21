const std = @import("std");
const builtin = @import("builtin");
const p = std.posix;
const arm = builtin.cpu.arch == .aarch64;
const enabled = builtin.os.tag != .windows and (arm or builtin.cpu.arch == .x86_64);
const signals = [_]p.SIG{ .SEGV, .BUS, .ILL, .TRAP };

/// Borrow immutable parallel arrays in emission order until guest threads join.
pub const Table = struct {
    base: usize,
    len: usize,
    offsets: []const u32,
    functions: []const @import("../ir/ssa/mod.zig").Function,
    fn lookup(t: Table, pc: usize) ?usize {
        const off = pc -% t.base;
        if (off >= t.len) return null;
        var lo: usize = 0;
        var hi = t.offsets.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (t.offsets[mid] <= off) lo = mid + 1 else hi = mid;
        }
        return if (lo == 0) null else lo - 1;
    }
};
var active = std.atomic.Value(?*const Table).init(null);

/// Like the watchdog, installation needs exclusive process ownership.
pub const Guard = if (!enabled) struct {
    pub fn install(_: *const Table) Guard {
        return .{};
    }
    pub fn deinit(_: *Guard) void {}
} else struct {
    old: [signals.len]p.Sigaction = undefined,
    previous: ?*const Table,
    pub fn install(t: *const Table) Guard {
        var g: Guard = .{ .previous = active.swap(t, .acq_rel) };
        for (signals, &g.old) |sig, *old| p.sigaction(sig, &.{
            .handler = .{ .sigaction = handle },
            .mask = p.sigemptyset(),
            .flags = p.SA.SIGINFO | p.SA.RESETHAND,
        }, old);
        return g;
    }
    pub fn deinit(g: *Guard) void {
        for (signals, &g.old) |sig, *old| p.sigaction(sig, old, null);
        active.store(g.previous, .release);
    }
};

fn write(bytes: []const u8) void {
    var rest = bytes;
    while (rest.len != 0) {
        const n = std.c.write(2, rest.ptr, rest.len);
        if (n < 0) {
            if (p.errno(n) == .INTR) continue;
            return;
        }
        if (n == 0) return;
        rest = rest[@intCast(n)..];
    }
}
fn number(value: usize, comptime base: usize) void {
    var buf: [20]u8 = undefined;
    var i: usize = buf.len;
    var n = value;
    while (true) {
        i -= 1;
        buf[i] = "0123456789abcdef"[n % base];
        n /= base;
        if (n == 0) break;
    }
    write(buf[i..]);
}
fn frame(t: Table, index: usize, pc: usize) void {
    write("  #");
    number(index, 10);
    write(" 0x");
    number(pc, 16);
    if (t.lookup(pc)) |id| {
        write(" ");
        write(if (id < t.functions.len) t.functions[id].name else "<unknown>");
        write(" +0x");
        number(pc - t.base - t.offsets[id], 16);
    } else write(" <unknown>");
    write("\n");
}
fn site(ret: usize) usize {
    const addr = if (arm and builtin.os.tag.isDarwin()) ret & 0x0000ffffffffffff else ret;
    return addr -| (if (arm) @as(usize, 4) else 1);
}
fn walk(t: Table, pc: usize, sp: usize, start: usize, lr: usize) void {
    frame(t, 0, pc);
    var index: usize = 1;
    // Leaf functions omit the saved pair. Ignore stale LR inside this function.
    const caller = site(lr);
    const leaf = t.lookup(caller) != null and t.lookup(caller) != t.lookup(pc);
    if (leaf) {
        frame(t, index, caller);
        index += 1;
    }
    var fp = start;
    var depth: usize = 0;
    while (depth < 24 and index < 24 and fp != 0 and fp & 7 == 0 and fp >= sp and fp - sp < 32 * 1024 * 1024 and fp <= std.math.maxInt(usize) - 16) : (depth += 1) {
        const record: *const volatile [2]usize = @ptrFromInt(fp);
        const addr = site(record[1]);
        if (addr == 0) break;
        if (!(leaf and fp == start and addr == caller)) {
            if (t.lookup(addr) != null) {
                frame(t, index, addr);
                index += 1;
            } else if (t.lookup(pc) != null or index > 1) break;
        }
        const next = record[0];
        if (next <= fp or next - fp > 16 * 1024 * 1024) break;
        fp = next;
    }
}
fn handle(sig: p.SIG, _: *const p.siginfo_t, raw: ?*anyopaque) callconv(.c) void {
    if (std.debug.cpu_context.fromPosixSignalContext(raw)) |ctx| {
        const pc = if (arm) ctx.pc else ctx.gprs.get(.rip);
        write("blaze crash: ");
        write(switch (sig) {
            .SEGV => "SIGSEGV",
            .BUS => "SIGBUS",
            .ILL => "SIGILL",
            .TRAP => "SIGTRAP",
            else => unreachable,
        });
        write(" at 0x");
        number(pc, 16);
        write("\n");
        if (active.load(.acquire)) |t| {
            if (arm) walk(t.*, pc, ctx.sp, ctx.x[29], ctx.x[30]) else walk(t.*, pc, ctx.gprs.get(.rsp), ctx.gprs.get(.rbp), 0);
        }
    }
    // RESETHAND selected SIG_DFL. Queue delivery even for advancing traps.
    if (std.c.raise(sig) != 0) std.c._exit(128 + @as(c_int, @intCast(@backingInt(sig))));
}
pub noinline fn printCurrentBacktrace(reason: []const u8) void {
    if (!enabled) return;
    const t = active.load(.acquire) orelse return;
    write("blaze panic: ");
    write(reason);
    write("\n");
    walk(t.*, site(@returnAddress()), @frameAddress(), @frameAddress(), 0);
}
