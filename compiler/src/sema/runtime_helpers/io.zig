const std = @import("common.zig").std;
const Allocator = @import("common.zig").Allocator;
const ssa = @import("common.zig").ssa;
const FnId = @import("common.zig").FnId;
const SsaBuilder = @import("common.zig").SsaBuilder;
const DARWIN_SYS_READ = @import("common.zig").DARWIN_SYS_READ;
const DARWIN_SYS_WRITE = @import("common.zig").DARWIN_SYS_WRITE;
const DARWIN_SYS_OPEN = @import("common.zig").DARWIN_SYS_OPEN;
const DARWIN_SYS_CLOSE = @import("common.zig").DARWIN_SYS_CLOSE;
const DARWIN_SYS_IOCTL = @import("common.zig").DARWIN_SYS_IOCTL;
const DARWIN_SYS_FCNTL = @import("common.zig").DARWIN_SYS_FCNTL;
const ValueId = @import("common.zig").ValueId;
const enter = @import("common.zig").enter;

pub fn ioErr(b: *SsaBuilder, out: ValueId, errno: ValueId) !void {
    try b.store64(out, try b.constU64(1), 0);
    try b.store64(out, errno, 8);
    try b.ret(null);
}

/// Leave the builder in the success block, with ownership of the descriptor.
pub fn openPath(b: *SsaBuilder, out: ValueId, access: ValueId, mode: ValueId) !ValueId {
    const path = try b.param(1);
    const len = try b.param(2);
    const zero = try b.constU64(0);
    const buf = try b.stackAlloc(4096, 8);
    const too_long = try b.createBlock();
    const valid = try b.createBlock();
    const invalid = try b.createBlock();
    const init = try b.createBlock();
    const loop = try b.createBlock();
    const copy = try b.createBlock();
    const open = try b.createBlock();
    const failed = try b.createBlock();
    const success = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ult, len, try b.constU64(4096)), valid, too_long);
    try enter(b, too_long);
    try ioErr(b, out, try b.constU64(63)); // ENAMETOOLONG
    try enter(b, valid);
    const nul = try b.memchr(path, zero, len);
    try b.branch(try b.cmp(.cmp_ult, nul, len), invalid, init);
    try enter(b, invalid);
    try ioErr(b, out, try b.constU64(22)); // EINVAL
    try enter(b, init);
    try b.writeVar(0, init, zero);
    try b.jump(loop);
    b.switchToBlock(loop);
    const i = try b.readVar(0, loop);
    const dst = try b.gep(buf, i, 1);
    try b.branch(try b.cmp(.cmp_ult, i, len), copy, open);
    try enter(b, copy);
    try b.store8(dst, try b.load8(try b.gep(path, i, 1), 0), 0);
    try b.writeVar(0, copy, try b.add(i, try b.constU64(1)));
    try b.jump(loop);
    try b.sealBlock(loop);
    try enter(b, open);
    try b.store8(dst, zero, 0);
    // Darwin O_CLOEXEC keeps owned descriptors out of unrelated children.
    const flags = try b.bitOr(access, try b.constU64(0x1000000));
    const fd = try b.syscall(DARWIN_SYS_OPEN, &.{ buf, flags, mode });
    try b.branch(try b.cmp(.cmp_lt, fd, zero), failed, success);
    try enter(b, failed);
    try ioErr(b, out, try b.sub(zero, fd));
    try enter(b, success);
    return fd;
}

pub fn finishIo(b: *SsaBuilder, out: ValueId, fd: ?ValueId) !void {
    const zero = try b.constU64(0);
    if (fd) |owned| {
        const rc = try b.syscall(DARWIN_SYS_CLOSE, &.{owned});
        const err = try b.createBlock();
        const ok = try b.createBlock();
        try b.branch(try b.cmp(.cmp_lt, rc, zero), err, ok);
        try enter(b, err);
        try ioErr(b, out, try b.sub(zero, rc));
        try enter(b, ok);
    }
    try b.store64(out, zero, 0);
    try b.ret(null);
}

/// Duplicate atomically with close-on-exec. Returns the new fd or negative errno.
pub fn cloneFd(b: *SsaBuilder, fd: ValueId) !ValueId {
    const f_dupfd_cloexec = try b.constU64(67);
    return b.syscall(DARWIN_SYS_FCNTL, &.{ fd, f_dupfd_cloexec, try b.constU64(0) });
}

pub fn emitFdIsTerminal(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_fd_is_terminal", &.{.u64}, .u64);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    // Darwin arm64 TIOCGETA encodes the 72-byte struct termios size.
    const tiocgeta = try b.constU64(0x40487413);
    const termios = try b.stackAlloc(72, 8);
    const rc = try b.syscall(DARWIN_SYS_IOCTL, &.{ try b.param(0), tiocgeta, termios });
    const zero = try b.constU64(0);
    try b.ret(try b.select(.u64, try b.cmp(.cmp_eq, rc, zero), try b.constU64(1), zero));
    return b.finish();
}

pub fn isPathSeparator(b: *SsaBuilder, ch: ssa.ValueId) !ssa.ValueId {
    return b.cmp(.cmp_eq, ch, try b.constU64('/'));
}

pub fn emitPathSeparator(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_path_separator", &.{.u64}, .u64);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const matches = try isPathSeparator(&b, try b.param(0));
    try b.ret(try b.select(.u64, matches, try b.constU64(1), try b.constU64(0)));
    return b.finish();
}

pub fn emitFileOpen(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_file_open", &.{ .ptr, .ptr, .u64, .u64, .u64 }, .void);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const out = try b.param(0);
    const fd = try openPath(&b, out, try b.param(3), try b.param(4));
    try b.store64(out, fd, 8);
    try finishIo(&b, out, null);
    return b.finish();
}

/// Drain both child pipes concurrently. Reading either pipe to EOF first
/// can block forever if the other fills up. Returns the first errno or zero.
pub fn emitCapture(gpa: Allocator, reserve_fn: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_capture", &.{ .ptr, .ptr }, .u64);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const child = try b.param(0);
    const output = try b.param(1);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const disabled = try b.constU64(0xffff_ffff);
    const eintr = try b.constU64(4);
    const err = try b.stackAlloc(8, 8);
    try b.store64(err, zero, 0);
    // Darwin pollfd { fd: i32, events: i16, revents: i16 }.
    const fds = try b.stackAlloc(16, 8);
    inline for (0..2) |i| {
        const offset = 24 + i * 16;
        const fd = try b.select(.u64, try b.load64(child, offset), try b.load64(child, offset + 8), disabled);
        try b.store32(fds, fd, i * 8);
        try b.store32(fds, one, i * 8 + 4); // POLLIN
        try b.store64(child, zero, offset);
    }
    const check = try b.createBlock();
    const poll = try b.createBlock();
    const ready = try b.createBlock();
    const failed = try b.createBlock();
    const finish = try b.createBlock();
    try b.jump(check);
    b.switchToBlock(check);
    const active = try b.bitOr(try b.cmp(.cmp_ne, try b.load32(fds, 0), disabled), try b.cmp(.cmp_ne, try b.load32(fds, 8), disabled));
    try b.branch(active, poll, finish);
    try enter(&b, poll);
    const count = try b.syscall(230, &.{ fds, try b.constU64(2), try b.constU64(std.math.maxInt(u64)) });
    try b.branch(try b.cmp(.cmp_lt, count, zero), failed, ready);
    try enter(&b, failed);
    const errno = try b.sub(zero, count);
    const abort_poll = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, errno, eintr), check, abort_poll);
    try enter(&b, abort_poll);
    try b.store64(err, errno, 0);
    try b.jump(finish);
    try enter(&b, ready);
    inline for (0..2) |i| {
        const read = try b.createBlock();
        const advance = try b.createBlock();
        const fail = try b.createBlock();
        const abort_read = try b.createBlock();
        const next = try b.createBlock();
        const eof = try b.createBlock();
        const events = try b.lsr(try b.load32(fds, i * 8 + 4), try b.constU64(16));
        try b.branch(events, read, next);
        b.switchToBlock(read);
        const fd = try b.load32(fds, i * 8);
        const vec = try b.gep(output, try b.constU64(8 + i * 24), 1);
        const chunk = try b.constU64(8192);
        _ = try b.call(reserve_fn, .void, &.{ vec, chunk });
        const len = try b.load64(vec, 8);
        const ptr = try b.gep(try b.load64(vec, 0), len, 1);
        const n = try b.syscall(DARWIN_SYS_READ, &.{ fd, ptr, chunk });
        try b.branch(try b.cmp(.cmp_lt, n, zero), fail, advance);
        try enter(&b, fail);
        const read_errno = try b.sub(zero, n);
        try b.branch(try b.cmp(.cmp_eq, read_errno, eintr), read, abort_read);
        try b.sealBlock(read);
        try enter(&b, abort_read);
        try b.store64(err, read_errno, 0);
        try b.jump(finish);
        try enter(&b, advance);
        try b.store64(vec, try b.add(len, n), 8);
        try b.branch(try b.cmp(.cmp_eq, n, zero), eof, next);
        try enter(&b, eof);
        _ = try b.syscall(DARWIN_SYS_CLOSE, &.{fd});
        try b.store32(fds, disabled, i * 8);
        try b.jump(next);
        try enter(&b, next);
    }
    try b.jump(check);
    try b.sealBlock(check);
    try enter(&b, finish);
    inline for (0..2) |i| {
        const fd = try b.load32(fds, i * 8);
        const close = try b.createBlock();
        const next = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, fd, disabled), next, close);
        try enter(&b, close);
        _ = try b.syscall(DARWIN_SYS_CLOSE, &.{fd});
        try b.jump(next);
        try enter(&b, next);
    }
    try b.ret(try b.load64(err, 0));
    return b.finish();
}

// Darwin rejects read/write counts larger than INT_MAX.
pub fn ioChunk(b: *SsaBuilder, len: ValueId) !ValueId {
    const max = try b.constU64(std.math.maxInt(i32));
    return b.select(.u64, try b.cmp(.cmp_ult, len, max), len, max);
}

pub fn emitFsWrite(gpa: Allocator) !ssa.Function {
    return writeAll(gpa, true);
}

pub fn emitFdWriteAll(gpa: Allocator) !ssa.Function {
    return writeAll(gpa, false);
}

fn writeAll(gpa: Allocator, comptime owned: bool) !ssa.Function {
    var b = if (owned)
        try SsaBuilder.init(gpa, "__blaze_fs_write", &.{ .ptr, .ptr, .u64, .ptr, .u64 }, .void)
    else
        try SsaBuilder.init(gpa, "__blaze_fd_write_all", &.{ .ptr, .u64, .ptr, .u64 }, .void);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const out = try b.param(0);
    const ptr = try b.param(if (owned) 3 else 2);
    const len = try b.param(if (owned) 4 else 3);
    const fd = if (owned) try openPath(&b, out, try b.constU64(0x601), try b.constU64(0o644)) else try b.param(1);
    const zero = try b.constU64(0);
    const init = try b.createBlock();
    const loop = try b.createBlock();
    const write = try b.createBlock();
    const fail = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(init);
    try enter(&b, init);
    try b.writeVar(1, init, zero);
    try b.jump(loop);
    b.switchToBlock(loop);
    const off = try b.readVar(1, loop);
    try b.branch(try b.cmp(.cmp_ult, off, len), write, done);
    try enter(&b, write);
    const n = try b.syscall(DARWIN_SYS_WRITE, &.{ fd, try b.gep(ptr, off, 1), try ioChunk(&b, try b.sub(len, off)) });
    const interrupted = try b.cmp(.cmp_eq, n, try b.sub(zero, try b.constU64(4)));
    try b.writeVar(1, write, try b.select(.u64, interrupted, off, try b.add(off, n)));
    try b.branch(try b.bitOr(interrupted, try b.cmp(.cmp_lt, zero, n)), loop, fail);
    try b.sealBlock(loop);
    try enter(&b, fail);
    if (owned) _ = try b.syscall(DARWIN_SYS_CLOSE, &.{fd});
    // A zero-byte write on a nonempty slice cannot make progress.
    try ioErr(&b, out, try b.select(.u64, try b.cmp(.cmp_eq, n, zero), try b.constU64(5), try b.sub(zero, n)));
    try enter(&b, done);
    try finishIo(&b, out, if (owned) fd else null);
    return b.finish();
}
