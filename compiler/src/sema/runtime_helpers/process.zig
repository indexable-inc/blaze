const std = @import("common.zig").std;
const Allocator = @import("common.zig").Allocator;
const ssa = @import("common.zig").ssa;
const FnId = @import("common.zig").FnId;
const SsaBuilder = @import("common.zig").SsaBuilder;
const DARWIN_SYS_MMAP = @import("common.zig").DARWIN_SYS_MMAP;
const DARWIN_SYS_MUNMAP = @import("common.zig").DARWIN_SYS_MUNMAP;
const DARWIN_SYS_EXIT = @import("common.zig").DARWIN_SYS_EXIT;
const PROT_RW = @import("common.zig").PROT_RW;
const MAP_PRIVATE_ANON = @import("common.zig").MAP_PRIVATE_ANON;
const emitWordCopy = @import("vector.zig").emitWordCopy;
const DARWIN_SYS_READ = @import("common.zig").DARWIN_SYS_READ;
const DARWIN_SYS_WRITE = @import("common.zig").DARWIN_SYS_WRITE;
const DARWIN_SYS_OPEN = @import("common.zig").DARWIN_SYS_OPEN;
const DARWIN_SYS_CLOSE = @import("common.zig").DARWIN_SYS_CLOSE;
const DARWIN_SYS_FCNTL = @import("common.zig").DARWIN_SYS_FCNTL;
const ValueId = @import("common.zig").ValueId;
const enter = @import("common.zig").enter;

/// Child layout: pid, three Option<fd> pairs, Option<wait status>.
pub fn emitWait(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_wait", &.{.ptr}, .u64);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const child = try b.param(0);
    const zero = try b.constU64(0);
    const cached = try b.createBlock();
    const check = try b.createBlock();
    const close = try b.createBlock();
    const wait = try b.createBlock();
    const ready = try b.createBlock();
    const failed = try b.createBlock();
    try b.branch(try b.load64(child, 56), cached, check);
    try enter(&b, cached);
    try b.ret(try b.load64(child, 64));
    try enter(&b, check);
    const pid = try b.load64(child, 0);
    const status = try b.stackAlloc(8, 8);
    try b.branch(try b.load64(child, 8), close, wait);
    try enter(&b, close);
    _ = try b.syscall(DARWIN_SYS_CLOSE, &.{try b.load64(child, 16)});
    try b.store64(child, zero, 8);
    try b.jump(wait);
    b.switchToBlock(wait);
    const rc = try b.syscall(7, &.{ pid, status, zero, zero });
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, rc, try b.sub(zero, try b.constU64(4))), wait, done);
    try b.sealBlock(wait);
    try enter(&b, done);
    try b.branch(try b.cmp(.cmp_lt, rc, zero), failed, ready);
    try enter(&b, failed);
    try b.ret(rc);
    try enter(&b, ready);
    const raw = try b.load32(status, 0);
    try b.store64(child, raw, 64);
    try b.store64(child, try b.constU64(1), 56);
    try b.ret(raw);
    return b.finish();
}

fn spawnCheck(b: *SsaBuilder, rc: ValueId, err: ValueId, failed: ssa.BlockId) !void {
    const next = try b.createBlock();
    const zero = try b.constU64(0);
    try b.store64(err, try b.sub(zero, rc), 0);
    try b.branch(try b.cmp(.cmp_lt, rc, zero), failed, next);
    try enter(b, next);
}

pub fn closeOwned(b: *SsaBuilder, slots: ValueId, offset: u32) !void {
    const fd = try b.load64(slots, offset);
    const close = try b.createBlock();
    const next = try b.createBlock();
    try b.branch(try b.cmp(.cmp_lt, fd, try b.constU64(0)), next, close);
    try enter(b, close);
    _ = try b.syscall(DARWIN_SYS_CLOSE, &.{fd});
    try b.store64(slots, try b.constU64(std.math.maxInt(u64)), offset);
    try b.jump(next);
    try enter(b, next);
}

// Share argv's mapping and cleanup paths. Reserve one pointer per possible
// entry plus a sentinel, then room for every set, including overwritten ones.
const SpawnEnv = struct {
    inherited: ValueId,
    ops: ValueId,
    size: ValueId,
    inherited_len: ValueId,
    vector_bytes: ValueId,
};

fn planSpawnEnv(b: *SsaBuilder, cmd: ValueId, argv_bytes: ValueId) !SpawnEnv {
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const empty = try b.stackAlloc(8, 8);
    try b.store64(empty, zero, 0);
    const inherited = try processEnvp(b, empty);
    const ops = try b.load64(cmd, 64);
    const scratch = try b.stackAlloc(24, 8);
    try b.store64(scratch, zero, 0);
    try b.store64(scratch, zero, 8);
    try b.store64(scratch, argv_bytes, 16);
    const custom = try b.createBlock();
    const scan = try b.createBlock();
    const step = try b.createBlock();
    const reserve_ptrs = try b.createBlock();
    const measure = try b.createBlock();
    const add = try b.createBlock();
    const finish = try b.createBlock();
    const invalid = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, ops, zero), done, custom);
    try enter(b, custom);
    const count = try b.load64(ops, 16);
    const entries = try b.load64(ops, 8);
    try b.branch(try b.cmp(.cmp_eq, try b.load64(ops, 0), zero), scan, reserve_ptrs);
    b.switchToBlock(scan);
    const n = try b.load64(scratch, 0);
    try b.branch(try b.cmp(.cmp_eq, try b.load64(try b.gep(inherited, n, 8), 0), zero), reserve_ptrs, step);
    try enter(b, step);
    try b.store64(scratch, try b.add(n, one), 0);
    try b.jump(scan);
    try b.sealBlock(scan);
    try enter(b, reserve_ptrs);
    const slots = try b.add(try b.add(try b.load64(scratch, 0), count), one);
    const vector_bytes = try b.shl(slots, try b.constU64(3));
    try b.store64(scratch, vector_bytes, 8);
    try b.store64(scratch, try b.add(argv_bytes, vector_bytes), 16);
    try b.writeVar(5, reserve_ptrs, zero);
    try b.jump(measure);
    b.switchToBlock(measure);
    const i = try b.readVar(5, measure);
    try b.branch(try b.cmp(.cmp_ult, i, count), add, finish);
    try enter(b, add);
    const op = try b.gep(entries, try b.mul(i, try b.constU64(40)), 1);
    const key = try b.load64(op, 8);
    const kl = try b.load64(op, 16);
    const vl = try b.load64(op, 32);
    const bad_key = try b.bitOr(try b.cmp(.cmp_eq, kl, zero), try b.cmp(.cmp_ult, try b.memchr(key, try b.constU64('='), kl), kl));
    const nul = try b.bitOr(try b.cmp(.cmp_ult, try b.memchr(key, zero, kl), kl), try b.cmp(.cmp_ult, try b.memchr(try b.load64(op, 24), zero, vl), vl));
    const bytes = try b.add(try b.add(kl, vl), try b.constU64(2));
    try b.store64(scratch, try b.add(try b.load64(scratch, 16), bytes), 16);
    try b.writeVar(5, add, try b.add(i, one));
    try b.branch(try b.bitOr(bad_key, nul), invalid, measure);
    try b.sealBlock(measure);
    try enter(b, invalid);
    try b.ret(try b.constU64(22));
    try enter(b, finish);
    try b.jump(done);
    try enter(b, done);
    return .{ .inherited = inherited, .ops = ops, .size = try b.load64(scratch, 16), .inherited_len = try b.load64(scratch, 0), .vector_bytes = try b.load64(scratch, 8) };
}

fn spawnEnv(b: *SsaBuilder, plan: SpawnEnv, vec: ValueId) !ValueId {
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const eq = try b.constU64('=');
    const custom = try b.createBlock();
    const loop = try b.createBlock();
    const inspect = try b.createBlock();
    const scan = try b.createBlock();
    const compare = try b.createBlock();
    const byte = try b.createBlock();
    const advance = try b.createBlock();
    const remove = try b.createBlock();
    const apply = try b.createBlock();
    const append = try b.createBlock();
    const next = try b.createBlock();
    const finish = try b.createBlock();
    const done = try b.createBlock();
    const plain = try b.cmp(.cmp_eq, plan.ops, zero);
    try b.branch(plain, done, custom);
    try enter(b, custom);
    const count = try b.load64(plan.ops, 16);
    const entries = try b.load64(plan.ops, 8);
    const state = try b.stackAlloc(32, 8);
    try b.store64(state, plan.inherited_len, 0);
    try b.store64(state, try b.gep(vec, plan.vector_bytes, 1), 8);
    try emitWordCopy(b, vec, plan.inherited, try b.shl(plan.inherited_len, try b.constU64(3)), 6);
    try b.writeVar(7, b.current_block, zero);
    try b.jump(loop);
    b.switchToBlock(loop);
    const i = try b.readVar(7, loop);
    const len = try b.load64(state, 0);
    try b.branch(try b.cmp(.cmp_ult, i, count), inspect, finish);
    try enter(b, inspect);
    const op = try b.gep(entries, try b.mul(i, try b.constU64(40)), 1);
    const key = try b.load64(op, 8);
    const kl = try b.load64(op, 16);
    try b.store64(state, zero, 16);
    try b.jump(scan);
    b.switchToBlock(scan);
    const j = try b.load64(state, 16);
    try b.branch(try b.cmp(.cmp_ult, j, len), compare, apply);
    try enter(b, compare);
    const slot = try b.gep(vec, j, 8);
    const item = try b.load64(slot, 0);
    try b.store64(state, zero, 24);
    try b.jump(byte);
    b.switchToBlock(byte);
    const k = try b.load64(state, 24);
    const ch = try b.load8(try b.gep(item, k, 1), 0);
    const separator = try b.createBlock();
    const match = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, k, kl), separator, match);
    try enter(b, separator);
    try b.branch(try b.cmp(.cmp_eq, ch, eq), remove, advance);
    try enter(b, match);
    try b.store64(state, try b.add(k, one), 24);
    try b.branch(try b.cmp(.cmp_eq, ch, try b.load8(try b.gep(key, k, 1), 0)), byte, advance);
    try b.sealBlock(byte);
    try enter(b, advance);
    try b.store64(state, try b.add(j, one), 16);
    try b.jump(scan);
    try b.sealBlock(scan);
    // Swap-remove the old binding before applying each operation in order.
    try enter(b, remove);
    const last = try b.sub(len, one);
    try b.store64(slot, try b.load64(try b.gep(vec, last, 8), 0), 0);
    try b.store64(state, last, 0);
    try b.jump(apply);
    try enter(b, apply);
    try b.branch(try b.cmp(.cmp_eq, try b.load64(op, 0), zero), append, next);
    try enter(b, append);
    const dst = try b.load64(state, 8);
    const pos = try b.load64(state, 0);
    try b.store64(try b.gep(vec, pos, 8), dst, 0);
    try b.store64(state, try b.add(pos, one), 0);
    try emitWordCopy(b, dst, key, kl, 8);
    const sep = try b.gep(dst, kl, 1);
    try b.store8(sep, eq, 0);
    const value = try b.gep(sep, one, 1);
    const vl = try b.load64(op, 32);
    try emitWordCopy(b, value, try b.load64(op, 24), vl, 9);
    const end = try b.gep(value, vl, 1);
    try b.store8(end, zero, 0);
    try b.store64(state, try b.gep(end, one, 1), 8);
    try b.jump(next);
    try enter(b, next);
    try b.writeVar(7, next, try b.add(i, one));
    try b.jump(loop);
    try b.sealBlock(loop);
    try enter(b, finish);
    try b.store64(try b.gep(vec, len, 8), zero, 0);
    try b.jump(done);
    try enter(b, done);
    return b.select(.ptr, plain, plan.inherited, vec);
}

/// The spawn copy contains argv, three fd selectors and an optional
/// NUL-terminated working directory (pointer and byte length).
/// The fourth pipe reports child setup errors and closes on successful exec.
pub fn emitSpawn(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_spawn", &.{ .ptr, .ptr }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    try enter(&b, entry);
    const cmd = try b.param(0);
    const child = try b.param(1);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const none = try b.constU64(std.math.maxInt(u64));
    const args = try b.load64(cmd, 0);
    const len = try b.load64(cmd, 8);
    const argv_bytes = try b.shl(try b.add(len, one), try b.constU64(3));
    const plan = try planSpawnEnv(&b, cmd, argv_bytes);
    const size = plan.size;
    const argv = try b.syscall(DARWIN_SYS_MMAP, &.{ zero, size, try b.constU64(PROT_RW), try b.constU64(MAP_PRIVATE_ANON), none, zero });
    const oom = try b.createBlock();
    const init = try b.createBlock();
    try b.branch(try b.cmp(.cmp_lt, argv, zero), oom, init);
    try enter(&b, oom);
    try b.ret(try b.sub(zero, argv));
    try enter(&b, init);
    const slots = try b.stackAlloc(64, 8);
    const err = try b.stackAlloc(8, 8);
    inline for (0..8) |n| try b.store64(slots, none, n * 8);
    try b.store64(err, try b.constU64(22), 0);
    const failed = try b.createBlock();
    const loop = try b.createBlock();
    const body = try b.createBlock();
    const setup = try b.createBlock();
    const advance = try b.createBlock();
    try b.writeVar(0, init, zero);
    try b.branch(try b.cmp(.cmp_eq, len, zero), failed, loop);
    b.switchToBlock(loop);
    const i = try b.readVar(0, loop);
    const dst = try b.gep(argv, i, 8);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, setup);
    try enter(&b, body);
    const s = try b.gep(args, try b.mul(i, try b.constU64(24)), 1);
    const ptr = try b.load64(s, 0);
    const count = try b.load64(s, 8);
    try b.store64(dst, ptr, 0);
    try b.branch(try b.cmp(.cmp_ult, try b.memchr(ptr, zero, count), count), failed, advance);
    try enter(&b, advance);
    try b.writeVar(0, advance, try b.add(i, one));
    try b.jump(loop);
    try b.sealBlock(loop);
    try enter(&b, setup);
    try b.store64(dst, zero, 0);
    const cwd = try b.load64(cmd, 48);
    const validate_dir = try b.createBlock();
    const setup_io = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, cwd, zero), setup_io, validate_dir);
    try enter(&b, validate_dir);
    const cwd_len = try b.load64(cmd, 56);
    try b.branch(try b.cmp(.cmp_ult, try b.memchr(cwd, zero, cwd_len), cwd_len), failed, setup_io);
    try enter(&b, setup_io);
    const dev = try b.stackAlloc(16, 8);
    try b.store64(dev, try b.constU64(0x6c756e2f7665642f), 0);
    try b.store64(dev, try b.constU64('l'), 8);
    const env = try spawnEnv(&b, plan, try b.gep(argv, argv_bytes, 1));
    inline for (0..4) |n| {
        const next = try b.createBlock();
        if (n < 3) {
            const spec = try b.load64(cmd, 24 + n * 8);
            const pipe = try b.createBlock();
            const other = try b.createBlock();
            try b.branch(try b.cmp(.cmp_eq, spec, try b.sub(none, one)), pipe, other);
            try enter(&b, other);
            const null_dev = try b.createBlock();
            try b.branch(try b.cmp(.cmp_eq, spec, try b.sub(none, try b.constU64(2))), null_dev, next);
            try enter(&b, null_dev);
            const fd = try b.syscall(DARWIN_SYS_OPEN, &.{ dev, try b.constU64(2), zero });
            try spawnCheck(&b, fd, err, failed);
            try b.store64(slots, fd, n * 16);
            try b.jump(next);
            try enter(&b, pipe);
        }
        const pair = try b.syscall(42, &.{});
        try spawnCheck(&b, pair, err, failed);
        try b.store64(slots, try b.bitAnd(pair, try b.constU64(0xffffffff)), n * 16 + (if (n == 0) 0 else 8));
        try b.store64(slots, try b.lsr(pair, try b.constU64(32)), n * 16 + (if (n == 0) 8 else 0));
        try b.jump(next);
        try enter(&b, next);
    }
    // Never let a new pipe occupy a redirection target. Record ownership
    // before each fallible operation so the failure path closes every end.
    const first_free = try b.constU64(3);
    inline for (0..8) |n| {
        const fd = try b.load64(slots, n * 8);
        const move = try b.createBlock();
        const protect = try b.createBlock();
        const next = try b.createBlock();
        const check = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, fd, none), next, check);
        try enter(&b, check);
        try b.branch(try b.cmp(.cmp_ult, fd, first_free), move, protect);
        try enter(&b, move);
        const dup = try b.syscall(DARWIN_SYS_FCNTL, &.{ fd, zero, first_free }); // F_DUPFD
        try spawnCheck(&b, dup, err, failed);
        try b.store64(slots, dup, n * 8);
        _ = try b.syscall(DARWIN_SYS_CLOSE, &.{fd});
        try b.jump(protect);
        try enter(&b, protect);
        const owned = try b.load64(slots, n * 8);
        try spawnCheck(&b, try b.syscall(DARWIN_SYS_FCNTL, &.{ owned, try b.constU64(2), one }), err, failed);
        try b.jump(next);
        try enter(&b, next);
    }
    const report = try b.load64(slots, 48);
    const pid = try b.syscall(2, &.{});
    try spawnCheck(&b, pid, err, failed);
    const exec = try b.createBlock();
    const parent = try b.createBlock();
    const rejected = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, pid, zero), exec, parent);
    try enter(&b, exec);
    const change_dir = try b.createBlock();
    const redirect_io = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, cwd, zero), redirect_io, change_dir);
    try enter(&b, change_dir);
    try spawnCheck(&b, try b.syscall(12, &.{cwd}), err, rejected); // chdir
    try b.jump(redirect_io);
    try enter(&b, redirect_io);
    inline for (0..3) |n| {
        const owned = try b.load64(slots, n * 16);
        const spec = try b.load64(cmd, 24 + n * 8);
        const fd = try b.select(.u64, try b.cmp(.cmp_eq, owned, none), spec, owned);
        const next = try b.createBlock();
        const redirect = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, fd, none), next, redirect);
        try enter(&b, redirect);
        try spawnCheck(&b, try b.syscall(90, &.{ fd, try b.constU64(n) }), err, rejected);
        try b.jump(next);
        try enter(&b, next);
    }
    inline for (0..6) |n| try closeOwned(&b, slots, n * 8);
    try closeOwned(&b, slots, 56);
    const program = try b.load64(argv, 0);
    const plen = try b.load64(args, 8);
    const direct = try b.createBlock();
    const lookup = try b.createBlock();
    const slash = try b.memchr(program, try b.constU64('/'), plen);
    try b.branch(try b.cmp(.cmp_ult, slash, plen), direct, lookup);
    try enter(&b, lookup);
    try execSearch(&b, program, plen, argv, env, err, rejected);
    try enter(&b, direct);
    const rc = try b.syscall(59, &.{ program, argv, env });
    try b.store64(err, try b.sub(zero, rc), 0);
    try b.jump(rejected);
    try enter(&b, rejected);
    _ = try b.syscall(DARWIN_SYS_WRITE, &.{ report, err, try b.constU64(8) });
    _ = try b.syscall(DARWIN_SYS_EXIT, &.{try b.constU64(127)});
    try b.ret(one);
    try enter(&b, parent);
    inline for (0..4) |n| try closeOwned(&b, slots, n * 16);
    const read = try b.createBlock();
    try b.jump(read);
    b.switchToBlock(read);
    const got = try b.syscall(DARWIN_SYS_READ, &.{ try b.load64(slots, 56), err, try b.constU64(8) });
    const check = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, got, try b.sub(zero, try b.constU64(4))), read, check);
    try b.sealBlock(read);
    try enter(&b, check);
    try closeOwned(&b, slots, 56);
    const success = try b.createBlock();
    const reap = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, got, zero), success, reap);
    try enter(&b, reap);
    try b.store64(err, try b.select(.u64, try b.cmp(.cmp_lt, got, zero), try b.sub(zero, got), try b.load64(err, 0)), 0);
    const wait = try b.createBlock();
    try b.jump(wait);
    b.switchToBlock(wait);
    const waited = try b.syscall(7, &.{ pid, zero, zero, zero });
    try b.branch(try b.cmp(.cmp_eq, waited, try b.sub(zero, try b.constU64(4))), wait, failed);
    try b.sealBlock(wait);
    try enter(&b, success);
    try b.store64(child, pid, 0);
    inline for (0..3) |n| {
        const fd = try b.load64(slots, n * 16 + 8);
        try b.store64(child, try b.cmp(.cmp_ne, fd, none), n * 16 + 8);
        try b.store64(child, fd, n * 16 + 16);
    }
    try b.store64(child, zero, 56);
    try b.store64(child, zero, 64);
    _ = try b.syscall(DARWIN_SYS_MUNMAP, &.{ argv, size });
    try b.ret(zero);
    try enter(&b, failed);
    inline for (0..8) |n| try closeOwned(&b, slots, n * 8);
    _ = try b.syscall(DARWIN_SYS_MUNMAP, &.{ argv, size });
    try b.ret(try b.load64(err, 0));
    return b.finish();
}

/// execvp-style search. A successful execve never returns. Only missing
/// components and permission failures permit trying another directory.
fn execSearch(b: *SsaBuilder, program: ValueId, plen: ValueId, argv: ValueId, env: ValueId, err: ValueId, rejected: ssa.BlockId) !void {
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const enoent = try b.constU64(2);
    const eacces = try b.constU64(13);
    const slash = try b.constU64('/');
    const candidate = try b.stackAlloc(1024, 8);
    const cursor = try b.stackAlloc(8, 8);
    const length = try b.stackAlloc(8, 8);
    const fallback = try b.stackAlloc(24, 8);
    inline for ("/usr/bin:/bin\x00", 0..) |c, j| try b.store8(fallback, try b.constU64(c), j);
    const scan = try b.createBlock();
    const inspect = try b.createBlock();
    const defaults = try b.createBlock();
    const start = try b.createBlock();
    try b.store64(cursor, env, 0);
    try b.jump(scan);
    b.switchToBlock(scan);
    const slot = try b.load64(cursor, 0);
    const item = try b.load64(slot, 0);
    try b.branch(try b.cmp(.cmp_eq, item, zero), defaults, inspect);
    try enter(b, inspect);
    try b.store64(cursor, try b.gep(slot, one, 8), 0);
    inline for ("PATH=", 0..) |c, j| {
        const more = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, try b.load8(item, j), try b.constU64(c)), more, scan);
        try enter(b, more);
    }
    try b.sealBlock(scan);
    try b.store64(cursor, try b.gep(item, try b.constU64(5), 1), 0);
    try b.jump(start);
    try enter(b, defaults);
    try b.store64(cursor, fallback, 0);
    try b.jump(start);
    try enter(b, start);
    try b.store64(err, enoent, 0);
    const reset = try b.createBlock();
    const dir = try b.createBlock();
    const append = try b.createBlock();
    const end = try b.createBlock();
    const copy = try b.createBlock();
    const run = try b.createBlock();
    const again = try b.createBlock();
    const fatal = try b.createBlock();
    try b.jump(reset);
    b.switchToBlock(reset);
    try b.store64(length, zero, 0);
    try b.jump(dir);
    b.switchToBlock(dir);
    const src = try b.load64(cursor, 0);
    const n = try b.load64(length, 0);
    const ch = try b.load8(src, 0);
    const last = try b.cmp(.cmp_eq, ch, zero);
    try b.store64(cursor, try b.gep(src, one, 1), 0);
    try b.branch(try b.bitOr(last, try b.cmp(.cmp_eq, ch, try b.constU64(':'))), end, append);
    try enter(b, append);
    const bounded = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ult, n, try b.constU64(1023)), bounded, dir);
    try enter(b, bounded);
    try b.store8(try b.gep(candidate, n, 1), ch, 0);
    try b.store64(length, try b.add(n, one), 0);
    try b.jump(dir);
    try b.sealBlock(dir);
    try enter(b, end);
    try b.store8(try b.gep(candidate, n, 1), slash, 0);
    const prefix = try b.select(.u64, try b.cmp(.cmp_eq, n, zero), zero, try b.add(n, one));
    try b.store64(length, zero, 0);
    try b.branch(try b.cmp(.cmp_ult, plen, try b.sub(try b.constU64(1024), prefix)), copy, again);
    b.switchToBlock(copy);
    const j = try b.load64(length, 0);
    try b.store8(try b.gep(candidate, try b.add(prefix, j), 1), try b.load8(try b.gep(program, j, 1), 0), 0);
    try b.store64(length, try b.add(j, one), 0);
    try b.branch(try b.cmp(.cmp_eq, j, plen), run, copy);
    try b.sealBlock(copy);
    try enter(b, run);
    const errno = try b.sub(zero, try b.syscall(59, &.{ candidate, argv, env }));
    const denied = try b.cmp(.cmp_eq, errno, eacces);
    try b.store64(err, try b.select(.u64, denied, eacces, try b.load64(err, 0)), 0);
    const missing = try b.bitOr(try b.cmp(.cmp_eq, errno, enoent), try b.cmp(.cmp_eq, errno, try b.constU64(20)));
    try b.branch(try b.bitOr(denied, missing), again, fatal);
    try enter(b, fatal);
    try b.store64(err, errno, 0);
    try b.jump(rejected);
    try enter(b, again);
    try b.branch(last, rejected, reset);
    try b.sealBlock(reset);
}

/// argv[argc] is the sentinel preceding envp. Embedded callers without
/// argv supply a zero word that doubles as the empty vector.
fn processEnvp(b: *SsaBuilder, empty: ValueId) !ValueId {
    const globals = try b.globalAddr(0);
    const base = try b.load64(globals, 8);
    const start = try b.add(try b.load64(globals, 0), try b.constU64(1));
    return b.select(.u64, try b.cmp(.cmp_eq, base, try b.constU64(0)), empty, try b.gep(base, start, 8));
}

/// Copy the first exact key match into an initially empty owned buffer.
pub fn emitEnvVar(gpa: Allocator, extend: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_env_var", &.{ .ptr, .ptr, .u64 }, .u64);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const out = try b.param(0);
    const key = try b.param(1);
    const len = try b.param(2);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const eq = try b.constU64('=');
    const cursor = try b.stackAlloc(8, 8);
    const offset = try b.stackAlloc(8, 8);
    const scan = try b.createBlock();
    const inspect = try b.createBlock();
    const check = try b.createBlock();
    const compare = try b.createBlock();
    const advance = try b.createBlock();
    const found = try b.createBlock();
    const count = try b.createBlock();
    const step = try b.createBlock();
    const copy = try b.createBlock();
    const missing = try b.createBlock();
    try b.store64(cursor, try processEnvp(&b, out), 0);
    try b.branch(try b.cmp(.cmp_eq, len, zero), missing, scan);
    b.switchToBlock(scan);
    const slot = try b.load64(cursor, 0);
    const item = try b.load64(slot, 0);
    try b.branch(try b.cmp(.cmp_eq, item, zero), missing, inspect);
    try enter(&b, inspect);
    try b.store64(cursor, try b.gep(slot, one, 8), 0);
    try b.store64(offset, zero, 0);
    try b.jump(check);
    b.switchToBlock(check);
    const i = try b.load64(offset, 0);
    const byte = try b.load8(try b.gep(item, i, 1), 0);
    const separator = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, byte, eq), separator, compare);
    try enter(&b, separator);
    try b.branch(try b.cmp(.cmp_eq, i, len), found, scan);
    try enter(&b, compare);
    const match = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, byte, zero), scan, match);
    try enter(&b, match);
    try b.branch(try b.cmp(.cmp_ult, i, len), advance, scan);
    try enter(&b, advance);
    try b.store64(offset, try b.add(i, one), 0);
    try b.branch(try b.cmp(.cmp_eq, byte, try b.load8(try b.gep(key, i, 1), 0)), check, scan);
    try b.sealBlock(check);
    try b.sealBlock(scan);
    try enter(&b, missing);
    try b.ret(zero);
    try enter(&b, found);
    const value = try b.gep(item, try b.add(len, one), 1);
    try b.store64(offset, zero, 0);
    try b.jump(count);
    b.switchToBlock(count);
    const n = try b.load64(offset, 0);
    try b.branch(try b.cmp(.cmp_eq, try b.load8(try b.gep(value, n, 1), 0), zero), copy, step);
    try enter(&b, step);
    try b.store64(offset, try b.add(n, one), 0);
    try b.jump(count);
    try b.sealBlock(count);
    try enter(&b, copy);
    _ = try b.call(extend, .void, &.{ out, value, n });
    try b.ret(one);
    return b.finish();
}
