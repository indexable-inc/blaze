//! Immutable little-endian BZG1 files. Keep the mapping alive through JIT deinit.
//! Single editor, concurrent callSlot readers. Arithmetic wraps and comparisons are unsigned.
const std = @import("std");
const builtin = @import("builtin");
const Allocator = std.mem.Allocator;
const bytes = std.mem.sliceAsBytes;
const Blake = std.crypto.hash.Blake3;
const Time = std.Io.Clock.Timestamp;
const Mapping = []align(std.heap.page_size_min) u8;
pub const ValId = [32]u8;
pub const CompactInst = extern struct { op: u8, flags: u8 = 0, dst: u16 = 0, src1: u16 = 0, src2: u16 = 0 };
pub const FatInst = extern struct { op: u64, ty: usize, span: u64, parent: usize, lhs: usize, rhs: usize, users: usize, metadata: usize };
pub const insts_per_cache_line = 128 / @sizeOf(CompactInst);
/// arg.src1 selects x0..x3. select_cond.flags names the condition vreg.
pub const Op = enum(u8) { arg, const_i16, const_u64, add, add_imm, sub, mul, and_op, or_op, xor_op, shl, shr, cmp_lt, cmp_eq, select_cond, ret };
pub const BzgHeader = extern struct {
    magic: [4]u8 = "BZG1".*,
    version: u32 = 1,
    fn_count: u32,
    total_insts: u32,
    total_aux: u32,
    reserved: u32 = 0,
    total_bytes: u64,
    root_val_id: ValId,
};
pub const FnEntry = extern struct {
    val_id: ValId = undefined,
    inst_off: u32,
    inst_len: u32,
    aux_off: u32,
    aux_len: u32,
    param_count: u16,
    vreg_count: u16,
    flags: u32 = 0,
    reserved: u64 = 0,
};
comptime {
    std.debug.assert(@sizeOf(CompactInst) == 8 and @sizeOf(FatInst) == 64);
    std.debug.assert(@sizeOf(BzgHeader) == 64 and @sizeOf(FnEntry) == 64);
}
pub const FnView = struct { entry: FnEntry, insts: []const CompactInst, aux_u64: []const u64 };

fn hash(parts: []const []const u8) ValId {
    var h = Blake.init(.{});
    for (parts) |part| h.update(part);
    var id: ValId = undefined;
    h.final(&id);
    return id;
}
fn digest(e: FnEntry, inst: []const CompactInst, aux: []const u64) ValId {
    var canonical = e;
    canonical.inst_off = 0;
    canonical.aux_off = 0;
    return hash(&.{ std.mem.asBytes(&canonical)[32..], bytes(inst), bytes(aux) });
}
fn root(data: []const u8) ValId {
    return hash(&.{ data[0..32], data[64..] });
}
fn same(a: ValId, b: ValId) bool {
    return std.mem.eql(u8, &a, &b);
}
pub const GraphBuilder = struct {
    a: Allocator,
    entries: std.ArrayListUnmanaged(FnEntry) = .empty,
    insts: std.ArrayListUnmanaged(CompactInst) = .empty,
    aux: std.ArrayListUnmanaged(u64) = .empty,

    pub fn init(a: Allocator) GraphBuilder {
        return .{ .a = a };
    }
    pub fn deinit(s: *GraphBuilder) void {
        s.entries.deinit(s.a);
        s.insts.deinit(s.a);
        s.aux.deinit(s.a);
    }
    pub fn addFunction(s: *GraphBuilder, inst: []const CompactInst, aux: []const u64, params: u16, regs: u16) !ValId {
        const max = std.math.maxInt(u32);
        if (inst.len > max - s.insts.items.len or aux.len > max - s.aux.items.len or s.entries.items.len == max) return error.Limit;
        var e = FnEntry{ .inst_off = @intCast(s.insts.items.len), .inst_len = @intCast(inst.len), .aux_off = @intCast(s.aux.items.len), .aux_len = @intCast(aux.len), .param_count = params, .vreg_count = regs };
        e.val_id = digest(e, inst, aux);
        try s.insts.ensureUnusedCapacity(s.a, inst.len);
        try s.aux.ensureUnusedCapacity(s.a, aux.len);
        try s.entries.append(s.a, e);
        s.insts.appendSliceAssumeCapacity(inst);
        s.aux.appendSliceAssumeCapacity(aux);
        return e.val_id;
    }
    pub fn serialize(s: GraphBuilder) ![]u8 {
        const data = try s.a.alloc(u8, 64 + s.entries.items.len * 64 + (s.insts.items.len + s.aux.items.len) * 8);
        var header = BzgHeader{ .fn_count = @intCast(s.entries.items.len), .total_insts = @intCast(s.insts.items.len), .total_aux = @intCast(s.aux.items.len), .total_bytes = data.len, .root_val_id = undefined };
        var off: usize = 0;
        for ([_][]const u8{ std.mem.asBytes(&header), bytes(s.entries.items), bytes(s.insts.items), bytes(s.aux.items) }) |part| {
            @memcpy(data[off..][0..part.len], part);
            off += part.len;
        }
        @memcpy(data[32..64], &root(data));
        return data;
    }
    pub fn write(s: GraphBuilder, path: [*:0]const u8) !void {
        if (builtin.os.tag == .windows) return error.Unsupported;
        const data = try s.serialize();
        defer s.a.free(data);
        const fd = std.c.open(path, .{ .ACCMODE = .WRONLY, .CREAT = true, .TRUNC = true, .NOFOLLOW = true }, @as(c_uint, 0o600));
        if (fd < 0) return error.OpenFailed;
        {
            errdefer _ = std.c.close(fd);
            var rest: []const u8 = data;
            while (rest.len != 0) {
                const written = std.c.write(fd, rest.ptr, @min(rest.len, 1 << 30));
                if (written < 0 and std.c.errno(written) == .INTR) continue;
                if (written <= 0) return error.WriteFailed;
                rest = rest[@intCast(written)..];
            }
        }
        if (std.c.close(fd) != 0) return error.CloseFailed;
    }
};
pub const MappedGraphStore = struct {
    mapping: Mapping,
    header: *const BzgHeader,
    entries: []const FnEntry,
    insts: []const CompactInst,
    aux_u64: []const u64,

    pub fn open(path: [*:0]const u8) !MappedGraphStore {
        if (builtin.os.tag == .windows) return error.Unsupported;
        const fd = std.c.open(path, .{ .ACCMODE = .RDONLY });
        if (fd < 0) return error.OpenFailed;
        defer _ = std.c.close(fd);
        const len = try @import("platform.zig").mappingSize(fd);
        if (len < 64) return error.InvalidGraph;
        const m = try std.posix.mmap(null, @intCast(len), .{ .READ = true }, .{ .TYPE = .PRIVATE }, fd, 0);
        errdefer std.posix.munmap(m);
        const h: *const BzgHeader = @ptrCast(m.ptr);
        const i = 64 + @as(usize, h.fn_count) * 64;
        const j = i + @as(usize, h.total_insts) * 8;
        if (!std.mem.eql(u8, &h.magic, "BZG1") or h.version != 1 or h.reserved != 0 or h.total_bytes != m.len or j + @as(usize, h.total_aux) * 8 != m.len) return error.InvalidGraph;
        return .{ .mapping = m, .header = h, .entries = std.mem.bytesAsSlice(FnEntry, @as([]align(8) u8, @alignCast(m[64..i]))), .insts = std.mem.bytesAsSlice(CompactInst, @as([]align(8) u8, @alignCast(m[i..j]))), .aux_u64 = std.mem.bytesAsSlice(u64, @as([]align(8) u8, @alignCast(m[j..]))) };
    }
    pub fn deinit(s: MappedGraphStore) void {
        if (builtin.os.tag == .windows) unreachable; // No POSIX mapping can be opened here.
        std.posix.munmap(s.mapping);
    }
    fn view(s: MappedGraphStore, e: FnEntry) ?FnView {
        const i = @as(usize, e.inst_off) + e.inst_len;
        const j = @as(usize, e.aux_off) + e.aux_len;
        if (i > s.insts.len or j > s.aux_u64.len) return null;
        const inst = s.insts[e.inst_off..i];
        const aux = s.aux_u64[e.aux_off..j];
        if (!same(e.val_id, digest(e, inst, aux))) return null;
        return .{ .entry = e, .insts = inst, .aux_u64 = aux };
    }
    pub fn lookupByValId(s: MappedGraphStore, id: ValId) ?FnView {
        for (s.entries) |e| if (same(e.val_id, id)) return s.view(e);
        return null;
    }
    pub fn verify(s: MappedGraphStore) !void {
        if (!same(root(s.mapping), s.header.root_val_id)) return error.InvalidGraph;
        var i: usize = 0;
        var j: usize = 0;
        for (s.entries) |e| {
            if (e.inst_off != i or e.aux_off != j or s.view(e) == null) return error.InvalidGraph;
            i += e.inst_len;
            j += e.aux_len;
        }
        if (i != s.insts.len or j != s.aux_u64.len) return error.InvalidGraph;
    }
};

const Fact = struct { value: ?u64 = null, alias: ?u16 = null, cond: u16 = 0 };
fn source(facts: []Fact, v: u16) !u16 {
    if (v >= facts.len) return error.InvalidGraph;
    return facts[v].alias orelse error.InvalidGraph;
}
fn binary(op: Op) bool {
    return @backingInt(op) >= @backingInt(Op.add) and op != .add_imm and op != .ret;
}
fn fold(op: Op, a: u64, b: u64) u64 {
    return switch (op) {
        .add, .add_imm => a +% b,
        .sub => a -% b,
        .mul => a *% b,
        .and_op => a & b,
        .or_op => a | b,
        .xor_op => a ^ b,
        .shl => a << @truncate(b),
        .shr => a >> @truncate(b),
        .cmp_lt => @intFromBool(a < b),
        .cmp_eq => @intFromBool(a == b),
        else => unreachable,
    };
}
const slot_size = 16384;
const Code = struct {
    words: []u32,
    n: usize = 0,
    count: usize = 0,
    fn emit(c: *Code, w: u32) !void {
        if (c.n == c.words.len) return error.CodeLimit;
        c.words[c.n] = w;
        c.n += 1;
    }
    fn imm(c: *Code, d: u32, x: u64) !void {
        const inv = @popCount(x) > 32;
        const y = if (inv) ~x else x;
        try c.emit((if (inv) @as(u32, 0x92800000) else 0xd2800000) | (@as(u32, @truncate(y & 65535)) << 5) | d);
        for (1..4) |i| {
            const part: u32 = @truncate(x >> @intCast(i * 16) & 65535);
            if (part != (if (inv) @as(u32, 65535) else 0)) try c.emit(0xf2800000 | (@as(u32, @intCast(i)) << 21) | (part << 5) | d);
        }
    }
    fn spill(v: u32) u32 {
        return ((v - 11) << 10) | 31 << 5;
    }
    fn load(c: *Code, v: u32, tmp: u32) !u32 {
        if (v < 11) return v + 4;
        try c.emit(0xf9400000 | spill(v) | tmp);
        return tmp;
    }
    fn lower(c: *Code, t: CompactInst, op: Op, fact: Fact) !void {
        const d: u32 = if (t.dst < 11) t.dst + 4 else 17;
        if (fact.value) |x| {
            try c.imm(d, x);
        } else if (op == .arg) {
            try c.emit(0xaa0003e0 | (@as(u32, t.src1) << 16) | d);
        } else {
            const a = try c.load(t.src1, 15);
            const b = if (op == .add_imm) blk: {
                try c.imm(16, t.src2);
                break :blk @as(u32, 16);
            } else try c.load(t.src2, 16);
            const pair = (b << 16) | (a << 5);
            switch (op) {
                .cmp_lt, .cmp_eq => {
                    try c.emit(0xeb00001f | pair);
                    try c.emit((if (op == .cmp_lt) @as(u32, 0x9a9f27e0) else 0x9a9f17e0) | d);
                },
                .select_cond => {
                    const cond = try c.load(fact.cond, 17);
                    try c.emit(0xf100001f | (cond << 5));
                    try c.emit(0x9a801000 | pair | d);
                },
                else => {
                    const base: u32 = switch (op) {
                        .add, .add_imm => 0x8b000000,
                        .sub => 0xcb000000,
                        .mul => 0x9b007c00,
                        .and_op => 0x8a000000,
                        .or_op => 0xaa000000,
                        .xor_op => 0xca000000,
                        .shl => 0x9ac02000,
                        .shr => 0x9ac02400,
                        else => unreachable,
                    };
                    try c.emit(base | pair | d);
                },
            }
        }
        if (t.dst >= 11) try c.emit(0xf9000000 | spill(t.dst) | d);
    }
};
fn compile(a: Allocator, e: FnEntry, raw: []const CompactInst, aux: []const u64) !Code {
    if (e.param_count > 4 or raw.len == 0 or e.vreg_count > 521) return error.InvalidGraph;
    const inst = try a.dupe(CompactInst, raw);
    const facts = try a.alloc(Fact, e.vreg_count);
    @memset(facts, .{});
    for (inst, 0..) |*t, i| {
        if (t.op > @backingInt(Op.ret)) return error.InvalidGraph;
        const op: Op = @fromBackingInt(t.op);
        if ((op == .ret) != (i == inst.len - 1)) return error.InvalidGraph;
        if (op == .ret) {
            t.src1 = try source(facts, t.src1);
            break;
        }
        if (t.dst >= facts.len or facts[t.dst].alias != null) return error.InvalidGraph;
        var f = Fact{ .alias = t.dst };
        switch (op) {
            .arg => if (t.src1 >= e.param_count) return error.InvalidGraph,
            .const_i16 => f.value = @bitCast(@as(i64, @as(i16, @bitCast(t.src1)))),
            .const_u64 => f.value = if (t.src1 < aux.len) aux[t.src1] else return error.InvalidGraph,
            .select_cond => {
                t.src1 = try source(facts, t.src1);
                t.src2 = try source(facts, t.src2);
                f.cond = try source(facts, t.flags);
            },
            else => {
                t.src1 = try source(facts, t.src1);
                if (binary(op)) t.src2 = try source(facts, t.src2);
                const x = facts[t.src1].value;
                const y: ?u64 = if (binary(op)) facts[t.src2].value else t.src2;
                if (x != null and y != null) {
                    f.value = fold(op, x.?, y.?);
                } else if (op == .mul and (x == 0 or y == 0)) {
                    f.value = 0;
                } else if (op == .mul or op == .add or op == .add_imm or op == .xor_op) {
                    const neutral: u64 = @intFromBool(op == .mul);
                    if (y == neutral) f = facts[t.src1] else if (x == neutral and binary(op)) f = facts[t.src2];
                }
            },
        }
        facts[t.dst] = f;
    }
    var live = std.StaticBitSet(521).empty;
    const last = inst.len - 1;
    const result = inst[last].src1;
    live.set(result);
    var i = last;
    while (i > 0) {
        i -= 1;
        const t = inst[i];
        if (!live.isSet(t.dst) or facts[t.dst].value != null) continue;
        const op: Op = @fromBackingInt(t.op);
        if (op != .arg) live.set(t.src1);
        if (binary(op)) live.set(t.src2);
        if (op == .select_cond) live.set(try source(facts, t.flags));
    }
    var c = Code{ .words = try a.alloc(u32, slot_size / 4), .count = 1 };
    const frame: u32 = std.mem.alignForward(u32, @as(u32, e.vreg_count) -| 11, 2) * 8;
    if (frame != 0) try c.emit(0xd10003ff | (frame << 10));
    for (inst[0..last]) |t| {
        if (!live.isSet(t.dst)) continue;
        c.count += 1;
        try c.lower(t, @fromBackingInt(t.op), facts[t.dst]);
    }
    const ret = try c.load(result, 15);
    try c.emit(0xaa0003e0 | (ret << 16));
    if (frame != 0) try c.emit(0x910003ff | (frame << 10));
    try c.emit(0xd65f03c0);
    return c;
}

extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;
const Atomic = std.atomic.Value(usize);
const Stats = struct { result: u64 = 0, opt_insts: usize, code_bytes: usize, edit_to_exec_ns: u64 = 0, jit_swap_ns: u64 = 0 };
pub const LiveSsaJit = struct {
    a: Allocator,
    entries: []FnEntry,
    insts: []CompactInst,
    aux: []u64,
    slab: []align(128) u8,
    arena: Mapping,
    slots: []Atomic,
    readers: Atomic = .init(0),

    pub fn init(a: Allocator, store: MappedGraphStore) !LiveSsaJit {
        if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos) return error.Unsupported;
        try store.verify();
        if (store.entries.len == 0) return error.InvalidGraph;
        const entries = try a.dupe(FnEntry, store.entries);
        errdefer a.free(entries);
        const insts = try a.dupe(CompactInst, store.insts);
        errdefer a.free(insts);
        const aux = try a.dupe(u64, store.aux_u64);
        errdefer a.free(aux);
        const slab = try a.alignedAlloc(u8, .fromByteUnits(128), 128 * 1024);
        errdefer a.free(slab);
        const slots = try a.alloc(Atomic, entries.len);
        errdefer a.free(slots);
        const arena = try std.posix.mmap(null, slots.len * 2 * slot_size, .{ .READ = true, .WRITE = true, .EXEC = true }, .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .JIT = true }, -1, 0);
        errdefer std.posix.munmap(arena);
        var s = LiveSsaJit{ .a = a, .entries = entries, .insts = insts, .aux = aux, .slab = slab, .arena = arena, .slots = slots };
        for (entries, 0..) |e, i| {
            slots[i] = .init(0);
            var f = std.heap.FixedBufferAllocator.init(slab);
            const c = try compile(f.allocator(), e, s.body(e), s.cold(e));
            s.swap(i, c);
        }
        return s;
    }
    pub fn deinit(s: *LiveSsaJit) void {
        std.posix.munmap(s.arena);
        s.a.free(s.slots);
        s.a.free(s.slab);
        s.a.free(s.aux);
        s.a.free(s.insts);
        s.a.free(s.entries);
    }
    fn body(s: *LiveSsaJit, e: FnEntry) []CompactInst {
        return s.insts[e.inst_off..][0..e.inst_len];
    }
    fn cold(s: *LiveSsaJit, e: FnEntry) []u64 {
        return s.aux[e.aux_off..][0..e.aux_len];
    }
    pub fn valId(s: *LiveSsaJit, i: usize) ValId {
        return s.entries[i].val_id;
    }
    fn swap(s: *LiveSsaJit, i: usize, c: Code) void {
        const base = s.arena.ptr + i * 2 * slot_size;
        const dest = if (s.slots[i].load(.acquire) == @intFromPtr(base)) base + slot_size else base;
        const data = bytes(c.words[0..c.n]);
        pthread_jit_write_protect_np(0);
        @memcpy(dest[0..data.len], data);
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(dest, data.len);
        s.slots[i].store(@intFromPtr(dest), .release);
        // Drain prior readers before the next edit can recycle their slot.
        while (s.readers.load(.seq_cst) != 0) std.atomic.spinLoopHint();
    }
    pub fn callSlot(s: *LiveSsaJit, i: usize, a0: u64, a1: u64, a2: u64, a3: u64) u64 {
        _ = s.readers.fetchAdd(1, .seq_cst);
        defer _ = s.readers.fetchSub(1, .seq_cst);
        const fun: *const fn (u64, u64, u64, u64) callconv(.c) u64 = @ptrFromInt(s.slots[i].load(.acquire));
        return fun(a0, a1, a2, a3);
    }
    fn index(s: *LiveSsaJit, id: ValId) !usize {
        for (s.entries, 0..) |e, i| if (same(e.val_id, id)) return i;
        return error.UnknownValId;
    }
    fn edit(s: *LiveSsaJit, io: ?std.Io, i: usize, idx: usize, t: CompactInst, override: ?u64) !Stats {
        const e = s.entries[i];
        if (idx >= e.inst_len) return error.InvalidGraph;
        var f = std.heap.FixedBufferAllocator.init(s.slab);
        const a = f.allocator();
        const inst = try a.dupe(CompactInst, s.body(e));
        const aux = try a.dupe(u64, s.cold(e));
        inst[idx] = t;
        if (override) |v| {
            if (t.op != @backingInt(Op.const_u64) or t.src1 >= aux.len) return error.InvalidGraph;
            aux[t.src1] = v;
        }
        const c = try compile(a, e, inst, aux);
        const id = digest(e, inst, aux);
        var stats = Stats{ .opt_insts = c.count, .code_bytes = c.n * 4 };
        const start = if (io) |clock| Time.now(clock, .boot) else null;
        s.swap(i, c);
        if (start) |stamp| stats.jit_swap_ns = @intCast(stamp.durationTo(Time.now(io.?, .boot)).raw.nanoseconds);
        @memcpy(s.body(e), inst);
        @memcpy(s.cold(e), aux);
        s.entries[i].val_id = id;
        return stats;
    }
    pub fn patchByValIdAndSwap(s: *LiveSsaJit, id: ValId, idx: usize, t: CompactInst, override: ?u64) !ValId {
        const i = try s.index(id);
        _ = try s.edit(null, i, idx, t, override);
        return s.valId(i);
    }
    pub fn timedPatch(s: *LiveSsaJit, io: std.Io, id: ValId, idx: usize, t: CompactInst, override: ?u64, args: [4]u64) !Stats {
        const start = Time.now(io, .boot);
        const i = try s.index(id);
        var stats = try s.edit(io, i, idx, t, override);
        stats.result = s.callSlot(i, args[0], args[1], args[2], args[3]);
        stats.edit_to_exec_ns = @intCast(start.durationTo(Time.now(io, .boot)).raw.nanoseconds);
        return stats;
    }
};
