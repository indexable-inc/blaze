//! What the system's unwinder reads to take a panic through compiled frames: `.eh_frame`, one entry a frame,
//! and for each function with landing pads the call sites that `rust_eh_personality` looks up (the LSDA).
//! Every address in both is relative, so they go into the image behind the literals and no loader changes them.
const std = @import("std");
const common = @import("common.zig");
const ssa = @import("../ir/ssa/mod.zig");
const work_pool = @import("../fast/work_pool.zig");
const Landing = common.Landing;
const heap = std.heap;
const math = std.math;
const mem = std.mem;
const assert = std.debug.assert;
const Bytes = std.ArrayListUnmanaged(u8);
const A = std.mem.Allocator;

const parallel_chunk_fns: usize = 512;

comptime {
    assert(parallel_chunk_fns > 0);
}

/// Where a frame keeps what its caller needs back, at every call the function makes. A panic starts in
/// a call, so the tables hold there and say nothing about the instructions that set the frame up.
pub const Frame = struct {
    /// DWARF's number of the register that finds the frame, and how far above it the caller's stack ends.
    base: u8,
    size: u32,
    saved: [22]Saved = undefined,
    len: u8 = 0,

    pub const Saved = struct { reg: u8, below: u32 };

    /// `reg` lies `below` bytes under the end of the caller's stack.
    pub fn keep(f: *Frame, reg: u8, below: u32) void {
        f.saved[f.len] = .{ .reg = reg, .below = below };
        f.len += 1;
    }

    /// `reg` lies at `base + at`.
    pub fn save(f: *Frame, reg: u8, at: u32) void {
        f.keep(reg, f.size - at);
    }
};

/// DWARF's number of v0 on ARM. Of v8 to v15 only the low halves are saved, and these numbers stand for them.
pub const arm_vectors = 64;

pub const Function = struct {
    /// In bytes from the start of the image.
    start: u32,
    end: u32,
    /// None if it calls nothing, so that no panic passes through it.
    frame: ?*const Frame,
    /// Raw DWARF CFA instructions from assembly `.cfi_*` directives.
    raw: ?Raw = null,
    landings: []const Landing = &.{},

    pub const Raw = struct {
        cfa: []const u8,
        /// Omit the machine's default CIE initial instructions (`.cfi_startproc simple`).
        simple: bool = false,
    };
};

/// Appends PC-ordered entries covering `[base, base + len)` for a precompiled function's CFI procedures,
/// filling gaps before, between, and after procedures with bare entries so every address maps accurately.
pub fn appendRaw(
    a: A,
    list: *std.ArrayList(Function),
    base: u32,
    len: u32,
    procs: []const ssa.Machine.Cfi,
) Error!void {
    assert(len > 0);
    var cursor: u32 = 0;
    for (procs) |proc| {
        if (proc.start < cursor or proc.start >= proc.end or proc.end > len) return error.InvalidLanding;
        if (proc.start > cursor) {
            try list.append(a, .{ .start = base + cursor, .end = base + proc.start, .frame = null });
        }
        try list.append(a, .{
            .start = base + proc.start,
            .end = base + proc.end,
            .frame = null,
            .raw = .{ .cfa = proc.cfa, .simple = proc.simple },
        });
        cursor = proc.end;
    }
    if (cursor < len) {
        try list.append(a, .{ .start = base + cursor, .end = base + len, .frame = null });
    }
}

pub const Machine = struct {
    /// Bytes in a unit of `Landing`.
    unit: u32,
    /// DWARF's column of the return address.
    ret: u8,
    /// Call frame instructions that hold in every frame.
    initial: []const u8,

    pub const arm: Machine = .{ .unit = 4, .ret = 30, .initial = &.{} };
    /// The call itself puts the return address under the end of the caller's stack.
    pub const x86_64: Machine = .{ .unit = 1, .ret = 16, .initial = &.{ cfa.offset | 16, 1 } };
};

pub const Tables = struct {
    /// In bytes from the start of the image. The end is that of the image.
    frames: u32 = 0,
    len: u32 = 0,
    /// The frames in order of their functions, for the index that each image format keeps.
    entries: []const Entry = &.{},
    /// Some call has a landing pad. A loader that tells no unwinder about the tables must refuse the image.
    pads: bool = false,

    pub const Entry = struct {
        function: u32,
        /// In `.eh_frame`, or none for a function without a frame.
        at: ?u32,
    };
};

pub const Error = error{ OutOfMemory, AdrOutOfRange, InvalidLanding };

const pcrel_sdata4 = 0x1b;
const omitted = 0xff;
const uleb = 1;
const cfa = struct {
    const nop = 0x00;
    const def = 0x0c;
    /// The register follows, as it has more than six bits.
    const offset_extended = 0x05;
    /// The register is in the low six bits.
    const offset = 0x80;
};

const Out = struct {
    a: A,
    bytes: *Bytes,
    /// Of the first byte in the image.
    base: u32,

    fn at(o: Out) usize {
        return o.base + o.bytes.items.len;
    }

    fn byte(o: Out, value: u8) !void {
        try o.bytes.append(o.a, value);
    }

    fn number(o: Out, value: u32) !void {
        var rest = value;
        while (rest >= 0x80) : (rest >>= 7) try o.byte(@as(u8, @truncate(rest)) | 0x80);
        try o.byte(@intCast(rest));
    }

    fn word(o: Out, value: u32) !void {
        try o.bytes.appendSlice(o.a, &mem.toBytes(mem.nativeToLittle(u32, value)));
    }

    fn relative(o: Out, target: usize) Error!void {
        const delta = @as(i64, @intCast(target)) - @as(i64, @intCast(o.at()));
        try o.word(@bitCast(math.cast(i32, delta) orelse return error.AdrOutOfRange));
    }

    fn pad(o: Out, alignment: usize) !void {
        while (o.at() % alignment != 0) try o.byte(cfa.nop);
    }

    /// A record starts with its length, which `close` fills in.
    fn open(o: Out) !usize {
        try o.word(0);
        return o.bytes.items.len;
    }

    fn close(o: Out, start: usize) !void {
        try o.pad(4);
        mem.writeInt(u32, o.bytes.items[start - 4 ..][0..4], @intCast(o.bytes.items.len - start), .little);
    }
};

const SliceOut = struct {
    dst: []u8,
    pos: usize = 0,
    base: usize = 0,

    inline fn at(s: *const SliceOut) usize {
        return s.base + s.pos;
    }

    inline fn byte(s: *SliceOut, value: u8) void {
        s.dst[s.pos] = value;
        s.pos += 1;
    }

    inline fn number(s: *SliceOut, value: u32) void {
        var rest = value;
        while (rest >= 0x80) : (rest >>= 7) s.byte(@as(u8, @truncate(rest)) | 0x80);
        s.byte(@intCast(rest));
    }

    inline fn word(s: *SliceOut, value: u32) void {
        mem.writeInt(u32, s.dst[s.pos..][0..4], value, .little);
        s.pos += 4;
    }

    inline fn relative(s: *SliceOut, target: usize) Error!void {
        const delta = @as(i64, @intCast(target)) - @as(i64, @intCast(s.at()));
        s.word(@bitCast(math.cast(i32, delta) orelse return error.AdrOutOfRange));
    }

    inline fn slice(s: *SliceOut, data: []const u8) void {
        @memcpy(s.dst[s.pos..][0..data.len], data);
        s.pos += data.len;
    }
};

inline fn ulebLen(value: u32) usize {
    var rest = value;
    var n: usize = 1;
    while (rest >= 0x80) : (rest >>= 7) n += 1;
    return n;
}

const LsdaInfo = struct {
    table_len: u32 = 0,
    total_len: u32 = 0,
    catches: bool = false,
};

fn measureCallSites(unit: u32, f: Function) Error!LsdaInfo {
    const end = f.end - f.start;
    var done: u32 = 0;
    var table_len: usize = 0;
    var catches = false;
    for (f.landings) |l| {
        const returns = l.returns * unit;
        const pad = l.pad * unit;
        // The unwinder looks up the byte before the return address.
        if (returns < done + unit or returns > end or pad == 0 or pad >= end) return error.InvalidLanding;
        if (returns - unit != done) {
            table_len += ulebLen(done) + ulebLen(returns - unit - done) + 2;
        }
        table_len += ulebLen(returns - unit) + ulebLen(unit) + ulebLen(pad) + 1;
        catches = catches or l.catches;
        done = returns;
    }
    if (done != end) table_len += ulebLen(done) + ulebLen(end - done) + 2;
    const table_u32 = math.cast(u32, table_len) orelse return error.AdrOutOfRange;
    const total = 3 + ulebLen(table_u32) + table_len + @as(usize, if (catches) 2 else 0);
    const total_u32 = math.cast(u32, total) orelse return error.AdrOutOfRange;
    return .{ .table_len = table_u32, .total_len = total_u32, .catches = catches };
}

/// The whole function, in order: the personality ends the program at an address that no entry covers. So the
/// stretches between calls with a pad have entries too, whose pad is 0: a panic passes through.
fn encodeCallSites(dst: []u8, unit: u32, f: Function, info: LsdaInfo) void {
    var out: SliceOut = .{ .dst = dst };
    out.byte(omitted); // Pads count from the function.
    out.byte(omitted); // No type table: a catch takes every panic, and Rust's personality asks for no type.
    out.byte(uleb);
    out.number(info.table_len);
    const end = f.end - f.start;
    var done: u32 = 0;
    for (f.landings) |l| {
        const returns = l.returns * unit;
        const pad = l.pad * unit;
        if (returns - unit != done) {
            out.number(done);
            out.number(returns - unit - done);
            out.byte(0);
            out.byte(0);
        }
        out.number(returns - unit);
        out.number(unit);
        out.number(pad);
        out.byte(@intFromBool(l.catches));
        done = returns;
    }
    if (done != end) {
        out.number(done);
        out.number(end - done);
        out.byte(0);
        out.byte(0);
    }
    // The one action, which entry 1 above names: a type, so the search stops here, and no further action.
    if (info.catches) out.slice(&.{ 1, 0 });
    assert(out.pos == dst.len);
}

fn measureFde(f: Function) Error!u32 {
    if (f.frame == null and f.raw == null) return 0;
    assert(f.end > f.start);
    var body: usize = 12 + @as(usize, if (f.landings.len != 0) 5 else 1);
    if (f.frame) |frame| {
        body += 1 + ulebLen(frame.base) + ulebLen(frame.size);
        for (frame.saved[0..frame.len]) |s| {
            assert(s.below % 8 == 0);
            body += (if (s.reg < 64) @as(usize, 1) else 1 + ulebLen(s.reg)) + ulebLen(s.below / 8);
        }
    } else if (f.raw) |raw| {
        body += raw.cfa.len;
    }
    const aligned = mem.alignForward(usize, body, 4);
    return math.cast(u32, 4 + aligned) orelse error.AdrOutOfRange;
}

fn encodeFde(dst: []u8, dst_addr: usize, cie_addr: usize, f: Function, lsda_addr: usize) Error!void {
    assert(dst.len >= 4);
    assert(dst.len % 4 == 0);
    var out: SliceOut = .{ .dst = dst, .base = dst_addr };
    out.word(@intCast(dst.len - 4));
    out.word(math.cast(u32, out.at() - cie_addr) orelse return error.AdrOutOfRange);
    try out.relative(f.start);
    out.word(f.end - f.start);
    if (f.landings.len != 0) {
        out.byte(4);
        try out.relative(lsda_addr);
    } else {
        out.byte(0);
    }
    if (f.frame) |frame| {
        out.byte(cfa.def);
        out.number(frame.base);
        out.number(frame.size);
        for (frame.saved[0..frame.len]) |s| {
            assert(s.below % 8 == 0);
            if (s.reg < 64) {
                out.byte(cfa.offset | s.reg);
            } else {
                out.byte(cfa.offset_extended);
                out.number(s.reg);
            }
            out.number(s.below / 8);
        }
    } else if (f.raw) |raw| {
        out.slice(raw.cfa);
    }
    assert(out.pos <= dst.len);
    assert(dst.len - out.pos < 4);
    while (out.pos < dst.len) out.byte(cfa.nop);
}

/// Appends the tables to `bytes`, whose first byte lies at `base` in the image. `personality` is the function
/// that the unwinder asks about a frame with landing pads, or null when no frame has pads.
pub fn write(
    a: A,
    bytes: *Bytes,
    base: u32,
    machine: Machine,
    personality: ?u32,
    functions: []const Function,
) Error!Tables {
    const lease = if (functions.len >= parallel_chunk_fns) work_pool.acquireSharedPool() catch null else null;
    defer if (lease) |owned| owned.release();
    return writeWithTeam(a, bytes, base, machine, personality, functions, if (lease) |owned| owned.pool else null);
}

pub fn writeWithTeam(
    a: A,
    bytes: *Bytes,
    base: u32,
    machine: Machine,
    personality: ?u32,
    functions: []const Function,
    team: ?*work_pool.WorkPool,
) Error!Tables {
    const o: Out = .{ .a = a, .bytes = bytes, .base = base };
    const entries = try a.alloc(Tables.Entry, functions.len);
    errdefer a.free(entries);
    var out: Tables = .{ .entries = entries };

    var scratch_arena = heap.ArenaAllocator.init(heap.smp_allocator);
    defer scratch_arena.deinit();
    const scratch = scratch_arena.allocator();

    const lsda_infos = try scratch.alloc(LsdaInfo, functions.len);
    const fde_lens = try scratch.alloc(u32, functions.len);
    var needs_simple = false;

    const n_chunks = functions.len / parallel_chunk_fns + @intFromBool(functions.len % parallel_chunk_fns != 0);
    if (team != null and n_chunks > 1) {
        const workers = team.?;
        const lanes = workers.threadCount();
        var lane_simple: [64]bool = @splat(false);
        var lane_pads: [64]bool = @splat(false);
        var lane_err: [64]?Error = @splat(null);
        var lane_err_idx: [64]usize = @splat(math.maxInt(usize));
        const Measure = struct {
            functions: []const Function,
            machine: Machine,
            has_personality: bool,
            lsda_infos: []LsdaInfo,
            fde_lens: []u32,
            lane_simple: *[64]bool,
            lane_pads: *[64]bool,
            lane_err: *[64]?Error,
            lane_err_idx: *[64]usize,

            fn recordError(ctx: *const @This(), lane: usize, idx: usize, err: Error) void {
                if (idx < ctx.lane_err_idx[lane]) {
                    ctx.lane_err_idx[lane] = idx;
                    ctx.lane_err[lane] = err;
                }
            }

            fn run(ctx: *const @This(), chunk: usize, wc: *work_pool.WorkerCtx) void {
                const lane = wc.worker_id;
                const lo = chunk * parallel_chunk_fns;
                if (lo >= ctx.lane_err_idx[lane]) return;
                const hi = @min(lo + parallel_chunk_fns, ctx.functions.len);
                var prev_end: u32 = if (lo > 0) ctx.functions[lo - 1].end else 0;
                var simple = false;
                var pads = false;
                for (lo..hi) |i| {
                    const f = ctx.functions[i];
                    assert(f.frame == null or f.raw == null);
                    assert(f.start >= prev_end);
                    assert(f.end >= f.start);
                    prev_end = f.end;
                    if (f.raw) |raw| {
                        if (raw.simple and ctx.machine.initial.len != 0) simple = true;
                    }
                    if (f.landings.len != 0) {
                        if (f.frame == null or !ctx.has_personality) {
                            ctx.recordError(lane, i, error.InvalidLanding);
                            return;
                        }
                        pads = true;
                        ctx.lsda_infos[i] = measureCallSites(ctx.machine.unit, f) catch |err| {
                            ctx.recordError(lane, i, err);
                            return;
                        };
                    } else {
                        ctx.lsda_infos[i] = .{};
                    }
                    ctx.fde_lens[i] = measureFde(f) catch |err| {
                        ctx.recordError(lane, i, err);
                        return;
                    };
                }
                if (simple) ctx.lane_simple[lane] = true;
                if (pads) ctx.lane_pads[lane] = true;
            }
        };
        const mctx: Measure = .{
            .functions = functions,
            .machine = machine,
            .has_personality = personality != null,
            .lsda_infos = lsda_infos,
            .fde_lens = fde_lens,
            .lane_simple = &lane_simple,
            .lane_pads = &lane_pads,
            .lane_err = &lane_err,
            .lane_err_idx = &lane_err_idx,
        };
        workers.parallelForSteal(n_chunks, &mctx, Measure.run);
        var first_err: ?Error = null;
        var first_idx: usize = math.maxInt(usize);
        for (lane_err[0..lanes], lane_err_idx[0..lanes]) |maybe_err, err_idx| {
            if (maybe_err) |err| {
                if (err_idx < first_idx) {
                    first_idx = err_idx;
                    first_err = err;
                }
            }
        }
        if (first_err) |err| return err;
        for (lane_simple[0..lanes], lane_pads[0..lanes]) |s, p| {
            if (s) needs_simple = true;
            if (p) out.pads = true;
        }
    } else {
        var prev_end: u32 = 0;
        for (functions, lsda_infos, fde_lens) |f, *info, *flen| {
            assert(f.frame == null or f.raw == null);
            assert(f.start >= prev_end);
            assert(f.end >= f.start);
            prev_end = f.end;
            if (f.raw) |raw| {
                if (raw.simple and machine.initial.len != 0) needs_simple = true;
            }
            if (f.landings.len != 0) {
                if (f.frame == null or personality == null) return error.InvalidLanding;
                out.pads = true;
                info.* = try measureCallSites(machine.unit, f);
            } else {
                info.* = .{};
            }
            flen.* = try measureFde(f);
        }
    }

    const sites = try scratch.alloc(usize, functions.len);
    if (out.pads) {
        const lsda_base_off = bytes.items.len;
        var cursor: usize = lsda_base_off;
        for (lsda_infos, sites) |info, *at| {
            if (info.total_len != 0) {
                at.* = base + cursor;
                cursor = math.add(usize, cursor, info.total_len) catch return error.AdrOutOfRange;
            } else {
                at.* = 0;
            }
        }
        try bytes.resize(a, cursor);
        if (team != null and n_chunks > 1) {
            const EmitLsda = struct {
                functions: []const Function,
                lsda_infos: []const LsdaInfo,
                sites: []const usize,
                dst: []u8,
                base: u32,
                unit: u32,

                fn run(ctx: *const @This(), chunk: usize, _: *work_pool.WorkerCtx) void {
                    const lo = chunk * parallel_chunk_fns;
                    const hi = @min(lo + parallel_chunk_fns, ctx.functions.len);
                    for (lo..hi) |i| {
                        const info = ctx.lsda_infos[i];
                        if (info.total_len == 0) continue;
                        const off = ctx.sites[i] - ctx.base;
                        encodeCallSites(ctx.dst[off..][0..info.total_len], ctx.unit, ctx.functions[i], info);
                    }
                }
            };
            const lctx: EmitLsda = .{
                .functions = functions,
                .lsda_infos = lsda_infos,
                .sites = sites,
                .dst = bytes.items,
                .base = base,
                .unit = machine.unit,
            };
            team.?.parallelForSteal(n_chunks, &lctx, EmitLsda.run);
        } else {
            for (functions, lsda_infos, sites) |f, info, site| {
                if (info.total_len == 0) continue;
                const off = site - base;
                encodeCallSites(bytes.items[off..][0..info.total_len], machine.unit, f, info);
            }
        }
    } else {
        @memset(sites, 0);
    }

    try o.pad(8);
    const start = o.at();
    const plain = try shared(o, machine, null, false);
    const simple_cie = if (needs_simple) try shared(o, machine, null, true) else plain;
    const landing = if (out.pads) try shared(o, machine, personality.?, false) else plain;

    const fde_offs = try scratch.alloc(usize, functions.len);
    var fde_cursor = bytes.items.len;
    for (functions, entries, fde_lens, fde_offs) |f, *entry, flen, *off| {
        if (flen == 0) {
            entry.* = .{ .function = f.start, .at = null };
            off.* = 0;
            continue;
        }
        const at_rel = math.cast(u32, (base + fde_cursor) - start) orelse return error.AdrOutOfRange;
        entry.* = .{ .function = f.start, .at = at_rel };
        off.* = fde_cursor;
        fde_cursor = math.add(usize, fde_cursor, flen) catch return error.AdrOutOfRange;
    }
    const end_len = math.add(usize, fde_cursor, 4) catch return error.AdrOutOfRange;
    try bytes.resize(a, end_len);

    if (team != null and n_chunks > 1) {
        const workers = team.?;
        const lanes = workers.threadCount();
        var lane_err: [64]?Error = @splat(null);
        const EmitFde = struct {
            functions: []const Function,
            fde_lens: []const u32,
            fde_offs: []const usize,
            sites: []const usize,
            dst: []u8,
            base: u32,
            plain: usize,
            simple_cie: usize,
            landing: usize,
            lane_err: *[64]?Error,

            fn run(ctx: *const @This(), chunk: usize, wc: *work_pool.WorkerCtx) void {
                const lane = wc.worker_id;
                if (ctx.lane_err[lane] != null) return;
                const lo = chunk * parallel_chunk_fns;
                const hi = @min(lo + parallel_chunk_fns, ctx.functions.len);
                for (lo..hi) |i| {
                    const flen = ctx.fde_lens[i];
                    if (flen == 0) continue;
                    const f = ctx.functions[i];
                    const cie = if (f.landings.len != 0)
                        ctx.landing
                    else if (f.raw) |raw|
                        (if (raw.simple) ctx.simple_cie else ctx.plain)
                    else
                        ctx.plain;
                    const off = ctx.fde_offs[i];
                    encodeFde(ctx.dst[off..][0..flen], ctx.base + off, cie, f, ctx.sites[i]) catch |err| {
                        ctx.lane_err[lane] = err;
                        return;
                    };
                }
            }
        };
        const fctx: EmitFde = .{
            .functions = functions,
            .fde_lens = fde_lens,
            .fde_offs = fde_offs,
            .sites = sites,
            .dst = bytes.items,
            .base = base,
            .plain = plain,
            .simple_cie = simple_cie,
            .landing = landing,
            .lane_err = &lane_err,
        };
        workers.parallelForSteal(n_chunks, &fctx, EmitFde.run);
        for (lane_err[0..lanes]) |maybe_err| if (maybe_err) |err| return err;
    } else {
        for (functions, fde_lens, fde_offs, sites) |f, flen, off, lsda| {
            if (flen == 0) continue;
            const cie = if (f.landings.len != 0)
                landing
            else if (f.raw) |raw|
                (if (raw.simple) simple_cie else plain)
            else
                plain;
            try encodeFde(bytes.items[off..][0..flen], base + off, cie, f, lsda);
        }
    }
    mem.writeInt(u32, bytes.items[fde_cursor..][0..4], 0, .little);
    out.frames = math.cast(u32, start) orelse return error.AdrOutOfRange;
    out.len = math.cast(u32, o.at() - start) orelse return error.AdrOutOfRange;
    return out;
}

/// What the entries of many frames share (a CIE). Gives its place in the image.
fn shared(o: Out, machine: Machine, personality: ?u32, simple: bool) Error!usize {
    const at = o.at();
    const record = try o.open();
    try o.word(0);
    try o.byte(1); // version
    try o.bytes.appendSlice(o.a, if (personality != null) "zPLR\x00" else "zR\x00");
    try o.byte(1); // code alignment
    try o.byte(0x78); // data alignment: -8
    try o.byte(machine.ret);
    if (personality) |function| {
        try o.byte(7);
        try o.byte(pcrel_sdata4);
        try o.relative(function);
        try o.byte(pcrel_sdata4);
    } else try o.byte(1);
    try o.byte(pcrel_sdata4);
    if (!simple) try o.bytes.appendSlice(o.a, machine.initial);
    try o.close(record);
    return at;
}
