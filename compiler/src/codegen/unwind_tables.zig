//! What the system's unwinder reads to take a panic through compiled frames: `.eh_frame`, one entry a frame,
//! and for each function with landing pads the call sites that `rust_eh_personality` looks up (the LSDA).
//! Every address in both is relative, so they go into the image behind the literals and no loader changes them.
const std = @import("std");
const common = @import("common.zig");
const ssa = @import("../ir/ssa/mod.zig");
const Landing = common.Landing;
const math = std.math;
const assert = std.debug.assert;
const Bytes = std.ArrayListUnmanaged(u8);
const A = std.mem.Allocator;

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
        try o.bytes.appendSlice(o.a, &std.mem.toBytes(std.mem.nativeToLittle(u32, value)));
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
        std.mem.writeInt(u32, o.bytes.items[start - 4 ..][0..4], @intCast(o.bytes.items.len - start), .little);
    }
};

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
    const o: Out = .{ .a = a, .bytes = bytes, .base = base };
    const entries = try a.alloc(Tables.Entry, functions.len);
    errdefer a.free(entries);
    const sites = try a.alloc(usize, functions.len);
    defer a.free(sites);
    var scratch: Bytes = .empty;
    defer scratch.deinit(a);
    var out: Tables = .{ .entries = entries };
    var needs_simple = false;
    var prev_end: u32 = 0;
    for (functions, sites) |f, *at| {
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
            at.* = o.at();
            try callSites(o, &scratch, machine.unit, f);
        }
    }
    try o.pad(8);
    const start = o.at();
    const plain = try shared(o, machine, null, false);
    const simple_cie = if (needs_simple) try shared(o, machine, null, true) else plain;
    const landing = if (out.pads) try shared(o, machine, personality.?, false) else plain;
    for (functions, entries, sites) |f, *entry, lsda| {
        entry.* = .{ .function = f.start, .at = null };
        if (f.frame == null and f.raw == null) continue;
        assert(f.end > f.start);
        entry.at = math.cast(u32, o.at() - start) orelse return error.AdrOutOfRange;
        const record = try o.open();
        const cie = if (f.landings.len != 0)
            landing
        else if (f.raw) |raw|
            (if (raw.simple) simple_cie else plain)
        else
            plain;
        try o.word(@intCast(o.at() - cie));
        try o.relative(f.start);
        try o.word(f.end - f.start);
        if (f.landings.len != 0) {
            try o.byte(4);
            try o.relative(lsda);
        } else try o.byte(0);
        if (f.frame) |frame| {
            try o.byte(cfa.def);
            try o.number(frame.base);
            try o.number(frame.size);
            for (frame.saved[0..frame.len]) |s| {
                assert(s.below % 8 == 0);
                if (s.reg < 64) try o.byte(cfa.offset | s.reg) else {
                    try o.byte(cfa.offset_extended);
                    try o.number(s.reg);
                }
                try o.number(s.below / 8);
            }
        } else if (f.raw) |raw| {
            try o.bytes.appendSlice(o.a, raw.cfa);
        }
        try o.close(record);
    }
    try o.word(0);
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

/// The whole function, in order: the personality ends the program at an address that no entry covers. So the
/// stretches between calls with a pad have entries too, whose pad is 0: a panic passes through.
fn callSites(o: Out, scratch: *Bytes, unit: u32, f: Function) Error!void {
    scratch.clearRetainingCapacity();
    const table: Out = .{ .a = o.a, .bytes = scratch, .base = 0 };
    const end = f.end - f.start;
    var done: u32 = 0;
    var catches = false;
    for (f.landings) |l| {
        const returns = l.returns * unit;
        const pad = l.pad * unit;
        // The unwinder looks up the byte before the return address.
        if (returns < done + unit or returns > end or pad == 0 or pad >= end) return error.InvalidLanding;
        if (returns - unit != done) for ([_]u32{ done, returns - unit - done, 0, 0 }) |v| try table.number(v);
        for ([_]u32{ returns - unit, unit, pad, @intFromBool(l.catches) }) |v| try table.number(v);
        catches = catches or l.catches;
        done = returns;
    }
    if (done != end) for ([_]u32{ done, end - done, 0, 0 }) |v| try table.number(v);
    try o.byte(omitted); // Pads count from the function.
    try o.byte(omitted); // No type table: a catch takes every panic, and Rust's personality asks for no type.
    try o.byte(uleb);
    try o.number(@intCast(scratch.items.len));
    try o.bytes.appendSlice(o.a, scratch.items);
    // The one action, which entry 1 above names: a type, so the search stops here, and no further action.
    if (catches) try o.bytes.appendSlice(o.a, &.{ 1, 0 });
}
