const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa.zig");

pub const CodegenMode = enum {
    native,
    sfi_x86_64_v1_strict,
    pub inline fn isSfi(self: CodegenMode) bool {
        return self == .sfi_x86_64_v1_strict;
    }
};
pub const CodegenError = error{ SyscallForbiddenInSfi, UnconfinedMemForbiddenInSfi, DirectCallForbiddenInSfi, BranchOutOfRange, RipOutOfRange, FrameTooLarge, TooManyCallArgs, UnsupportedOp, OutOfMemory };
pub const Reg = enum(u4) { rax = 0, rcx = 1, rdx = 2, rbx = 3, rsp = 4, rbp = 5, rsi = 6, rdi = 7, r8 = 8, r9 = 9, r10 = 10, r11 = 11, r12 = 12, r13 = 13, r14 = 14, r15 = 15 };
pub const Cond = enum(u4) { o = 0x0, no = 0x1, b = 0x2, ae = 0x3, e = 0x4, ne = 0x5, be = 0x6, a = 0x7, s = 0x8, ns = 0x9, p = 0xA, np = 0xB, l = 0xC, ge = 0xD, le = 0xE, g = 0xF };

pub const CompiledModule = struct {
    bytes: std.ArrayListUnmanaged(u8) = .empty,
    code_len: u32 = 0,
    fn_byte_offsets: std.ArrayListUnmanaged(u32) = .empty,
    fn_byte_lens: std.ArrayListUnmanaged(u32) = .empty,
    fn_frame_sizes: std.ArrayListUnmanaged(u16) = .empty,
    pub fn deinit(self: *CompiledModule, a: Allocator) void {
        self.bytes.deinit(a);
        self.fn_byte_offsets.deinit(a);
        self.fn_byte_lens.deinit(a);
        self.fn_frame_sizes.deinit(a);
        self.* = .{};
    }
    pub fn asBytes(self: *const CompiledModule) []const u8 {
        return self.bytes.items;
    }
    pub fn functionBytes(self: *const CompiledModule, id: ssa.FnId) []const u8 {
        return self.bytes.items[self.fn_byte_offsets.items[id]..][0..self.fn_byte_lens.items[id]];
    }
};

pub const enc = struct {
    const Buf = *std.ArrayListUnmanaged(u8);
    fn num(r: Reg) u8 {
        return @backingInt(r);
    }
    fn low(r: Reg) u8 {
        return num(r) & 7;
    }
    fn rex(b: Buf, a: Allocator, w: bool, r: u8, x: u8, m: u8, force: bool) !void {
        const p: u8 = 0x40 | (if (w) @as(u8, 8) else 0) | ((r >> 3) << 2) | ((x >> 3) << 1) | (m >> 3);
        if (force or p != 0x40) try b.append(a, p);
    }
    fn imm(b: Buf, a: Allocator, v: anytype) !void {
        var bytes: [@sizeOf(@TypeOf(v))]u8 = undefined;
        std.mem.writeInt(@TypeOf(v), &bytes, v, .little);
        try b.appendSlice(a, &bytes);
    }
    fn rr(b: Buf, a: Allocator, w: bool, op: u8, r: u8, m: Reg) !void {
        try rex(b, a, w, r, 0, num(m), false);
        if (op == 0xaf) try b.append(a, 0x0f);
        try b.appendSlice(a, &.{ op, 0xc0 | ((r & 7) << 3) | low(m) });
    }
    fn fits8(d: i32) bool {
        return d >= -128 and d <= 127;
    }
    fn alu(b: Buf, a: Allocator, ext: u8, dst: Reg, v: i32) !void {
        if (fits8(v)) {
            try rr(b, a, true, 0x83, ext, dst);
            try imm(b, a, @as(i8, @intCast(v)));
        } else {
            try rr(b, a, true, 0x81, ext, dst);
            try imm(b, a, v);
        }
    }
    fn shift(b: Buf, a: Allocator, ext: u8, dst: Reg, count: u8) !void {
        std.debug.assert(count >= 1 and count <= 63);
        try rr(b, a, true, 0xc1, ext, dst);
        try b.append(a, count);
    }
    // mod=00 with base 5 would be RIP-relative. Force a zero disp8 there.
    fn mem(b: Buf, a: Allocator, width: u8, op: u8, r: Reg, base: Reg, d: i32) !void {
        const mode: u8 = if (d == 0 and low(base) != 5) 0 else if (fits8(d)) 1 else 2;
        try rex(b, a, width == 64, num(r), 0, num(base), width == 8 and num(r) >= 4);
        try b.appendSlice(a, &.{ op, (mode << 6) | (low(r) << 3) | low(base) });
        if (low(base) == 4) try b.append(a, 0x24);
        if (mode == 1) try imm(b, a, @as(i8, @intCast(d)));
        if (mode == 2) try imm(b, a, d);
    }
    fn gp(r: Reg) bool {
        return num(r) <= 3 or (num(r) >= 6 and num(r) <= 12);
    }
    fn indexed(b: Buf, a: Allocator, w: bool, op: u8, r: Reg, idx: Reg) !void {
        std.debug.assert(gp(r) and gp(idx));
        try movReg32(b, a, idx, idx);
        try rex(b, a, w, num(r), num(idx), 15, false);
        try b.appendSlice(a, &.{ op, (low(r) << 3) | 4, (low(idx) << 3) | 7 });
    }
    pub fn nop(b: Buf, a: Allocator) !void {
        try b.appendSlice(a, &.{0x90});
    }
    pub fn ret(b: Buf, a: Allocator) !void {
        try b.appendSlice(a, &.{0xc3});
    }
    pub fn syscall(b: Buf, a: Allocator) !void {
        try b.appendSlice(a, &.{ 0xf, 0x05 });
    }
    pub fn cqo(b: Buf, a: Allocator) !void {
        try b.appendSlice(a, &.{ 0x48, 0x99 });
    }
    pub fn pushReg(b: Buf, a: Allocator, r: Reg) !void {
        try rex(b, a, false, 0, 0, num(r), false);
        try b.append(a, 0x50 | low(r));
    }
    pub fn popReg(b: Buf, a: Allocator, r: Reg) !void {
        try rex(b, a, false, 0, 0, num(r), false);
        try b.append(a, 0x58 | low(r));
    }
    pub fn movReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
        try rr(b, a, true, 0x89, num(src), dst);
    }
    pub fn movReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
        try rr(b, a, false, 0x89, num(src), dst);
    }
    pub fn addReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
        try rr(b, a, true, 0x01, num(src), dst);
    }
    pub fn subReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
        try rr(b, a, true, 0x29, num(src), dst);
    }
    pub fn andReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
        try rr(b, a, true, 0x21, num(src), dst);
    }
    pub fn orReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
        try rr(b, a, true, 0x09, num(src), dst);
    }
    pub fn xorReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
        try rr(b, a, true, 0x31, num(src), dst);
    }
    pub fn xorReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
        try rr(b, a, false, 0x31, num(src), dst);
    }
    pub fn cmpReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
        try rr(b, a, true, 0x39, num(src), dst);
    }
    pub fn testReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
        try rr(b, a, true, 0x85, num(src), dst);
    }
    pub fn imulReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
        try rr(b, a, true, 0xaf, num(dst), src);
    }
    pub fn movImm32(b: Buf, a: Allocator, dst: Reg, v: u32) !void {
        try rex(b, a, false, 0, 0, num(dst), false);
        try b.append(a, 0xb8 | low(dst));
        try imm(b, a, v);
    }
    pub fn movImm64(b: Buf, a: Allocator, dst: Reg, v: u64) !void {
        try rex(b, a, true, 0, 0, num(dst), false);
        try b.append(a, 0xb8 | low(dst));
        try imm(b, a, v);
    }
    pub fn movImmAuto(b: Buf, a: Allocator, dst: Reg, v: u64) !void {
        if (v <= 0xffff_ffff) try movImm32(b, a, dst, @intCast(v)) else try movImm64(b, a, dst, v);
    }
    pub fn addImm64(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
        try alu(b, a, 0, dst, v);
    }
    pub fn subImm64(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
        try alu(b, a, 5, dst, v);
    }
    pub fn andImm64(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
        try alu(b, a, 4, dst, v);
    }
    pub fn orImm64(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
        try alu(b, a, 1, dst, v);
    }
    pub fn xorImm64(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
        try alu(b, a, 6, dst, v);
    }
    pub fn cmpImm64(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
        try alu(b, a, 7, dst, v);
    }
    pub fn shlImm64(b: Buf, a: Allocator, dst: Reg, count: u8) !void {
        try shift(b, a, 4, dst, count);
    }
    pub fn shlCl64(b: Buf, a: Allocator, dst: Reg) !void {
        try rr(b, a, true, 0xd3, 4, dst);
    }
    pub fn shrImm64(b: Buf, a: Allocator, dst: Reg, count: u8) !void {
        try shift(b, a, 5, dst, count);
    }
    pub fn shrCl64(b: Buf, a: Allocator, dst: Reg) !void {
        try rr(b, a, true, 0xd3, 5, dst);
    }
    pub fn sarImm64(b: Buf, a: Allocator, dst: Reg, count: u8) !void {
        try shift(b, a, 7, dst, count);
    }
    pub fn sarCl64(b: Buf, a: Allocator, dst: Reg) !void {
        try rr(b, a, true, 0xd3, 7, dst);
    }
    pub fn mulReg64(b: Buf, a: Allocator, r: Reg) !void {
        try rr(b, a, true, 0xf7, 4, r);
    }
    pub fn divReg64(b: Buf, a: Allocator, r: Reg) !void {
        try rr(b, a, true, 0xf7, 6, r);
    }
    pub fn idivReg64(b: Buf, a: Allocator, r: Reg) !void {
        try rr(b, a, true, 0xf7, 7, r);
    }
    pub fn callReg64(b: Buf, a: Allocator, r: Reg) !void {
        try rr(b, a, false, 0xff, 2, r);
    }
    pub fn jmpRel8(b: Buf, a: Allocator, rel: i8) !void {
        try b.appendSlice(a, &.{0xeb});
        try imm(b, a, rel);
    }
    pub fn jmpRel32(b: Buf, a: Allocator, rel: i32) !void {
        try b.appendSlice(a, &.{0xe9});
        try imm(b, a, rel);
    }
    pub fn callRel32(b: Buf, a: Allocator, rel: i32) !void {
        try b.appendSlice(a, &.{0xe8});
        try imm(b, a, rel);
    }
    pub fn jccRel8(b: Buf, a: Allocator, cc: Cond, rel: i8) !void {
        try b.appendSlice(a, &.{0x70 | @as(u8, @backingInt(cc))});
        try imm(b, a, rel);
    }
    pub fn jccRel32(b: Buf, a: Allocator, cc: Cond, rel: i32) !void {
        try b.appendSlice(a, &.{ 0x0f, 0x80 | @as(u8, @backingInt(cc)) });
        try imm(b, a, rel);
    }
    pub fn leaRipRel32(b: Buf, a: Allocator, dst: Reg, rel: i32) !void {
        try rex(b, a, true, num(dst), 0, 0, false);
        try b.appendSlice(a, &.{ 0x8d, (low(dst) << 3) | 5 });
        try imm(b, a, rel);
    }
    pub fn leaRspDisp(b: Buf, a: Allocator, dst: Reg, d: i32) !void {
        try mem(b, a, 64, 0x8d, dst, .rsp, d);
    }
    pub fn loadBase64(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
        try mem(b, a, 64, 0x8b, r, base, d);
    }
    pub fn loadRsp64(b: Buf, a: Allocator, r: Reg, d: i32) !void {
        try mem(b, a, 64, 0x8b, r, .rsp, d);
    }
    pub fn sfiLoad64(b: Buf, a: Allocator, r: Reg, idx: Reg) !void {
        try indexed(b, a, true, 0x8b, r, idx);
    }
    pub fn sfiLoad64Disp(b: Buf, a: Allocator, r: Reg, d: i32) !void {
        std.debug.assert(gp(r) and d >= 0 and d <= 32760);
        try mem(b, a, 64, 0x8b, r, .r15, d);
    }
    pub fn loadBase32(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
        try mem(b, a, 32, 0x8b, r, base, d);
    }
    pub fn loadRsp32(b: Buf, a: Allocator, r: Reg, d: i32) !void {
        try mem(b, a, 32, 0x8b, r, .rsp, d);
    }
    pub fn loadBase8(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
        try mem(b, a, 8, 0x8a, r, base, d);
    }
    pub fn loadRsp8(b: Buf, a: Allocator, r: Reg, d: i32) !void {
        try mem(b, a, 8, 0x8a, r, .rsp, d);
    }
    pub fn sfiLoad8(b: Buf, a: Allocator, r: Reg, idx: Reg) !void {
        std.debug.assert(r != idx);
        try xorReg32(b, a, r, r);
        try indexed(b, a, false, 0x8a, r, idx);
    }
    pub fn storeBase64(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
        try mem(b, a, 64, 0x89, r, base, d);
    }
    pub fn storeRsp64(b: Buf, a: Allocator, r: Reg, d: i32) !void {
        try mem(b, a, 64, 0x89, r, .rsp, d);
    }
    pub fn sfiStore64(b: Buf, a: Allocator, idx: Reg, r: Reg) !void {
        try indexed(b, a, true, 0x89, r, idx);
    }
    pub fn sfiStore64Disp(b: Buf, a: Allocator, r: Reg, d: i32) !void {
        std.debug.assert(gp(r) and d >= 0 and d <= 32760);
        try mem(b, a, 64, 0x89, r, .r15, d);
    }
    pub fn storeBase32(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
        try mem(b, a, 32, 0x89, r, base, d);
    }
    pub fn storeRsp32(b: Buf, a: Allocator, r: Reg, d: i32) !void {
        try mem(b, a, 32, 0x89, r, .rsp, d);
    }
    pub fn storeBase8(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
        try mem(b, a, 8, 0x88, r, base, d);
    }
    pub fn storeRsp8(b: Buf, a: Allocator, r: Reg, d: i32) !void {
        try mem(b, a, 8, 0x88, r, .rsp, d);
    }
    pub fn sfiStore8(b: Buf, a: Allocator, idx: Reg, r: Reg) !void {
        try indexed(b, a, false, 0x88, r, idx);
    }
    pub fn sfiSubFuel(b: Buf, a: Allocator, units: u16) !void {
        std.debug.assert(units != 0);
        try subImm64(b, a, .r14, units);
    }
    pub fn sfiHostcall(b: Buf, a: Allocator, slot: u8) !void {
        std.debug.assert(slot == 0 or slot == 8 or slot == 16);
        try b.appendSlice(a, &.{ 0x41, 0xff, 0x55, slot });
    }
};
/// IXTV1 structural checks do not establish translation equivalence.
const ix = @import("../ir/ixtv1.zig");
pub const IXTV1_MAGIC = ix.MAGIC;
pub const IXTV1_VERSION = ix.VERSION;
pub const ISA_X86_64: u8 = 2;
pub const FLAGS_STRICT_SFI = ix.FLAGS_STRICT_SFI;
pub const Ixtv1Summary = ix.PacketSummary;

const Packet = struct {
    const regs = [_]u16{ 7, 6, 2, 1, 8, 9 };
    const Reader = struct {
        rest: []const u8,
        fn take(r: *Reader, n: usize) ![]const u8 {
            if (n > r.rest.len) return error.Truncated;
            const bytes = r.rest[0..n];
            r.rest = r.rest[n..];
            return bytes;
        }
        fn get(r: *Reader, comptime T: type) !T {
            const n = @sizeOf(T);
            return std.mem.readInt(T, (try r.take(n))[0..n], .little);
        }
        fn args(r: *Reader) !void {
            _ = try r.take(2 * @as(usize, try r.get(u8)));
        }
        fn graph(r: *Reader) !u16 {
            const count = try r.get(u16);
            if (count == 0) return error.MissingEntry;
            for (0..count) |b| {
                const header = try r.take(5);
                if (std.mem.readInt(u16, header[0..2], .little) != b) return error.BadBlock;
                if (header[2] > 1) return error.BadLoopMarker;
                const n = try r.get(u16);
                for (0..n) |_| {
                    const inst = try r.take(16);
                    if (inst[0] > 16) return error.BadOpcode;
                    if (inst[0] == 9 and (inst[7] & 14) > 10) return error.BadComparison;
                }
                switch (try r.get(u8)) {
                    0 => _ = try r.take(2),
                    1 => {
                        if (try r.get(u16) >= count) return error.BadTarget;
                        try r.args();
                    },
                    2 => {
                        _ = try r.take(2);
                        if (try r.get(u16) >= count or try r.get(u16) >= count) return error.BadTarget;
                        try r.args();
                        try r.args();
                    },
                    3 => {
                        _ = try r.take(4);
                        _ = try r.take(10 * @as(usize, try r.get(u16)));
                    },
                    else => return error.BadTerminator,
                }
            }
            return count;
        }
    };

    const Interval = struct {
        id: u16,
        start: u16,
        end: u16,
        slot: ?u16 = null,
        fn before(_: void, a: Interval, b: Interval) bool {
            return if (a.start == b.start) a.id < b.id else a.start < b.start;
        }
    };
    fn put(list: *std.ArrayListUnmanaged(u8), gpa: Allocator, value: u16) !void {
        var buf: [2]u8 = undefined;
        std.mem.writeInt(u16, &buf, value, .little);
        try list.appendSlice(gpa, &buf);
    }
    fn field(bytes: []const u8, offset: usize) u16 {
        return std.mem.readInt(u16, bytes[offset..][0..2], .little);
    }
};

pub fn emitIxtv1Packet(gpa: Allocator, pre_fn: *const ssa.Function, post_fn: *const ssa.Function, code_bytes: []const u8, frame_size: u16) ![]u8 {
    if (frame_size > 65520 or frame_size % 16 != 0) return error.BadFrame;
    const len = std.math.cast(u32, code_bytes.len) orelse return error.PacketOverflow;
    // Reuse the canonical graph lowering and loop-expanded live intervals.
    // Only the prefix through the interval table survives. Reassign every
    // location before serializing x86 frame metadata and variable-width code.
    const template = try ix.emitFromSsa(gpa, pre_fn, post_fn, &.{}, frame_size);
    defer gpa.free(template);
    var r = Packet.Reader{ .rest = template[12..] };
    _ = try r.graph();
    _ = try r.graph();
    const n = try r.get(u16);
    const table = template.len - r.rest.len;
    const live = try gpa.alloc(Packet.Interval, n);
    defer gpa.free(live);
    for (live) |*v| {
        const record = try r.take(9);
        v.* = .{ .id = Packet.field(record, 0), .start = Packet.field(record, 5), .end = Packet.field(record, 7) };
    }
    const prefix = template.len - r.rest.len;
    _ = try r.take(3);
    const old_spills = try r.get(u16);
    _ = try r.take(@as(usize, old_spills) * 8);
    const perms = try r.take(r.rest.len - 4);
    const order = try gpa.alloc(u16, n);
    defer gpa.free(order);
    for (order, 0..) |*index, i| index.* = @intCast(i);
    const Compare = struct {
        fn less(values: []Packet.Interval, i: u16, j: u16) bool {
            return Packet.Interval.before({}, values[i], values[j]);
        }
        fn byWireId(_: void, a: [9]u8, b: [9]u8) bool {
            return Packet.field(&a, 0) < Packet.field(&b, 0);
        }
    };
    std.mem.sort(u16, order, live, Compare.less);
    var free: [Packet.regs.len]u32 = @splat(0);
    var spills: u16 = 0;
    template[6] = ISA_X86_64;
    for (order) |i| {
        const v = &live[i];
        const at = table + 9 * @as(usize, i);
        const location: u16 = for (&free, Packet.regs) |*next, reg| {
            if (next.* > v.start) continue;
            next.* = @as(u32, v.end) + 1;
            break reg;
        } else blk: {
            if (spills >= 8190) return error.FrameTooLarge;
            v.slot = spills;
            spills += 1;
            break :blk v.slot.?;
        };
        template[at + 2] = @intFromBool(v.slot != null);
        std.mem.writeInt(u16, template[at + 3 ..][0..2], location, .little);
    }
    // Block arguments can reorder wire IDs. Keep spill slots in allocation order.
    const records = std.mem.bytesAsSlice([9]u8, template[table..prefix]);
    std.mem.sort([9]u8, records, {}, Compare.byWireId);
    for (records, 0..) |*record, i| {
        if (i > 0 and Packet.field(&records[i - 1], 0) == Packet.field(record, 0)) return error.BadValue;
    }
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    try out.appendSlice(gpa, template[0..prefix]);
    try out.append(gpa, 0);
    try Packet.put(&out, gpa, @max(frame_size, std.mem.alignForward(u16, spills * 8, 16)));
    try Packet.put(&out, gpa, spills);
    for (order) |i| {
        const v = live[i];
        if (v.slot) |slot| {
            try Packet.put(&out, gpa, slot);
            try Packet.put(&out, gpa, v.id);
            try Packet.put(&out, gpa, v.start);
            try Packet.put(&out, gpa, v.end);
        }
    }
    try out.appendSlice(gpa, perms);
    var buf: [4]u8 = undefined;
    std.mem.writeInt(u32, &buf, len, .little);
    try out.appendSlice(gpa, &buf);
    try out.appendSlice(gpa, code_bytes);
    return out.toOwnedSlice(gpa);
}

pub fn verifyIxtv1Packet(bytes: []const u8) !Ixtv1Summary {
    var r = Packet.Reader{ .rest = bytes };
    if (!std.mem.eql(u8, try r.take(IXTV1_MAGIC.len), IXTV1_MAGIC)) return error.BadMagic;
    if (try r.get(u8) != IXTV1_VERSION) return error.BadVersion;
    if (try r.get(u8) != ISA_X86_64) return error.BadIsa;
    if (try r.get(u8) != FLAGS_STRICT_SFI) return error.BadFlags;
    var s = Ixtv1Summary{
        .version = IXTV1_VERSION,
        .isa = ISA_X86_64,
        .flags = FLAGS_STRICT_SFI,
        .pre_entry = try r.get(u16),
        .post_entry = try r.get(u16),
        .pre_blocks = try r.graph(),
        .post_blocks = try r.graph(),
        .alloc_count = try r.get(u16),
        .saved_count = 0,
        .frame_size = 0,
        .spill_count = 0,
        .perm_count = 0,
        .code_len = 0,
    };
    if (s.pre_entry >= s.pre_blocks or s.post_entry >= s.post_blocks) return error.BadEntry;
    const allocs = try r.take(9 * @as(usize, s.alloc_count));
    var spilled: usize = 0;
    for (0..s.alloc_count) |i| {
        const v = allocs[i * 9 ..];
        if (i > 0 and Packet.field(allocs, (i - 1) * 9) >= Packet.field(v, 0)) return error.BadValue;
        if (Packet.field(v, 5) > Packet.field(v, 7)) return error.BadInterval;
        switch (v[2]) {
            0 => if (std.mem.indexOfScalar(u16, &Packet.regs, Packet.field(v, 3)) == null) return error.BadRegister,
            1 => spilled += 1,
            else => return error.BadLocation,
        }
    }
    s.saved_count = try r.get(u8);
    if (s.saved_count != 0) return error.BadSavedCount;
    s.frame_size = try r.get(u16);
    if (s.frame_size > 65520 or s.frame_size % 16 != 0) return error.BadFrame;
    s.spill_count = try r.get(u16);
    if (s.spill_count != spilled or spilled > s.frame_size / 8) return error.BadSpill;
    for (0..spilled) |slot| {
        const record = try r.take(8);
        if (Packet.field(record, 0) != slot) return error.BadSpill;
        const id = Packet.field(record, 2);
        var lo: usize = 0;
        var hi: usize = s.alloc_count;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (Packet.field(allocs, mid * 9) < id) lo = mid + 1 else hi = mid;
        }
        if (lo == s.alloc_count) return error.BadSpill;
        const v = allocs[lo * 9 ..];
        if (Packet.field(v, 0) != id or v[2] != 1 or Packet.field(v, 3) != slot or !std.mem.eql(u8, v[5..9], record[4..])) return error.BadSpill;
    }
    s.perm_count = try r.get(u16);
    if (s.perm_count > @min(s.pre_blocks, s.post_blocks)) return error.BadPermutation;
    var seen_pre = std.StaticBitSet(65536).empty;
    var seen_post = std.StaticBitSet(65536).empty;
    for (0..s.perm_count) |_| {
        const pre = try r.get(u16);
        const post = try r.get(u16);
        if (pre >= s.pre_blocks or post >= s.post_blocks or seen_pre.isSet(pre) or seen_post.isSet(post)) return error.BadPermutation;
        seen_pre.set(pre);
        seen_post.set(post);
    }
    s.code_len = try r.get(u32);
    _ = try r.take(s.code_len);
    if (r.rest.len != 0) return error.TrailingData;
    return s;
}

fn memoryOp(c: *Lower, x: ssa.Inst) CodegenError!void {
    const b = c.b;
    const a = c.a;
    switch (x.op) {
        .sfi_load8, .sfi_load64, .sfi_store8, .sfi_store64 => {
            // The index is always a scratch copy. Zero-extension must never
            // truncate an SSA value still live across the access.
            try c.read(x.lhs, .rax);
            if (x.op == .sfi_load64) return enc.sfiLoad64(b, a, .rax, .rax);
            if (x.op == .sfi_load8) {
                try enc.sfiLoad8(b, a, .r10, .rax);
                return enc.movReg64(b, a, .rax, .r10);
            }
            try c.read(x.rhs, .r10);
            if (x.op == .sfi_store8) return enc.sfiStore8(b, a, .rax, .r10);
            return enc.sfiStore64(b, a, .rax, .r10);
        },
        else => {},
    }
    const store = x.op == .store8 or x.op == .store32 or x.op == .store64;
    const off = if (store) x.aux else x.rhs;
    var base: Reg = .r10;
    var disp: i32 = 0;
    if (c.strict) {
        const obj = switch (c.loc[x.lhs]) {
            .object => |start| start,
            else => return error.UnconfinedMemForbiddenInSfi,
        };
        const width: u32 = switch (x.op) {
            .load8, .store8 => 1,
            .load32, .store32 => 4,
            .load64, .store64 => 8,
            else => return error.UnsupportedOp,
        };
        const size = c.f.insts.get(x.lhs).lhs;
        if (off > size or width > size - off) return error.UnconfinedMemForbiddenInSfi;
        base = .rsp;
        disp = obj + @as(i32, @intCast(off));
    } else {
        try c.read(x.lhs, base);
        // x86 sign-extends disp32, while SSA offsets are unsigned.
        if (off > std.math.maxInt(i32)) {
            try enc.movImm32(b, a, .r11, off);
            try enc.addReg64(b, a, base, .r11);
        } else disp = @intCast(off);
    }
    if (store) try c.read(x.rhs, .rax);
    switch (x.op) {
        .load8 => {
            try enc.xorReg32(b, a, .rax, .rax);
            try enc.loadBase8(b, a, .rax, base, disp);
        },
        .load32 => try enc.loadBase32(b, a, .rax, base, disp),
        .load64 => try enc.loadBase64(b, a, .rax, base, disp),
        .store8 => try enc.storeBase8(b, a, .rax, base, disp),
        .store32 => try enc.storeBase32(b, a, .rax, base, disp),
        .store64 => try enc.storeBase64(b, a, .rax, base, disp),
        else => return error.UnsupportedOp,
    }
}

// Stage operands outside the allocator's register set. This also handles
// a destination that reuses the last live occurrence of either input.
fn instruction(c: *Lower, i: usize, x: ssa.Inst) CodegenError!void {
    const a = c.a;
    const b = c.b;
    switch (x.op) {
        .const_u64 => return enc.movImmAuto(b, a, .rax, c.f.constValueAt(i)),
        .copy => return c.read(x.lhs, .rax),
        .add, .sub, .mul, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .select, .gep => {},
        .udiv, .sdiv, .urem, .umulh => if (c.strict) return error.UnsupportedOp,
        else => return error.UnsupportedOp,
    }
    try c.read(x.lhs, .rax);
    if (x.op == .shl or x.op == .lsr or x.op == .asr) {
        if (c.f.insts.items(.op)[x.rhs] == .const_u64) {
            const k: u8 = @intCast(c.f.constValueAt(x.rhs) & 63);
            if (k == 0) return;
            return switch (x.op) {
                .shl => enc.shlImm64(b, a, .rax, k),
                .lsr => enc.shrImm64(b, a, .rax, k),
                .asr => enc.sarImm64(b, a, .rax, k),
                else => unreachable,
            };
        }
        if (!c.strict) {
            try c.read(x.rhs, .rcx);
            return switch (x.op) {
                .shl => enc.shlCl64(b, a, .rax),
                .lsr => enc.shrCl64(b, a, .rax),
                .asr => enc.sarCl64(b, a, .rax),
                else => unreachable,
            };
        }
        try c.read(x.rhs, .r10);
        // Each stage skips precisely one four-byte REX.W C1 instruction.
        for ([_]u8{ 1, 2, 4, 8, 16, 32 }) |bit| {
            try enc.movReg64(b, a, .r11, .r10);
            try enc.andImm64(b, a, .r11, bit);
            try enc.testReg64(b, a, .r11, .r11);
            try enc.jccRel8(b, a, .e, 4);
            switch (x.op) {
                .shl => try enc.shlImm64(b, a, .rax, bit),
                .lsr => try enc.shrImm64(b, a, .rax, bit),
                .asr => try enc.sarImm64(b, a, .rax, bit),
                else => unreachable,
            }
        }
        return;
    }
    try c.read(x.rhs, .r10);
    switch (x.op) {
        .add => try enc.addReg64(b, a, .rax, .r10),
        .sub => try enc.subReg64(b, a, .rax, .r10),
        .mul => try enc.imulReg64(b, a, .rax, .r10),
        .bit_and => try enc.andReg64(b, a, .rax, .r10),
        .bit_or => try enc.orReg64(b, a, .rax, .r10),
        .bit_xor => try enc.xorReg64(b, a, .rax, .r10),
        .gep => {
            if (x.aux != 1) {
                try enc.movImm32(b, a, .r11, x.aux);
                try enc.imulReg64(b, a, .r10, .r11);
            }
            try enc.addReg64(b, a, .rax, .r10);
        },
        .umulh => {
            try enc.mulReg64(b, a, .r10);
            try enc.movReg64(b, a, .rax, .rdx);
        },
        .udiv, .urem => {
            try enc.xorReg32(b, a, .rdx, .rdx);
            try enc.divReg64(b, a, .r10);
            if (x.op == .urem) try enc.movReg64(b, a, .rax, .rdx);
        },
        .sdiv => {
            try enc.cqo(b, a);
            try enc.idivReg64(b, a, .r10);
        },
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => {
            const cc: Cond = switch (x.op) {
                .cmp_eq => .e,
                .cmp_ne => .ne,
                .cmp_lt => .l,
                .cmp_le => .le,
                .cmp_ult => .b,
                .cmp_ule => .be,
                else => unreachable,
            };
            try enc.cmpReg64(b, a, .rax, .r10);
            try enc.movImm32(b, a, .rax, 1);
            try enc.jccRel8(b, a, cc, 5);
            try enc.movImm32(b, a, .rax, 0);
        },
        .select => {
            try c.read(x.aux, .r11);
            try enc.testReg64(b, a, .rax, .rax);
            try enc.jccRel8(b, a, .ne, 5);
            try enc.movReg64(b, a, .rax, .r11);
            try enc.jmpRel8(b, a, 3);
            try enc.movReg64(b, a, .rax, .r10);
        },
        else => unreachable,
    }
}

const Bytes = std.ArrayListUnmanaged(u8);
const Relocation = struct { end: usize, target: u32, data: bool };

// x86 measures rel32 from the end of the instruction, including its displacement.
fn patch(b: *Bytes, end: usize, target: usize) CodegenError!void {
    if (end < 4 or end > b.items.len) return error.BranchOutOfRange;
    const delta = @as(i128, target) - @as(i128, end);
    const rel = std.math.cast(i32, delta) orelse return error.BranchOutOfRange;
    std.mem.writeInt(i32, b.items[end - 4 ..][0..4], rel, .little);
}

pub fn compileModule(a: Allocator, m: *const ssa.Module, mode: CodegenMode) CodegenError!CompiledModule {
    var out: CompiledModule = .{};
    errdefer out.deinit(a);
    var refs: std.ArrayListUnmanaged(Relocation) = .empty;
    defer refs.deinit(a);
    const count = m.functions.items.len;
    try out.fn_byte_offsets.ensureTotalCapacity(a, count);
    try out.fn_byte_lens.ensureTotalCapacity(a, count);
    try out.fn_frame_sizes.ensureTotalCapacity(a, count);

    for (m.functions.items) |*f| {
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const tmp = arena.allocator();
        var c = Lower{
            .a = a,
            .tmp = tmp,
            .b = &out.bytes,
            .f = f,
            .strict = mode.isSfi(),
            .refs = &refs,
            .loc = try tmp.alloc(Location, f.insts.len),
        };
        const start = out.code_len;
        try c.run();
        out.code_len = std.math.cast(u32, out.bytes.items.len) orelse return error.BranchOutOfRange;
        out.fn_byte_offsets.appendAssumeCapacity(start);
        out.fn_byte_lens.appendAssumeCapacity(out.code_len - start);
        out.fn_frame_sizes.appendAssumeCapacity(std.math.cast(u16, c.frame) orelse return error.FrameTooLarge);
    }

    const data_start = std.mem.alignForward(usize, out.bytes.items.len, m.rodata_alignment);
    while (out.bytes.items.len < data_start) try out.bytes.append(a, 0x90); // NOP
    out.code_len = std.math.cast(u32, data_start) orelse return error.BranchOutOfRange;
    if (m.rodata.items.len > std.math.maxInt(usize) - out.bytes.items.len) return error.RipOutOfRange;
    try out.bytes.appendSlice(a, m.rodata.items);
    for (refs.items) |ref| {
        const target: usize = if (ref.data) blk: {
            if (ref.target > m.rodata.items.len) return error.RipOutOfRange;
            break :blk @as(usize, out.code_len) + ref.target;
        } else blk: {
            if (ref.target >= count) return error.UnsupportedOp;
            break :blk out.fn_byte_offsets.items[ref.target];
        };
        patch(&out.bytes, ref.end, target) catch |err| {
            // CALL ends in E8 rel32. LEA ends in ModRM(r/m=5) rel32.
            if (ref.end >= 5 and out.bytes.items[ref.end - 5] == 0xe8) return err;
            return error.RipOutOfRange;
        };
    }

    // Vtable entries hold signed offsets relative to the slot itself.
    const rodata = out.bytes.items[out.code_len..];
    for (m.vtable_entries.items) |slot| {
        if (slot.callee >= count or slot.rodata_offset > rodata.len or rodata.len - slot.rodata_offset < 4) return error.UnsupportedOp;
        const delta = @as(i64, out.fn_byte_offsets.items[slot.callee]) - out.code_len - slot.rodata_offset;
        std.mem.writeInt(i32, rodata[slot.rodata_offset..][0..4], std.math.cast(i32, delta) orelse return error.RipOutOfRange, .little);
    }
    return out;
}

const abi = [_]Reg{ .rdi, .rsi, .rdx, .rcx, .r8, .r9 };
const preserved = [_]Reg{ .rbx, .r12, .r13, .r14, .r15 };
const Location = union(enum) { reg: Reg, spill: i32, object: i32 };
const Edge = struct { end: usize, block: ?u32 };
const Lower = struct {
    a: Allocator,
    tmp: Allocator,
    b: *Bytes,
    f: *const ssa.Function,
    strict: bool,
    refs: *std.ArrayListUnmanaged(Relocation),
    loc: []Location,
    edges: std.ArrayListUnmanaged(Edge) = .empty,
    frame: i32 = 0,
    saves: [5]?i32 = @splat(null),
    fuel: bool = false,
    fn reserve(c: *Lower, size: u32, alignment: u32) !i32 {
        if (size > 65520 or alignment > 16 or !std.math.isPowerOfTwo(alignment)) return error.FrameTooLarge;
        const off = std.mem.alignForward(u32, @intCast(c.frame), alignment);
        if (off + size > 65520) return error.FrameTooLarge;
        c.frame = @intCast(off + size);
        return @intCast(off);
    }
    fn plan(c: *Lower) !void {
        const ops = c.f.insts.items(.op);
        var calls = false;
        var sandbox = false;
        for (ops) |op| switch (op) {
            .call, .call_indirect => {
                if (c.strict) return error.DirectCallForbiddenInSfi;
                calls = true;
            },
            .syscall => {
                if (c.strict) return error.SyscallForbiddenInSfi;
                calls = true;
            },
            .global_addr, .extern_addr => return if (c.strict) error.UnconfinedMemForbiddenInSfi else error.UnsupportedOp,
            .sfi_load8, .sfi_load64, .sfi_store8, .sfi_store64 => sandbox = true,
            else => {},
        };
        const leaf = [_]Reg{ .rdi, .rsi, .r8, .r9 } ++ preserved;
        const pool: []const Reg = if (c.strict) &abi else leaf[@as(usize, if (calls) 4 else 0) .. leaf.len - @as(usize, @intFromBool(sandbox))];
        // Keep stable homes across CFG edges (including parallel phi moves).
        // Straight-line code can recycle a register after its final read.
        const last = try c.tmp.alloc(usize, ops.len);
        @memset(last, ops.len);
        if (c.f.blocks.items.len == 1 and ops.len != 0 and ops[ops.len - 1] == .ret) {
            for (ops, 0..) |op, i| {
                const x = c.f.insts.get(i);
                last[i] = i;
                switch (op) {
                    .copy, .load8, .load32, .load64, .sfi_load8, .sfi_load64, .ret => if (x.lhs != ssa.NONE) {
                        last[x.lhs] = i;
                    },
                    .call, .call_indirect, .syscall => {
                        for (c.f.callArgsOf(i)) |v| last[v] = i;
                        if (op == .call_indirect) last[x.aux] = i;
                    },
                    .select => {
                        last[x.lhs] = i;
                        last[x.rhs] = i;
                        last[x.aux] = i;
                    },
                    .store8, .store32, .store64, .sfi_store8, .sfi_store64, .gep => {
                        last[x.lhs] = i;
                        last[x.rhs] = i;
                    },
                    else => if (op.isBinary()) {
                        last[x.lhs] = i;
                        last[x.rhs] = i;
                    },
                }
            }
        }
        var busy: [16]usize = @splat(0);
        // Bind parameters first so no incoming argument can be overwritten.
        for ([_]bool{ true, false }) |params| for (ops, 0..) |op, i| {
            if ((op == .param) != params or !op.producesValue()) continue;
            const x = c.f.insts.get(i);
            if (op == .stack_alloc) {
                c.loc[i] = .{ .object = try c.reserve(@max(8, x.lhs), @max(8, x.rhs)) };
                continue;
            }
            if (params and x.aux >= abi.len) return error.TooManyCallArgs;
            for (pool) |r| {
                if (params and !calls and r != abi[x.aux] and r != .rbx and @backingInt(r) < 12) continue;
                const k = @backingInt(r);
                if (busy[k] > (if (params) @as(usize, 0) else i)) continue;
                busy[k] = @max(1, last[i]);
                c.loc[i] = .{ .reg = r };
                for (preserved, 0..) |p, j| if (p == r and c.saves[j] == null) {
                    c.saves[j] = try c.reserve(8, 8);
                };
                break;
            } else c.loc[i] = .{ .spill = try c.reserve(8, 8) };
        };
        c.frame = @intCast(std.mem.alignForward(u32, @intCast(c.frame), 16));
    }

    fn read(c: *Lower, v: u32, r: Reg) !void {
        switch (c.loc[v]) {
            .reg => |s| if (s != r) try enc.movReg64(c.b, c.a, r, s),
            .spill => |d| try enc.loadRsp64(c.b, c.a, r, d),
            .object => |d| {
                if (c.strict) return error.UnconfinedMemForbiddenInSfi;
                try enc.leaRspDisp(c.b, c.a, r, d);
            },
        }
    }
    fn put(c: *Lower, i: usize, r: Reg) !void {
        switch (c.loc[i]) {
            .reg => |d| if (d != r) try enc.movReg64(c.b, c.a, d, r),
            .spill => |d| try enc.storeRsp64(c.b, c.a, r, d),
            .object => return error.UnsupportedOp,
        }
    }
    fn finish(c: *Lower) !void {
        for (c.saves, 0..) |off, j| if (off) |d| try enc.loadRsp64(c.b, c.a, preserved[j], d);
        if (c.frame != 0) try enc.addImm64(c.b, c.a, .rsp, c.frame);
        if (!c.strict) try enc.popReg(c.b, c.a, .rbp);
        try enc.ret(c.b, c.a);
    }
    fn edge(c: *Lower, from: usize, to: u32) !void {
        const block = c.f.blocks.items[to];
        const Move = struct { dst: usize, src: ?u32 };
        var moves: std.ArrayListUnmanaged(Move) = .empty;
        for (block.inst_start..block.inst_end) |i| {
            if (c.f.insts.items(.op)[i] != .phi) continue;
            for (c.f.phiArgsOf(i)) |inc| if (inc.block == from) {
                if (inc.value != i) try moves.append(c.tmp, .{ .dst = i, .src = inc.value });
                break;
            };
        }
        // Break cycles by redirecting every use of one source to r11.
        while (moves.items.len != 0) {
            for (moves.items, 0..) |m, j| {
                for (moves.items) |other| {
                    if (other.src != null and other.src.? == m.dst) break;
                } else {
                    if (m.src) |v| try c.read(v, .rax);
                    try c.put(m.dst, if (m.src == null) .r11 else .rax);
                    _ = moves.swapRemove(j);
                    break;
                }
            } else {
                const v = moves.items[0].src.?;
                try c.read(v, .r11);
                for (moves.items) |*m| if (m.src == v) {
                    m.src = null;
                };
            }
        }
        if (c.strict and to <= from) {
            c.fuel = true;
            try enc.sfiSubFuel(c.b, c.a, 1);
            try enc.jccRel32(c.b, c.a, .l, 0);
            try c.edges.append(c.tmp, .{ .end = c.b.items.len, .block = null });
        }
        try enc.jmpRel32(c.b, c.a, 0);
        try c.edges.append(c.tmp, .{ .end = c.b.items.len, .block = to });
    }

    fn run(c: *Lower) !void {
        try c.plan();
        const b = c.b;
        const a = c.a;
        if (!c.strict) {
            try enc.pushReg(b, a, .rbp);
            try enc.movReg64(b, a, .rbp, .rsp);
        }
        if (c.frame != 0) try enc.subImm64(b, a, .rsp, c.frame);
        for (c.saves, 0..) |off, j| if (off) |d| try enc.storeRsp64(b, a, preserved[j], d);
        for (c.f.insts.items(.op), 0..) |op, i| if (op == .param) try c.put(i, abi[c.f.insts.items(.aux)[i]]);
        const starts = try c.tmp.alloc(usize, c.f.blocks.items.len);
        for (c.f.blocks.items, 0..) |blk, id| {
            starts[id] = b.items.len;
            for (blk.inst_start..blk.inst_end) |i| {
                const x = c.f.insts.get(i);
                switch (x.op) {
                    .block, .param, .nop, .stack_alloc, .phi => continue,
                    .jump => try c.edge(id, x.aux),
                    .branch => {
                        try c.read(x.lhs, .rax);
                        try enc.testReg64(b, a, .rax, .rax);
                        try enc.jccRel32(b, a, .e, 0);
                        const end = b.items.len;
                        try c.edge(id, x.rhs);
                        try patch(b, end, b.items.len);
                        try c.edge(id, x.aux);
                    },
                    .ret => {
                        if (x.lhs != ssa.NONE) try c.read(x.lhs, .rax);
                        try c.finish();
                    },
                    .load8, .load32, .load64, .store8, .store32, .store64, .sfi_load8, .sfi_load64, .sfi_store8, .sfi_store64 => try memoryOp(c, x),
                    .fn_ptr, .str_ptr => {
                        if (c.strict) return error.UnsupportedOp;
                        try enc.leaRipRel32(b, a, .rax, 0);
                        try c.refs.append(a, .{ .end = b.items.len, .target = if (x.op == .str_ptr) x.lhs else x.aux, .data = x.op == .str_ptr });
                    },
                    .call, .call_indirect, .syscall => {
                        const args = c.f.callArgsOf(i);
                        if (args.len > 6) return error.TooManyCallArgs;
                        for (args, 0..) |v, j| try c.read(v, if (x.op == .syscall and j == 3) .r10 else abi[j]);
                        if (x.op == .syscall) {
                            try enc.movImm32(b, a, .rax, x.aux);
                            try enc.syscall(b, a);
                        } else if (x.op == .call_indirect) {
                            try c.read(x.aux, .r11);
                            try enc.callReg64(b, a, .r11);
                        } else {
                            try enc.callRel32(b, a, 0);
                            try c.refs.append(a, .{ .end = b.items.len, .target = x.aux, .data = false });
                        }
                    },
                    else => try instruction(c, i, x),
                }
                if (x.op.producesValue()) try c.put(i, .rax);
            }
        }
        const exit = b.items.len;
        if (c.fuel) try c.finish();
        for (c.edges.items) |e| try patch(b, e.end, if (e.block) |id| starts[id] else exit);
    }
};
