const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa/mod.zig");
/// IXTV1 structural checks do not establish translation equivalence.
const verify_packet = @import("../verify_packet.zig");
pub const IXTV1_MAGIC = verify_packet.MAGIC;
pub const IXTV1_VERSION = verify_packet.VERSION;
const mem = std.mem;
pub const ISA_X86_64: u8 = 2;
pub const FLAGS_STRICT_SFI = verify_packet.FLAGS_STRICT_SFI;
pub const Ixtv1Summary = verify_packet.PacketSummary;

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
            return mem.readInt(T, (try r.take(n))[0..n], .little);
        }

        fn args(r: *Reader) !void {
            _ = try r.take(2 * @as(usize, try r.get(u8)));
        }

        fn graph(r: *Reader) !u16 {
            const count = try r.get(u16);
            if (count == 0) return error.MissingEntry;
            for (0..count) |b| {
                const header = try r.take(5);
                if (mem.readInt(u16, header[0..2], .little) != b) return error.BadBlock;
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
        mem.writeInt(u16, &buf, value, .little);
        try list.appendSlice(gpa, &buf);
    }

    fn field(bytes: []const u8, offset: usize) u16 {
        return mem.readInt(u16, bytes[offset..][0..2], .little);
    }
};

pub fn emitIxtv1Packet(
    gpa: Allocator,
    pre_fn: *const ssa.Function,
    post_fn: *const ssa.Function,
    code_bytes: []const u8,
    frame_size: u32,
) ![]u8 {
    if (frame_size > 65520 or frame_size % 16 != 0) return error.BadFrame;
    const len = std.math.cast(u32, code_bytes.len) orelse return error.PacketOverflow;
    // Reuse the canonical graph lowering and loop-expanded live intervals.
    // Only the prefix through the interval table survives. Reassign every
    // location before serializing x86 frame metadata and variable-width code.
    const template = try verify_packet.emitFromSsa(gpa, pre_fn, post_fn, &.{}, frame_size);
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
    mem.sort(u16, order, live, Compare.less);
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
        mem.writeInt(u16, template[at + 3 ..][0..2], location, .little);
    }
    // Block arguments can reorder wire IDs. Keep spill slots in allocation order.
    const records = mem.bytesAsSlice([9]u8, template[table..prefix]);
    mem.sort([9]u8, records, {}, Compare.byWireId);
    for (records, 0..) |*record, i| {
        if (i > 0 and Packet.field(&records[i - 1], 0) == Packet.field(record, 0)) return error.BadValue;
    }
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    try out.appendSlice(gpa, template[0..prefix]);
    try out.append(gpa, 0);
    try Packet.put(&out, gpa, @max(@as(u16, @intCast(frame_size)), mem.alignForward(u16, spills * 8, 16)));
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
    mem.writeInt(u32, &buf, len, .little);
    try out.appendSlice(gpa, &buf);
    try out.appendSlice(gpa, code_bytes);
    return out.toOwnedSlice(gpa);
}

pub fn verifyIxtv1Packet(bytes: []const u8) !Ixtv1Summary {
    var r = Packet.Reader{ .rest = bytes };
    if (!mem.eql(u8, try r.take(IXTV1_MAGIC.len), IXTV1_MAGIC)) return error.BadMagic;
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
            0 => if (mem.indexOfScalar(u16, &Packet.regs, Packet.field(v, 3)) == null) return error.BadRegister,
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
        if (Packet.field(v, 0) != id or v[2] != 1 or Packet.field(v, 3) != slot or !mem.eql(u8, v[5..9], record[4..])) {
            return error.BadSpill;
        }
    }
    s.perm_count = try r.get(u16);
    if (s.perm_count > @min(s.pre_blocks, s.post_blocks)) return error.BadPermutation;
    var seen_pre = std.StaticBitSet(65536).empty;
    var seen_post = std.StaticBitSet(65536).empty;
    for (0..s.perm_count) |_| {
        const pre = try r.get(u16);
        const post = try r.get(u16);
        if (pre >= s.pre_blocks or post >= s.post_blocks or seen_pre.isSet(pre) or seen_post.isSet(post)) {
            return error.BadPermutation;
        }
        seen_pre.set(pre);
        seen_post.set(post);
    }
    s.code_len = try r.get(u32);
    _ = try r.take(s.code_len);
    if (r.rest.len != 0) return error.TrailingData;
    return s;
}
