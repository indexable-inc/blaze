const ssa = @import("../ssa/mod.zig");
const std = @import("std");
const Allocator = std.mem.Allocator;
const ValueId = ssa.ValueId;
const NONE = ssa.NONE;

pub const GvnKey = struct {
    op: u8,
    ty: u8,
    lhs: u32,
    rhs: u32,
    aux: u32,

    inline fn hash(self: GvnKey) u64 {
        var h: u64 = (@as(u64, self.op) << 56) ^ (@as(u64, self.ty) << 48) ^
            (@as(u64, self.lhs) *% 0x9E37_79B9_7F4A_7C15) ^
            (@as(u64, self.rhs) *% 0xBF58_476D_1CE4_E5B9) ^
            (@as(u64, self.aux) *% 0x94D0_49BB_1331_11EB);
        h ^= h >> 30;
        h *%= 0xBF58_476D_1CE4_E5B9;
        h ^= h >> 27;
        return h;
    }

    inline fn eql(a: GvnKey, b: GvnKey) bool {
        return a.op == b.op and a.ty == b.ty and a.lhs == b.lhs and a.rhs == b.rhs and a.aux == b.aux;
    }
};

pub const GvnSlot = struct {
    key: GvnKey = .{ .op = 0, .ty = 0, .lhs = 0, .rhs = 0, .aux = 0 },
    val: ValueId = NONE,
};

pub inline fn gvnLookup(slots: []const GvnSlot, mask: usize, key: GvnKey) ValueId {
    var idx: usize = @intCast(key.hash() & mask);
    while (true) {
        const s = slots[idx];
        if (s.val == NONE) return NONE;
        if (GvnKey.eql(s.key, key)) return s.val;
        idx = (idx + 1) & mask;
    }
}

pub inline fn gvnInsert(
    slots: []GvnSlot,
    mask: usize,
    undo: *std.ArrayListUnmanaged(u32),
    alloc: Allocator,
    key: GvnKey,
    val: ValueId,
) !void {
    var idx: usize = @intCast(key.hash() & mask);
    while (slots[idx].val != NONE) {
        if (GvnKey.eql(slots[idx].key, key)) return;
        idx = (idx + 1) & mask;
    }
    slots[idx] = .{ .key = key, .val = val };
    try undo.append(alloc, @intCast(idx));
}
