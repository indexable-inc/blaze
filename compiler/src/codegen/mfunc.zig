//! Selected operations retain SSA positions for the allocation proof. One
//! block is live at a time. Only selected rows need operand writes.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");

pub const VReg = enum(u32) {
    zero = ssa.NONE,
    _,

    pub fn of(v: ssa.ValueId) VReg {
        return @fromBackingInt(v);
    }

    pub fn id(v: VReg) ssa.ValueId {
        std.debug.assert(v != .zero);
        return @backingInt(v);
    }
};

pub const Op = enum(u8) {
    expand, // existing ABI, control flow, spill and other multiword sequences
    folded, // scheduled at its sole consumer
    cmp_branch,
    cmp_select,
    ldr_index,
    str_index,
    add,
    sub,
    and_,
    orr,
    eor,
    ubfx,
    extr,
    fp,
    neon,
    adds_adc,
    subs_sbc,
};

pub const Shift = packed struct(u8) {
    amount: u6 = 0,
    right: bool = false,
    _: u1 = 0,
};

pub const Float = packed struct(u8) {
    op: enum(u3) { add, sub, mul, div, neg, sqrt },
    bank: enum(u1) { s, d },
    forward: bool = false,
    _: u3 = 0,
};

// v16..v31 are promoted stack slots. Zero asks the emitter for a
// temporary, with a load or store if the operand is in memory.
pub const Vector = packed struct(u24) {
    op: ssa.VectorOp,
    lhs: u5 = 0,
    rhs: u5 = 0,
    dst: u5 = 0,
    _: u1 = 0,
};

pub const Inst = struct {
    op: Op,
    // EXTR and carry chains span a group ending at the result definition.
    result: VReg = .zero,
    lhs: VReg = .zero,
    rhs: VReg = .zero,
    shift: Shift = .{},
    fp: Float = .{ .op = .add, .bank = .d },
    vector: Vector = .{ .op = .load },
    field_end: u6 = 0, // inclusive high bit of UBFX
};

const Rows = std.MultiArrayList(Inst);

pub const MFunc = struct {
    rows: Rows.Slice = .empty,
    base: u32 = 0,

    pub fn init(a: std.mem.Allocator, blocks: []const ssa.BlockInfo) !MFunc {
        var largest: u32 = 0;
        for (blocks) |b| largest = @max(largest, b.inst_end - b.inst_start);
        var rows: Rows = .empty;
        try rows.setCapacity(a, largest);
        return .{ .rows = rows.slice() };
    }

    pub fn deinit(m: *MFunc, a: std.mem.Allocator) void {
        m.rows.deinit(a);
    }

    pub fn begin(m: *MFunc, first: u32, end: u32) void {
        m.base = first;
        std.debug.assert(end - first <= m.rows.capacity);
        m.rows.len = end - first;
        @memset(m.rows.items(.op), .expand);
    }

    pub fn op(m: *const MFunc, i: u32) Op {
        return m.rows.items(.op)[i - m.base];
    }

    pub fn set(m: *MFunc, i: u32, inst: Inst) void {
        m.rows.set(i - m.base, inst);
    }

    pub fn get(m: *const MFunc, i: u32) Inst {
        if (m.rows.len == 0 or m.op(i) == .expand) return .{ .op = .expand };
        return m.rows.get(i - m.base);
    }
};
