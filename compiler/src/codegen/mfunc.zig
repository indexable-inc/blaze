//! Function-wide SSA positions survive physical allocation and its proof.
//! Only selected rows need operand writes.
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
    cmp_value, // joined comparisons whose truth value is the result
    cmp_flags, // no result but the flags, which every reader still finds
    flag_branch, // asks the flags that an earlier row left
    flag_select,
    ldr_index,
    str_index,
    add,
    sub,
    and_,
    orr,
    eor,
    ubfx, // of one operand, as the next one is
    sbfx,
    bic, // these three take the inverse of the second operand
    orn,
    eon,
    minus, // a sum with the negative of a value
    extr,
    fp,
    neon,
    adds_flags, // a sum or a difference, whose carry stays in the flags for every reader
    subs_flags,
    signed_value, // a signed sum or difference with its overflow test saved as a boolean
    adds_adc,
    subs_sbc,
};

pub const Shift = packed struct(u8) {
    amount: u6 = 0,
    how: Kind = .lsl,

    pub const Kind = enum(u2) { lsl, lsr, asr, ror };
};

pub const Float = packed struct(u20) {
    pub const Input = packed struct(u6) {
        /// Zero uses the regular scratch register. Otherwise the first read fills
        /// this register and subsequent reads use the copy already there.
        reg: u5 = 0,
        ready: bool = false,
    };

    op: enum(u3) { add, sub, mul, div, neg, sqrt },
    bank: enum(u1) { s, d },
    forward: bool = false,
    distance: u3 = 0, // possible same-bank consumer in this block
    left: Input = .{},
    right: Input = .{},
};

// Registers of promoted stack slots. Zero asks the emitter for a
// temporary, with a load or store if the operand is in memory.
pub const Vector = packed struct(u56) {
    op: ssa.VectorOp,
    lhs: u5 = 0,
    rhs: u5 = 0,
    dst: u5 = 0,
    /// Of an operation with three inputs.
    third: u5 = 0,
    rhs_lane_zero: bool = false,
    _: u3 = 0,
    lhs_off: u12 = 0,
    rhs_off: u12 = 0,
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
    field_end: u6 = 0, // inclusive high bit of UBFX and SBFX
};

const Rows = std.MultiArrayList(Inst);

pub const MFunc = struct {
    rows: Rows.Slice = .empty,

    pub fn init(a: std.mem.Allocator, blocks: []const ssa.BlockInfo) !MFunc {
        const count = if (blocks.len == 0) 0 else blocks[blocks.len - 1].inst_end;
        var rows: Rows = .empty;
        try rows.setCapacity(a, count);
        return .{ .rows = rows.slice() };
    }

    pub fn deinit(m: *MFunc, a: std.mem.Allocator) void {
        m.rows.deinit(a);
    }

    pub fn begin(m: *MFunc, first: u32, end: u32) void {
        m.rows.len = m.rows.capacity;
        @memset(m.rows.items(.op)[first..end], .expand);
    }

    pub fn op(m: *const MFunc, i: u32) Op {
        return m.rows.items(.op)[i];
    }

    pub fn set(m: *MFunc, i: u32, inst: Inst) void {
        m.rows.set(i, inst);
    }

    pub fn get(m: *const MFunc, i: u32) Inst {
        if (m.rows.len == 0 or m.op(i) == .expand) return .{ .op = .expand };
        return m.rows.get(i);
    }
};
