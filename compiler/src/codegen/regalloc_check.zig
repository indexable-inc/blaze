//! Translation validation of register allocation. One walk over the emitted
//! machine code tracks which SSA value every register and stack slot holds and
//! rejects the first instruction that reads another one. The allocator's homes
//! are a certificate: a wrong home fails here, it never weakens the check.
//! A decoder per ISA turns machine code into `Step`; nothing here calls the
//! allocator or an emitter.
//!
//! Joins need no fixpoint. A block starts with every location `in` (whatever
//! was there on entry). Reading one records a need (block, location, value);
//! needs walk backwards over the machine edges until a write settles them.
//!
//! Not covered: which operation, immediate or condition was selected.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa/mod.zig");
const Op = ssa.Op;
const Loc = @import("common.zig").Loc;
pub const Landing = @import("common.zig").Landing;
const NONE = ssa.NONE;
const debug = std.debug;
const math = std.math;
const meta = std.meta;

/// Locations: 0..31 general, 32..63 vector, 64 flags, then tracked slots.
pub const FP = 32;
const FLAGS = 64;
const SLOTS = 65;
/// Scratch opmask registers `k0..k7` (`K0 + 0 .. K0 + 7`) used within a single instruction group.
pub const K0: u8 = 244;
pub const SP: u8 = 253;
pub const ZERO: u8 = 254;
pub const NO: u8 = 255;

pub const Order = enum { none, arith, compare, choose, pick3, fma3 };
pub const Step = struct {
    kind: enum {
        nop,
        move,
        imm,
        insert,
        add,
        op,
        load,
        store,
        push,
        pop,
        mask,
        sp_set,
        sp_align,
        jump,
        jump_reg,
        cond,
        call,
        call_reg,
        ret,
        trap,
        syscall,
        /// Clears bits 128..255 of all YMM registers while preserving the low 128 bits.
        vzeroupper,
    },
    /// Successor position in code units (words or bytes).
    next: u32 = 0,
    rd: u8 = NO,
    rd2: u8 = NO,
    a: u8 = NO,
    b: u8 = NO,
    c: u8 = NO,
    base: u8 = NO,
    index: u8 = NO,
    scale: u2 = 0,
    width: u8 = 8,
    /// A load that fills what is above the value with its sign.
    signed: bool = false,
    /// `a` and `b` cannot be exchanged.
    order: Order = .none,
    /// A memory-operand arithmetic/compare/FMA load: `.any` checks the memory address against the group's load,
    /// `.ordered` additionally enforces `c` (LHS) before memory (RHS) for `sub`/`fsub`/`fdiv` and ordered 256-bit
    /// vector ops, `.fma3_f32`/`.fma3_f64` checks 256-bit FMA3 accumulator (`a == rd`), multiplicand (`c`), lane
    /// element width (W=0/W=1), and memory, `.cmp_reg_mem` enforces `.compare` with `c` (LHS) vs memory (RHS),
    /// and `.cmp_mem_reg` memory (LHS) vs `c` (RHS), `.cmp_mem_imm` memory (LHS) vs immediate `imm` (RHS),
    /// and `.bmi_mem` a post-peephole memory-operand BMI1/BMI2 GPR operation,
    /// and `.rmw_mem` a post-peephole memory-destination read-modify-write ALU operation.
    mem_arith: enum(u4) {
        none,
        any,
        ordered,
        cmp_reg_mem,
        cmp_mem_reg,
        cmp_mem_imm,
        bmi_mem,
        rmw_mem,
        fma3_f32,
        fma3_f64,
        widen_f32_f64,
    } = .none,
    /// A direct immediate-to-memory store (`s.imm` holds the exact stored value for `s.width`).
    store_imm: bool = false,
    /// The low words of `a` and `b` become the two words of vector register `rd`.
    joins: bool = false,
    /// The high word of vector register `a` moves to the low word of `rd`.
    upper: bool = false,
    /// A vector product reads just the low double of b.
    rhs_lane_zero: bool = false,
    /// An access of the shared address of an operation that also has a private one.
    shared: bool = false,
    flags_in: bool = false,
    flags_out: bool = false,
    /// Overwrites or invalidates status flags without producing a reliable condition-code value.
    flags_clobber: bool = false,
    /// Producer defines only CF and OF (e.g. x86 `mul`/`imul`); ZF/SF/PF are undefined.
    flags_ovf_only: bool = false,
    /// Consumer reads flags beyond CF/OF (e.g. ZF/SF/PF in `jz`/`jl`/`setne`/`cmove`).
    flags_need_all: bool = false,
    disp: i64 = 0,
    imm: u64 = 0,
    /// insert, mask: bits of the old value that survive.
    keep: u64 = 0,
    target: i64 = 0,
};

/// `own` is the one constant that the code of `inst` brings along and that no operand of it holds.
/// `flags`: it asks the flags for its condition, not the place of it.
pub const Mark = struct { inst: u32, pos: u32, extra: u32 = NONE, own: ?u64 = null, flags: bool = false };
pub const Jump = struct { pos: u32, target: u32 };
pub const Patch = struct { pos: u32, rd: u8 = NO, value: u32 };
pub const Patches = struct {
    call: []const Patch = &.{},
    fn_ptr: []const Patch = &.{},
    str_ptr: []const Patch = &.{},
    global_addr: []const Patch = &.{},
    extern_addr: []const Patch = &.{},
    thread_addr: []const Patch = &.{},
};

/// The calling convention, stated again on purpose instead of shared.
pub const Abi = struct {
    args: []const u8,
    /// Win64: one position counter for both register files.
    shared: bool = false,
    shadow: u32 = 0,
    sret: u8 = NO,
    result: [2]u8,
    link: u8 = NO,
    /// Bits by location. Registers a call may change, unless its mask says less.
    volatiles: u64,
    preserved: u64,
    /// Those of them of which only the low half is. `entry` is that half.
    halves: u64 = 0,
    pinned: u64 = 0,
    /// Always lost at a call, whatever the callee's mask says.
    linker: u64 = 0,
    /// Lost where a thread-local's address is made, with the flags.
    thread: u64 = 0,
    syscall_args: []const u8,
    syscall_number: u8,
    memchr: [3]u8,
    /// Address, operand, replacement of an atomic loop.
    atomic: ?[3]u8 = null,
    /// Condition and both choices of a select, or both operands of a gep.
    staged: ?[3]u8 = null,
    cas: ?[3]u8 = null,
    /// Holds the entry frame's address through the whole body.
    frame: u8 = NO,
    x86: bool = false,
};

pub const Input = struct {
    f: *const ssa.Function,
    locs: []const Loc,
    vectors: []const u5 = &.{},
    marks: []const Mark,
    starts: []const u32,
    jumps: []const Jump,
    patches: Patches = .{},
    landings: []const Landing = &.{},
    masks: ?[]const u32 = null,
    fp_masks: ?[]const u16 = null,
    abi: Abi,
    /// The convention of each `ssa.convention.Choice`, if a call here can name one.
    named: []const Abi = &.{},
    /// Offsets are relative to SP inside the body.
    entry_sp: i64,
    /// Offset of the first incoming stack argument.
    incoming: i64,
    /// Unknown distance that realigning SP adds below the entry frame.
    gap: i64 = 0,
    /// What `abi.frame` holds.
    frame: u32 = 0,
    body_end: u32,
    end: u32,
    sfi: bool = false,

    /// When non-null, block 0 and `fast_block` run before the frame prologue (at `sp == entry_sp`),
    /// and the prologue + parameter moves execute on the edge `0 -> slow_block`.
    shrink_wrap: ?ShrinkWrap = null,
    jump_tables: []const JumpTable = &.{},

    pub const ShrinkWrap = struct {
        fast_block: u32,
        slow_block: u32,
        prologue_pos: u32,
    };

    pub const JumpTable = struct {
        head: u32,
        scrutinee: u32,
        min_val: u64,
        norm_pos: u32,
        cmp_pos: u32,
        lea_pos: u32,
        jmp_pos: u32,
        table_pos: u32,
        exhaustive: bool = false,
        idx_reg: u8 = NO,
        absorbed: []const u32,
        targets: []const u32,
        default_target: u32,
    };

    /// Parsed pure single-block branch predicate on a switch scrutinee (`cmp_eq`/`cmp_ne`/`cmp_ult`/
    /// `cmp_ule` on `scrutinee` or a constant `sub`/`add` offset, or a 64-bit bitmask `(mask >> (x -% off)) & 1`).
    pub const SwitchNode = struct {
        scrutinee: u32,
        offset_inst: u32 = NONE,
        lsr_inst: u32 = NONE,
        and_inst: u32 = NONE,
        true_blk: u32,
        false_blk: u32,
        kind: Kind,

        pub const Kind = union(enum) {
            cmp: struct { op: ssa.Op, offset: u64, k: u64, swapped: bool },
            mask: struct { offset: u64, mask: u64, invert: bool },
        };

        /// Evaluates the predicate on unsigned value `v`, returning the next block or `null` if a
        /// bitmask shift count would be `>= 64`.
        pub fn step(self: SwitchNode, v: u64) ?u32 {
            switch (self.kind) {
                .cmp => |cm| {
                    const adj = v -% cm.offset;
                    const lhs_v = if (cm.swapped) cm.k else adj;
                    const rhs_v = if (cm.swapped) adj else cm.k;
                    const taken = switch (cm.op) {
                        .cmp_eq => lhs_v == rhs_v,
                        .cmp_ne => lhs_v != rhs_v,
                        .cmp_ult => lhs_v < rhs_v,
                        .cmp_ule => lhs_v <= rhs_v,
                        else => unreachable,
                    };
                    return if (taken) self.true_blk else self.false_blk;
                },
                .mask => |m| {
                    const shift = v -% m.offset;
                    if (shift >= 64) return null;
                    const bit = ((m.mask >> @intCast(shift)) & 1) != 0;
                    const taken = if (m.invert) !bit else bit;
                    return if (taken) self.true_blk else self.false_blk;
                },
            }
        }
    };

    fn peelSwitchExpr(f: *const ssa.Function, expr: u32, want_scrut: ?u32) ?struct {
        scrut: u32,
        offset: u64,
        offset_inst: u32,
    } {
        const ops = f.insts.items(.op);
        const tys = f.insts.items(.ty);
        if (expr >= ops.len) return null;
        if (want_scrut == null or expr == want_scrut.?) {
            const ty = tys[expr];
            if (!ty.isFloat() and ty != .u16 and !ty.isPair() and !ty.isVector() and ops[expr] != .const_u64) {
                if (want_scrut != null) return .{ .scrut = expr, .offset = 0, .offset_inst = NONE };
            }
        }
        const inst = f.insts.get(expr);
        if ((inst.op == .sub or inst.op == .add) and inst.ty == .u64) {
            if (inst.rhs < ops.len and
                ops[inst.rhs] == .const_u64 and
                inst.lhs < ops.len and
                ops[inst.lhs] != .const_u64)
            {
                const scrut = inst.lhs;
                if (want_scrut == null or scrut == want_scrut.?) {
                    const st = tys[scrut];
                    if (!st.isFloat() and st != .u16 and !st.isPair() and !st.isVector()) {
                        const c = f.constValueAt(inst.rhs);
                        return .{
                            .scrut = scrut,
                            .offset = if (inst.op == .sub) c else 0 -% c,
                            .offset_inst = expr,
                        };
                    }
                }
            } else if (inst.op == .add and inst.lhs < ops.len and ops[inst.lhs] == .const_u64 and
                inst.rhs < ops.len and ops[inst.rhs] != .const_u64)
            {
                const scrut = inst.rhs;
                if (want_scrut == null or scrut == want_scrut.?) {
                    const st = tys[scrut];
                    if (!st.isFloat() and st != .u16 and !st.isPair() and !st.isVector()) {
                        return .{
                            .scrut = scrut,
                            .offset = 0 -% f.constValueAt(inst.lhs),
                            .offset_inst = expr,
                        };
                    }
                }
            }
        }
        if (want_scrut == null) {
            const ty = tys[expr];
            if (!ty.isFloat() and ty != .u16 and !ty.isPair() and !ty.isVector() and ops[expr] != .const_u64) {
                return .{ .scrut = expr, .offset = 0, .offset_inst = NONE };
            }
        }
        return null;
    }

    /// Matches a pure switch-DAG branch block `b` on `want_scrut` (or discovers the scrutinee when `null`).
    pub fn matchSwitchNode(f: *const ssa.Function, b: u32, want_scrut: ?u32, allow_mask: bool) ?SwitchNode {
        const blk = f.blocks.items[b];
        if (blk.inst_end < blk.inst_start + 3) return null;
        const br_idx = blk.inst_end - 1;
        const cond_idx = blk.inst_end - 2;
        const ops = f.insts.items(.op);
        const tys = f.insts.items(.ty);
        const br = f.insts.get(br_idx);
        if (br.op != .branch or br.lhs != cond_idx or br.rhs == br.aux) return null;
        const cond = f.insts.get(cond_idx);

        // 1. Comparison predicate: `cmp_eq`, `cmp_ne`, `cmp_ult`, `cmp_ule` against a constant.
        if (cond.op == .cmp_eq or cond.op == .cmp_ne or cond.op == .cmp_ult or cond.op == .cmp_ule) {
            var expr: u32 = NONE;
            var key_id: u32 = NONE;
            var swapped = false;
            if (cond.rhs < ops.len and
                ops[cond.rhs] == .const_u64 and
                cond.lhs < ops.len and
                ops[cond.lhs] != .const_u64)
            {
                expr = cond.lhs;
                key_id = cond.rhs;
            } else if (cond.lhs < ops.len and
                ops[cond.lhs] == .const_u64 and
                cond.rhs < ops.len and
                ops[cond.rhs] != .const_u64)
            {
                expr = cond.rhs;
                key_id = cond.lhs;
                swapped = true;
            } else {
                return null;
            }
            const k = f.constValueAt(key_id);
            // Check bitmask wrapped in `cmp_eq/cmp_ne(bit_and(lsr(mask, from), 1), 0)` when `allow_mask`.
            if (allow_mask and (cond.op == .cmp_eq or cond.op == .cmp_ne) and k == 0 and
                expr < ops.len and ops[expr] == .bit_and)
            {
                if (matchBitmaskAnd(f, expr, want_scrut)) |bm| {
                    return .{
                        .scrutinee = bm.scrut,
                        .offset_inst = bm.offset_inst,
                        .lsr_inst = bm.lsr_inst,
                        .and_inst = expr,
                        .true_blk = br.rhs,
                        .false_blk = br.aux,
                        .kind = .{ .mask = .{
                            .offset = bm.offset,
                            .mask = bm.mask,
                            .invert = cond.op == .cmp_eq,
                        } },
                    };
                }
            }
            const peeled = peelSwitchExpr(f, expr, want_scrut) orelse return null;
            const expr_ty = tys[expr];
            if (expr_ty == .u32) {
                if (k > math.maxInt(u32)) return null;
            } else if (expr_ty == .u8) {
                if (k > 255) return null;
            }
            return .{
                .scrutinee = peeled.scrut,
                .offset_inst = peeled.offset_inst,
                .true_blk = br.rhs,
                .false_blk = br.aux,
                .kind = .{ .cmp = .{ .op = cond.op, .offset = peeled.offset, .k = k, .swapped = swapped } },
            };
        }

        // 2. Direct bitmask branch: `bit_and(lsr(const(mask), expr), const(1))` (from `sets.zig`).
        if (allow_mask and cond.op == .bit_and) {
            const bm = matchBitmaskAnd(f, cond_idx, want_scrut) orelse return null;
            return .{
                .scrutinee = bm.scrut,
                .offset_inst = bm.offset_inst,
                .lsr_inst = bm.lsr_inst,
                .and_inst = cond_idx,
                .true_blk = br.rhs,
                .false_blk = br.aux,
                .kind = .{ .mask = .{ .offset = bm.offset, .mask = bm.mask, .invert = false } },
            };
        }
        return null;
    }

    fn matchBitmaskAnd(f: *const ssa.Function, and_idx: u32, want_scrut: ?u32) ?struct {
        scrut: u32,
        offset: u64,
        offset_inst: u32,
        lsr_inst: u32,
        mask: u64,
    } {
        const ops = f.insts.items(.op);
        const and_inst = f.insts.get(and_idx);
        if (and_inst.op != .bit_and) return null;
        var lsr_id: u32 = NONE;
        if (and_inst.rhs < ops.len and ops[and_inst.rhs] == .const_u64 and f.constValueAt(and_inst.rhs) == 1) {
            lsr_id = and_inst.lhs;
        } else if (and_inst.lhs < ops.len and ops[and_inst.lhs] == .const_u64 and f.constValueAt(and_inst.lhs) == 1) {
            lsr_id = and_inst.rhs;
        } else {
            return null;
        }
        if (lsr_id >= ops.len or ops[lsr_id] != .lsr) return null;
        const lsr_inst = f.insts.get(lsr_id);
        if (lsr_inst.ty != .u64 or lsr_inst.lhs >= ops.len or ops[lsr_inst.lhs] != .const_u64) return null;
        const peeled = peelSwitchExpr(f, lsr_inst.rhs, want_scrut) orelse return null;
        return .{
            .scrut = peeled.scrut,
            .offset = peeled.offset,
            .offset_inst = peeled.offset_inst,
            .lsr_inst = lsr_id,
            .mask = f.constValueAt(lsr_inst.lhs),
        };
    }

    /// Sound unsigned upper bound for a 64-bit SSA integer value derived strictly from its local
    /// defining instructions. Does not follow `.copy` because x86-64 lowering rewrites bit-count
    /// and byte-swap instructions into `.copy` placeholders in the lowered function.
    pub fn scrutineeMax(f: *const ssa.Function, value: u32) ?u64 {
        return scrutineeMaxAt(f, value, 6);
    }

    fn scrutineeMaxAt(f: *const ssa.Function, value: u32, fuel: u8) ?u64 {
        const ops = f.insts.items(.op);
        if (value >= ops.len) return null;
        const ty = f.insts.items(.ty)[value];
        if (ty == .u16 or ty.isFloat() or ty.isPair() or ty.isVector()) return null;
        const x = f.insts.get(value);
        return switch (x.op) {
            .const_u64 => f.constValueAt(value),
            .load8, .sfi_load8 => 0xff,
            .load16 => 0xffff,
            .load32, .ror32 => 0xffff_ffff,
            .cmp_eq,
            .cmp_ne,
            .cmp_lt,
            .cmp_le,
            .cmp_ult,
            .cmp_ule,
            .fcmp_eq,
            .fcmp_ne,
            .fcmp_lt,
            .fcmp_le,
            .adds_c,
            .subs_b,
            => 1,
            .bit_and => blk: {
                if (fuel == 0) break :blk null;
                const lm = scrutineeMaxAt(f, x.lhs, fuel - 1);
                const rm = scrutineeMaxAt(f, x.rhs, fuel - 1);
                if (lm != null and rm != null) break :blk @min(lm.?, rm.?);
                break :blk lm orelse rm;
            },
            .lsr => blk: {
                if (fuel == 0 or x.rhs >= ops.len or ops[x.rhs] != .const_u64) break :blk null;
                const shift: u6 = @truncate(f.constValueAt(x.rhs));
                const lm = scrutineeMaxAt(f, x.lhs, fuel - 1);
                if (shift == 0) break :blk lm;
                break :blk (lm orelse math.maxInt(u64)) >> shift;
            },
            .urem => blk: {
                if (fuel == 0 or x.rhs >= ops.len or ops[x.rhs] != .const_u64) break :blk null;
                const d = f.constValueAt(x.rhs);
                if (d == 0) break :blk null;
                const lm = scrutineeMaxAt(f, x.lhs, fuel - 1);
                break :blk if (lm) |m| @min(m, d - 1) else d - 1;
            },
            .udiv => blk: {
                if (fuel == 0 or x.rhs >= ops.len or ops[x.rhs] != .const_u64) break :blk null;
                const d = f.constValueAt(x.rhs);
                if (d == 0) break :blk null;
                const lm = scrutineeMaxAt(f, x.lhs, fuel - 1);
                if (d == 1) break :blk lm;
                break :blk (lm orelse math.maxInt(u64)) / d;
            },
            .select => blk: {
                if (fuel == 0) break :blk null;
                const tm = scrutineeMaxAt(f, x.rhs, fuel - 1) orelse break :blk null;
                const fm = scrutineeMaxAt(f, x.aux, fuel - 1) orelse break :blk null;
                break :blk @max(tm, fm);
            },
            else => null,
        };
    }

    fn choice(in: *const Input, c: ssa.convention.Choice) *const Abi {
        return if (in.named.len == 0) &in.abi else &in.named[@backingInt(c)];
    }

    /// Registers that hold nothing usable after this call.
    pub fn lost(in: *const Input, i: u32) u64 {
        const abi = in.choice(in.f.callConvention(i));
        const callee = in.f.insts.items(.aux)[i];
        switch (in.f.insts.items(.op)[i]) {
            .syscall => return if (abi.link == NO)
                abi.volatiles
            else
                abi.volatiles & ~(@as(u64, 1) << @intCast(abi.link)),
            // The mask describes a return. Unwinding restores only what the convention preserves.
            .call => if (!in.f.unwinds(i) and in.f.callConvention(i) == .system)
                if (in.masks) |masks| if (callee < masks.len) {
                    // The result is the call's, also where the callee never returns and so writes none.
                    const ty = in.f.insts.items(.ty)[i];
                    const result: u64 = if (ty == .void or ty.isFloat())
                        0
                    else if (ty.isPair() and !abi.shared)
                        (@as(u64, 1) << @intCast(abi.result[0])) | (@as(u64, 1) << @intCast(abi.result[1]))
                    else
                        @as(u64, 1) << @intCast(abi.result[0]);
                    const vectors: u64 = if (in.fp_masks) |fp_masks| blk: {
                        debug.assert(fp_masks.len == masks.len);
                        const fp_res: u64 = fpResultMask(ty, abi.shared);
                        const hi_vecs = abi.volatiles & (@as(u64, 0xffff_0000) << FP);
                        const lo_vecs = ((@as(u64, fp_masks[callee]) | fp_res) << FP) & abi.volatiles;
                        break :blk lo_vecs | hi_vecs;
                    } else abi.volatiles & (@as(u64, 0xffff_ffff) << FP);
                    return (masks[callee] & abi.volatiles) | result | vectors | abi.linker;
                },
            else => {},
        }
        return abi.volatiles;
    }
};

pub const Place = union(enum) { reg: u8, high: u8, stack: u32 };
pub const Cursor = struct {
    abi: *const Abi,
    gp: usize = 0,
    fp: usize = 0,
    stack: u32 = 0,

    pub fn next(k: *Cursor, ty: ssa.IrType) Place {
        if (ty == .arm_result) return .{ .reg = k.abi.sret };
        if (ty == .quad_hi) return .{ .high = @intCast(FP + k.fp - 1) };
        const float = ty.isFloat() or ty == .quad_lo;
        const n = if (k.abi.shared) k.gp + k.fp else if (float) k.fp else k.gp;
        if (n < if (float and !k.abi.shared) 8 else k.abi.args.len) {
            if (float) k.fp += 1 else k.gp += 1;
            return .{ .reg = if (float) @intCast(FP + n) else k.abi.args[n] };
        }
        defer k.stack += 8;
        return .{ .stack = k.stack };
    }
};

/// Which XMM registers (bits 0..15) a call result writes on return.
pub fn fpResultMask(ty: ssa.IrType, shared: bool) u16 {
    return switch (ty) {
        .f32, .f64, .pair_if, .pair_fi => 0x0001,
        .pair64 => if (shared) 0x0001 else 0,
        .pair_ff => 0x0003,
        .pair_quad => 0x0101,
        .floats3 => 0x0007,
        .floats4 => 0x000f,
        else => 0,
    };
}

/// Which result register carries each word of a value that has more than one.
pub fn halfRegister(ty: ssa.IrType, half: u2) u4 {
    return switch (ty) {
        .pair_ff, .floats3, .floats4 => 8 + @as(u4, half),
        .pair_if => if (half == 0) 0 else 8,
        .pair_fi => if (half == 0) 8 else 0,
        // No register holds the high word alone: it must have been moved out.
        .pair_quad => if (half == 0) 8 else 15,
        else => half,
    };
}

/// Result register code for half `half` of a 2-part pair call under `shared` (Win64 packs `.pair64` in `xmm0`).
fn pairHalfReg(ty: ssa.IrType, shared: bool, half: u2) u4 {
    if (shared and ty == .pair64) return if (half == 0) 8 else 15;
    return halfRegister(ty, half);
}

pub const Fault = struct {
    kind: enum {
        none,
        undecodable,
        wrong_value,
        stale_scratch,
        wrong_constant,
        operand_not_read,
        operands_swapped,
        result_not_in_home,
        wrong_argument,
        wrong_return,
        callee_register_lost,
        stack_pointer,
        frame_overlap,
        wrong_edge,
        phi_not_in_home,
        value_lost_on_path,
        wrong_patch,
        unsupported,
    } = .none,
    pos: u32 = 0,
    inst: u32 = NONE,
    loc: u32 = NONE,
    want: u32 = NONE,
    have: Cell = .junk,

    pub fn format(self: Fault, w: *std.Io.Writer) std.Io.Writer.Error!void {
        try w.print("{t} at code {d}, value %{d}, location {d}, wants %{d}, holds {t} {d}", .{
            self.kind,
            self.pos,
            self.inst,
            self.loc,
            self.want,
            self.have.tag,
            self.have.val,
        });
    }
};
/// Stored code must carry the same allocation proof as a fresh build.
pub const on = true;

const clock = @import("../accel/platform.zig");
var elapsed: std.atomic.Value(u64) = .init(0);

pub fn reportTime() void {
    if (clock.timing()) debug.print("us register proof workers {d}\n", .{elapsed.swap(0, .monotonic) / 1000});
}

fn report(f: *const ssa.Function, in: Input, fault: Fault) void {
    debug.print("register allocation check: {f}\n", .{fault});
    if (fault.inst >= f.insts.len) return;
    const from = fault.inst -| 12;
    for (from..@min(from + 24, f.insts.len)) |i| {
        const x = f.insts.get(i);
        debug.print("  %{d} {t} {t} {d} {d} {d} home {t} {d}\n", .{
            i,                                   x.op,
            x.ty,                                @as(i64, @as(i32, @bitCast(x.lhs))),
            @as(i64, @as(i32, @bitCast(x.rhs))), @as(i64, @as(i32, @bitCast(x.aux))),
            in.locs[i].tag,                      in.locs[i].val,
        });
    }
}

pub const Error = error{ WrongAllocation, OutOfMemory };

const SignatureFault = struct {
    caller: usize,
    aux: u32,
    inst: usize,
    wrong: usize,
    args_len: usize,
    got: ssa.IrType,
    want: ssa.IrType,
};

fn checkCallerSignatures(funcs: []const ssa.Function, caller: usize) ?SignatureFault {
    const f = &funcs[caller];
    const types = f.insts.items(.ty);
    for (f.insts.items(.op), f.insts.items(.aux), types, 0..) |op, aux, ty, i| {
        if (op != .call or aux >= funcs.len) continue;
        const callee = &funcs[aux];
        if (callee.machine != null and callee.param_count == 0 and callee.ret_type == .void) continue;
        const args = f.callArgsOf(@intCast(i))[@intFromBool(ty.isPair())..];
        const wrong: usize = for (args, 0..) |v, k| {
            if (k >= callee.param_count or !types[v].sameRegister(callee.param_types[k])) break k;
        } else if (args.len != callee.param_count or (ty != .void and !ty.sameRegister(callee.ret_type)))
            args.len
        else
            continue;
        return .{
            .caller = caller,
            .aux = aux,
            .inst = i,
            .wrong = wrong,
            .args_len = args.len,
            .got = if (wrong < args.len) types[args[wrong]] else ty,
            .want = if (wrong < callee.param_count) callee.param_types[wrong] else callee.ret_type,
        };
    }
    return null;
}

fn reportSignatureFault(fault: SignatureFault) Error {
    debug.print(
        "function {d} calls {d} at %{d}: argument {d} of {d} (the last is the result) is not in the register that the callee reads: {t} {t}\n",
        .{
            fault.caller,
            fault.aux,
            fault.inst,
            fault.wrong,
            fault.args_len,
            fault.got,
            fault.want,
        },
    );
    return error.WrongAllocation;
}

/// The proof of one function takes both ends of a call from the types there. Here they are the same:
/// a word that the caller leaves in a general register is not read from a vector one.
/// Every build asks, as it costs one look at each argument and a program that fails it computes with other values.
pub fn signatures(m: *const ssa.Module) Error!void {
    const timer = clock.Timer.start();
    defer timer.report("call signatures");
    const funcs = m.functions.items;
    const chunk_fns: usize = 512;
    const pool = @import("../fast/work_pool.zig");
    const lease = if (funcs.len >= chunk_fns) pool.acquireSharedPool() catch null else null;
    defer if (lease) |owned| owned.release();
    if (lease) |owned| {
        const workers = owned.pool;
        const n_chunks = funcs.len / chunk_fns + @intFromBool(funcs.len % chunk_fns != 0);
        var first_caller: std.atomic.Value(usize) = .init(math.maxInt(usize));
        var lane_faults: [64]?SignatureFault = @splat(null);
        const Scan = struct {
            funcs: []const ssa.Function,
            first_caller: *std.atomic.Value(usize),
            lane_faults: *[64]?SignatureFault,

            fn run(ctx: *const @This(), chunk: usize, wc: *pool.WorkerCtx) void {
                const lo = chunk * chunk_fns;
                if (lo >= ctx.first_caller.load(.monotonic)) return;
                const hi = @min(lo + chunk_fns, ctx.funcs.len);
                for (lo..hi) |caller| {
                    if (checkCallerSignatures(ctx.funcs, caller)) |fault| {
                        _ = ctx.first_caller.fetchMin(caller, .monotonic);
                        const slot = &ctx.lane_faults[wc.worker_id];
                        if (slot.* == null or caller < slot.*.?.caller) slot.* = fault;
                        return;
                    }
                }
            }
        };
        const sctx: Scan = .{
            .funcs = funcs,
            .first_caller = &first_caller,
            .lane_faults = &lane_faults,
        };
        workers.parallelForSteal(n_chunks, &sctx, Scan.run);
        const winner = first_caller.load(.monotonic);
        if (winner < funcs.len) {
            var best: ?SignatureFault = null;
            for (lane_faults[0..workers.threadCount()]) |maybe| {
                if (maybe) |fault| {
                    if (best == null or fault.caller < best.?.caller) best = fault;
                }
            }
            return reportSignatureFault(best.?);
        }
        return;
    }
    for (0..funcs.len) |caller| {
        if (checkCallerSignatures(funcs, caller)) |fault| return reportSignatureFault(fault);
    }
}

const Tag = enum(u4) {
    junk,
    in,
    id,
    temp,
    res,
    constant,
    addr,
    mem,
    entry,
    entry_high,
    arg,
    object,
    undef,
    joined,
    low,
    low32,
};

fn fitsIn32(ty: ssa.IrType) bool {
    return ty == .i1 or ty == .u8 or ty == .u16 or ty == .u32 or ty == .f32;
}

/// `low`: only the low half of what the location had where the block begins, as a call leaves it.
/// `deps`: operands of the current group this value was computed from.
const Const = union(enum) {
    bits: u64,
    fn_ptr: u32,
    str_ptr: u32,
    global_addr: u32,
    extern_addr: u32,
};

pub const Cell = packed struct(u64) {
    tag: Tag,
    deps: u28 = 0,
    val: u32 = 0,
    const junk: Cell = .{ .tag = .junk };

    fn same(a: Cell, b: Cell) bool {
        return a.tag == b.tag and a.val == b.val;
    }
};
const FROM_CALL: u28 = 1 << 27;

const Need = struct { block: u32, loc: u32, next: u32, inst: u32, pos: u32 };
const Slot = struct { loc: u32, cell: Cell };
const Exit = struct {
    block: u32,
    target: u32,
    mask: u64,
    cells: u32,
    body: [2]u32,
    edge: [2]u32,
    upper_lost: u32 = 0,
    upper256_lost: u32 = 0,
};
const Regs = [65]Cell;
const entry_regs = blk: {
    var r: Regs = undefined;
    for (r[0..64], 0..) |*c, i| c.* = .{ .tag = .in, .val = i };
    r[FLAGS] = .junk;
    break :blk r;
};

/// State at the start of a block, before anything is known.
fn unknown(in: Input) State {
    var s = State{ .regs = entry_regs, .written = 0, .sp = 0, .guard = 0, .live = true };
    if (in.abi.frame != NO) s.regs[in.abi.frame] = .{ .tag = .addr, .val = in.frame };
    return s;
}

const State = struct {
    regs: Regs,
    kmask: [8]Cell = @splat(.junk),
    /// Vector width in bytes (`16`, `32`, `64`) of the compare that produced each opmask register.
    kmask_width: [8]u8 = @splat(0),
    written: u64,
    sp: i64,
    guard: u28,
    live: bool,
    /// FP registers (`0..31`) whose last write in this block wrote a wide (`width >= 32`) value.
    wide_fp: u32 = 0,
    /// FP registers (`0..31`) whose last write in this block wrote a 512-bit (`width >= 64`) value.
    wide512_fp: u32 = 0,
    /// Proven constant-fill width in bytes (`0`, `16`, `32`, `64`) for each FP register (`0..31`).
    const_fp_width: [32]u8 = @splat(0),
    /// FP registers (`0..31`) whose upper 128 bits were cleared (`vzeroupper` or a `<32B` write) since block entry.
    upper_lost: u32 = 0,
    /// FP registers (`0..31`) whose upper 256 bits were cleared (`vzeroupper` or a `<64B` write) since block entry.
    upper256_lost: u32 = 0,
    /// FP registers (`0..31`) still carrying the intact upper 64 bits of a `.res(8)` call result.
    res_upper_ok: u32 = 0,
    /// True when the current `FLAGS` cell was produced by an instruction defining only CF/OF (`mul`/`imul`).
    flags_ovf_only: bool = false,
};

/// Whether the machine code of a block's last instruction leaves for other blocks.
fn closes(op: Op) bool {
    return switch (op.terminator() orelse return false) {
        .jump, .branch, .unwind => true,
        .ret, .trap => false,
    };
}

fn List(comptime T: type) type {
    return std.ArrayListUnmanaged(T);
}

pub fn For(comptime Isa: type) type {
    return struct {
        const Self = @This();
        a: Allocator,
        in: Input,
        isa: Isa,
        fault: Fault = .{},
        ops: []const Op,
        lhs: []const u32,
        rhs: []const u32,
        aux: []const u32,

        s: State = undefined,
        pos: u32 = 0,
        block: u32 = NONE,
        jump: usize = 0,
        landing: usize = 0,
        used: [@typeInfo(Patches).@"struct".field_names.len]usize = @splat(0),
        ever: u64 = 0,

        // Frame split: tracked below `lo` and from `hi`, objects between.
        lo: u32 = 0,
        hi: u32 = 0,
        slots: []Cell = &.{},
        slot_epoch: []u32 = &.{},
        epoch: u32 = 0,
        touched: List(u32) = .empty,
        undo: List(Slot) = .empty,
        in_edge: bool = false,

        consts: List(Const) = .empty,
        /// Words of the vector registers that calls, returns and entry code fill by halves.
        joined: List([2]Cell) = .empty,
        deferred: []bool,
        pending_vec_loads: [8]struct { slot: u32, load_inst: u32 } = undefined,
        pending_vec_count: u8 = 0,
        group_deps: []u28,
        absorbed: []bool,
        jt_by_head: []u32,
        param_abi: []u32,

        // Current group.
        first: u32 = 0,
        last: u32 = 0,
        fp_chain_pos: u32 = 0,
        fp_chain_val: u32 = NONE,
        vec_mem: ?struct {
            slot: u32,
            load_inst: u32,
            addr: u32,
            mem_deps: u28,
            other_deps: u28,
            arg_idx: u8,
            consumed: bool = false,
        } = null,
        begin: u32 = 0,
        const_begin: u32 = 0,
        /// Registers written since this operation began.
        overwritten: u64 = 0,
        ids: [27]u32 = undefined,
        n: u5 = 0,
        /// Constants equal to an earlier operand, whose bit they share. Each has a home of its own.
        twins: [27]struct { v: u32, bit: u28 } = undefined,
        n_twins: usize = 0,
        const_leaves: u28 = 0,
        must: u28 = 0,
        seen: u28 = 0,
        pairs: [8]struct { order: Order, l: u28, r: u28, either: bool } = undefined,
        n_pairs: usize = 0,
        stores: [4]struct { l: u28, r: u28, width: u8 } = undefined,
        n_stores: usize = 0,
        /// The operand that a shared access goes through, if the operation has two addresses.
        shared: u28 = 0,
        /// The low and the high word of a pair, and where a target without vector registers puts them.
        words: ?struct { data: [2]u28, to: u32 } = null,
        pick3: ?struct { mask: u28, yes: u28, no: u28 } = null,
        fma3: ?struct { acc: u28, mul0: u28, mul1: u28 } = null,
        lane_scalar: ?u32 = null,
        stored: usize = 0,
        halves: u4 = 0,
        called: bool = false,
        mem_alu_narrow32: bool = false,
        own_consts: bool = false,
        from_flags: bool = false,
        /// What the condition of the last member depends on.
        asked: u28 = 0,
        own: ?u64 = null,
        returned: bool = false,
        /// The bound that a byte fill reads although it is no operand.
        extra: u28 = 0,
        forks: List(struct { pos: u32, s: State }) = .empty,
        loops: List(struct {
            head: u32,
            tail: u32,
            writes: u64,
            kmask_writes: u8,
            kmask_min_width: [8]u8,
            narrow_fp: u32,
            narrow256_fp: u32,
            flags: bool,
        }) = .empty,

        exits: List(Exit) = .empty,
        cells: List(Cell) = .empty,
        finals: List(Slot) = .empty,
        body: [2]u32 = .{ 0, 0 },
        needs: List(Need) = .empty,
        heads: []u32,
        returns: List(struct { block: u32, regs: u64 }) = .empty,
        trap_link: ?Cell = null,

        pub fn prove(a: Allocator, in: Input, isa: Isa) Error!void {
            const timer = clock.Timer.start();
            defer if (timer.started != 0) {
                _ = elapsed.fetchAdd(clock.now() - timer.started, .monotonic);
            };
            var fault: Fault = .{};
            run(a, in, isa, &fault) catch |err| {
                if (err == error.WrongAllocation) report(in.f, in, fault);
                return err;
            };
        }

        pub fn run(a: Allocator, in: Input, isa: Isa, fault: *Fault) Error!void {
            const n = in.f.insts.len;
            const heads = try a.alloc(u32, 2 * n + 128);
            @memset(heads, NONE);
            const deferred = try a.alloc(bool, n);
            @memset(deferred, false);
            const nb = in.f.blocks.items.len;
            const absorbed = try a.alloc(bool, nb);
            @memset(absorbed, false);
            const jt_by_head = try a.alloc(u32, nb);
            @memset(jt_by_head, NONE);
            const param_abi = try a.alloc(u32, in.f.param_count);
            @memset(param_abi, NONE);
            var c = Self{
                .a = a,
                .in = in,
                .isa = isa,
                .ops = in.f.insts.items(.op),
                .lhs = in.f.insts.items(.lhs),
                .rhs = in.f.insts.items(.rhs),
                .aux = in.f.insts.items(.aux),
                .deferred = deferred,
                .group_deps = try a.alloc(u28, n),
                .absorbed = absorbed,
                .jt_by_head = jt_by_head,
                .param_abi = param_abi,
                .heads = heads,
            };
            errdefer fault.* = c.fault;
            if (in.sfi and (in.shrink_wrap != null or in.jump_tables.len != 0)) {
                return c.fail(.unsupported, NONE, NONE, .junk);
            }
            try c.layout();
            if (in.jump_tables.len != 0) try c.validateJumpTables();
            if (in.shrink_wrap != null) try c.validateShrinkWrap();
            if (in.body_end != in.end and in.jump_tables.len == 0) try c.trailer();
            try c.prologue();
            var mark: usize = 0;
            for (0..in.f.blocks.items.len) |b| try c.walkBlock(@intCast(b), &mark);
            if (mark != in.marks.len or c.jump != in.jumps.len or c.landing != in.landings.len) {
                return c.fail(.wrong_edge, NONE, NONE, .junk);
            }
            inline for (@typeInfo(Patches).@"struct".field_names, 0..) |name, k| {
                if (c.used[k] != @field(in.patches, name).len) return c.fail(.wrong_patch, NONE, NONE, .junk);
            }
            try c.settle();
        }

        fn inPrePrologue(c: *const Self) bool {
            const sw = c.in.shrink_wrap orelse return false;
            return (c.block == 0 and c.pos < sw.prologue_pos) or c.block == sw.fast_block;
        }

        fn activeJumpTable(c: *const Self) ?*const Input.JumpTable {
            if (c.block == NONE or c.block >= c.jt_by_head.len) return null;
            const idx = c.jt_by_head[c.block];
            if (idx == NONE) return null;
            if (c.last != c.in.f.blocks.items[c.block].inst_end) return null;
            return &c.in.jump_tables[idx];
        }

        fn validateShrinkWrap(c: *Self) Error!void {
            const sw = c.in.shrink_wrap.?;
            const blocks = c.in.f.blocks.items;
            if (blocks.len < 3 or
                c.in.f.predsOf(0).len != 0 or
                sw.fast_block == 0 or sw.slow_block == 0 or
                sw.fast_block >= blocks.len or sw.slow_block >= blocks.len or
                sw.fast_block == sw.slow_block or
                c.in.starts[0] != 0)
            {
                return c.fail(.unsupported, NONE, NONE, .junk);
            }
            if (c.jt_by_head[0] != NONE or c.absorbed[sw.fast_block] or c.absorbed[sw.slow_block]) {
                return c.fail(.unsupported, NONE, NONE, .junk);
            }
            const b0_term = blocks[0].inst_end - 1;
            if (c.ops[b0_term] != .branch) return c.fail(.unsupported, NONE, b0_term, .junk);
            const r0 = c.rhs[b0_term];
            const a0 = c.aux[b0_term];
            if (!((r0 == sw.fast_block and a0 == sw.slow_block) or (r0 == sw.slow_block and a0 == sw.fast_block))) {
                return c.fail(.wrong_edge, NONE, b0_term, .junk);
            }
            const fast_preds = c.in.f.predsOf(sw.fast_block);
            if (fast_preds.len != 1 or fast_preds[0] != 0) return c.fail(.wrong_edge, NONE, sw.fast_block, .junk);
            const fast_blk = blocks[sw.fast_block];
            if (fast_blk.inst_start + 1 < fast_blk.inst_end and c.ops[fast_blk.inst_start + 1] == .phi) {
                return c.fail(.unsupported, NONE, sw.fast_block, .junk);
            }
            const fast_term = fast_blk.inst_end - 1;
            if (c.ops[fast_term] != .ret or c.rhs[fast_term] == ssa.TAIL) {
                return c.fail(.unsupported, NONE, fast_term, .junk);
            }
            var cursor = Cursor{ .abi = &c.in.abi };
            for (c.in.f.param_types[0..c.in.f.param_count], 0..) |ty, i| {
                if (ty == .u16 or ty == .quad_lo or ty == .quad_hi or ty == .pair_quad or ty.isVector()) {
                    return c.fail(.unsupported, NONE, NONE, .junk);
                }
                switch (cursor.next(ty)) {
                    .reg => |r| c.param_abi[i] = r,
                    .high => return c.fail(.unsupported, NONE, NONE, .junk),
                    .stack => |o| {
                        const at_slot = c.slotOf(c.in.incoming + o) orelse
                            return c.fail(.frame_overlap, o, NONE, .junk);
                        c.param_abi[i] = SLOTS + at_slot;
                    },
                }
            }
        }

        fn validateJumpTables(c: *Self) Error!void {
            const blocks = c.in.f.blocks.items;
            var in_dag: []bool = &.{};
            var dag_nodes: []Input.SwitchNode = &.{};
            var dfs_state: []u2 = &.{};
            var def_jt: []u32 = &.{};
            var ab_jt: []u32 = &.{};
            var has_exhaustive_dag = false;
            for (c.in.jump_tables, 0..) |jt, jt_idx| {
                const min_ab: usize = if (jt.exhaustive) 3 else 5;
                if (jt.head >= blocks.len or
                    jt.default_target >= blocks.len or
                    jt.scrutinee >= c.ops.len or
                    jt.targets.len < 6 or
                    jt.targets.len > 256 or
                    jt.absorbed.len < min_ab or
                    c.jt_by_head[jt.head] != NONE or
                    c.absorbed[jt.head])
                {
                    return c.fail(.unsupported, NONE, jt.head, .junk);
                }
                if (jt.table_pos < c.in.body_end or
                    jt.table_pos > c.in.end or
                    c.in.end - jt.table_pos < jt.targets.len * 4 or
                    jt.idx_reg >= FP)
                {
                    return c.fail(.wrong_patch, NONE, jt.head, .junk);
                }
                if (jt.exhaustive) {
                    if (jt.min_val != 0 or jt.norm_pos != jt.lea_pos or jt.cmp_pos != jt.lea_pos) {
                        return c.fail(.wrong_patch, NONE, jt.head, .junk);
                    }
                    const max_bound = Input.scrutineeMax(c.in.f, jt.scrutinee) orelse
                        return c.fail(.wrong_edge, NONE, jt.scrutinee, .junk);
                    if (max_bound >= jt.targets.len) {
                        return c.fail(.wrong_edge, NONE, jt.scrutinee, .junk);
                    }
                    if (!has_exhaustive_dag) {
                        in_dag = try c.a.alloc(bool, blocks.len);
                        @memset(in_dag, false);
                        dag_nodes = try c.a.alloc(Input.SwitchNode, blocks.len);
                        dfs_state = try c.a.alloc(u2, blocks.len);
                        @memset(dfs_state, 0);
                        def_jt = try c.a.alloc(u32, c.ops.len);
                        @memset(def_jt, NONE);
                        ab_jt = try c.a.alloc(u32, blocks.len);
                        @memset(ab_jt, NONE);
                        has_exhaustive_dag = true;
                    }
                    defer {
                        in_dag[jt.head] = false;
                        dfs_state[jt.head] = 0;
                        for (jt.absorbed) |ab| {
                            if (ab < blocks.len) {
                                in_dag[ab] = false;
                                dfs_state[ab] = 0;
                            }
                        }
                    }
                    in_dag[jt.head] = true;
                    for (jt.absorbed) |ab| {
                        if (ab >= blocks.len or
                            ab == jt.head or
                            in_dag[ab] or
                            c.absorbed[ab] or
                            c.jt_by_head[ab] != NONE)
                        {
                            return c.fail(.wrong_edge, NONE, ab, .junk);
                        }
                        in_dag[ab] = true;
                    }
                    const head_node = Input.matchSwitchNode(c.in.f, jt.head, jt.scrutinee, false) orelse
                        return c.fail(.unsupported, NONE, jt.head, .junk);
                    if (head_node.offset_inst != NONE) return c.fail(.unsupported, NONE, jt.head, .junk);
                    dag_nodes[jt.head] = head_node;
                    for (jt.absorbed) |ab| {
                        const preds = c.in.f.predsOf(ab);
                        if (preds.len == 0) return c.fail(.wrong_edge, NONE, ab, .junk);
                        for (preds) |p| {
                            if (p >= blocks.len or !in_dag[p]) return c.fail(.wrong_edge, NONE, ab, .junk);
                        }
                        const ab_blk = blocks[ab];
                        if (ab_blk.inst_start + 1 < ab_blk.inst_end and
                            c.ops[ab_blk.inst_start + 1] == .phi)
                        {
                            return c.fail(.unsupported, NONE, ab, .junk);
                        }
                        const node = Input.matchSwitchNode(c.in.f, ab, jt.scrutinee, true) orelse
                            return c.fail(.unsupported, NONE, ab, .junk);
                        dag_nodes[ab] = node;
                        const cond_idx = ab_blk.inst_end - 2;
                        for (ab_blk.inst_start..ab_blk.inst_end - 1) |k| {
                            if (k == cond_idx or k == node.offset_inst or k == node.lsr_inst or k == node.and_inst) {
                                def_jt[k] = @intCast(jt_idx);
                                continue;
                            }
                            switch (c.ops[k]) {
                                .block, .nop => {},
                                .const_u64 => {
                                    const loc = c.in.locs[k];
                                    if (loc.tag != .remat and loc.tag != .none) {
                                        return c.fail(.unsupported, NONE, @intCast(k), .junk);
                                    }
                                },
                                else => return c.fail(.unsupported, NONE, @intCast(k), .junk),
                            }
                        }
                    }
                    // Structural 3-color DFS from `jt.head`: prove acyclicity, full reachability of every
                    // absorbed block, phi-free validity of all outgoing edges, and that `default_target`
                    // is an actual outgoing destination of the DAG.
                    var stack = try c.a.alloc(struct { blk: u32, child: u8 }, jt.absorbed.len + 2);
                    var sp: usize = 0;
                    dfs_state[jt.head] = 1;
                    stack[0] = .{ .blk = jt.head, .child = 0 };
                    sp = 1;
                    var saw_default = false;
                    while (sp > 0) {
                        const top = &stack[sp - 1];
                        if (top.child >= 2) {
                            dfs_state[top.blk] = 2;
                            sp -= 1;
                            continue;
                        }
                        const node = dag_nodes[top.blk];
                        const succ = if (top.child == 0) node.true_blk else node.false_blk;
                        top.child += 1;
                        if (succ >= blocks.len) return c.fail(.wrong_edge, NONE, succ, .junk);
                        if (in_dag[succ]) {
                            if (dfs_state[succ] == 1) return c.fail(.wrong_edge, NONE, succ, .junk);
                            if (dfs_state[succ] == 0) {
                                dfs_state[succ] = 1;
                                debug.assert(sp < stack.len);
                                stack[sp] = .{ .blk = succ, .child = 0 };
                                sp += 1;
                            }
                        } else {
                            if (c.absorbed[succ]) return c.fail(.wrong_edge, NONE, succ, .junk);
                            if (blocks[succ].inst_start + 1 < blocks[succ].inst_end and
                                c.ops[blocks[succ].inst_start + 1] == .phi)
                            {
                                return c.fail(.unsupported, NONE, succ, .junk);
                            }
                            if (succ == jt.default_target) saw_default = true;
                        }
                    }
                    for (jt.absorbed) |ab| {
                        if (dfs_state[ab] != 2) return c.fail(.wrong_edge, NONE, ab, .junk);
                    }
                    if (!saw_default) return c.fail(.wrong_edge, NONE, jt.default_target, .junk);
                    for (0..jt.targets.len) |v| {
                        var cur: u32 = jt.head;
                        var steps: usize = 0;
                        while (in_dag[cur]) {
                            if (steps > jt.absorbed.len) return c.fail(.wrong_edge, NONE, cur, .junk);
                            cur = dag_nodes[cur].step(v) orelse return c.fail(.wrong_edge, NONE, cur, .junk);
                            if (cur >= blocks.len) return c.fail(.wrong_edge, NONE, cur, .junk);
                            steps += 1;
                        }
                        if (cur != jt.targets[v]) return c.fail(.wrong_edge, NONE, jt.head, .junk);
                    }
                    for (jt.absorbed) |ab| {
                        c.absorbed[ab] = true;
                        ab_jt[ab] = @intCast(jt_idx);
                    }
                    c.jt_by_head[jt.head] = @intCast(jt_idx);
                    continue;
                }
                var expected: [256]u32 = undefined;
                var assigned: [256]bool = @splat(false);
                @memset(expected[0..jt.targets.len], jt.default_target);
                var hits: List(u32) = .empty;
                var cur: u32 = jt.head;
                var step_idx: usize = 0;
                while (true) : (step_idx += 1) {
                    const blk = blocks[cur];
                    if (blk.inst_end < blk.inst_start + 3) return c.fail(.unsupported, NONE, cur, .junk);
                    const br = blk.inst_end - 1;
                    const cmp = blk.inst_end - 2;
                    if (c.ops[br] != .branch or c.lhs[br] != cmp) return c.fail(.unsupported, NONE, br, .junk);
                    const cmp_op = c.ops[cmp];
                    if (cmp_op != .cmp_eq and cmp_op != .cmp_ne) return c.fail(.unsupported, NONE, cmp, .junk);
                    const l = c.lhs[cmp];
                    const r = c.rhs[cmp];
                    const const_id = if (l == jt.scrutinee and c.ops[r] == .const_u64)
                        r
                    else if (r == jt.scrutinee and c.ops[l] == .const_u64)
                        l
                    else
                        return c.fail(.unsupported, NONE, cmp, .junk);
                    const hit = if (cmp_op == .cmp_eq) c.rhs[br] else c.aux[br];
                    const next_blk = if (cmp_op == .cmp_eq) c.aux[br] else c.rhs[br];
                    if (hit >= blocks.len or hit == jt.head or c.absorbed[hit]) {
                        return c.fail(.wrong_edge, NONE, hit, .junk);
                    }
                    if (blocks[hit].inst_start + 1 < blocks[hit].inst_end and
                        c.ops[blocks[hit].inst_start + 1] == .phi)
                    {
                        return c.fail(.unsupported, NONE, hit, .junk);
                    }
                    const off = c.in.f.constValueAt(const_id) -% jt.min_val;
                    if (off >= jt.targets.len) return c.fail(.wrong_edge, NONE, cmp, .junk);
                    const idx: usize = @intCast(off);
                    if (!assigned[idx]) {
                        assigned[idx] = true;
                        expected[idx] = hit;
                    }
                    try hits.append(c.a, hit);
                    if (step_idx == jt.absorbed.len) {
                        if (next_blk != jt.default_target) return c.fail(.wrong_edge, NONE, next_blk, .junk);
                        break;
                    }
                    const ab = jt.absorbed[step_idx];
                    if (ab != next_blk or
                        ab >= blocks.len or
                        ab == jt.head or
                        c.absorbed[ab] or
                        c.jt_by_head[ab] != NONE)
                    {
                        return c.fail(.wrong_edge, NONE, ab, .junk);
                    }
                    const ab_preds = c.in.f.predsOf(ab);
                    if (ab_preds.len != 1 or ab_preds[0] != cur) return c.fail(.wrong_edge, NONE, ab, .junk);
                    const ab_blk = blocks[ab];
                    for (ab_blk.inst_start..ab_blk.inst_end - 2) |k| {
                        switch (c.ops[k]) {
                            .block, .nop => {},
                            .const_u64 => {
                                const loc = c.in.locs[k];
                                if (loc.tag != .remat and loc.tag != .none) {
                                    return c.fail(.unsupported, NONE, @intCast(k), .junk);
                                }
                            },
                            else => return c.fail(.unsupported, NONE, @intCast(k), .junk),
                        }
                    }
                    c.absorbed[ab] = true;
                    cur = ab;
                }
                if (jt.default_target == jt.head or c.absorbed[jt.default_target]) {
                    return c.fail(.wrong_edge, NONE, jt.default_target, .junk);
                }
                if (blocks[jt.default_target].inst_start + 1 < blocks[jt.default_target].inst_end and
                    c.ops[blocks[jt.default_target].inst_start + 1] == .phi)
                {
                    return c.fail(.unsupported, NONE, jt.default_target, .junk);
                }
                for (hits.items) |h| {
                    if (c.absorbed[h]) return c.fail(.wrong_edge, NONE, h, .junk);
                }
                if (!std.mem.eql(u32, expected[0..jt.targets.len], jt.targets)) {
                    return c.fail(.wrong_edge, NONE, jt.head, .junk);
                }
                c.jt_by_head[jt.head] = @intCast(jt_idx);
            }
            if (has_exhaustive_dag) {
                // Reject any definition inside an exhaustive DAG's absorbed blocks that is used by any
                // block outside that same DAG's absorbed set (including other DAGs' absorbed blocks).
                for (blocks, 0..) |blk, b_idx| {
                    const owner = ab_jt[b_idx];
                    for (blk.inst_start..blk.inst_end) |k| {
                        var ops_it = c.in.f.operands(@intCast(k));
                        while (ops_it.next()) |op| {
                            if (op.value < def_jt.len and def_jt[op.value] != NONE and def_jt[op.value] != owner) {
                                return c.fail(.unsupported, NONE, op.value, .junk);
                            }
                        }
                    }
                }
            }
        }

        fn fail(c: *Self, kind: @FieldType(Fault, "kind"), loc: u32, want: u32, have: Cell) Error {
            c.fault = .{ .kind = kind, .pos = c.pos, .inst = c.first, .loc = loc, .want = want, .have = have };
            return error.WrongAllocation;
        }

        // ---- frame ----

        /// Single linear scan computing which `.none` `stack_alloc` slots are used exclusively inside
        /// contiguous, ABI-valid fused 2-part pair-call and pair-return groups (and not vector-promoted).
        fn findElidedPairSlots(c: *const Self) error{OutOfMemory}![]bool {
            const f = c.in.f;
            const n = c.ops.len;
            const eligible = try c.a.alloc(bool, n);
            const used_by_pair = try c.a.alloc(bool, n);
            const role = try c.a.alloc(u2, n); // 0 = other, 1 = call, 2 = ret_s0, 3 = member
            @memset(eligible, false);
            @memset(used_by_pair, false);
            @memset(role, 0);

            if (!c.in.abi.x86 or c.in.sfi) return eligible;
            const tys = f.insts.items(.ty);
            for (c.ops, 0..) |op, i| {
                if (op == .stack_alloc and c.in.locs[i].tag == .none and
                    (i >= c.in.vectors.len or c.in.vectors[i] == 0))
                {
                    eligible[i] = true;
                }
            }
            const ret_ok = f.ret_type.isPair() and f.ret_type.parts() == 2 and
                (!c.in.abi.shared or f.ret_type == .pair64);
            for (f.blocks.items) |blk| {
                var i: usize = blk.inst_start + 1;
                while (i < blk.inst_end) : (i += 1) {
                    const op = c.ops[i];
                    if ((op == .call or op == .call_indirect) and tys[i].isPair() and tys[i].parts() == 2 and
                        !f.unwinds(i) and !f.tailCall(i))
                    {
                        const all = f.callArgsOf(i);
                        const shared = c.in.choice(f.callConvention(i)).shared;
                        if (all.len != 0 and (!shared or tys[i] == .pair64)) {
                            const slot_id = all[0];
                            if (slot_id < n and eligible[slot_id] and f.pairSlot(slot_id, tys[i])) {
                                role[i] = 1;
                                used_by_pair[slot_id] = true;
                                var loads: usize = 0;
                                while (loads < 4 and i + 1 + loads < blk.inst_end) : (loads += 1) {
                                    const j = i + 1 + loads;
                                    const jop = c.ops[j];
                                    switch (jop) {
                                        .load8, .load16, .load32, .load64 => {},
                                        else => break,
                                    }
                                    if (c.lhs[j] != slot_id or (c.rhs[j] != 0 and c.rhs[j] != 8)) break;
                                    if ((jop == .load32 or jop == .load64) and tys[j] == .u16) break;
                                    if (jop != .load64 and c.in.locs[j].tag == .reg and c.in.locs[j].val >= FP) break;
                                    role[j] = 3;
                                }
                                i += loads;
                                continue;
                            }
                        }
                    } else if (ret_ok and op == .store64 and i + 2 == blk.inst_end - 1 and
                        c.ops[i + 1] == .store64 and c.ops[i + 2] == .ret and c.rhs[i + 2] != ssa.TAIL)
                    {
                        const slot_id = c.lhs[i + 2];
                        if (slot_id < n and eligible[slot_id] and f.pairSlot(slot_id, f.ret_type) and
                            c.lhs[i] == slot_id and c.lhs[i + 1] == slot_id and
                            ((c.aux[i] == 0 and c.aux[i + 1] == 8) or (c.aux[i] == 8 and c.aux[i + 1] == 0)) and
                            c.rhs[i] != slot_id and c.rhs[i + 1] != slot_id and
                            tys[c.rhs[i]] != .f32 and tys[c.rhs[i + 1]] != .f32)
                        {
                            role[i] = 2;
                            role[i + 1] = 3;
                            role[i + 2] = 3;
                            used_by_pair[slot_id] = true;
                            i += 2;
                            continue;
                        }
                    }
                }
            }
            for (c.ops, 0..) |op, i| switch (role[i]) {
                1 => {
                    for (f.callArgsOf(i)[1..]) |v| {
                        if (v < n) {
                            eligible[v] = false;
                        }
                    }
                    if (op == .call_indirect and c.aux[i] < n) eligible[c.aux[i]] = false;
                },
                2 => if (c.rhs[i] < n) {
                    eligible[c.rhs[i]] = false;
                },
                3 => if (op == .store64 and c.rhs[i] < n) {
                    eligible[c.rhs[i]] = false;
                },
                0 => {
                    var it = f.operands(i);
                    while (it.next()) |ref| {
                        if (ref.value < n) {
                            eligible[ref.value] = false;
                        }
                    }
                },
            };
            for (eligible, used_by_pair) |*e, u| e.* = e.* and u;
            return eligible;
        }

        fn layout(c: *Self) Error!void {
            const elided_pairs = try c.findElidedPairSlots();
            var objects: List([2]u32) = .empty;
            for (c.ops, 0..) |op, i| {
                if (op == .stack_alloc) {
                    const loc = c.in.locs[i];
                    // One that is in a register all the time needs no place, and then no access to memory is one to it.
                    if (loc.tag == .none and i < c.in.vectors.len and c.in.vectors[i] != 0) continue;
                    // A private pair-call/return slot fused directly in registers needs no stack storage.
                    if (loc.tag == .none and elided_pairs[i]) continue;
                    if (loc.tag != .stack_obj) return c.fail(.frame_overlap, NONE, @intCast(i), .junk);
                    const stop = math.add(u32, loc.val, @max(c.lhs[i], 1)) catch
                        return c.fail(.frame_overlap, NONE, @intCast(i), .junk);
                    try objects.append(c.a, .{ loc.val, stop });
                }
            }
            const list = objects.items;
            for (1..@max(1, list.len)) |i| {
                if (list[i][0] < list[i - 1][0]) {
                    std.mem.sort([2]u32, list, {}, struct {
                        fn less(_: void, x: [2]u32, y: [2]u32) bool {
                            return x[0] < y[0];
                        }
                    }.less);
                    break;
                }
            }
            for (1..@max(1, list.len)) |i| {
                if (list[i][0] < list[i - 1][1]) return c.fail(.frame_overlap, list[i][0], NONE, .junk);
            }
            if (list.len != 0) {
                c.lo = list[0][0] & ~@as(u32, 7);
                c.hi = std.mem.alignForward(u32, list[list.len - 1][1], 8);
                if (c.hi > c.in.entry_sp) return c.fail(.frame_overlap, c.hi, NONE, .junk);
            }
            const top: u32 = @intCast(c.in.incoming + 8 * ssa.MAX_PARAMS);
            const count = (c.lo + (top - c.hi)) / 8 + 1;
            c.slots = try c.a.alloc(Cell, count);
            c.slot_epoch = try c.a.alloc(u32, count);
            @memset(c.slot_epoch, 0);
        }

        fn slotOf(c: *const Self, offset: i64) ?u32 {
            if (offset < 0 or @mod(offset, 8) != 0) return null;
            const o: u64 = @intCast(offset);
            const k = if (o < c.lo) o / 8 else if (o >= c.hi) (o - c.hi + c.lo) / 8 else return null;
            return if (k < c.slots.len) @intCast(k) else null;
        }

        fn slot(c: *const Self, k: u32) Cell {
            return if (c.slot_epoch[k] == c.epoch)
                c.slots[k]
            else if (c.block == NONE)
                .junk
            else
                .{ .tag = .in, .val = SLOTS + k };
        }

        fn setSlot(c: *Self, k: u32, cell: Cell) Error!void {
            if (c.forks.items.len != 0 and !c.in_edge) return c.fail(.unsupported, SLOTS + k, NONE, cell);
            if (c.in_edge) {
                try c.undo.append(c.a, .{ .loc = k, .cell = c.slot(k) });
            } else if (c.slot_epoch[k] != c.epoch) try c.touched.append(c.a, k);
            c.slot_epoch[k] = c.epoch;
            c.slots[k] = cell;
        }

        fn lessSlot(_: void, x: Slot, y: Slot) bool {
            return x.loc < y.loc;
        }

        fn at(c: *const Self, loc: u32) Cell {
            return if (loc < SLOTS) c.s.regs[loc] else c.slot(loc - SLOTS);
        }

        fn home(c: *const Self, v: u32) ?u32 {
            if (c.inPrePrologue() and c.ops[v] == .param) {
                const abi_loc = c.param_abi[c.aux[v]];
                return if (abi_loc != NONE and abi_loc < SLOTS) abi_loc else null;
            }
            const loc = c.in.locs[v];
            return switch (loc.tag) {
                .reg => loc.val,
                .spill => SLOTS + (c.slotOf(loc.val) orelse return null),
                .none, .remat, .stack_obj => null,
            };
        }

        fn put(c: *Self, loc: u32, cell: Cell) Error!void {
            if (loc >= SLOTS) return c.setSlot(loc - SLOTS, cell);
            c.write(@intCast(loc), cell);
        }

        fn write(c: *Self, r: u8, cell: Cell) void {
            if (r >= K0 and r < K0 + 8) {
                c.s.kmask[r - K0] = cell;
                return;
            }
            if (r >= FLAGS) return;
            c.s.regs[r] = cell;
            c.s.written |= @as(u64, 1) << @intCast(r);
            c.overwritten |= @as(u64, 1) << @intCast(r);
            if (r >= FP) c.s.res_upper_ok &= ~(@as(u32, 1) << @intCast(r - FP));
        }

        // ---- values ----

        fn need(c: *Self, block: u32, loc: u32, want: Cell) Error!void {
            const key = c.keyOf(want);
            try c.needs.append(c.a, .{
                .block = block,
                .loc = loc,
                .next = c.heads[key],
                .inst = c.first,
                .pos = c.pos,
            });
            c.heads[key] = @intCast(c.needs.items.len - 1);
        }

        fn keyOf(c: *const Self, want: Cell) usize {
            return switch (want.tag) {
                .id => want.val,
                .entry => c.ops.len + want.val,
                .entry_high => c.ops.len + 64 + want.val,
                .object => c.ops.len + 128 + want.val,
                else => unreachable,
            };
        }

        /// Whether a cell is value `v`; `in` cells answer null.
        fn holds(c: *const Self, cell: Cell, want: Cell) ?bool {
            if (cell.tag == .in) return null;
            // All homes of vectors are 16 bytes, and non-half preserved registers require full-width restores.
            if (cell.tag == .low) {
                if (want.tag == .object or want.tag == .entry_high) return false;
                if (want.tag == .entry and c.in.abi.halves >> @intCast(want.val) & 1 == 0) return false;
                return null;
            }
            if (cell.tag == .low32) {
                if (want.tag != .id or !fitsIn32(c.in.f.insts.items(.ty)[want.val])) return false;
                return null;
            }
            if (Cell.same(cell, want)) return true;
            if (want.tag == .object) return cell.tag == .undef;
            if (want.tag != .id) return false;
            const v = want.val;
            return switch (cell.tag) {
                .constant => switch (c.consts.items[cell.val]) {
                    .bits => |k| c.ops[v] == .const_u64 and c.in.f.constValueAt(v) == k,
                    .fn_ptr => |target| c.ops[v] == .fn_ptr and c.aux[v] == target,
                    .str_ptr => |off| c.ops[v] == .str_ptr and c.lhs[v] == off,
                    .global_addr => |off| c.ops[v] == .global_addr and c.lhs[v] == off,
                    .extern_addr => |sym| c.ops[v] == .extern_addr and c.lhs[v] == sym,
                },
                .addr => if (c.addrOfValue(v)) |base| base == cell.val else false,
                else => false,
            };
        }

        fn expect(c: *Self, loc: u32, want: Cell, kind: @FieldType(Fault, "kind")) Error!void {
            return c.expectCell(loc, c.at(loc), want, kind);
        }

        fn expectCell(c: *Self, loc: u32, cell: Cell, want: Cell, kind: @FieldType(Fault, "kind")) Error!void {
            if (c.holds(cell, want)) |ok| return if (ok) {} else c.fail(kind, loc, want.val, cell);
            try c.need(c.block, cell.val, want);
        }

        fn id(v: u32) Cell {
            return .{ .tag = .id, .val = v };
        }

        fn join(c: *Self, words: [2]Cell) Error!Cell {
            try c.joined.append(c.a, words);
            return .{ .tag = .joined, .val = @intCast(c.joined.items.len - 1) };
        }

        /// One word of a vector register whose halves are known.
        fn word(c: *const Self, r: u8, half: u1) ?Cell {
            if (r < FP or r >= FLAGS or c.s.regs[r].tag != .joined) return null;
            return c.joined.items[c.s.regs[r].val][half];
        }

        /// Whether `r` is a vector register that holds a promoted slot. Its low word is not the slot.
        fn holdsSlot(c: *const Self, r: u8) bool {
            if (r < FP or r >= FLAGS or c.in.vectors.len == 0) return false;
            const cell = c.s.regs[r];
            if (cell.tag != .in) return cell.tag == .object;
            return for (c.ids[0..c.n]) |v| {
                if (c.in.vectors[v] != 0 and FP + @as(u32, c.in.vectors[v]) == cell.val) break true;
            } else false;
        }

        fn constant(c: *Self, v: u64) Error!Cell {
            try c.consts.append(c.a, .{ .bits = v });
            return .{ .tag = .constant, .val = @intCast(c.consts.items.len - 1) };
        }

        fn symConstant(c: *Self, v: Const) Error!Cell {
            try c.consts.append(c.a, v);
            return .{ .tag = .constant, .val = @intCast(c.consts.items.len - 1) };
        }

        fn constBits(c: *const Self, cell: Cell) ?u64 {
            if (cell.tag != .constant) return null;
            return switch (c.consts.items[cell.val]) {
                .bits => |k| k,
                else => null,
            };
        }

        fn raw(c: *Self, r: u8) Error!Cell {
            if (r == ZERO) return c.constant(0);
            if (r >= K0 and r < K0 + 8) return c.s.kmask[r - K0];
            if (r == SP) {
                return .{
                    .tag = .addr,
                    .val = math.cast(u32, c.s.sp) orelse return c.fail(.stack_pointer, r, NONE, .junk),
                };
            }
            return c.s.regs[r];
        }

        /// Like `raw`, for a reader. A value that comes back from where it was saved arrives from a slot that is the
        /// home of nobody, and a constant is made again. In the home of an operand that is taken for the operand: the
        /// constant if it is equal, and the value as a guess that the need has proved.
        fn settled(c: *Self, r: u8) Error!Cell {
            const cell = try c.raw(r);
            // What this operation wrote there is not what came back before it.
            if (r >= FLAGS or c.overwritten >> @intCast(r) & 1 != 0) return cell;
            switch (cell.tag) {
                .in, .low, .low32 => if (cell.val == r) return cell,
                .constant => if (cell.val >= c.const_begin) return cell,
                .addr => {},
                else => return cell,
            }
            const from_in = cell.tag == .in or cell.tag == .low or cell.tag == .low32;
            if (from_in and c.ofHome(cell.val, null) != null) return cell;
            const v = c.ofHome(r, if (cell.tag == .constant or cell.tag == .addr) cell else null) orelse return cell;
            if (cell.tag == .low32 and !fitsIn32(c.in.f.insts.items(.ty)[v])) return cell;
            if (from_in) try c.need(c.block, cell.val, id(v));
            c.s.regs[r] = id(v);
            return id(v);
        }

        /// The operand whose home is `loc`, and that holds what `same` is.
        fn ofHome(c: *const Self, loc: u32, same: ?Cell) ?u32 {
            for (c.ids[0..c.n]) |v| {
                if (c.home(v) == loc and (same == null or c.holds(same.?, id(v)) == true)) return v;
            }
            const t = c.twin(loc) orelse return null;
            return if (same == null or c.holds(same.?, id(t.v)) == true) t.v else null;
        }

        /// The inline `memchr` loop uses only its designated scratch vector registers
        /// (`xmm0`/`xmm1` on x86-64, `v0..v7` on AArch64); unrelated vector reads must still fail.
        fn isMemchrScratchVec(c: *const Self, r: u8) bool {
            if (c.ops[c.first] != .memchr or r < FP or r >= FLAGS) return false;
            return r < if (c.in.abi.x86) @as(u8, FP + 2) else @as(u8, FP + 8);
        }

        /// An operation, address or branch reads a register.
        fn read(c: *Self, r: u8) Error!u28 {
            if (r == NO or r == ZERO) return 0;
            const cell = try c.settled(r);
            if (r < 64 and c.in.abi.pinned >> @intCast(r) & 1 != 0) return 0;
            // The search kernel's scratch vectors depend on the path; none is allocated.
            if (c.isMemchrScratchVec(r)) return 0;
            const deps: u28 = switch (cell.tag) {
                .id => c.leaf(cell.val) orelse return c.fail(.wrong_value, r, NONE, cell),
                .in, .low, .low32 => blk: {
                    for (c.ids[0..c.n], 0..) |v, k| {
                        const promoted = v < c.in.vectors.len and c.in.vectors[v] != 0;
                        if (promoted and cell.tag != .in) continue;
                        if (cell.tag == .low32 and !fitsIn32(c.in.f.insts.items(.ty)[v])) continue;
                        const from: ?u32 = if (promoted) FP + @as(u32, c.in.vectors[v]) else c.home(v);
                        if (from != cell.val) continue;
                        if (promoted and r >= FP and r < FLAGS) {
                            const bit: u32 = @as(u32, 1) << @intCast(r - FP);
                            const lost_bits = if (c.lhs[v] > 32)
                                (c.s.upper256_lost & bit) != 0
                            else if (c.lhs[v] > 16)
                                (c.s.upper_lost & bit) != 0
                            else
                                false;
                            if (lost_bits) {
                                return c.fail(.wrong_value, r, v, cell);
                            }
                        }
                        const want: Cell = if (promoted) .{ .tag = .object, .val = v } else id(v);
                        try c.need(c.block, cell.val, want);
                        c.s.regs[r] = want;
                        break :blk @as(u28, 1) << @intCast(k);
                    }
                    if (c.twin(cell.val)) |t| {
                        if (cell.tag != .low32 or fitsIn32(c.in.f.insts.items(.ty)[t.v])) {
                            try c.need(c.block, cell.val, id(t.v));
                            c.s.regs[r] = id(t.v);
                            break :blk t.bit;
                        }
                    }
                    return c.fail(.wrong_value, r, NONE, cell);
                },
                .object => c.leaf(cell.val) orelse return c.fail(.wrong_value, r, NONE, cell),
                .temp, .mem => if (cell.tag == .temp and cell.val < c.begin * 2)
                    return c.fail(.stale_scratch, r, NONE, cell)
                else
                    cell.deps,
                .res => if (cell.val >> 4 < c.begin) return c.fail(.stale_scratch, r, NONE, cell) else FROM_CALL,
                .constant => blk: {
                    if (cell.val < c.const_begin) return c.fail(.stale_scratch, r, NONE, cell);
                    if (r >= FP and r < FLAGS and c.s.const_fp_width[r - FP] >= 16) {
                        const bits = c.constBits(cell) orelse return c.fail(.wrong_constant, r, NONE, cell);
                        if (c.constSplatMatches(r, bits, null)) |dep| break :blk dep;
                    }
                    for (c.ids[0..c.n], 0..) |v, k| {
                        if (c.holds(cell, id(v)) == true) {
                            // A repeated floating input can stay in a spare register.
                            // Only its first, fresh read proves the literal's bits.
                            // Later reads must still name this operand.
                            if (r >= FP and
                                r < FLAGS and
                                c.in.locs[v].tag == .remat and
                                c.in.f.insts.items(.ty)[v].isFloat())
                                c.s.regs[r] = id(v);
                            break :blk @as(u28, 1) << @intCast(k);
                        }
                    }
                    const bits = c.constBits(cell) orelse return c.fail(.wrong_constant, r, NONE, cell);
                    if (!c.own_consts and
                        c.own != bits and
                        c.farOffset() != bits and
                        !c.reductionConstant(r, bits))
                    {
                        return c.fail(.wrong_constant, r, NONE, cell);
                    }
                    break :blk 0;
                },
                .addr => blk: {
                    break :blk c.addressOf(cell) orelse return c.fail(.wrong_value, r, NONE, cell);
                },
                .undef, .junk, .entry, .entry_high, .arg, .joined => return c.fail(.wrong_value, r, NONE, cell),
            };
            c.seen |= deps;
            return deps;
        }

        /// The offset of an access where no instruction has the bits for it, so it is in a register.
        fn farOffset(c: *const Self) ?u64 {
            const op = c.ops[c.first];
            const offset = if (op.isLoad()) c.rhs[c.first] else if (op.isStore()) c.aux[c.first] else return null;
            return if (offset >> 24 != 0) offset else null;
        }

        /// Exact zero / all-ones constant vector splat (`pxor`/`vpxor`/`pcmpeqd`/`vpcmpeqd`/`vpternlogd 0xff`).
        fn constSplatMatches(c: *const Self, r: u8, bits: u64, want_dst: ?u32) ?u28 {
            if (!c.in.abi.x86 or r < FP or r >= FLAGS or c.last != c.first + 1 or
                !c.inlineCall(c.first) or c.ops[c.first] != .vector)
            {
                return null;
            }
            const vop = c.vectorOp(c.first) orelse return null;
            const lane_mask: u64 = switch (vop) {
                .splat => 0xff,
                .vsplat32 => 0xffff_ffff,
                .vsplat64 => math.maxInt(u64),
                else => return null,
            };
            const args = c.in.f.callArgsOf(c.first);
            if (args.len != 2 or c.ops[args[0]] != .const_u64 or args[1] >= c.ops.len) return null;
            if (want_dst) |dst_slot| if (args[1] != dst_slot) return null;
            const want_bytes: u8 = if (c.ops[args[1]] == .stack_alloc)
                @intCast(@min(64, c.lhs[args[1]]))
            else if (ssa.VectorOp.isWide512(c.aux[c.first]))
                64
            else if (ssa.VectorOp.isWide(c.aux[c.first]))
                32
            else
                16;
            if (c.s.const_fp_width[r - FP] < want_bytes) return null;
            const masked = c.in.f.constValueAt(args[0]) & lane_mask;
            if ((bits == 0 and masked == 0) or (bits == math.maxInt(u64) and masked == lane_mask)) {
                return c.leaf(args[0]);
            }
            return null;
        }

        /// SSE2 widens with a zero vector and counts bits or masks byte shifts with broadcast masks.
        /// Neither can supply an address or stand in for a missing vector load.
        fn reductionConstant(c: *const Self, r: u8, bits: u64) bool {
            if (!c.in.abi.x86 or r < FP or r >= FLAGS or !c.inlineCall(c.first)) return false;
            const op = ssa.VectorOp.decode(c.aux[c.first]) orelse return false;
            return switch (op) {
                .sum, .vsum_u8x16, .vsum_u32x4 => bits == 0,
                .vpopcnt128, .vcnt128 => bits == 0 or bits == 0x5555_5555 or bits == 0x3333_3333 or bits == 0x0f0f_0f0f,
                .vshli, .vshri, .vroli => if (ssa.VectorOp.turn(c.aux[c.first])) |t| blk: {
                    if (t.width != 8) break :blk false;
                    const lane: u8 = if (op == .vshri)
                        @as(u8, 0xff) >> @intCast(t.by)
                    else
                        @truncate(@as(u16, 0xff) << @intCast(t.by));
                    break :blk bits == @as(u32, lane) * 0x0101_0101;
                } else false,
                .vsari => if (ssa.VectorOp.turn(c.aux[c.first])) |t|
                    t.width == 8 and t.by == 7 and bits == 0
                else
                    false,
                .vshl_u8x16 => bits == 0xf0f0_f0f0 or bits == 0xfcfc_fcfc or bits == 0xfefe_fefe,
                .vshr_u8x16 => bits == 0x0f0f_0f0f or bits == 0x3f3f_3f3f or bits == 0x7f7f_7f7f,
                .vshl_u32x4, .vshr_u32x4, .vshr_i32x4 => bits == 31,
                .vshl_u64x2, .vshr_u64x2, .vshr_i64x2 => bits == 63,
                .tbl => bits == 0 or bits == 0x7070_7070 or (bits <= 0x0f0f_0f0f and bits % 0x0101_0101 == 0),
                else => false,
            };
        }

        /// Equal constants, symbols, or frame addresses are one operand: no code can tell them apart.
        fn sameValue(c: *const Self, x: u32, v: u32) bool {
            if (x == v) return true;
            const op = c.ops[v];
            if (op == .const_u64) return c.ops[x] == .const_u64 and c.in.f.constValueAt(x) == c.in.f.constValueAt(v);
            if (op == .fn_ptr) return c.ops[x] == .fn_ptr and c.aux[x] == c.aux[v];
            if (op == .str_ptr or op == .global_addr or op == .extern_addr) {
                return c.ops[x] == op and c.lhs[x] == c.lhs[v];
            }
            if (c.addrOfValue(v)) |av| {
                if (c.addrOfValue(x)) |ax| return ax == av;
            }
            return false;
        }

        fn leaf(c: *const Self, v: u32) ?u28 {
            for (c.ids[0..c.n], 0..) |x, k| {
                if (c.sameValue(x, v)) return @as(u28, 1) << @intCast(k);
            }
            return null;
        }

        /// The bit of an equal constant whose home is `loc`, which must hold it.
        fn twin(c: *const Self, loc: u32) ?@TypeOf(c.twins[0]) {
            for (c.twins[0..c.n_twins]) |t| if (c.home(t.v) == loc) return t;
            return null;
        }

        // ---- group description, from SSA only ----

        fn operand(c: *Self, v: u32) Error!u28 {
            if (v >= c.ops.len) return c.fail(.unsupported, NONE, v, .junk);
            if (v >= c.first and v < c.last) return c.group_deps[v];
            if (c.deferred[v] and !(c.from_flags and v == c.lhs[c.last - 1])) {
                const l = try c.operand(c.lhs[v]);
                const r = switch (c.ops[v].operands()) {
                    .lhs => 0,
                    .pair => try c.operand(c.rhs[v]),
                    .none, .triple, .arguments, .indirect => return c.fail(.unsupported, NONE, v, .junk),
                };
                try c.describe(v, l, r, 0);
                return l | r;
            }
            if (c.leaf(v)) |bit| {
                if (c.ids[@ctz(bit)] != v) {
                    const dup = for (c.twins[0..c.n_twins]) |t| {
                        if (t.v == v) break true;
                    } else false;
                    if (!dup) {
                        if (c.n_twins == c.twins.len) return c.fail(.unsupported, NONE, v, .junk);
                        c.twins[c.n_twins] = .{ .v = v, .bit = bit };
                        c.n_twins += 1;
                    }
                }
                return bit;
            }
            if (c.n == c.ids.len) return c.fail(.unsupported, NONE, v, .junk);
            c.ids[c.n] = v;
            const bit = @as(u28, 1) << c.n;
            c.n += 1;
            if (c.ops[v] == .const_u64) c.const_leaves |= bit;
            return bit;
        }

        fn pair(c: *Self, order: Order, l: u28, r: u28) Error!void {
            if (c.n_pairs == c.pairs.len) return c.fail(.unsupported, NONE, NONE, .junk);
            c.pairs[c.n_pairs] = .{ .order = order, .l = l, .r = r, .either = false };
            c.n_pairs += 1;
        }

        fn addStore(c: *Self, l: u28, r: u28, width: u8) Error!void {
            if (c.n_stores == c.stores.len) return c.fail(.unsupported, NONE, NONE, .junk);
            c.stores[c.n_stores] = .{ .l = l, .r = r, .width = width };
            c.n_stores += 1;
        }

        fn shiftOperand(c: *const Self, v: u32) bool {
            return (c.deferred[v] or (v >= c.first and v < c.last)) and
                (c.ops[v] == .shl or c.ops[v] == .lsr or c.ops[v] == .ror);
        }

        fn isChangedOp(c: *const Self, v: u32) bool {
            return c.deferred[v] and (c.ops[v] == .bit_xor or c.ops[v] == .sub);
        }

        /// The inverse or the negative of a value that its user makes: one of the two registers of that, and not any
        /// one.
        fn changedOperand(c: *const Self, v: u32) bool {
            if (c.isChangedOp(v)) return true;
            return c.deferred[v] and c.ops[v] == .bit_and and
                (c.isChangedOp(c.lhs[v]) or c.isChangedOp(c.rhs[v]));
        }

        fn member(c: *Self, i: u32) Error!void {
            const op = c.ops[i];
            c.group_deps[i] = 0;
            switch (op.operands()) {
                .none, .indirect => return,
                .arguments => {
                    if (op == .call or !c.inlineCall(i)) return;
                    const args = c.in.f.callArgsOf(i);
                    if (op == .vector and
                        c.vectorOp(i) == .vmul_f64x2 and
                        args.len == 3 and
                        c.deferred[args[1]] and
                        c.ops[args[1]] == .stack_alloc)
                    {
                        const scalar = c.in.f.callArgsOf(args[1] + 1)[0];
                        const l = try c.operand(args[0]);
                        const r = try c.operand(scalar);
                        c.lane_scalar = scalar;
                        c.group_deps[i] = l | r | try c.operand(args[2]);
                        c.must |= c.group_deps[i];
                        return c.pair(.arith, l, r);
                    }
                    var arg_deps: [4]u28 = .{ 0, 0, 0, 0 };
                    var found_vec_mem: ?struct { slot: u32, load_inst: u32, addr: u32, arg_idx: u8 } = null;
                    for (args, 0..) |v, j| {
                        const pending_load: ?u32 = if (op == .vector) c.findPendingVecLoad(v) else null;
                        const dep: u28 = if (pending_load) |load_inst| blk: {
                            const vop_i = c.vectorOp(i);
                            const ok_fold = if (c.lhs[v] == 16)
                                vop_i == .vf32_to_f64_lo and j == 0 and ssa.VectorOp.isWide(c.aux[i])
                            else
                                vop_i != .vf32_to_f64_lo and j < 2 and ssa.VectorOp.isWide(c.aux[i]);
                            if (found_vec_mem != null or !ok_fold) {
                                return c.fail(.unsupported, NONE, v, .junk);
                            }
                            const addr = c.in.f.callArgsOf(load_inst)[0];
                            found_vec_mem = .{
                                .slot = v,
                                .load_inst = load_inst,
                                .addr = addr,
                                .arg_idx = @intCast(j),
                            };
                            break :blk try c.operand(addr);
                        } else try c.operand(v);
                        if (j < arg_deps.len) arg_deps[j] = dep;
                        c.group_deps[i] |= dep;
                    }
                    c.must |= c.group_deps[i];
                    if (found_vec_mem) |vm| {
                        c.vec_mem = .{
                            .slot = vm.slot,
                            .load_inst = vm.load_inst,
                            .addr = vm.addr,
                            .mem_deps = arg_deps[vm.arg_idx],
                            .other_deps = if (args.len >= 3) arg_deps[1 - vm.arg_idx] else 0,
                            .arg_idx = vm.arg_idx,
                        };
                    }
                    if (op == .encoded and args.len > 1) {
                        try c.pair(.arith, arg_deps[0], arg_deps[1]);
                    }
                    if (c.vectorOp(i)) |v| {
                        if (v == .vmla_f32x4 or v == .vmla_f64x2 or v == .vmla_u32x4) {
                            c.fma3 = .{
                                .acc = arg_deps[2],
                                .mul0 = arg_deps[0],
                                .mul1 = arg_deps[1],
                            };
                        } else if (v == .vonto1 and c.in.abi.x86) {
                            try c.pair(.arith, arg_deps[0], arg_deps[2]);
                        } else if (v.ordered()) {
                            const l = arg_deps[0];
                            const r = arg_deps[1];
                            if (v == .vwords) c.words = .{ .data = .{ l, r }, .to = args[2] };
                            // Without a register that both other inputs share, a pick takes the second one by the mask
                            // first.
                            if (v == .cas128) {
                                c.shared = r;
                            } else if (v == .vpick128) {
                                const m = arg_deps[2];
                                c.pick3 = .{ .mask = m, .yes = l, .no = r };
                                try c.pair(.arith, l | m, r);
                            } else if (v == .vonto2 and c.in.abi.x86) {
                                c.pick3 = .{ .mask = l, .no = r, .yes = arg_deps[3] };
                            } else {
                                try c.pair(.arith, l, r);
                            }
                        }
                    }
                    return;
                },
                .lhs, .pair, .triple => {},
            }
            if (op == .ret and (c.lhs[i] == NONE or c.in.f.ret_type.isPair())) {
                if (c.lhs[i] != NONE) _ = try c.operand(c.lhs[i]);
                return;
            }
            const l = try c.operand(c.lhs[i]);
            c.asked = l;
            const r: u28 = if (op.operands() == .lhs) 0 else try c.operand(c.rhs[i]);
            const x: u28 = if (op.operands() == .triple) try c.operand(c.aux[i]) else 0;
            c.group_deps[i] = l | r | x;
            if (op != .ret and !(op == .branch and c.rhs[i] == c.aux[i])) c.must |= l | r | x;
            try c.describe(i, l, r, x);
        }

        /// Records which operands may not trade places.
        fn describe(c: *Self, i: u32, l: u28, r: u28, x: u28) Error!void {
            switch (c.ops[i]) {
                .sub, .subs_b, .udiv, .sdiv, .urem, .shl, .lsr, .asr, .ror, .ror32, .fsub, .fdiv => try c.pair(
                    .arith,
                    l,
                    r,
                ),
                .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => try c.pair(.compare, l, r),
                // Beside comparisons that do have an order.
                .cmp_eq, .cmp_ne => {
                    try c.pair(.compare, l, r);
                    c.pairs[c.n_pairs - 1].either = true;
                },
                // x86 compares the other way round so that NaN fails.
                .fcmp_lt, .fcmp_le => if (c.in.abi.x86) try c.pair(.compare, r, l) else try c.pair(.compare, l, r),
                // The instruction changes its second register, so a value that it computes itself comes last.
                .select => if (c.deferred[c.rhs[i]]) try c.pair(.choose, x, r) else try c.pair(.choose, r, x),
                .gep => {
                    if (c.aux[i] != 1 or c.changedOperand(c.rhs[i])) try c.pair(.arith, l, r);
                    if (c.in.abi.x86) switch (c.aux[i]) {
                        3, 5, 6, 9, 10, 12, 18, 20, 24, 36, 40, 72 => try c.pair(.arith, r, r),
                        else => {},
                    };
                },
                .add, .bit_and, .bit_or, .bit_xor => {
                    const ls = c.shiftOperand(c.lhs[i]);
                    const rs = c.shiftOperand(c.rhs[i]);
                    if (ls and (!rs or c.ops[c.rhs[i]] == .shl)) {
                        try c.pair(.arith, r, l);
                    } else if (rs) {
                        try c.pair(.arith, l, r);
                    }
                    if (c.changedOperand(c.lhs[i])) {
                        try c.pair(.arith, r, l);
                    } else if (c.changedOperand(c.rhs[i])) {
                        try c.pair(.arith, l, r);
                    }
                },
                .store8, .store16, .store32, .store64, .sfi_store8, .sfi_store64 => try c.addStore(
                    l,
                    r,
                    @intCast(c.ops[i].accessWidth()),
                ),
                .atomic_store => try c.addStore(l, r, 0),
                .atomic_rmw_add,
                .atomic_rmw_sub,
                .atomic_rmw_xchg,
                .atomic_rmw_and,
                .atomic_rmw_or,
                .atomic_rmw_xor,
                .atomic_cas,
                => try c.addStore(l, l | r | x, 0),
                else => {},
            }
        }

        /// Reserved syscall numbers lower to instructions, not to a trap.
        fn inlineCall(c: *const Self, i: u32) bool {
            return c.ops[i] == .vector or
                c.ops[i] == .encoded or
                c.ops[i] == .syscall and (c.aux[i] == ssa.SMULH or ssa.Neon.decode(c.aux[i]) != null);
        }

        /// Null for an instruction on words too: what it holds may look like one of these.
        fn vectorOp(c: *const Self, i: u32) ?ssa.VectorOp {
            return if (c.ops[i] == .encoded) null else ssa.VectorOp.decode(c.aux[i]);
        }

        /// The instruction of the processor that the group stands for, and how many registers it reads.
        fn given(c: *const Self) ?struct { ssa.Encoded, u8 } {
            const args = if (c.ops[c.first] == .encoded or c.ops[c.first] == .vector)
                c.in.f.callArgsOf(c.first)
            else
                return null;
            if (c.ops[c.first] == .encoded) {
                const code: ssa.Encoded = @bitCast(c.aux[c.first]);
                return .{ code, @intCast(args.len - @intFromBool(code.onto)) };
            }
            const n = (ssa.VectorOp.decode(c.aux[c.first]) orelse return null).sources() orelse return null;
            return .{ @bitCast(math.cast(u32, c.in.f.constValueAt(args[n])) orelse return null), n };
        }

        fn addressed(c: *Self, s: Step, where: u28) Error!void {
            if (s.shared and c.shared != 0 and where & ~c.shared != 0) {
                return c.fail(.operands_swapped, s.base, NONE, .junk);
            }
        }

        fn ordered(c: *Self, order: Order, d0: u28, d1: u28, unary_rhs: bool) Error!void {
            if (order == .none or d1 == 0 or (d0 == 0 and !unary_rhs)) return;
            var any = false;
            for (c.pairs[0..c.n_pairs]) |p| {
                if (p.order != order) continue;
                if (d0 & ~p.l == 0 and d1 & ~p.r == 0 or p.either and d1 & ~p.l == 0 and d0 & ~p.r == 0) return;
                any = true;
            }
            if (any) return c.fail(.operands_swapped, NONE, NONE, .junk);
        }

        // ---- machine steps ----

        fn next(c: *Self) Error!Step {
            // Only the group says what a word means that no other operation has.
            const own: ?Step = if (@hasDecl(@TypeOf(c.isa), "given"))
                (if (c.given()) |x| c.isa.given(c.pos, x[0], x[1], c.ops[c.first] == .encoded) else null)
            else
                null;
            var s: Step = own orelse c.isa.decode(c.pos) orelse return c.fail(.undecodable, NONE, NONE, .junk);
            const calls = c.in.patches.call;
            if (s.kind == .nop and c.used[0] < calls.len and calls[c.used[0]].pos == c.pos) s.kind = .call;
            if (s.next <= c.pos or s.next > c.in.end) return c.fail(.undecodable, NONE, NONE, .junk);
            return s;
        }

        fn temp(c: *const Self, deps: u28, half: u1) Cell {
            return .{ .tag = .temp, .deps = deps | c.s.guard, .val = c.pos * 2 + half };
        }

        const IndexedStackExpect = struct { base: u32, disp: i64, scale: u2 };

        fn constIdxOffset(c: *const Self, v: u32) i64 {
            if (v >= c.ops.len or !c.deferred[v]) return 0;
            if (c.in.f.insts.items(.ty)[v].byteWidth() != 8) return 0;
            const op = c.ops[v];
            if (op == .add) {
                if (c.ops[c.rhs[v]] == .const_u64) {
                    if (math.cast(i32, @as(i64, @bitCast(c.in.f.constValueAt(c.rhs[v]))))) |d| return d;
                }
                if (c.ops[c.lhs[v]] == .const_u64) {
                    if (math.cast(i32, @as(i64, @bitCast(c.in.f.constValueAt(c.lhs[v]))))) |d| return d;
                }
            } else if (op == .sub and c.ops[c.rhs[v]] == .const_u64) {
                if (math.cast(i32, @as(i64, @bitCast(c.in.f.constValueAt(c.rhs[v]))))) |d| return -@as(i64, d);
            }

            return 0;
        }

        fn stackBaseAddr(c: *const Self, v: u32) ?struct { base: u32, disp: i64 } {
            if (v >= c.ops.len) return null;
            if (!c.deferred[v]) {
                const base_off = c.addrOfValue(v) orelse return null;
                return .{ .base = v, .disp = base_off };
            }
            if (c.in.f.insts.items(.ty)[v].byteWidth() != 8) return null;
            const op = c.ops[v];
            if (op == .add) {
                for ([_][2]u32{ .{ c.lhs[v], c.rhs[v] }, .{ c.rhs[v], c.lhs[v] } }) |p| {
                    if (c.ops[p[1]] != .const_u64 or c.deferred[p[0]]) continue;
                    const d = math.cast(i32, @as(i64, @bitCast(c.in.f.constValueAt(p[1])))) orelse continue;
                    const base_off = c.addrOfValue(p[0]) orelse continue;
                    return .{ .base = p[0], .disp = base_off + @as(i64, d) };
                }
            } else if (op == .sub and c.ops[c.rhs[v]] == .const_u64 and !c.deferred[c.lhs[v]]) {
                const d = math.cast(i32, @as(i64, @bitCast(c.in.f.constValueAt(c.rhs[v])))) orelse return null;
                const base_off = c.addrOfValue(c.lhs[v]) orelse return null;
                return .{ .base = c.lhs[v], .disp = base_off - @as(i64, d) };
            }

            return null;
        }

        fn decomposeIndexedExpr(
            c: *const Self,
            ptr: u32,
            extra_disp: i64,
            depth: u8,
            allow_root: bool,
        ) ?IndexedStackExpect {
            if (depth >= 4 or ptr >= c.ops.len or (!allow_root and !c.deferred[ptr])) return null;
            const op = c.ops[ptr];
            if (op == .gep) {
                const stride = c.aux[ptr];
                if (stride != 1 and stride != 2 and stride != 4 and stride != 8) return null;
                const sb = c.stackBaseAddr(c.lhs[ptr]) orelse return null;
                const idx_off = c.constIdxOffset(c.rhs[ptr]);
                const scaled = math.mul(i64, idx_off, @as(i64, stride)) catch return null;
                const total = math.add(i64, sb.disp, extra_disp) catch return null;
                return .{
                    .base = sb.base,
                    .disp = math.add(i64, total, scaled) catch return null,
                    .scale = @intCast(@ctz(stride)),
                };
            }
            if (op == .add and c.in.f.insts.items(.ty)[ptr].byteWidth() == 8) {
                for ([_][2]u32{ .{ c.lhs[ptr], c.rhs[ptr] }, .{ c.rhs[ptr], c.lhs[ptr] } }) |p| {
                    if (c.ops[p[1]] == .const_u64 and c.deferred[p[0]]) {
                        const d = math.cast(i32, @as(i64, @bitCast(c.in.f.constValueAt(p[1])))) orelse continue;
                        const next_disp = math.add(i64, extra_disp, d) catch continue;
                        if (c.decomposeIndexedExpr(p[0], next_disp, depth + 1, false)) |found| return found;
                    }
                }
                for ([_][2]u32{ .{ c.lhs[ptr], c.rhs[ptr] }, .{ c.rhs[ptr], c.lhs[ptr] } }) |p| {
                    const sb = c.stackBaseAddr(p[0]) orelse continue;
                    const idx_node = p[1];
                    var scale: u2 = 0;
                    var idx_off: i64 = 0;
                    if (idx_node < c.ops.len and c.deferred[idx_node] and c.ops[idx_node] == .shl and
                        c.ops[c.rhs[idx_node]] == .const_u64)
                    {
                        const k = c.in.f.constValueAt(c.rhs[idx_node]);
                        if (k < 1 or k > 3) continue;
                        scale = @intCast(k);
                        idx_off = c.constIdxOffset(c.lhs[idx_node]);
                    } else {
                        idx_off = c.constIdxOffset(idx_node);
                    }
                    const scaled = math.mul(i64, idx_off, @as(i64, 1) << scale) catch continue;
                    const total = math.add(i64, sb.disp, extra_disp) catch continue;
                    return .{
                        .base = sb.base,
                        .disp = math.add(i64, total, scaled) catch continue,
                        .scale = scale,
                    };
                }
            }
            return null;
        }

        fn expectedIndexedStackAddr(c: *const Self, s: Step) ?IndexedStackExpect {
            // `s.width` is in bytes (4/8 for scalar, 32/64 for 256/512-bit vector memory-operand ops).
            if (s.mem_arith != .none and s.width >= 32) {
                const vm = c.vec_mem orelse return null;
                return c.decomposeIndexedExpr(vm.addr, 0, 0, false);
            }
            if (s.signed) {
                if (!c.signedLoadOk(s.width)) return null;
                const load_id = c.lhs[c.lhs[c.first]];
                return c.decomposeIndexedExpr(c.lhs[load_id], c.rhs[load_id], 0, false);
            }
            const op = c.ops[c.first];
            if (op.isLoad()) return c.decomposeIndexedExpr(c.lhs[c.first], c.rhs[c.first], 0, false);
            if (op.isStore()) return c.decomposeIndexedExpr(c.lhs[c.first], c.aux[c.first], 0, false);
            if (op == .vector) {
                const vop = c.vectorOp(c.first) orelse return null;
                const args = c.in.f.callArgsOf(c.first);
                if (args.len != 2) return null;
                const ptr = switch (vop) {
                    .vload128, .load => args[0],
                    .vstore128 => args[1],
                    else => return null,
                };
                return c.decomposeIndexedExpr(ptr, 0, 0, false);
            }
            return null;
        }

        /// For an indexed stack access the field displacement may be part
        /// of the base. Require exactly the original object and offset.
        fn readBase(c: *Self, s: Step) Error!u28 {
            if (s.index == NO or s.base == NO or c.block == NONE) return c.read(s.base);
            if (c.in.abi.x86) {
                const cell = try c.raw(s.base);
                if (cell.tag != .addr) return c.read(s.base);
                const expected = c.expectedIndexedStackAddr(s) orelse return c.read(s.base);
                const bit = c.leaf(expected.base) orelse return c.read(s.base);
                if (s.scale != expected.scale or @as(i64, cell.val) + s.disp != expected.disp) {
                    return c.fail(.wrong_value, s.base, expected.base, cell);
                }
                c.seen |= bit;
                return bit;
            }
            const op = c.ops[c.first];
            if (!op.isLoad() and !op.isStore()) return c.read(s.base);
            const sum = c.lhs[c.first];
            if (c.ops[sum] != .gep and c.ops[sum] != .add) return c.read(s.base);
            const base = c.lhs[sum];
            if (c.ops[base] != .stack_alloc) return c.read(s.base);
            const bit = c.leaf(base) orelse return c.read(s.base);
            const start = c.objectAt(base) orelse return c.read(s.base);
            const off = if (op.isLoad()) c.rhs[c.first] else c.aux[c.first];
            const cell = try c.raw(s.base);
            if (cell.tag != .addr or cell.val + s.disp != start + off)
                return c.fail(.wrong_value, s.base, base, cell);
            c.seen |= bit;
            return bit;
        }

        /// Frame offset, or null when the address is computed from values.
        fn frameAddress(c: *Self, s: Step) Error!?i64 {
            if (s.index != NO or s.base == NO) return null;
            const cell = try c.raw(s.base);
            return if (cell.tag == .addr) @as(i64, cell.val) + s.disp else null;
        }

        /// Frame offset of an object; an argument area comes from the ABI alone.
        fn objectAt(c: *const Self, v: u32) ?i64 {
            return switch (c.ops[v]) {
                .stack_alloc => if (c.in.locs[v].tag == .stack_obj) c.in.locs[v].val else null,
                .argument_area => if (c.aux[v] == @backingInt(ssa.Area.incoming))
                    c.in.incoming
                else
                    c.in.choice(@fromBackingInt(@intCast(c.rhs[v]))).shadow,
                else => null,
            };
        }

        /// Frame offset of a stack object or an interior/end `add(stack_alloc, const_u64)` address.
        fn addrOfValue(c: *const Self, v: u32) ?i64 {
            if (c.objectAt(v)) |base| return base;
            if (c.ops[v] == .add and c.in.f.insts.items(.ty)[v].byteWidth() == 8) {
                for ([_][2]u32{ .{ c.lhs[v], c.rhs[v] }, .{ c.rhs[v], c.lhs[v] } }) |p| {
                    if (p[0] >= c.ops.len or p[1] >= c.ops.len) continue;
                    if (c.ops[p[0]] != .stack_alloc or c.ops[p[1]] != .const_u64) continue;
                    const base = c.objectAt(p[0]) orelse continue;
                    const k = c.in.f.constValueAt(p[1]);
                    if (k > c.lhs[p[0]] or k > (1 << 28)) continue;
                    return base + @as(i64, @intCast(k));
                }
            }
            return null;
        }

        /// Bounds `[lo, hi)` of the stack object owned or pointed into by `v`.
        fn objectBounds(c: *const Self, v: u32) ?[2]i64 {
            if (c.objectAt(v)) |base| return .{ base, base + c.lhs[v] };
            if (c.ops[v] == .add and c.in.f.insts.items(.ty)[v].byteWidth() == 8) {
                for ([_][2]u32{ .{ c.lhs[v], c.rhs[v] }, .{ c.rhs[v], c.lhs[v] } }) |p| {
                    if (p[0] >= c.ops.len or p[1] >= c.ops.len) continue;
                    if (c.ops[p[0]] != .stack_alloc or c.ops[p[1]] != .const_u64) continue;
                    const base = c.objectAt(p[0]) orelse continue;
                    const k = c.in.f.constValueAt(p[1]);
                    if (k > c.lhs[p[0]] or k > (1 << 28)) continue;
                    return .{ base + @as(i64, @intCast(k)), base + c.lhs[p[0]] };
                }
            }
            return null;
        }

        /// The operand whose object contains [offset, offset + width).
        fn object(c: *Self, offset: i64, width: u8) ?u28 {
            for (c.ids[0..c.n], 0..) |v, k| {
                const bounds = c.objectBounds(v) orelse continue;
                if (offset < bounds[0] or offset + width > bounds[1]) continue;
                const bit = @as(u28, 1) << @intCast(k);
                c.seen |= bit;
                return bit;
            }
            for (c.twins[0..c.n_twins]) |t| {
                const bounds = c.objectBounds(t.v) orelse continue;
                if (offset < bounds[0] or offset + width > bounds[1]) continue;
                c.seen |= t.bit;
                return t.bit;
            }
            return null;
        }

        /// Explicit native SSA load/store targeting a `stack_alloc` at its exact SSA offset when
        /// `[off, off + width)` exceeds the object's size (e.g. a dynamically unreachable branch).
        /// Never applies in SFI mode and never matches a spill/reload or a mismatched offset/width.
        fn outOfBoundsStackObject(c: *Self, s: Step, offset: i64, k: usize) ?u28 {
            if (c.in.sfi or c.block == NONE) return null;
            const u: u32 = switch (s.kind) {
                .store => blk: {
                    if (k == 0 and c.last == c.first + 1) break :blk c.first;
                    if (s.b != NO and c.last == c.first + 2) break :blk c.first + @as(u32, @intCast(k));
                    return null;
                },
                .load => blk: {
                    if (s.signed) {
                        if (k != 0 or !c.signedLoadOk(s.width)) return null;
                        break :blk c.lhs[c.lhs[c.first]];
                    }
                    if (c.ops[c.first].isLoad()) {
                        if (k == 0 and (c.last == c.first + 1 or s.mem_arith != .none)) break :blk c.first;
                        if (s.rd2 != NO and c.last == c.first + 2) break :blk c.first + @as(u32, @intCast(k));
                    }
                    return null;
                },
                else => return null,
            };
            const op = c.ops[u];
            if (if (s.kind == .store) !op.isStore() else !op.isLoad()) return null;
            if (s.width != op.accessWidth()) return null;
            const ptr = c.lhs[u];
            if (ptr >= c.ops.len) return null;
            const base = c.addrOfValue(ptr) orelse return null;
            const ssa_off: i64 = if (s.kind == .store) c.aux[u] else c.rhs[u];
            if (offset != base + ssa_off) return null;
            const bit = c.leaf(ptr) orelse return null;
            c.seen |= bit;
            return bit;
        }

        /// Reject reading a vector or opmask register whose available width is narrower than the consumer requires.
        fn checkVecWidth(c: *Self, r: u8, want: u8) Error!void {
            if (r >= K0 and r < K0 + 8) {
                if (want > 0 and c.s.kmask_width[r - K0] < want) {
                    return c.fail(.wrong_value, r, c.first, c.s.kmask[r - K0]);
                }
                return;
            }
            if (r < FP or r >= FLAGS or want < 32) return;
            const bit: u32 = @as(u32, 1) << @intCast(r - FP);
            const cell = c.s.regs[r];
            if (want >= 64) {
                const ok = switch (cell.tag) {
                    .temp => (c.s.wide512_fp & bit) != 0,
                    .in, .object => (c.s.upper256_lost & bit) == 0,
                    .constant => c.s.const_fp_width[r - FP] >= want,
                    else => true,
                };
                if (!ok) return c.fail(.wrong_value, r, c.first, cell);
            } else {
                const ok = switch (cell.tag) {
                    .temp => (c.s.wide_fp & bit) != 0,
                    .in, .object => (c.s.upper_lost & bit) == 0,
                    .constant => c.s.const_fp_width[r - FP] >= want,
                    else => true,
                };
                if (!ok) return c.fail(.wrong_value, r, c.first, cell);
            }
        }

        fn step(c: *Self, s: Step) Error!void {
            if (s.rhs_lane_zero) {
                const scalar = c.lane_scalar orelse return c.fail(.wrong_value, s.b, NONE, .junk);
                try c.expect(s.b, id(scalar), .wrong_value);
                c.lane_scalar = null;
            }
            defer if (s.kind != .vzeroupper and s.rd >= K0 and s.rd < K0 + 8) {
                c.s.kmask_width[s.rd - K0] = s.width;
            } else if (s.kind != .vzeroupper and s.rd >= FP and s.rd < FLAGS) {
                const bit: u32 = @as(u32, 1) << @intCast(s.rd - FP);
                const rd_fp = s.rd - FP;
                c.s.const_fp_width[rd_fp] = if (s.kind == .imm)
                    s.width
                else if (s.kind == .move and s.a >= FP and s.a < FLAGS)
                    @min(s.width, c.s.const_fp_width[s.a - FP])
                else
                    0;
                if (s.width >= 64) {
                    c.s.wide_fp |= bit;
                    c.s.wide512_fp |= bit;
                    c.s.upper_lost &= ~bit;
                    c.s.upper256_lost &= ~bit;
                } else if (s.width >= 32) {
                    c.s.wide_fp |= bit;
                    c.s.wide512_fp &= ~bit;
                    c.s.upper_lost &= ~bit;
                    c.s.upper256_lost |= bit;
                } else {
                    c.s.wide_fp &= ~bit;
                    c.s.wide512_fp &= ~bit;
                    c.s.upper_lost |= bit;
                    c.s.upper256_lost |= bit;
                }
            };
            switch (s.kind) {
                .nop, .jump, .jump_reg, .cond, .ret, .trap, .call, .call_reg, .syscall => {},
                .vzeroupper => {
                    for (0..16) |k| {
                        const r: u8 = FP + @as(u8, @intCast(k));
                        const bit: u32 = @as(u32, 1) << @intCast(k);
                        const cell = c.s.regs[r];
                        const wide_obj = cell.tag == .object and c.lhs[cell.val] > 16;
                        const wide_tmp = cell.tag == .temp and (c.s.wide_fp & bit) != 0;
                        if (wide_obj or wide_tmp) c.write(r, .junk);
                        if (c.s.const_fp_width[k] > 16) c.s.const_fp_width[k] = 16;
                    }
                    c.s.wide_fp &= ~@as(u32, 0xffff);
                    c.s.wide512_fp &= ~@as(u32, 0xffff);
                    c.s.upper_lost |= 0xffff;
                    c.s.upper256_lost |= 0xffff;
                },
                .move => {
                    if (s.a >= K0 and s.a < K0 + 8) {
                        // `kmovq` (`width == 8`) reads 64 mask bits (from a 64B compare); `kmovd` (`width == 4`) reads 32.
                        try c.checkVecWidth(s.a, s.width *| 8);
                    } else if (s.width >= 32 and s.rd >= FP and s.rd < FLAGS and s.a >= FP and s.a < FLAGS) {
                        try c.checkVecWidth(s.a, s.width);
                    }
                    var val = if (c.isMemchrScratchVec(s.a))
                        c.temp(0, 0)
                    else if (c.holdsSlot(s.a))
                        c.temp(try c.read(s.a), 0)
                    else if (s.rd < FP)
                        c.word(s.a, 0) orelse try c.settled(s.a)
                    else
                        try c.settled(s.a);
                    // Narrow moves (e.g. 32-bit movd) preserve at most 32 bits; GPR->FP moves carry at most 64 bits.
                    if (s.width < 8) {
                        const is_reduction_const = if (c.constBits(val)) |bits|
                            c.reductionConstant(s.rd, bits)
                        else
                            false;
                        const narrowing = c.block != NONE and
                            ((c.ops[c.first] == .reinterpret and fitsIn32(c.in.f.insts.items(.ty)[c.first])) or
                                (c.inlineCall(c.first) and s.rd >= FP and s.a < FP and !is_reduction_const));
                        if (narrowing) {
                            val = c.temp(try c.read(s.a), 0);
                        } else switch (val.tag) {
                            .entry, .entry_high, .addr, .object, .joined => val = .junk,
                            .arg => if (!fitsIn32(c.in.f.param_types[val.val])) {
                                val = .junk;
                            },
                            .res => if (c.first != NONE and !fitsIn32(c.in.f.insts.items(.ty)[c.first])) {
                                val = .junk;
                            },
                            .id => if (!fitsIn32(c.in.f.insts.items(.ty)[val.val])) {
                                val = .junk;
                            },
                            .constant => val = if (c.constBits(val)) |bits|
                                try c.constant(bits & 0xffff_ffff)
                            else
                                .junk,
                            .in, .low => val = .{ .tag = .low32, .val = val.val },
                            .temp => if (c.fp_chain_val != NONE and val.val == c.fp_chain_val and
                                c.fp_chain_pos > c.first and c.in.f.insts.items(.ty)[c.fp_chain_pos - 1] != .f32)
                            {
                                val = .junk;
                            },
                            .low32, .mem, .junk, .undef => {},
                        }
                    } else if (s.rd >= FP and s.rd < FLAGS and s.a < FP) {
                        if (val.tag == .entry and c.in.abi.halves >> @intCast(val.val) & 1 == 0) {
                            return c.fail(.callee_register_lost, @intCast(val.val), NONE, val);
                        }
                        if (val.tag == .in) val = .{ .tag = .low, .val = val.val };
                    }
                    const keep_upper = s.a >= FP and s.a < FLAGS and s.rd >= FP and s.rd < FLAGS and
                        s.width >= 16 and (c.s.res_upper_ok & (@as(u32, 1) << @intCast(s.a - FP))) != 0;
                    c.write(s.rd, val);
                    if (keep_upper) c.s.res_upper_ok |= @as(u32, 1) << @intCast(s.rd - FP);
                },
                .imm => {
                    c.write(s.rd, try c.constant(s.imm));
                    if (s.flags_out) {
                        c.s.regs[FLAGS] = c.temp(0, 0);
                        c.s.flags_ovf_only = false;
                    }
                },
                .insert => {
                    const old = try c.raw(s.rd);
                    const bits = c.constBits(old) orelse return c.fail(.wrong_value, s.rd, NONE, old);
                    c.write(s.rd, try c.constant(bits & s.keep | s.imm));
                },
                .sp_set => c.s.sp = blk: {
                    const cell = try c.raw(s.a);
                    if (cell.tag != .addr) return c.fail(.stack_pointer, s.a, NONE, cell);
                    break :blk @as(i64, cell.val) + s.disp;
                },
                .sp_align => {
                    if (c.block != NONE or c.s.sp != c.in.gap or c.in.gap == 0) {
                        return c.fail(.stack_pointer, SP, NONE, .junk);
                    }
                    c.s.sp = 0;
                },
                .push => {
                    c.s.sp -= 8;
                    try c.setSlot(
                        c.slotOf(c.s.sp) orelse return c.fail(.frame_overlap, SP, NONE, .junk),
                        try c.raw(s.a),
                    );
                },
                .pop => {
                    c.write(s.rd, c.slot(c.slotOf(c.s.sp) orelse return c.fail(.frame_overlap, SP, NONE, .junk)));
                    c.s.sp += 8;
                },
                .mask => {
                    const cell = try c.raw(s.a);
                    if (c.constBits(cell)) |bits| return c.write(s.rd, try c.constant(bits & s.keep));
                    if (c.block == NONE) return c.convertArgument(s);
                    if (cell.tag == .res and cell.val >> 4 >= c.begin and cell.deps == FROM_CALL) {
                        const mask_width: u28 = switch (s.keep) {
                            0xff => 1,
                            0xffff => 2,
                            0xffff_ffff => 4,
                            else => 0,
                        };
                        if (mask_width != 0) {
                            c.seen |= FROM_CALL;
                            return c.write(s.rd, .{ .tag = .res, .deps = FROM_CALL | mask_width, .val = cell.val });
                        }
                    }
                    c.write(s.rd, c.temp(try c.read(s.a), 0));
                },
                .add => {
                    const cell = try c.raw(s.a);
                    if (cell.tag == .addr) {
                        const sum = math.cast(u32, @as(i64, cell.val) + s.disp) orelse
                            return c.fail(.stack_pointer, s.a, NONE, cell);
                        for (c.ids[0..c.n], 0..) |v, k| {
                            if (c.holds(cell, id(v)) == true) {
                                c.seen |= @as(u28, 1) << @intCast(k);
                            }
                        }
                        return c.write(s.rd, .{ .tag = .addr, .val = sum });
                    }
                    const d = try c.read(s.a);
                    c.write(s.rd, c.temp(d, 0));
                    if (s.flags_out) {
                        c.s.regs[FLAGS] = c.temp(d, 1);
                        c.s.flags_ovf_only = false;
                    }
                },
                .op => {
                    if (s.upper) {
                        if (c.word(s.a, 1)) |cell| return c.write(s.rd, cell);
                        const src_cell = try c.raw(s.a);
                        if (s.a >= FP and s.a < FLAGS and
                            (c.s.res_upper_ok & (@as(u32, 1) << @intCast(s.a - FP))) != 0 and
                            src_cell.tag == .res and src_cell.val >> 4 >= c.begin and
                            src_cell.deps == FROM_CALL and (src_cell.val & 15) == 8)
                        {
                            c.seen |= FROM_CALL;
                            return c.write(s.rd, .{
                                .tag = .res,
                                .deps = FROM_CALL,
                                .val = (src_cell.val & ~@as(u32, 15)) | 15,
                            });
                        }
                    }
                    if (s.joins and c.block != NONE and
                        (c.ops[c.first] == .call or c.ops[c.first] == .call_indirect or c.ops[c.last - 1] == .ret))
                    {
                        return c.write(s.rd, try c.join(.{ try c.raw(s.a), try c.raw(s.b) }));
                    }
                    if (c.block == NONE) return c.fail(.wrong_value, s.a, NONE, .junk);
                    if (c.in.abi.x86 and s.a == NO and s.b == NO and s.c == NO and s.rd != NO and s.rd < FP) {
                        if (try c.consumeRipSymPatch(s.rd)) |sym| {
                            c.write(s.rd, sym);
                            return;
                        }
                    }
                    const a_val: u32 = if (s.a < FLAGS and c.s.regs[s.a].tag == .temp) c.s.regs[s.a].val else NONE;
                    const b_val: u32 = if (s.b < FLAGS and c.s.regs[s.b].tag == .temp) c.s.regs[s.b].val else NONE;
                    const b_const_bits: ?u64 = if (s.b < FLAGS) c.constBits(c.s.regs[s.b]) else null;
                    const is_fneg_step = c.in.abi.x86 and s.rd >= FP and s.rd < FLAGS and
                        c.fp_chain_pos < c.last and c.ops[c.fp_chain_pos] == .fneg;
                    const is_vec_bcast_const = c.in.abi.x86 and s.a < FP and s.b == NO and s.c == NO and
                        s.rd >= FP and s.rd < FLAGS and
                        (if (c.constBits(c.s.regs[s.a])) |bits| c.reductionConstant(s.rd, bits) else false);
                    const d0 = if (is_vec_bcast_const)
                        @as(u28, 0)
                    else if (c.in.abi.x86 and s.a != NO and s.b != NO and s.c == NO and
                        s.rd != NO and s.rd < FP and !s.flags_out and !s.flags_in and
                        c.last == c.first + 1 and (c.ops[c.first] == .gep or c.ops[c.first] == .add))
                    blk_lea: {
                        const base_cell = try c.raw(s.a);
                        if (base_cell.tag != .addr) break :blk_lea try c.read(s.a);
                        const expected = c.decomposeIndexedExpr(c.first, 0, 0, true) orelse
                            break :blk_lea try c.read(s.a);
                        const bit = c.leaf(expected.base) orelse break :blk_lea try c.read(s.a);
                        if (s.scale != expected.scale or @as(i64, base_cell.val) + s.disp != expected.disp) {
                            return c.fail(.wrong_value, s.a, expected.base, base_cell);
                        }
                        c.seen |= bit;
                        break :blk_lea bit;
                    } else try c.read(s.a);
                    // An `fneg` sign-bit mask shares bits with `-0.0`; validate it via `b_const_bits`
                    // in `checkFpChainStep` without attributing a `-0.0` literal leaf to `fneg`'s result.
                    const d1 = if (is_fneg_step) @as(u28, 0) else try c.read(s.b);
                    const d2 = try c.read(s.c);
                    const vop = if (c.inlineCall(c.first)) c.vectorOp(c.first) else null;
                    if (s.a >= K0 and s.a < K0 + 8 and s.rd < FP) {
                        // `kmovq` (`width == 8`) reads 64 mask bits (from a 64B compare); `kmovd` (`width == 4`) reads 32.
                        if (vop == .vmask_u8x16 and ssa.VectorOp.isWideAny(c.aux[c.first])) {
                            const want_kbytes: u8 = if (ssa.VectorOp.isWide512(c.aux[c.first])) 8 else 4;
                            if (s.width < want_kbytes) return c.fail(.wrong_value, s.a, c.first, c.s.kmask[s.a - K0]);
                        }
                        try c.checkVecWidth(s.a, s.width *| 8);
                    } else if (vop == .vmask_u8x16 and ssa.VectorOp.isWideAny(c.aux[c.first]) and
                        s.a >= FP and s.a < FLAGS and (s.rd < FP or (s.rd >= K0 and s.rd < K0 + 8)))
                    {
                        const want_bytes: u8 = if (ssa.VectorOp.isWide512(c.aux[c.first])) 64 else 32;
                        if (s.width != want_bytes) return c.fail(.wrong_value, s.a, c.first, c.s.regs[s.a]);
                        try c.checkVecWidth(s.a, want_bytes);
                    } else if (s.width >= 16) {
                        if (vop == .vpair512 and s.width == 64) {
                            try c.checkVecWidth(s.a, 32);
                            try c.checkVecWidth(s.b, 32);
                        } else if (vop == .vf32_to_f64_lo and (s.width == 32 or s.width == 64)) {
                            const want_wide512 = s.width == 64;
                            const ok_aux = if (want_wide512)
                                ssa.VectorOp.isWide512(c.aux[c.first])
                            else
                                ssa.VectorOp.isWide(c.aux[c.first]);
                            if (!ok_aux or s.a < FP or s.a >= FLAGS or s.b != NO or s.c != NO) {
                                return c.fail(.unsupported, s.a, c.first, .junk);
                            }
                            const src_bytes: u8 = s.width / 2;
                            try c.checkVecWidth(s.a, src_bytes);
                            const src_cell = c.s.regs[s.a];
                            if (src_cell.tag == .object and c.lhs[src_cell.val] != src_bytes) {
                                return c.fail(.wrong_value, s.a, c.first, src_cell);
                            }
                        } else if ((vop == .vlo256 or vop == .vhi256) and s.width == 32) {
                            try c.checkVecWidth(s.a, 64);
                        } else if ((vop == .vlo128 or vop == .vhi128) and s.width == 16) {
                            try c.checkVecWidth(s.a, 32);
                        } else if (s.width >= 32) {
                            const widens_narrow = vop == .vpair256 or
                                vop == .vsplat32 or vop == .vsplat64 or vop == .splat or
                                (s.b == NO and
                                    s.c == NO and
                                    s.a >= FP and
                                    s.a < FLAGS and
                                    c.s.regs[s.a].tag == .constant);
                            if (!widens_narrow) {
                                try c.checkVecWidth(s.a, s.width);
                                try c.checkVecWidth(s.b, s.width);
                                try c.checkVecWidth(s.c, s.width);
                            }
                        }
                    }
                    if (s.order == .pick3) {
                        const p = c.pick3 orelse return c.fail(.unsupported, NONE, NONE, .junk);
                        if (d0 & ~p.mask != 0 or d1 & ~p.no != 0 or d2 & ~p.yes != 0) {
                            return c.fail(.operands_swapped, NONE, NONE, .junk);
                        }
                    } else if (s.order == .fma3) {
                        const fm = c.fma3 orelse return c.fail(.unsupported, NONE, NONE, .junk);
                        const muls_ok = (d1 & ~fm.mul0 == 0 and d2 & ~fm.mul1 == 0) or
                            (d1 & ~fm.mul1 == 0 and d2 & ~fm.mul0 == 0);
                        if (d0 & ~fm.acc != 0 or !muls_ok) {
                            return c.fail(.operands_swapped, NONE, NONE, .junk);
                        }
                    } else {
                        try c.ordered(s.order, d0, d1, s.a == NO);
                    }
                    var d = d0 | d1 | d2;
                    if (s.flags_in) {
                        if (s.flags_need_all and c.s.flags_ovf_only) {
                            return c.fail(.wrong_value, FLAGS, NONE, c.s.regs[FLAGS]);
                        }
                        const f = try c.read(FLAGS);
                        if (s.order == .choose and
                            c.ops[c.last - 1] == .select and
                            f & ~c.const_leaves != c.asked & ~c.const_leaves)
                        {
                            return c.fail(.wrong_value, FLAGS, NONE, c.s.regs[FLAGS]);
                        }
                        d |= f;
                    }
                    if (c.in.abi.x86 and s.rd >= FP and s.rd < FLAGS and c.fp_chain_pos < c.last and
                        isFpChainOp(c.ops[c.fp_chain_pos]))
                    {
                        try c.checkFpChainStep(s, d0, d1, a_val, b_val, b_const_bits);
                    }
                    if (s.rd != NO) c.write(s.rd, c.temp(d, 0));
                    if (s.rd2 != NO) c.write(s.rd2, c.temp(d, 1));
                    if (s.flags_out) {
                        c.s.regs[FLAGS] = c.temp(d, 1);
                        c.s.flags_ovf_only = s.flags_ovf_only;
                    } else if (s.flags_clobber) {
                        c.s.regs[FLAGS] = .junk;
                        c.s.flags_ovf_only = false;
                    }
                },
                .load => try c.load(s),
                .store => try c.store(s),
            }
        }

        /// Entry code may only narrow an argument in place to at least its parameter type width.
        fn convertArgument(c: *Self, s: Step) Error!void {
            const cell = try c.raw(s.a);
            if (s.signed or cell.tag != .arg or s.b != NO or s.c != NO) {
                return c.fail(.wrong_value, s.a, NONE, cell);
            }
            const width = c.in.f.param_types[cell.val].byteWidth();
            if (width == 0 or width >= 8) return c.fail(.wrong_value, s.a, NONE, cell);
            const required: u64 = (@as(u64, 1) << @intCast(width * 8)) - 1;
            if ((s.keep & required) != required) return c.fail(.wrong_value, s.a, NONE, cell);
            c.write(s.rd, cell);
        }

        fn isFpChainOp(op: Op) bool {
            return switch (op) {
                .fadd, .fsub, .fmul, .fdiv, .fneg, .fsqrt => true,
                else => false,
            };
        }

        fn usesFpChainPrev(c: *const Self, u: u32) bool {
            if (u <= c.first) return false;
            const prev = u - 1;
            return c.lhs[u] == prev or (c.ops[u].operands() == .pair and c.rhs[u] == prev);
        }

        /// Validates a register-only FP op in an x86-64 FP group: both the initial op's SSA operands
        /// (when `fp_chain_val == NONE`) and subsequent forwarded steps' exact predecessor stamp and
        /// companion operand before advancing `fp_chain_pos` and `fp_chain_val`.
        fn checkFpChainStep(
            c: *Self,
            s: Step,
            d0: u28,
            d1: u28,
            a_val: u32,
            b_val: u32,
            b_const_bits: ?u64,
        ) Error!void {
            const u = c.fp_chain_pos;
            const is_pair = c.ops[u].operands() == .pair;
            const want_w: u8 = if (c.in.f.insts.items(.ty)[u] == .f32) 4 else 8;
            if (c.ops[u] != .fneg and s.width != want_w) return c.fail(.wrong_value, s.rd, u, .junk);
            const mask_ok = if (c.ops[u] == .fneg) blk: {
                const want: u64 = if (c.in.f.insts.items(.ty)[u] == .f32) 1 << 31 else 1 << 63;
                break :blk b_val == NONE and b_const_bits == want;
            } else true;
            if (c.fp_chain_val != NONE) {
                if (!c.usesFpChainPrev(u)) return c.fail(.wrong_value, s.a, u - 1, .junk);
                const prev = u - 1;
                const uses_l = c.lhs[u] == prev;
                const uses_r = is_pair and c.rhs[u] == prev;
                const ok = if (!is_pair)
                    a_val == c.fp_chain_val and mask_ok
                else if (uses_l and uses_r)
                    a_val == c.fp_chain_val and b_val == c.fp_chain_val
                else blk: {
                    const other = if (uses_l) c.rhs[u] else c.lhs[u];
                    const l_prev = a_val == c.fp_chain_val and b_val == NONE and
                        c.depMatches(d1, other, false, NONE);
                    const r_prev = b_val == c.fp_chain_val and a_val == NONE and
                        c.depMatches(d0, other, false, NONE);
                    break :blk if (c.ops[u] == .fsub or c.ops[u] == .fdiv)
                        (if (uses_l) l_prev else r_prev)
                    else
                        l_prev or r_prev;
                };
                if (!ok) return c.fail(.wrong_value, s.a, prev, .junk);
            } else {
                const ok = if (!is_pair)
                    a_val == NONE and c.depMatches(d0, c.lhs[u], false, NONE) and mask_ok
                else blk: {
                    const fwd = a_val == NONE and b_val == NONE and
                        c.depMatches(d0, c.lhs[u], false, NONE) and c.depMatches(d1, c.rhs[u], false, NONE);
                    const rev = a_val == NONE and b_val == NONE and
                        c.depMatches(d0, c.rhs[u], false, NONE) and c.depMatches(d1, c.lhs[u], false, NONE);
                    break :blk if (c.ops[u] == .fsub or c.ops[u] == .fdiv) fwd else fwd or rev;
                };
                if (!ok) return c.fail(.wrong_value, s.a, u, .junk);
            }
            c.fp_chain_pos = u + 1;
            c.fp_chain_val = c.pos * 2;
        }

        fn spillTypeOk(ty: ssa.IrType, width: u8, fp_dest: bool) bool {
            if (fp_dest) {
                return ty == (if (width == 4) ssa.IrType.f32 else if (width == 8) ssa.IrType.f64 else return false);
            }
            return width == 8 and !ty.isFloat() and ty != .u16;
        }

        fn findPendingVecLoad(c: *const Self, home_id: u32) ?u32 {
            for (c.pending_vec_loads[0..c.pending_vec_count]) |entry| {
                if (entry.slot == home_id) return entry.load_inst;
            }
            return null;
        }

        fn removePendingVecLoad(c: *Self, home_id: u32) bool {
            for (c.pending_vec_loads[0..c.pending_vec_count], 0..) |entry, idx| {
                if (entry.slot == home_id) {
                    c.pending_vec_count -= 1;
                    c.pending_vec_loads[idx] = c.pending_vec_loads[c.pending_vec_count];
                    return true;
                }
            }
            return false;
        }

        /// Constant byte displacement accumulated across deferred address nodes feeding a folded vector load.
        fn expectedVecMemDisp(c: *const Self, v: u32, depth: u8) ?i64 {
            if (depth >= 6 or v >= c.ops.len) return null;
            if (!c.deferred[v]) return 0;
            const op = c.ops[v];
            if (op == .add) {
                const l = c.lhs[v];
                const r = c.rhs[v];
                if (c.ops[r] == .const_u64) {
                    const base = c.expectedVecMemDisp(l, depth + 1) orelse return null;
                    return math.add(i64, base, @as(i64, @bitCast(c.in.f.constValueAt(r)))) catch null;
                }
                if (c.ops[l] == .const_u64) {
                    const base = c.expectedVecMemDisp(r, depth + 1) orelse return null;
                    return math.add(i64, base, @as(i64, @bitCast(c.in.f.constValueAt(l)))) catch null;
                }
                const dl = c.expectedVecMemDisp(l, depth + 1) orelse return null;
                const dr = c.expectedVecMemDisp(r, depth + 1) orelse return null;
                return math.add(i64, dl, dr) catch null;
            }
            if (op == .sub) {
                const r = c.rhs[v];
                if (c.ops[r] != .const_u64) return null;
                const base = c.expectedVecMemDisp(c.lhs[v], depth + 1) orelse return null;
                return math.sub(i64, base, @as(i64, @bitCast(c.in.f.constValueAt(r)))) catch null;
            }
            if (op == .gep) {
                const stride = c.aux[v];
                if (stride != 1 and stride != 2 and stride != 4 and stride != 8) return null;
                const dl = c.expectedVecMemDisp(c.lhs[v], depth + 1) orelse return null;
                const dr = c.expectedVecMemDisp(c.rhs[v], depth + 1) orelse return null;
                const scaled = math.mul(i64, dr, @as(i64, stride)) catch return null;
                return math.add(i64, dl, scaled) catch null;
            }
            if (op == .shl) {
                const r = c.rhs[v];
                if (c.ops[r] != .const_u64) return null;
                const k = c.in.f.constValueAt(r);
                if (k < 1 or k > 3) return null;
                const dl = c.expectedVecMemDisp(c.lhs[v], depth + 1) orelse return null;
                return math.mul(i64, dl, @as(i64, 1) << @intCast(k)) catch null;
            }
            return null;
        }

        /// Expected frame offset for a folded vector load targeting a `stack_alloc` (directly or via deferred `add`).
        fn expectedVecFrameOffset(c: *const Self, v: u32, depth: u8) ?i64 {
            if (depth >= 6 or v >= c.ops.len) return null;
            if (c.addrOfValue(v)) |off| return off;
            if (!c.deferred[v] or c.ops[v] != .add) return null;
            const l = c.lhs[v];
            const r = c.rhs[v];
            if (c.ops[r] == .const_u64) {
                const base = c.expectedVecFrameOffset(l, depth + 1) orelse return null;
                return math.add(i64, base, @as(i64, @bitCast(c.in.f.constValueAt(r)))) catch null;
            }
            if (c.ops[l] == .const_u64) {
                const base = c.expectedVecFrameOffset(r, depth + 1) orelse return null;
                return math.add(i64, base, @as(i64, @bitCast(c.in.f.constValueAt(l)))) catch null;
            }
            return null;
        }

        /// Expected SIB index shift (`0..3` for `*1`/`*2`/`*4`/`*8`) across deferred address nodes.
        fn expectedVecMemScale(c: *const Self, v: u32, depth: u8) ?u2 {
            if (depth >= 6 or v >= c.ops.len) return null;
            if (!c.deferred[v]) return 0;
            const op = c.ops[v];
            if (op == .gep) {
                return switch (c.aux[v]) {
                    1 => 0,
                    2 => 1,
                    4 => 2,
                    8 => 3,
                    else => null,
                };
            }
            if (op == .shl) {
                const r = c.rhs[v];
                if (c.ops[r] != .const_u64) return null;
                const k = c.in.f.constValueAt(r);
                return if (k >= 1 and k <= 3) @intCast(k) else null;
            }
            if (op == .add) {
                const l = c.lhs[v];
                const r = c.rhs[v];
                if (c.ops[r] == .const_u64) return c.expectedVecMemScale(l, depth + 1);
                if (c.ops[l] == .const_u64) return c.expectedVecMemScale(r, depth + 1);
                const sl = c.expectedVecMemScale(l, depth + 1) orelse return null;
                const sr = c.expectedVecMemScale(r, depth + 1) orelse return null;
                if (sl != 0 and sr != 0) return null;
                return sl | sr;
            }
            return null;
        }

        /// Verifies a folded 256-bit VEX/EVEX memory-operand vector ALU, FMA3, or `vcode2` instruction against its
        /// deferred `vload128` producer and exact operand roles, width, SIB scale, and displacement/frame offset.
        fn checkVecMemArith(
            c: *Self,
            s: Step,
            acc_dep: u28,
            old: u28,
            where: u28,
            frame_offset: ?i64,
        ) Error!void {
            const vm = &(c.vec_mem orelse return c.fail(.unsupported, s.base, NONE, .junk));
            const is_widen_mem = s.mem_arith == .widen_f32_f64;
            if (vm.consumed or
                s.width != 32 or
                s.flags_out or
                s.rd == NO or
                s.rd < FP or
                s.rd >= FLAGS or
                (if (is_widen_mem) s.c != NO else (s.c == NO or s.c < FP or s.c >= FLAGS)) or
                !c.inlineCall(c.first) or
                c.ops[c.first] != .vector or
                !ssa.VectorOp.isWide(c.aux[c.first]))
            {
                return c.fail(.unsupported, s.base, c.first, .junk);
            }
            if ((where & ~c.const_leaves) != (vm.mem_deps & ~c.const_leaves)) {
                return c.fail(.operands_swapped, s.base, vm.load_inst, .junk);
            }
            if (frame_offset) |off| {
                const want_off = c.expectedVecFrameOffset(vm.addr, 0) orelse
                    return c.fail(.wrong_value, s.base, vm.load_inst, .junk);
                if (off != want_off) return c.fail(.wrong_value, s.base, vm.load_inst, .junk);
            } else {
                const base_cell = if (s.base != NO) try c.raw(s.base) else Cell.junk;
                if (s.index != NO and base_cell.tag == .addr) {
                    const expected = c.expectedIndexedStackAddr(s) orelse
                        return c.fail(.wrong_value, s.base, vm.load_inst, .junk);
                    if (s.scale != expected.scale or @as(i64, base_cell.val) + s.disp != expected.disp) {
                        return c.fail(.wrong_value, s.base, vm.load_inst, .junk);
                    }
                } else {
                    const want_disp = c.expectedVecMemDisp(vm.addr, 0) orelse
                        return c.fail(.wrong_value, s.base, vm.load_inst, .junk);
                    if (s.disp != want_disp) return c.fail(.wrong_value, s.base, vm.load_inst, .junk);
                    const want_scale = c.expectedVecMemScale(vm.addr, 0) orelse
                        return c.fail(.wrong_value, s.base, vm.load_inst, .junk);
                    if (s.scale != want_scale) return c.fail(.wrong_value, s.base, vm.load_inst, .junk);
                }
            }
            const vop = c.vectorOp(c.first) orelse return c.fail(.unsupported, s.base, c.first, .junk);
            if (vop == .vf32_to_f64_lo) {
                if (s.mem_arith != .widen_f32_f64 or vm.arg_idx != 0) {
                    return c.fail(.unsupported, s.base, c.first, .junk);
                }
            } else if (vop == .vmla_f32x4 or vop == .vmla_f64x2) {
                const want_fma: @FieldType(Step, "mem_arith") = if (vop == .vmla_f64x2) .fma3_f64 else .fma3_f32;
                if (s.mem_arith != want_fma or s.a != s.rd) return c.fail(.unsupported, s.c, c.first, .junk);
                const fm = c.fma3 orelse return c.fail(.unsupported, s.c, c.first, .junk);
                if ((acc_dep & ~c.const_leaves) != (fm.acc & ~c.const_leaves)) {
                    return c.fail(.operands_swapped, s.a, c.first, .junk);
                }
                if ((old & ~c.const_leaves) != (vm.other_deps & ~c.const_leaves)) {
                    return c.fail(.operands_swapped, s.c, c.first, .junk);
                }
            } else if (vop.ordered()) {
                if (s.mem_arith != .ordered or vm.arg_idx != 1) {
                    return c.fail(.operands_swapped, s.c, c.first, .junk);
                }
                if ((old & ~c.const_leaves) != (vm.other_deps & ~c.const_leaves)) {
                    return c.fail(.operands_swapped, s.c, c.first, .junk);
                }
            } else {
                if (s.mem_arith != .any) return c.fail(.unsupported, s.c, c.first, .junk);
                if ((old & ~c.const_leaves) != (vm.other_deps & ~c.const_leaves)) {
                    return c.fail(.operands_swapped, s.c, c.first, .junk);
                }
            }
            if (!c.removePendingVecLoad(vm.slot)) return c.fail(.unsupported, s.base, vm.load_inst, .junk);
            vm.consumed = true;
        }

        fn checkMemArith(c: *Self, s: Step, old: u28, old_temp_val: u32, where: u28) Error!void {
            if (s.mem_arith == .none) return;
            if (s.mem_arith == .fma3_f32 or s.mem_arith == .fma3_f64 or s.mem_arith == .widen_f32_f64) {
                return c.fail(.unsupported, s.base, NONE, .junk);
            }
            const tys = c.in.f.insts.items(.ty);
            const is_cmp = s.mem_arith == .cmp_reg_mem or s.mem_arith == .cmp_mem_reg;
            if (is_cmp) {
                if (c.ops[c.first] != .load64 or s.rd != NO or !s.flags_out or s.width != 8) {
                    return c.fail(.unsupported, s.base, NONE, .junk);
                }
            } else if (s.rd == NO or (c.ops[c.first] != .load32 and c.ops[c.first] != .load64)) {
                return c.fail(.unsupported, s.base, NONE, .junk);
            }
            const want_addr = c.group_deps[c.first] & ~c.const_leaves;
            const have_addr = where & ~c.const_leaves;
            if (have_addr != want_addr) return c.fail(.operands_swapped, s.base, NONE, .junk);
            const load_val: u32 = if (!is_cmp and c.first + 1 < c.last and c.ops[c.first + 1] == .reinterpret)
                c.first + 1
            else
                c.first;
            const user = load_val + 1;
            if (user >= c.last or c.ops[user].operands() != .pair) {
                return c.fail(.unsupported, s.c, NONE, .junk);
            }
            if (!is_cmp) {
                const fp_dest = s.rd >= FP;
                if (fp_dest) {
                    const want_load: Op = if (s.width == 4) .load32 else if (s.width == 8) .load64 else {
                        return c.fail(.unsupported, s.base, NONE, .junk);
                    };
                    const want_ty: ssa.IrType = if (s.width == 4) .f32 else .f64;
                    if (load_val != c.first + 1 or c.ops[c.first] != want_load or
                        tys[load_val] != want_ty or tys[user] != want_ty)
                    {
                        return c.fail(.unsupported, s.base, user, .junk);
                    }
                } else {
                    const want_load: Op = if (s.width == 4) .load32 else if (s.width == 8) .load64 else {
                        return c.fail(.unsupported, s.base, NONE, .junk);
                    };
                    if (c.ops[c.first] != want_load or load_val != c.first or
                        tys[user].isFloat() or tys[user] == .u16)
                    {
                        return c.fail(.unsupported, s.base, user, .junk);
                    }
                    const alu_ok = switch (c.ops[user]) {
                        .add, .bit_and, .bit_or, .bit_xor => s.mem_arith == .any,
                        .sub => s.mem_arith == .ordered,
                        else => false,
                    };
                    if (!alu_ok) return c.fail(.unsupported, s.c, user, .junk);
                    if (c.last == user + 2) {
                        const mask_id = user + 1;
                        if (s.width != 4 or c.ops[mask_id] != .bit_and or tys[mask_id] == .u16) {
                            return c.fail(.unsupported, s.c, mask_id, .junk);
                        }
                        const mask_const = if (c.lhs[mask_id] == user and c.rhs[mask_id] != user)
                            c.rhs[mask_id]
                        else if (c.rhs[mask_id] == user and c.lhs[mask_id] != user)
                            c.lhs[mask_id]
                        else
                            return c.fail(.unsupported, s.c, mask_id, .junk);
                        if (c.ops[mask_const] != .const_u64 or c.in.f.constValueAt(mask_const) != 0xffff_ffff) {
                            return c.fail(.unsupported, s.c, mask_id, .junk);
                        }
                        c.mem_alu_narrow32 = true;
                    } else if (c.last != user + 1) {
                        return c.fail(.unsupported, s.c, user, .junk);
                    }
                }
            }
            const load_is_rhs = c.rhs[user] == load_val and c.lhs[user] != load_val;
            const load_is_lhs = c.lhs[user] == load_val and c.rhs[user] != load_val;
            if (!load_is_rhs and !load_is_lhs) return c.fail(.unsupported, s.c, user, .junk);
            const other = if (load_is_rhs) c.lhs[user] else c.rhs[user];
            if (!c.depMatches(old, other, false, old_temp_val)) return c.fail(.operands_swapped, s.c, other, .junk);
            switch (s.mem_arith) {
                .none, .any => {},
                .ordered => try c.ordered(.arith, old, where, false),
                .fma3_f32, .fma3_f64, .widen_f32_f64, .cmp_mem_imm, .bmi_mem, .rmw_mem => unreachable,
                .cmp_reg_mem, .cmp_mem_reg => {
                    switch (c.ops[user]) {
                        .cmp_eq, .cmp_ne => {},
                        .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => {
                            if ((s.mem_arith == .cmp_reg_mem) != load_is_rhs) {
                                return c.fail(.operands_swapped, s.c, user, .junk);
                            }
                        },
                        else => return c.fail(.unsupported, s.c, user, .junk),
                    }
                    if (s.mem_arith == .cmp_reg_mem) {
                        try c.ordered(.compare, old, where, false);
                    } else {
                        try c.ordered(.compare, where, old, false);
                    }
                },
            }
            if (!is_cmp and s.rd >= FP) {
                c.fp_chain_pos = user + 1;
                c.fp_chain_val = c.pos * 2;
            }
        }

        fn depMatches(c: *const Self, have: u28, v: u32, allow_fp_chain: bool, old_temp_val: u32) bool {
            if (v >= c.first and v < c.last) {
                if (!allow_fp_chain or old_temp_val == NONE or old_temp_val != c.fp_chain_val) return false;
                if (v + 1 != c.fp_chain_pos or !isFpChainOp(c.ops[v])) return false;
                return (have & ~c.const_leaves) == (c.group_deps[v] & ~c.const_leaves);
            }
            if (old_temp_val != NONE or c.deferred[v]) return false;
            const bit = c.leaf(v) orelse return false;
            return have == bit;
        }

        fn spillLeafMatches(c: *const Self, mem_dep: u28, v: u32) bool {
            if ((v >= c.first and v < c.last) or c.deferred[v]) return false;
            const bit = c.leaf(v) orelse return false;
            return mem_dep == bit;
        }

        /// Reads an active spill slot holding an SSA operand of the current group.
        fn readSpillSlot(c: *Self, at_slot: u32, cell: Cell, width: u8, fp_dest: bool) Error!u28 {
            const loc = SLOTS + at_slot;
            const tys = c.in.f.insts.items(.ty);
            const dep: u28 = switch (cell.tag) {
                .id => blk: {
                    const v = cell.val;
                    const bit = c.leaf(v) orelse return c.fail(.wrong_value, loc, NONE, cell);
                    if (!spillTypeOk(tys[v], width, fp_dest)) return c.fail(.wrong_value, loc, v, cell);
                    break :blk bit;
                },
                .in => blk: {
                    for (c.ids[0..c.n], 0..) |v, k| {
                        if (c.home(v) != cell.val or !spillTypeOk(tys[v], width, fp_dest)) continue;
                        try c.need(c.block, cell.val, id(v));
                        break :blk @as(u28, 1) << @intCast(k);
                    }
                    if (c.twin(cell.val)) |t| {
                        if (spillTypeOk(tys[t.v], width, fp_dest)) {
                            try c.need(c.block, cell.val, id(t.v));
                            break :blk t.bit;
                        }
                    }
                    return c.fail(.wrong_value, loc, NONE, cell);
                },
                .constant => blk: {
                    for (c.ids[0..c.n], 0..) |v, k| {
                        if (c.holds(cell, id(v)) == true and spillTypeOk(tys[v], width, fp_dest)) {
                            break :blk @as(u28, 1) << @intCast(k);
                        }
                    }
                    return c.fail(.wrong_value, loc, NONE, cell);
                },
                else => return c.fail(.wrong_value, loc, NONE, cell),
            };
            c.seen |= dep;
            return dep;
        }

        fn checkSpillCmp(c: *Self, s: Step, old: u28, old_temp_val: u32, mem_dep: u28, slot_loc: u32) Error!void {
            if (s.rd != NO or !s.flags_out or s.width != 8) return c.fail(.unsupported, slot_loc, NONE, .junk);
            const u: u32 = switch (c.ops[c.first]) {
                .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => c.first,
                .select => blk: {
                    if (c.last != c.first + 1) return c.fail(.unsupported, slot_loc, NONE, .junk);
                    const cmp_id = c.lhs[c.first];
                    if (cmp_id >= c.ops.len or !c.deferred[cmp_id]) return c.fail(.unsupported, slot_loc, NONE, .junk);
                    switch (c.ops[cmp_id]) {
                        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => break :blk cmp_id,
                        else => return c.fail(.unsupported, slot_loc, NONE, .junk),
                    }
                },
                else => return c.fail(.unsupported, slot_loc, NONE, .junk),
            };
            if (c.in.f.insts.items(.ty)[c.lhs[u]] == .u16) return c.fail(.unsupported, slot_loc, u, .junk);
            if (s.mem_arith == .cmp_reg_mem) {
                if (!c.depMatches(old, c.lhs[u], false, old_temp_val) or !c.spillLeafMatches(mem_dep, c.rhs[u])) {
                    return c.fail(.operands_swapped, s.c, u, .junk);
                }
                try c.ordered(.compare, old, mem_dep, false);
            } else {
                if (!c.spillLeafMatches(mem_dep, c.lhs[u]) or !c.depMatches(old, c.rhs[u], false, old_temp_val)) {
                    return c.fail(.operands_swapped, s.c, u, .junk);
                }
                try c.ordered(.compare, mem_dep, old, false);
            }
        }

        fn checkSpillArith(c: *Self, s: Step, old: u28, old_temp_val: u32, mem_dep: u28, slot_loc: u32) Error!void {
            if (s.rd == NO) return c.fail(.unsupported, slot_loc, NONE, .junk);
            const fp_dest = s.rd >= FP;
            if (!fp_dest and (s.width != 8 or !s.flags_out or c.last != c.first + 1)) {
                return c.fail(.unsupported, slot_loc, NONE, .junk);
            }
            if (fp_dest and (s.flags_out or c.fp_chain_pos >= c.last)) {
                return c.fail(.unsupported, slot_loc, NONE, .junk);
            }
            const u: u32 = if (fp_dest) c.fp_chain_pos else c.first;
            const op_ok = if (fp_dest) switch (c.ops[u]) {
                .fadd, .fmul => s.mem_arith == .any,
                .fsub, .fdiv => s.mem_arith == .ordered,
                else => false,
            } else switch (c.ops[u]) {
                .add, .bit_and, .bit_or, .bit_xor => s.mem_arith == .any,
                .sub => s.mem_arith == .ordered,
                else => false,
            };
            if (!op_ok or !spillTypeOk(c.in.f.insts.items(.ty)[u], s.width, fp_dest)) {
                return c.fail(.unsupported, slot_loc, u, .junk);
            }
            if (fp_dest and c.fp_chain_val != NONE and !c.usesFpChainPrev(u)) {
                return c.fail(.wrong_value, slot_loc, u - 1, .junk);
            }
            const match_rhs = c.depMatches(old, c.lhs[u], fp_dest, old_temp_val) and
                c.spillLeafMatches(mem_dep, c.rhs[u]);
            const match_lhs = s.mem_arith == .any and
                c.spillLeafMatches(mem_dep, c.lhs[u]) and
                c.depMatches(old, c.rhs[u], fp_dest, old_temp_val);
            if (!match_rhs and !match_lhs) return c.fail(.operands_swapped, slot_loc, u, .junk);
            if (s.mem_arith == .ordered) try c.ordered(.arith, old, mem_dep, false);
            if (fp_dest) {
                c.fp_chain_pos = u + 1;
                c.fp_chain_val = c.pos * 2;
            }
        }

        /// Verifies a memory-operand ALU/CMP/FP instruction reading one of its own SSA operands directly
        /// from that operand's spill slot (distinct from folded `.load64`/`.load32` checked by `checkMemArith`).
        fn checkSpillMemArith(
            c: *Self,
            s: Step,
            old: u28,
            old_temp_val: u32,
            mem_dep: u28,
            slot_loc: u32,
        ) Error!void {
            switch (s.mem_arith) {
                .none => unreachable,
                .fma3_f32, .fma3_f64, .widen_f32_f64, .cmp_mem_imm, .bmi_mem, .rmw_mem => return c.fail(
                    .unsupported,
                    slot_loc,
                    NONE,
                    .junk,
                ),
                .cmp_reg_mem, .cmp_mem_reg => try c.checkSpillCmp(s, old, old_temp_val, mem_dep, slot_loc),
                .any, .ordered => try c.checkSpillArith(s, old, old_temp_val, mem_dep, slot_loc),
            }
        }

        /// A sign-extending load is valid only when verifying a folded `asr(shl(load8/16/32, k), k)`
        /// whose load width and shift count match `width`.
        fn signedLoadOk(c: *const Self, width: u8) bool {
            if (width != 1 and width != 2 and width != 4) return false;
            if (c.block == NONE or c.ops[c.first] != .asr or c.last != c.first + 1) return false;
            const tys = c.in.f.insts.items(.ty);
            if (tys[c.first].byteWidth() != 8) return false;
            const shl_id = c.lhs[c.first];
            if (shl_id >= c.ops.len or !c.deferred[shl_id] or c.ops[shl_id] != .shl or tys[shl_id].byteWidth() != 8) {
                return false;
            }
            const load_id = c.lhs[shl_id];
            const want_load: Op = switch (width) {
                1 => .load8,
                2 => .load16,
                4 => .load32,
                else => unreachable,
            };
            if (load_id >= c.ops.len or !c.deferred[load_id] or c.ops[load_id] != want_load) return false;
            if (tys[load_id] == .u16 and want_load == .load32) return false;
            const shift_a = c.rhs[c.first];
            const shift_s = c.rhs[shl_id];
            if (c.ops[shift_a] != .const_u64 or c.ops[shift_s] != .const_u64) return false;
            const want: u64 = 64 - @as(u64, width) * 8;
            return (c.in.f.constValueAt(shift_a) & 63) == want and (c.in.f.constValueAt(shift_s) & 63) == want;
        }

        fn load(c: *Self, s: Step) Error!void {
            const jt_load = if (c.activeJumpTable()) |jt|
                (c.pos > jt.lea_pos and c.pos < jt.jmp_pos and s.width == 4)
            else
                false;
            if (s.signed and !jt_load and !c.signedLoadOk(s.width)) return c.fail(.unsupported, NONE, NONE, .junk);
            if (s.mem_arith == .cmp_mem_imm or s.mem_arith == .bmi_mem or s.mem_arith == .rmw_mem) {
                return c.fail(.unsupported, s.base, NONE, .junk);
            }
            // Unclassified flag-setting compare-with-memory (`0x38` byte compare) belongs exclusively to `memchr`.
            if (s.rd == NO and s.flags_out and s.mem_arith == .none and c.ops[c.first] != .memchr) {
                return c.fail(.unsupported, s.base, NONE, .junk);
            }
            const old_temp_val: u32 = if (s.c < FLAGS and
                c.s.regs[s.c].tag == .temp and
                c.s.regs[s.c].val >= c.begin * 2)
                c.s.regs[s.c].val
            else
                NONE;
            const old = try c.read(s.c);
            const is_fma_mem = s.mem_arith == .fma3_f32 or s.mem_arith == .fma3_f64;
            const is_widen_mem = s.mem_arith == .widen_f32_f64;
            const acc_dep: u28 = if (is_fma_mem) try c.read(s.a) else 0;
            const vec_mem_op = s.mem_arith != .none and s.width >= 32;
            const mem_width: u8 = if (is_widen_mem) s.width / 2 else s.width;
            if (vec_mem_op) {
                if (s.rd < FP or s.rd >= FLAGS) {
                    return c.fail(.unsupported, s.base, NONE, .junk);
                }
                if (is_widen_mem) {
                    if (s.c != NO) return c.fail(.unsupported, s.c, NONE, .junk);
                } else {
                    if (s.c < FP or s.c >= FLAGS) {
                        return c.fail(.unsupported, s.base, NONE, .junk);
                    }
                    try c.checkVecWidth(s.c, s.width);
                }
                if (is_fma_mem) {
                    if (s.a != s.rd) return c.fail(.unsupported, s.a, NONE, .junk);
                    try c.checkVecWidth(s.a, s.width);
                }
            }
            defer if (s.flags_out) {
                c.s.regs[FLAGS] = c.temp(c.seen, 1);
                c.s.flags_ovf_only = false;
            };
            const offset = try c.frameAddress(s) orelse {
                const d0 = try c.readBase(s);
                const d1 = try c.read(s.index);
                try c.ordered(s.order, d0, d1, false);
                if (vec_mem_op) {
                    try c.checkVecMemArith(s, acc_dep, old, d0 | d1, null);
                } else {
                    try c.checkMemArith(s, old, old_temp_val, d0 | d1);
                }
                try c.addressed(s, d0 | d1);
                c.write(s.rd, c.temp(d0 | d1 | old | acc_dep, 0));
                if (s.rd2 != NO) c.write(s.rd2, c.temp(d0 | d1, 1));
                return;
            };
            for ([_]u8{ s.rd, s.rd2 }, 0..) |rd, k| {
                if (rd == NO and (k == 1 or s.c == NO)) continue;
                const o = offset + @as(i64, @intCast(k)) * s.width;
                // A stack probe in entry code reads nothing of ours.
                if (c.block == NONE and o >= c.lo and o < c.hi) {
                    c.write(rd, .junk);
                    continue;
                }
                var oob_stack = false;
                const obj_bit = c.object(o, mem_width) orelse blk: {
                    if (c.outOfBoundsStackObject(s, o, k)) |bit| {
                        oob_stack = true;
                        break :blk bit;
                    }
                    break :blk null;
                };
                if (obj_bit) |bit| {
                    if (s.signed) {
                        const load_id = c.lhs[c.lhs[c.first]];
                        if (c.addrOfValue(c.lhs[load_id])) |base| {
                            if (o != base + @as(i64, c.rhs[load_id])) {
                                return c.fail(.wrong_value, @intCast(@max(o, 0)), load_id, .junk);
                            }
                        }
                    }
                    if (vec_mem_op) {
                        if (k != 0) return c.fail(.unsupported, s.base, NONE, .junk);
                        try c.checkVecMemArith(s, acc_dep, old, bit, o);
                    } else {
                        try c.checkMemArith(s, old, old_temp_val, bit);
                        if (k == 0 and c.block != NONE and c.inlineCall(c.first)) {
                            if (c.vectorOp(c.first)) |vop| {
                                if (vop == .vload128 or vop == .load or vop == .vstore128) {
                                    const args = c.in.f.callArgsOf(c.first);
                                    if (args.len == 2) {
                                        if (c.expectedVecFrameOffset(args[0], 0)) |want_off| {
                                            if (o != want_off) {
                                                return c.fail(.wrong_value, @intCast(@max(o, 0)), c.first, .junk);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    try c.addressed(s, bit);
                    var cell = c.temp(bit | old | acc_dep, @intCast(k));
                    if (!oob_stack and s.width == 8 and c.ops[c.last - 1] == .ret) {
                        cell = .{ .tag = .mem, .deps = bit, .val = @intCast(o) };
                    }
                    c.write(rd, cell);
                } else {
                    const at_slot = c.slotOf(o) orelse return c.fail(.wrong_value, @intCast(@max(o, 0)), NONE, .junk);
                    const cell = c.slot(at_slot);
                    if (s.mem_arith != .none) {
                        if (vec_mem_op or s.signed or c.block == NONE or s.rd2 != NO or k != 0 or s.c == NO) {
                            return c.fail(.unsupported, SLOTS + at_slot, NONE, cell);
                        }
                        const fp_dest = rd != NO and rd >= FP;
                        const mem_dep = try c.readSpillSlot(at_slot, cell, s.width, fp_dest);
                        try c.checkSpillMemArith(s, old, old_temp_val, mem_dep, SLOTS + at_slot);
                        if (rd != NO) c.write(rd, c.temp(old | mem_dep, 0));
                        continue;
                    }
                    if (s.signed or s.c != NO or s.flags_out) {
                        return c.fail(.unsupported, SLOTS + at_slot, NONE, cell);
                    }
                    var loaded = cell;
                    if (s.width == 16 and rd < 64 and c.in.abi.preserved >> @intCast(rd) & 1 != 0) {
                        const upper = c.slotOf(o + 8) orelse
                            return c.fail(.frame_overlap, SLOTS + at_slot, NONE, .junk);
                        for ([_]struct { slot: Cell, want: Cell }{
                            .{ .slot = cell, .want = .{ .tag = .entry, .val = rd } },
                            .{ .slot = c.slot(upper), .want = .{ .tag = .entry_high, .val = rd } },
                        }) |half| {
                            if (half.slot.tag == .in) {
                                try c.need(c.block, half.slot.val, half.want);
                            } else if (!Cell.same(half.slot, half.want)) {
                                return c.fail(.callee_register_lost, rd, NONE, half.slot);
                            }
                        }
                        loaded = .{ .tag = .entry, .val = rd };
                    } else if (s.width == 8 and rd >= FP and rd < 64) {
                        // An 8-byte load into an FP register never restores the upper 64 bits of a full-width preserved
                        // register.
                        if (cell.tag == .entry and c.in.abi.halves >> @intCast(cell.val) & 1 == 0) {
                            return c.fail(.callee_register_lost, @intCast(cell.val), NONE, cell);
                        }
                        if (cell.tag == .in) loaded = .{ .tag = .low, .val = cell.val };
                    } else if (s.width != 8 and cell.tag != .arg) {
                        return c.fail(.unsupported, SLOTS + at_slot, NONE, cell);
                    }
                    c.write(rd, loaded);
                }
            }
        }

        fn store(c: *Self, s: Step) Error!void {
            if (s.mem_arith != .none) return c.fail(.unsupported, NONE, NONE, .junk);
            const offset = try c.frameAddress(s);
            if (s.store_imm) {
                if (s.a != NO or s.b != NO or s.c != NO or s.rd != NO or s.rd2 != NO or s.flags_out) {
                    return c.fail(.unsupported, NONE, NONE, .junk);
                }
                var where: u28 = 0;
                if (offset) |base| {
                    var oob_stack = false;
                    where = c.object(base, s.width) orelse blk: {
                        if (c.outOfBoundsStackObject(s, base, 0)) |bit| {
                            oob_stack = true;
                            break :blk bit;
                        }
                        const at_slot = c.slotOf(base) orelse
                            return c.fail(.frame_overlap, @intCast(@max(base, 0)), NONE, .junk);
                        if (s.width != 8) return c.fail(.unsupported, SLOTS + at_slot, NONE, .junk);
                        try c.setSlot(at_slot, try c.constant(s.imm));
                        return;
                    };
                    if (c.pending_vec_count != 0) return c.fail(.unsupported, s.base, c.first, .junk);
                    if (!oob_stack) if (c.slotOf(base)) |at_slot| try c.setSlot(at_slot, .junk);
                    if (c.ops[c.first] == .call or c.ops[c.first] == .call_indirect) {
                        return c.fail(.unsupported, NONE, NONE, .junk);
                    }
                } else {
                    if (c.pending_vec_count != 0) return c.fail(.unsupported, s.base, c.first, .junk);
                    const d0 = try c.readBase(s);
                    const d1 = try c.read(s.index);
                    try c.ordered(s.order, d0, d1, false);
                    where = d0 | d1;
                }
                try c.addressed(s, where);
                const mask: u64 = switch (s.width) {
                    1 => 0xff,
                    2 => 0xffff,
                    4 => 0xffff_ffff,
                    8 => math.maxInt(u64),
                    else => return c.fail(.unsupported, NONE, NONE, .junk),
                };
                var matched_const: u28 = 0;
                for (c.ids[0..c.n], 0..) |v, k| {
                    if (c.ops[v] == .const_u64 and (c.in.f.constValueAt(v) & mask) == s.imm) {
                        matched_const |= @as(u28, 1) << @intCast(k);
                    }
                }
                if (matched_const == 0) {
                    return c.fail(.wrong_constant, NONE, NONE, try c.constant(s.imm));
                }
                if (c.n_stores == 0) return c.fail(.unsupported, NONE, NONE, .junk);
                var matched_width = false;
                for (c.stores[0..c.n_stores]) |m| {
                    if (m.width != s.width) continue;
                    matched_width = true;
                    if (where & ~(m.l | c.extra) == 0 and (matched_const & m.r) != 0) break;
                } else {
                    return c.fail(
                        if (matched_width) .operands_swapped else .unsupported,
                        NONE,
                        NONE,
                        try c.constant(s.imm),
                    );
                }
                c.seen |= matched_const;
                c.stored += 1;
                return;
            }
            if (s.a == NO and s.b == NO) return c.fail(.unsupported, NONE, NONE, .junk);
            var all = try c.read(s.c);
            for ([_]u8{ s.a, s.b }, 0..) |r, k| {
                if (r == NO) continue;
                var where: u28 = 0;
                if (offset) |base| {
                    const o = base + @as(i64, @intCast(k)) * s.width;
                    var oob_stack = false;
                    where = c.object(o, s.width) orelse blk: {
                        if (c.outOfBoundsStackObject(s, o, k)) |bit| {
                            oob_stack = true;
                            break :blk bit;
                        }
                        if (c.block == NONE and o >= c.lo and o < c.hi) continue; // va_list register save
                        const at_slot = c.slotOf(o) orelse
                            return c.fail(.frame_overlap, @intCast(@max(o, 0)), NONE, .junk);
                        const cell = try c.raw(r);
                        // Entry code puts a whole vector register that the caller keeps into two distinct half slots.
                        if (s.width == 16 and c.block == NONE and Cell.same(cell, .{ .tag = .entry, .val = r })) {
                            try c.setSlot(
                                c.slotOf(o + 8) orelse return c.fail(.frame_overlap, SLOTS + at_slot, NONE, .junk),
                                .{ .tag = .entry_high, .val = r },
                            );
                        } else if (s.width != 8) return c.fail(.unsupported, SLOTS + at_slot, NONE, .junk);
                        try c.setSlot(at_slot, cell);
                        continue;
                    };
                    if (c.pending_vec_count != 0) return c.fail(.unsupported, s.base, c.first, .junk);
                    // A store through an argument area ends what its slot held.
                    if (!oob_stack) if (c.slotOf(o)) |at_slot| try c.setSlot(at_slot, .junk);
                    if (c.ops[c.first] == .call or c.ops[c.first] == .call_indirect) {
                        try c.storeHalf(o, r, s.width);
                        continue;
                    }
                } else {
                    if (c.pending_vec_count != 0) return c.fail(.unsupported, s.base, c.first, .junk);
                    const d0 = try c.readBase(s);
                    const d1 = try c.read(s.index);
                    try c.ordered(s.order, d0, d1, false);
                    where = d0 | d1;
                }
                try c.addressed(s, where);
                if (s.width >= 32 and r >= FP and r < FLAGS) try c.checkVecWidth(r, s.width);
                if (c.block != NONE and c.inlineCall(c.first) and r >= FP and r < FLAGS and
                    c.s.regs[r].tag == .constant)
                {
                    if (c.vectorOp(c.first)) |vop| {
                        if (vop == .splat or vop == .vsplat32 or vop == .vsplat64) {
                            if (c.s.const_fp_width[r - FP] < s.width) {
                                return c.fail(.wrong_constant, r, c.first, c.s.regs[r]);
                            }
                        }
                    }
                }
                const data = try c.read(r);
                if (c.block != NONE and c.inlineCall(c.first)) {
                    const want_store_width: u8 = if (c.vectorOp(c.first)) |vop| blk: {
                        const aux = c.aux[c.first];
                        if (vop == .vstore128) break :blk @intCast(ssa.VectorOp.vectorBytes(aux));
                        if (vop.vectorResult()) break :blk @intCast(vop.slotBytes(aux, vop.arity() - 1));
                        break :blk 0;
                    } else 0;
                    const check_exact_width = want_store_width > 16 or
                        if (c.vectorOp(c.first)) |vop|
                            (vop == .splat or vop == .vsplat32 or vop == .vsplat64)
                        else
                            false;
                    if (check_exact_width and want_store_width != 0 and s.width != want_store_width) {
                        return c.fail(.wrong_value, r, c.first, if (r < 64) c.s.regs[r] else .junk);
                    }
                    if (k == 0) {
                        if (offset) |base| {
                            if (c.vectorOp(c.first)) |vop| {
                                if (vop == .vload128 or vop == .load or vop == .vstore128) {
                                    const args = c.in.f.callArgsOf(c.first);
                                    if (args.len == 2) {
                                        if (c.expectedVecFrameOffset(args[1], 0)) |want_off| {
                                            if (base != want_off) {
                                                return c.fail(.wrong_value, @intCast(@max(base, 0)), c.first, .junk);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                all |= where | data;
                if (c.words) |w| {
                    if (s.width == 8) {
                        if (k != 0) return c.fail(.unsupported, r, NONE, .junk);
                        const word_off: i64 = if (offset) |base| blk: {
                            const obj = c.addrOfValue(w.to) orelse return c.fail(.wrong_value, s.base, w.to, .junk);
                            break :blk base - obj;
                        } else blk: {
                            try c.expect(s.base, id(w.to), .wrong_value);
                            break :blk s.disp;
                        };
                        if (word_off != 0 and word_off != 8) return c.fail(.unsupported, r, NONE, .junk);
                        if (data != w.data[@intCast(@divExact(word_off, 8))]) {
                            return c.fail(.operands_swapped, r, NONE, c.s.regs[r]);
                        }
                    }
                }
                for (c.stores[0..c.n_stores], 0..) |m, j| {
                    if (s.b != NO and j != k) continue;
                    if (where & ~(m.l | c.extra) == 0 and data & ~m.r == 0) break;
                } else if (c.n_stores != 0) {
                    return c.fail(.operands_swapped, r, NONE, if (r < 64) c.s.regs[r] else .junk);
                }
            }
            c.stored += 1;
            if (s.rd != NO) c.write(s.rd, c.temp(all, 0));
            if (s.rd2 != NO) c.write(s.rd2, c.temp(all, 1));
            if (s.flags_out) {
                c.s.regs[FLAGS] = c.temp(all, 1);
                c.s.flags_ovf_only = false;
            }
        }

        // ---- calls and returns ----

        fn call(c: *Self, s: Step) Error!void {
            if (c.pending_vec_count != 0) return c.fail(.unsupported, NONE, c.first, .junk);
            const i = c.first;
            if (c.s.sp != 0) return c.fail(.stack_pointer, SP, NONE, .junk);
            const tys = c.in.f.insts.items(.ty);
            if (s.kind == .syscall) {
                if (c.ops[i] != .syscall or c.inlineCall(i)) return c.fail(.unsupported, NONE, NONE, .junk);
                const number = c.s.regs[c.in.abi.syscall_number];
                if (c.constBits(number) == null) return c.fail(.wrong_argument, c.in.abi.syscall_number, NONE, number);
                for (c.in.f.callArgsOf(i), 0..) |v, k| {
                    const r = c.in.abi.syscall_args[k];
                    // Linux spells MAP_PRIVATE | MAP_ANONYMOUS differently.
                    const cell = c.s.regs[r];
                    if (k == 3 and
                        c.ops[v] == .const_u64 and
                        c.constBits(cell) == 0x22)
                    {
                        continue;
                    }
                    try c.expect(r, id(v), .wrong_argument);
                }
                c.clobber(c.in.lost(i));
                for (c.in.abi.result, 0..) |r, k| c.write(r, c.res(@intCast(k)));
                c.s.regs[FLAGS] = c.res(2);
                c.s.flags_ovf_only = false;
                return;
            }
            if ((s.kind == .call) != (c.ops[i] == .call) or (s.kind == .call_reg and c.ops[i] != .call_indirect)) {
                return c.fail(.unsupported, NONE, NONE, .junk);
            }
            if (s.kind == .call) {
                try c.patched("call", c.aux[i]);
            } else if (c.in.abi.x86 and !c.in.sfi and s.a == NO) {
                const callee = c.aux[i];
                if (c.ops[callee] != .extern_addr) return c.fail(.wrong_patch, NONE, callee, .junk);
                try c.patched("extern_addr", c.lhs[callee]);
            } else {
                try c.expect(s.a, id(c.aux[i]), .wrong_argument);
            }
            const abi = c.in.choice(c.in.f.callConvention(i));
            var cursor = Cursor{ .abi = abi, .stack = abi.shadow };
            for (c.in.f.physicalArgs(i)) |v| switch (cursor.next(if (c.in.sfi) .u64 else tys[v])) {
                .reg => |r| if (tys[v] == .quad_lo and !c.in.sfi)
                    try c.expectCell(
                        r,
                        c.word(r, 0) orelse return c.fail(.wrong_argument, r, v, c.s.regs[r]),
                        id(v),
                        .wrong_argument,
                    )
                else
                    try c.expect(r, id(v), .wrong_argument),
                .high => |r| try c.expectCell(
                    r,
                    c.word(r, 1) orelse return c.fail(.wrong_argument, r, v, c.s.regs[r]),
                    id(v),
                    .wrong_argument,
                ),
                .stack => |o| try c.expect(
                    SLOTS + (c.slotOf(o) orelse return c.fail(.wrong_argument, o, v, .junk)),
                    id(v),
                    .wrong_argument,
                ),
            };
            const lost = c.in.lost(i);
            c.clobber(lost);
            // The callee owns its argument area.
            var o: u32 = 0;
            while (o < cursor.stack) : (o += 8) {
                try c.setSlot(c.slotOf(o) orelse return c.fail(.frame_overlap, o, NONE, .junk), .junk);
            }
            if (c.in.f.unwinds(i)) try c.land(c.rhs[i + 1], s.next);
            c.called = true;
            for (abi.result, 0..) |r, k| {
                // Win64 returns nothing in RDX.
                if (k == 1 and abi.shared) break;
                if (lost >> @intCast(r) & 1 != 0) c.write(r, c.res(@intCast(k)));
                if (lost >> @intCast(FP + k) & 1 != 0) {
                    c.write(@intCast(FP + k), c.res(@intCast(8 + k)));
                    if (k == 0 and (tys[i] == .pair_quad or (abi.shared and tys[i] == .pair64))) {
                        c.s.res_upper_ok |= 1;
                    }
                }
            }
            for (abi.result.len..@max(abi.result.len, tys[i].parts())) |k| {
                if (lost >> @intCast(FP + k) & 1 != 0) c.write(@intCast(FP + k), c.res(@intCast(8 + k)));
            }
        }

        /// The edge from a call to its landing pad: what the call left, before its result.
        fn land(c: *Self, pad: u32, returns: u32) Error!void {
            if (c.landing == c.in.landings.len) return c.fail(.wrong_edge, NONE, pad, .junk);
            const l = c.in.landings[c.landing];
            c.landing += 1;
            if (l.returns != returns or pad >= c.in.starts.len or l.pad != c.in.starts[pad]) {
                return c.fail(.wrong_edge, NONE, pad, .junk);
            }
            if (c.forks.items.len != 0 or !c.s.live) return c.fail(.unsupported, NONE, NONE, .junk);
            try c.framed();
            c.body = try c.changed();
            try c.record(pad);
        }

        fn res(c: *const Self, k: u4) Cell {
            return .{ .tag = .res, .deps = FROM_CALL, .val = c.pos << 4 | k };
        }

        fn clobber(c: *Self, mask: u64) void {
            var m = mask;
            while (m != 0) : (m &= m - 1) {
                const r: u6 = @intCast(@ctz(m));
                const cell = c.s.regs[r];
                const half = c.in.abi.halves >> r & 1 != 0;
                c.write(r, if (!half) .junk else switch (cell.tag) {
                    .in => .{ .tag = .low, .val = cell.val },
                    .low, .entry => cell,
                    else => .junk,
                });
            }
            // Calls never preserve upper YMM/ZMM lanes (callees may execute vzeroupper).
            for (0..16) |k| {
                const r: u8 = FP + @as(u8, @intCast(k));
                const bit: u32 = @as(u32, 1) << @intCast(k);
                const cell = c.s.regs[r];
                const wide_obj = cell.tag == .object and c.lhs[cell.val] > 16;
                const wide_tmp = cell.tag == .temp and (c.s.wide_fp & bit) != 0;
                if (wide_obj or wide_tmp) c.write(r, .junk);
            }
            c.s.wide_fp = 0;
            c.s.wide512_fp = 0;
            @memset(&c.s.const_fp_width, 0);
            c.s.upper_lost = 0xffff_ffff;
            c.s.upper256_lost = 0xffff_ffff;
            c.s.regs[FLAGS] = .junk;
            c.s.flags_ovf_only = false;
            c.s.kmask = @splat(.junk);
            c.s.kmask_width = @splat(0);
        }

        fn storeHalf(c: *Self, offset: i64, r: u8, width: u8) Error!void {
            const ty = c.in.f.insts.items(.ty)[c.first];
            const base: i64 = c.in.locs[c.in.f.callArgsOf(c.first)[0]].val;
            if (width != 8 or offset < base or @mod(offset - base, 8) != 0) {
                return c.fail(.wrong_argument, r, NONE, c.s.regs[r]);
            }
            const half = @divExact(offset - base, 8);
            const cell = c.s.regs[r];
            const shared = c.in.choice(c.in.f.callConvention(c.first)).shared;
            if (half < 0 or
                half >= ty.parts() or
                cell.tag != .res or
                cell.val >> 4 < c.begin or
                cell.deps != FROM_CALL or
                (cell.val & 15) != pairHalfReg(ty, shared, @intCast(half)))
            {
                return c.fail(.wrong_argument, r, NONE, cell);
            }
            _ = try c.read(r);
            c.halves |= @as(u4, 1) << @intCast(half);
        }

        fn ret(c: *Self) Error!void {
            const i = c.last - 1;
            if (c.ops[i] != .ret) return c.fail(.unsupported, NONE, NONE, .junk);
            if (c.s.sp != c.in.entry_sp) return c.fail(.stack_pointer, SP, NONE, .junk);
            const ty = c.in.f.ret_type;
            if (ty.isPair()) {
                const slot_loc = c.in.locs[c.lhs[i]];
                if (slot_loc.tag == .none) {
                    if (!c.in.abi.x86 or c.in.sfi or ty.parts() != 2 or c.last != c.first + 3 or
                        (c.in.abi.shared and ty != .pair64) or
                        (c.lhs[i] < c.in.vectors.len and c.in.vectors[c.lhs[i]] != 0))
                    {
                        return c.fail(.wrong_return, NONE, i, .junk);
                    }
                    const s0 = c.first;
                    const s1 = c.first + 1;
                    if (c.ops[s0] != .store64 or c.ops[s1] != .store64 or
                        c.lhs[s0] != c.lhs[i] or c.lhs[s1] != c.lhs[i] or
                        !((c.aux[s0] == 0 and c.aux[s1] == 8) or (c.aux[s0] == 8 and c.aux[s1] == 0)))
                    {
                        return c.fail(.wrong_return, NONE, i, .junk);
                    }
                    const vals = [2]u32{
                        if (c.aux[s0] == 0) c.rhs[s0] else c.rhs[s1],
                        if (c.aux[s0] == 0) c.rhs[s1] else c.rhs[s0],
                    };
                    if (c.in.abi.shared or ty == .pair_quad) {
                        for (0..2) |half| {
                            const cell = c.word(FP, @intCast(half)) orelse
                                return c.fail(.wrong_return, FP, vals[half], c.s.regs[FP]);
                            try c.expectCell(FP, cell, id(vals[half]), .wrong_return);
                        }
                    } else for (0..2) |half| {
                        const k = halfRegister(ty, @intCast(half));
                        const r: u8 = if (k >= 8) FP + @as(u8, k) - 8 else c.in.abi.result[k];
                        try c.expect(r, id(vals[half]), .wrong_return);
                    }
                    try c.restored();
                    return;
                }
                const base = slot_loc.val;
                // Win64 packs both words in one vector register, and so does every 128-bit float.
                if (c.in.abi.shared or ty == .pair_quad) {
                    for (0..2) |half| {
                        const cell = c.word(FP, @intCast(half)) orelse
                            return c.fail(.wrong_return, FP, NONE, c.s.regs[FP]);
                        if (cell.tag != .mem or cell.val != base + 8 * half) {
                            return c.fail(.wrong_return, FP, NONE, cell);
                        }
                    }
                } else for (0..ty.parts()) |half| {
                    const k = halfRegister(ty, @intCast(half));
                    const r: u8 = if (k >= 8) FP + @as(u8, k) - 8 else c.in.abi.result[k];
                    const cell = c.s.regs[r];
                    if (cell.tag != .mem or cell.val != base + 8 * half) return c.fail(.wrong_return, r, NONE, cell);
                }
            } else if (c.lhs[i] != NONE) {
                try c.expect(if (ty.isFloat()) FP else c.in.abi.result[0], id(c.lhs[i]), .wrong_return);
            }
            try c.restored();
        }

        /// `become`: the frame is undone, and a jump takes the place of the call. The callee returns to this
        /// function's caller, so the arguments are where the call takes them, and the rest is as at a `ret`.
        fn tail(c: *Self, s: Step) Error!void {
            const i = c.first;
            if (c.ops[c.last - 1] != .ret) return c.fail(.unsupported, NONE, NONE, .junk);
            if (c.s.sp != c.in.entry_sp) return c.fail(.stack_pointer, SP, NONE, .junk);
            if ((s.kind == .jump) != (c.ops[i] == .call)) return c.fail(.unsupported, NONE, NONE, .junk);
            if (s.kind == .jump) {
                try c.patched("call", c.aux[i]);
            } else if (c.in.abi.x86 and !c.in.sfi and s.a == NO) {
                const callee = c.aux[i];
                if (c.ops[callee] != .extern_addr) return c.fail(.wrong_patch, NONE, callee, .junk);
                try c.patched("extern_addr", c.lhs[callee]);
            } else {
                try c.expect(s.a, id(c.aux[i]), .wrong_argument);
            }
            const tys = c.in.f.insts.items(.ty);
            const abi = c.in.choice(c.in.f.callConvention(i));
            var cursor = Cursor{ .abi = abi, .stack = abi.shadow };
            for (c.in.f.physicalArgs(i)) |v| switch (cursor.next(if (c.in.sfi) .u64 else tys[v])) {
                .reg => |r| if (tys[v] == .quad_lo and !c.in.sfi)
                    return c.fail(.wrong_argument, r, v, c.s.regs[r])
                else
                    try c.expect(r, id(v), .wrong_argument),
                .high => |r| return c.fail(.wrong_argument, r, v, c.s.regs[r]),
                .stack => |o| return c.fail(.wrong_argument, o, v, .junk),
            };
            try c.restored();
        }

        /// Every register that the caller keeps holds again what it held at entry.
        fn restored(c: *Self) Error!void {
            var m = c.in.abi.preserved;
            var late: u64 = 0;
            while (m != 0) : (m &= m - 1) {
                const r: u8 = @intCast(@ctz(m));
                const cell = c.s.regs[r];
                const want = Cell{ .tag = .entry, .val = r };
                if (Cell.same(cell, want)) continue;
                if (cell.tag != .in and !(cell.tag == .low and c.in.abi.halves >> @intCast(r) & 1 != 0)) {
                    return c.fail(.callee_register_lost, r, NONE, cell);
                }
                if (cell.val == r) late |= @as(u64, 1) << @intCast(r) else try c.need(c.block, cell.val, want);
            }
            if (late != 0) try c.returns.append(c.a, .{ .block = c.block, .regs = late });
            c.returned = true;
        }

        fn patched(c: *Self, comptime name: []const u8, value: u32) Error!void {
            const list = @field(c.in.patches, name);
            const k = meta.fieldIndex(Patches, name).?;
            if (c.used[k] == list.len) return c.fail(.wrong_patch, NONE, NONE, .junk);
            const p = list[c.used[k]];
            c.used[k] += 1;
            if (p.pos != c.pos or p.value != value) return c.fail(.wrong_patch, p.rd, NONE, .junk);
            if (p.rd != NO) c.write(p.rd, c.temp(0, 0));
        }

        fn hasRipSymPatch(c: *const Self) bool {
            inline for (.{ "fn_ptr", "str_ptr", "global_addr", "extern_addr" }) |name| {
                const list = @field(c.in.patches, name);
                const k = meta.fieldIndex(Patches, name).?;
                if (c.used[k] < list.len and list[c.used[k]].pos == c.pos) return true;
            }
            return false;
        }

        fn consumeRipSymPatch(c: *Self, rd: u8) Error!?Cell {
            inline for (.{ "fn_ptr", "str_ptr", "global_addr", "extern_addr" }) |name| {
                const list = @field(c.in.patches, name);
                const k = meta.fieldIndex(Patches, name).?;
                if (c.used[k] < list.len and list[c.used[k]].pos == c.pos) {
                    const p = list[c.used[k]];
                    if (p.rd != NO and p.rd != rd) return c.fail(.wrong_patch, p.rd, NONE, .junk);
                    c.used[k] += 1;
                    return try c.symConstant(@unionInit(Const, name, p.value));
                }
            }
            return null;
        }

        // ---- control flow ----

        fn meet(c: *Self, other: State) Error!void {
            if (!c.s.live) {
                c.s = other;
                return;
            }
            if (c.s.sp != other.sp) return c.fail(.stack_pointer, SP, NONE, .junk);
            const guard = c.s.guard | other.guard;
            for (&c.s.regs, other.regs, 0..) |*x, y, r| {
                if (Cell.same(x.*, y) and (x.tag != .res or x.deps == y.deps)) {
                    x.deps |= y.deps;
                    continue;
                }
                const l = try c.known(x.*);
                const m = try c.known(y);
                x.* = if (l == null or m == null)
                    .junk
                else
                    .{ .tag = .temp, .deps = l.? | m.? | guard, .val = c.pos * 2 };
                if (r < 64) c.s.written |= @as(u64, 1) << @intCast(r);
            }
            for (&c.s.kmask, other.kmask, &c.s.kmask_width, other.kmask_width) |*x, y, *xw, yw| {
                xw.* = @min(xw.*, yw);
                if (Cell.same(x.*, y) and (x.tag != .res or x.deps == y.deps)) {
                    x.deps |= y.deps;
                    continue;
                }
                const l = try c.known(x.*);
                const m = try c.known(y);
                x.* = if (l == null or m == null)
                    .junk
                else
                    .{ .tag = .temp, .deps = l.? | m.? | guard, .val = c.pos * 2 };
                if (x.tag == .junk) xw.* = 0;
            }
            c.s.wide_fp &= other.wide_fp;
            c.s.wide512_fp &= other.wide512_fp;
            for (&c.s.const_fp_width, other.const_fp_width, 0..) |*w, ow, k| {
                w.* = if (c.s.regs[FP + k].tag == .constant) @min(w.*, ow) else 0;
            }
            c.s.upper_lost |= other.upper_lost;
            c.s.upper256_lost |= other.upper256_lost;
            c.s.res_upper_ok &= other.res_upper_ok;
            c.s.flags_ovf_only = (c.s.flags_ovf_only or other.flags_ovf_only) and c.s.regs[FLAGS].tag != .junk;
            c.s.written |= other.written;
            c.s.guard = guard;
        }

        /// Whether the home of `v` can hold it where the block begins. A home that is free again there
        /// goes to a value of the block, and a copy of what it held before is not that value.
        fn entered(c: *const Self, v: u32) bool {
            const blk = c.in.f.blocks.items[c.block];
            return v < blk.inst_start or v >= blk.inst_end or c.ops[v] == .param or c.ops[v] == .phi;
        }

        /// The operand that is the address `cell`. A place in the frame that lives now has one owner.
        fn addressOf(c: *const Self, cell: Cell) ?u28 {
            return for (c.ids[0..c.n], 0..) |v, k| {
                if (c.holds(cell, id(v)) == true) break @as(u28, 1) << @intCast(k);
            } else null;
        }

        /// Dependencies when any path may supply the value, null when unusable.
        fn known(c: *Self, cell: Cell) Error!?u28 {
            return switch (cell.tag) {
                .id, .object => c.leaf(cell.val),
                .temp => if (cell.val < c.begin * 2) null else cell.deps,
                .mem => cell.deps,
                .res => if (cell.val >> 4 < c.begin) null else FROM_CALL,
                .constant => if (cell.val < c.const_begin) null else 0,
                // One that only this code uses, such as the base of a table, belongs to no operand.
                .addr => c.addressOf(cell) orelse 0,
                .in, .low, .low32 => blk: {
                    for (c.ids[0..c.n], 0..) |v, k| {
                        if (cell.tag == .low32 and !fitsIn32(c.in.f.insts.items(.ty)[v])) continue;
                        if (c.home(v) == cell.val and c.entered(v)) {
                            try c.need(c.block, cell.val, id(v));
                            break :blk @as(u28, 1) << @intCast(k);
                        }
                    }
                    if (c.twin(cell.val)) |t| {
                        if (c.entered(t.v) and (cell.tag != .low32 or fitsIn32(c.in.f.insts.items(.ty)[t.v]))) {
                            try c.need(c.block, cell.val, id(t.v));
                            break :blk t.bit;
                        }
                    }
                    break :blk null;
                },
                .junk, .joined, .entry, .entry_high, .arg, .undef => null,
            };
        }

        fn arrive(c: *Self) Error!void {
            const live = c.s.live;
            var k: usize = 0;
            while (k < c.forks.items.len) {
                if (c.forks.items[k].pos != c.pos) {
                    k += 1;
                    continue;
                }
                const other = c.forks.swapRemove(k);
                if (c.in_edge) {
                    // The two edges of one branch never rejoin here.
                    if (live and c.undo.items.len != 0) return c.fail(.wrong_edge, NONE, NONE, .junk);
                    c.unwind();
                }
                try c.meet(other.s);
            }
            for (c.loops.items) |l| {
                if (l.head == c.pos) {
                    var m = l.writes;
                    while (m != 0) : (m &= m - 1) {
                        const r = @ctz(m);
                        c.s.regs[r] = if (try c.known(c.s.regs[r])) |d|
                            .{ .tag = .temp, .deps = d, .val = c.pos * 2 }
                        else
                            .junk;
                    }
                    var km = l.kmask_writes;
                    while (km != 0) : (km &= km - 1) {
                        const ki = @ctz(km);
                        if (try c.known(c.s.kmask[ki])) |d| {
                            c.s.kmask[ki] = .{ .tag = .temp, .deps = d, .val = c.pos * 2 };
                            c.s.kmask_width[ki] = @min(c.s.kmask_width[ki], l.kmask_min_width[ki]);
                        } else {
                            c.s.kmask[ki] = .junk;
                            c.s.kmask_width[ki] = 0;
                        }
                    }
                    c.s.wide_fp &= ~l.narrow_fp;
                    c.s.upper_lost |= l.narrow_fp;
                    c.s.wide512_fp &= ~l.narrow256_fp;
                    c.s.upper256_lost |= l.narrow256_fp;
                    for (&c.s.const_fp_width, 0..) |*w, fi| {
                        const bit: u32 = @as(u32, 1) << @intCast(fi);
                        if (c.s.regs[FP + fi].tag != .constant) {
                            w.* = 0;
                        } else if ((l.narrow_fp & bit) != 0 and w.* > 16) {
                            w.* = 16;
                        } else if ((l.narrow256_fp & bit) != 0 and w.* > 32) {
                            w.* = 32;
                        }
                    }
                    if (l.flags) {
                        c.s.regs[FLAGS] = .junk;
                        c.s.flags_ovf_only = false;
                    }
                }
            }
        }

        fn unwind(c: *Self) void {
            while (c.undo.pop()) |u| c.slots[u.loc] = u.cell;
        }

        fn findLoops(c: *Self, stop: u32) Error!void {
            const start = c.pos;
            defer c.pos = start;
            while (c.pos < stop) {
                const s = try c.next();
                if ((s.kind == .jump or s.kind == .cond) and s.target >= start and s.target <= c.pos)
                    try c.loops.append(c.a, .{
                        .head = @intCast(s.target),
                        .tail = c.pos,
                        .writes = 0,
                        .kmask_writes = 0,
                        .kmask_min_width = @splat(0xff),
                        .narrow_fp = 0,
                        .narrow256_fp = 0,
                        .flags = false,
                    });
                c.pos = s.next;
            }
            c.pos = start;
            while (c.pos < stop) {
                const s = try c.next();
                for (c.loops.items) |*l| {
                    if (c.pos >= l.head and c.pos <= l.tail) {
                        if (s.kind == .vzeroupper) {
                            l.narrow_fp |= 0xffff;
                            l.narrow256_fp |= 0xffff;
                        }
                        for ([_]u8{ s.rd, s.rd2 }) |r| {
                            if (r < 64) {
                                l.writes |= @as(u64, 1) << @intCast(r);
                                if (r >= FP) {
                                    const bit: u32 = @as(u32, 1) << @intCast(r - FP);
                                    if (s.width < 32) {
                                        l.narrow_fp |= bit;
                                        l.narrow256_fp |= bit;
                                    } else if (s.width < 64) {
                                        l.narrow256_fp |= bit;
                                    }
                                }
                            } else if (r >= K0 and r < K0 + 8) {
                                const ki = r - K0;
                                l.kmask_writes |= @as(u8, 1) << @intCast(ki);
                                l.kmask_min_width[ki] = @min(l.kmask_min_width[ki], s.width);
                            }
                        }
                        l.flags = l.flags or s.flags_out or s.flags_clobber;
                    }
                }
                c.pos = s.next;
            }
        }

        fn branchTo(c: *Self, s: Step, stop: u32) Error!void {
            var d = try c.read(s.a);
            if (s.flags_in) {
                if (s.flags_need_all and c.s.flags_ovf_only) {
                    return c.fail(.wrong_value, FLAGS, NONE, c.s.regs[FLAGS]);
                }
                d |= try c.read(FLAGS);
            }
            if (s.kind == .cond) c.s.guard |= d;
            defer if (s.kind == .jump) {
                c.s.live = false;
            };
            if (c.activeJumpTable()) |jt| {
                if (s.target > jt.norm_pos and s.target <= jt.jmp_pos) {
                    return c.fail(.wrong_edge, NONE, NONE, .junk);
                }
            }
            if (s.target >= c.in.body_end and c.in.body_end != c.in.end and c.in.jump_tables.len == 0) {
                return c.trapExit();
            }
            if (s.target > c.pos and s.target < stop) {
                if (c.undo.items.len != 0) return c.fail(.unsupported, NONE, NONE, .junk);
                return c.forks.append(c.a, .{ .pos = @intCast(s.target), .s = c.s });
            }
            const op = c.ops[c.last - 1];
            if (closes(op)) {
                const listed = c.jump < c.in.jumps.len and c.in.jumps[c.jump].pos == c.pos;
                if (!listed and s.target == stop) return c.forks.append(c.a, .{ .pos = stop, .s = c.s });
                if (listed) {
                    const j = c.in.jumps[c.jump];
                    c.jump += 1;
                    if (j.target >= c.in.starts.len or c.in.starts[j.target] != s.target) {
                        return c.fail(.wrong_edge, NONE, j.target, .junk);
                    }
                    return c.leave(j.target);
                }
            } else if (s.target == stop) {
                return c.forks.append(c.a, .{ .pos = stop, .s = c.s });
            } else for (c.loops.items) |l| {
                if (l.head == s.target and l.tail == c.pos) return;
            }
            return c.fail(.wrong_edge, NONE, NONE, .junk);
        }

        fn trapExit(c: *Self) Error!void {
            const link = c.trap_link orelse return;
            try c.expect(link.val, .{ .tag = .entry, .val = c.in.abi.link }, .callee_register_lost);
        }

        fn leave(c: *Self, target: u32) Error!void {
            const i = c.last - 1;
            const fast_edge = if (c.in.shrink_wrap) |sw| c.block == 0 and target == sw.fast_block else false;
            const want_sp = if (fast_edge) c.in.entry_sp else 0;
            if (c.s.sp != want_sp) return c.fail(.stack_pointer, SP, NONE, .junk);
            // Only the unwinder enters a landing pad.
            const succ = if (c.activeJumpTable()) |jt|
                !jt.exhaustive and target == jt.default_target
            else
                c.aux[i] == target or (c.ops[i] == .branch and c.rhs[i] == target);
            if (!succ) return c.fail(.wrong_edge, NONE, target, .junk);
            if (!fast_edge) try c.framed();
            const blk = c.in.f.blocks.items[target];
            var p = blk.inst_start + 1;
            while (p < blk.inst_end and c.ops[p] == .phi) : (p += 1) {
                const loc = c.home(p) orelse continue;
                for (c.in.f.phiArgsOf(p)) |inc| {
                    if (inc.block != c.block) continue;
                    try c.expect(loc, id(inc.value), .phi_not_in_home);
                    break;
                } else return c.fail(.phi_not_in_home, loc, p, .junk);
            }
            try c.record(target);
        }

        fn framed(c: *Self) Error!void {
            const r = c.in.abi.frame;
            if (r != NO and !Cell.same(c.s.regs[r], .{ .tag = .addr, .val = c.in.frame })) {
                return c.fail(.stack_pointer, r, NONE, c.s.regs[r]);
            }
        }

        fn record(c: *Self, target: u32) Error!void {
            const edge: u32 = @intCast(c.finals.items.len);
            for (c.undo.items) |u| try c.finals.append(c.a, .{ .loc = u.loc, .cell = c.slots[u.loc] });
            std.mem.sort(Slot, c.finals.items[edge..], {}, lessSlot);
            const start: u32 = @intCast(c.cells.items.len);
            var m = c.s.written;
            while (m != 0) : (m &= m - 1) {
                const cell = c.s.regs[@ctz(m)];
                // A call that leaves the caller's half where it was changes nothing for the caller.
                if (cell.tag != .low or cell.val != @ctz(m) or c.in.abi.halves & (m & (~m + 1)) == 0) {
                    c.ever |= m & (~m + 1);
                }
                try c.cells.append(c.a, cell);
            }
            try c.exits.append(c.a, .{
                .block = c.block,
                .target = target,
                .mask = c.s.written,
                .cells = start,
                .body = c.body,
                .edge = .{ edge, @intCast(c.finals.items.len) },
                .upper_lost = c.s.upper_lost,
                .upper256_lost = c.s.upper256_lost,
            });
        }

        /// Slots that this block has changed so far, sorted for lookup.
        fn changed(c: *Self) Error![2]u32 {
            const start: u32 = @intCast(c.finals.items.len);
            for (c.touched.items) |k| try c.finals.append(c.a, .{ .loc = k, .cell = c.slots[k] });
            std.mem.sort(Slot, c.finals.items[start..], {}, lessSlot);
            return .{ start, @intCast(c.finals.items.len) };
        }

        fn closeBody(c: *Self) Error!void {
            c.body = try c.changed();
            c.touched.clearRetainingCapacity();
            c.in_edge = true;
        }

        fn fresh(c: *Self) void {
            c.epoch += 1;
            c.touched.clearRetainingCapacity();
            c.undo.clearRetainingCapacity();
            c.in_edge = false;
            c.pending_vec_count = 0;
        }

        fn prologue(c: *Self) Error!void {
            c.fresh();
            c.s = .{ .regs = @splat(.junk), .written = ~@as(u64, 0), .sp = c.in.entry_sp, .guard = 0, .live = true };
            for (c.s.regs[FP..FLAGS]) |*r| r.* = .{ .tag = .undef };
            var m = c.in.abi.preserved | c.in.abi.pinned;
            while (m != 0) : (m &= m - 1) c.s.regs[@ctz(m)] = .{ .tag = .entry, .val = @ctz(m) };
            var cursor = Cursor{ .abi = &c.in.abi };
            for (c.in.f.param_types[0..c.in.f.param_count], 0..) |ty, i| {
                switch (cursor.next(if (c.in.sfi) .u64 else ty)) {
                    .reg => |r| {
                        const cell = Cell{ .tag = .arg, .val = @intCast(i) };
                        c.s.regs[r] = if (ty == .quad_lo and !c.in.sfi) try c.join(.{ cell, .junk }) else cell;
                    },
                    .high => |r| c.joined.items[c.s.regs[r].val][1] = .{ .tag = .arg, .val = @intCast(i) },
                    .stack => |o| try c.setSlot(
                        c.slotOf(c.in.incoming + o) orelse return c.fail(.frame_overlap, o, NONE, .junk),
                        .{ .tag = .arg, .val = @intCast(i) },
                    ),
                }
            }
            if (c.in.shrink_wrap != null) {
                if (c.in.starts[0] != 0) return c.fail(.unsupported, NONE, NONE, .junk);
                const param_inst = try c.a.alloc(u32, c.in.f.param_count);
                @memset(param_inst, NONE);
                for (c.ops, 0..) |op, i| {
                    if (op != .param) continue;
                    const idx = c.aux[i];
                    if (idx >= param_inst.len or param_inst[idx] != NONE) {
                        return c.fail(.unsupported, NONE, @intCast(i), .junk);
                    }
                    param_inst[idx] = @intCast(i);
                }
                for (param_inst, 0..) |p_id, k| {
                    if (p_id == NONE) continue;
                    const abi_loc = c.param_abi[k];
                    if (abi_loc == NONE) return c.fail(.unsupported, NONE, p_id, .junk);
                    try c.put(abi_loc, id(p_id));
                }
                try c.closeBody();
                try c.record(0);
                c.ever = 0;
                return;
            }
            while (c.pos < c.in.starts[0]) {
                const s = try c.next();
                try c.step(s);
                switch (s.kind) {
                    .jump, .jump_reg, .cond, .ret, .call, .call_reg, .syscall => return c.fail(
                        .unsupported,
                        NONE,
                        NONE,
                        .junk,
                    ),
                    else => {},
                }
                c.pos = s.next;
            }
            for (c.ops, 0..) |op, i| {
                if (op == .param) {
                    const loc = c.home(@intCast(i)) orelse continue;
                    const cell = c.at(loc);
                    if (!Cell.same(cell, .{ .tag = .arg, .val = c.aux[i] })) {
                        return c.fail(.wrong_value, loc, @intCast(i), cell);
                    }
                    try c.put(loc, id(@intCast(i)));
                }
            }
            if (c.s.sp != 0) return c.fail(.stack_pointer, SP, NONE, .junk);
            try c.framed();
            // Save slots must not alias a home; that shows as a lost value.
            try c.closeBody();
            try c.record(0);
            // Registers that entry code itself changed must be restored.
            c.ever = 0;
            m = c.in.abi.preserved;
            while (m != 0) : (m &= m - 1) {
                const r = @ctz(m);
                if (!Cell.same(c.s.regs[r], .{ .tag = .entry, .val = r })) c.ever |= @as(u64, 1) << @intCast(r);
            }
        }

        /// Shared trap exit: only the link register and SP matter to the host.
        fn trailer(c: *Self) Error!void {
            c.block = 0;
            c.fresh();
            c.s = unknown(c.in);
            c.pos = c.in.body_end;
            while (c.pos < c.in.end) {
                const s = try c.next();
                if (s.kind == .ret and c.s.sp != c.in.entry_sp) return c.fail(.stack_pointer, SP, NONE, .junk);
                if (s.kind == .ret and c.in.abi.link != NO) c.trap_link = c.s.regs[c.in.abi.link];
                if (s.kind != .ret and s.kind != .trap) try c.step(s);
                c.pos = s.next;
            }
            c.block = NONE;
            c.pos = 0;
        }

        fn walkBlock(c: *Self, b: u32, mark: *usize) Error!void {
            const blk = c.in.f.blocks.items[b];
            const stop = if (b + 1 < c.in.starts.len) c.in.starts[b + 1] else c.in.body_end;
            if (c.pos != c.in.starts[b]) return c.fail(.wrong_edge, NONE, b, .junk);
            if (c.absorbed[b]) {
                if (c.pos != stop) return c.fail(.unsupported, NONE, b, .junk);
                return;
            }
            c.block = b;
            c.fresh();
            c.s = unknown(c.in);
            if (c.in.shrink_wrap) |sw| {
                if (b == 0 or b == sw.fast_block) {
                    c.s.sp = c.in.entry_sp;
                    if (c.in.abi.frame != NO) c.s.regs[c.in.abi.frame] = .{ .tag = .in, .val = c.in.abi.frame };
                }
            }
            var i = blk.inst_start + 1;
            while (i < blk.inst_end) {
                if (mark.* == c.in.marks.len or c.in.marks[mark.*].inst != i or c.in.marks[mark.*].pos != c.pos) {
                    return c.fail(.unsupported, NONE, i, .junk);
                }
                const m = c.in.marks[mark.*];
                mark.* += 1;
                const more = mark.* < c.in.marks.len and
                    c.in.marks[mark.*].inst > i and
                    c.in.marks[mark.*].inst < blk.inst_end;
                const last = if (more) c.in.marks[mark.*].inst else blk.inst_end;
                const until = if (more) c.in.marks[mark.*].pos else stop;
                c.own = m.own;
                c.from_flags = m.flags;
                try c.group(i, last, until, m.extra);
                i = last;
            }
            if (c.pending_vec_count != 0) return c.fail(.operand_not_read, NONE, b, .junk);
            if (c.pos != stop) return c.fail(.unsupported, NONE, NONE, .junk);
        }

        fn group(c: *Self, first: u32, last: u32, until: u32, extra: u32) Error!void {
            c.first = first;
            c.last = last;
            const op = c.ops[first];
            if (until == c.pos) switch (op) {
                // No code: either nothing to do or folded into a later user.
                .block, .phi, .param, .argument_area, .stack_alloc, .nop, .const_u64 => return,
                .fn_ptr, .str_ptr, .global_addr, .extern_addr => return if (c.in.locs[first].tag == .remat or
                    c.in.locs[first].tag == .none)
                {} else c.fail(.result_not_in_home, NONE, first, .junk),
                .atomic_fence => {
                    if (c.pending_vec_count != 0) return c.fail(.unsupported, NONE, first, .junk);
                    return if (c.aux[first] != @as(u32, @bitCast(ssa.Barrier{ .kind = .compiler })))
                        c.fail(.operand_not_read, NONE, first, .junk);
                },
                .copy, .reinterpret, .jump, .branch, .unwind, .caught => {},
                .shl, .lsr, .asr, .ror => {
                    const zero_shift = c.ops[c.rhs[first]] == .const_u64 and
                        c.in.f.constValueAt(c.rhs[first]) &
                            (if (c.in.f.insts.items(.ty)[first] == .u16) @as(u64, 15) else 63) == 0;
                    const coalesced = zero_shift and if (c.home(first)) |loc|
                        (c.holds(c.at(loc), id(c.lhs[first])) orelse
                            (c.entered(c.lhs[first]) and c.home(c.lhs[first]) == loc))
                    else
                        false;
                    if (!coalesced) {
                        if (last != first + 1) return c.fail(.operand_not_read, NONE, first, .junk);
                        c.deferred[first] = true;
                        return;
                    }
                },
                else => {
                    if (op == .add and c.in.locs[first].tag == .remat and c.addrOfValue(first) != null) return;
                    // A private broadcast may fold into the product. Defer the
                    // freshly allocated slot so any ordinary use still fails.
                    if (op == .vector and last == first + 1 and c.vectorOp(first) == .vsplat64) {
                        const args = c.in.f.callArgsOf(first);
                        if (args.len == 2 and first != 0 and args[1] == first - 1 and c.ops[args[1]] == .stack_alloc and
                            args[1] <
                                c.in.vectors.len and c.in.vectors[args[1]] != 0 and c.in.f.insts.items(.ty)[args[0]] ==
                            .f64)
                        {
                            c.deferred[args[1]] = true;
                            return;
                        }
                    }
                    // A private 256-bit (or 128-bit widening-source) memory load may fold into a later wide vector op.
                    if (op == .vector and last == first + 1 and c.in.abi.x86) {
                        if (c.vectorOp(first)) |vop| {
                            const fold_size: u32 = if (ssa.VectorOp.isWide(c.aux[first]))
                                32
                            else if (!ssa.VectorOp.isWideAny(c.aux[first]))
                                16
                            else
                                0;
                            if ((vop == .vload128 or vop == .load) and fold_size != 0) {
                                const args = c.in.f.callArgsOf(first);
                                if (args.len == 2 and
                                    c.ops[args[1]] == .stack_alloc and
                                    c.lhs[args[1]] == fold_size and
                                    (args[0] >= c.in.vectors.len or c.in.vectors[args[0]] == 0) and
                                    c.findPendingVecLoad(args[1]) == null and
                                    c.pending_vec_count < c.pending_vec_loads.len)
                                {
                                    c.pending_vec_loads[c.pending_vec_count] = .{
                                        .slot = args[1],
                                        .load_inst = first,
                                    };
                                    c.pending_vec_count += 1;
                                    return;
                                }
                            }
                        }
                    }
                    // A copy between two slots of one register: the register is the other slot from now on.
                    if (last == first + 1) {
                        if (c.copied()) |slots| {
                            try c.expect(
                                FP + @as(u32, c.in.vectors[slots[0]]),
                                .{ .tag = .object, .val = slots[0] },
                                .wrong_value,
                            );
                            return c.write(FP + @as(u8, c.in.vectors[slots[1]]), .{ .tag = .object, .val = slots[1] });
                        }
                    }
                    if (op.isSideEffecting() or last != first + 1) return c.fail(.operand_not_read, NONE, first, .junk);
                    c.deferred[first] = true;
                    return;
                },
            };
            if (op == .atomic_fence and c.pending_vec_count != 0) {
                return c.fail(.unsupported, NONE, first, .junk);
            }
            c.begin = c.pos;
            c.fp_chain_pos = first;
            c.fp_chain_val = NONE;
            c.vec_mem = null;
            c.const_begin = @intCast(c.consts.items.len);
            c.n = 0;
            c.n_twins = 0;
            c.overwritten = 0;
            c.const_leaves = 0;
            c.must = 0;
            c.seen = 0;
            c.n_pairs = 0;
            c.n_stores = 0;
            c.shared = 0;
            c.words = null;
            c.pick3 = null;
            c.fma3 = null;
            c.stored = 0;
            c.halves = 0;
            c.called = false;
            c.mem_alu_narrow32 = false;
            c.returned = false;
            c.s.guard = 0;
            const pair_call = (op == .call or op == .call_indirect) and c.in.f.insts.items(.ty)[first].isPair();
            const fused_pair_call = pair_call and c.in.abi.x86 and !c.in.sfi and
                c.in.f.insts.items(.ty)[first].parts() == 2 and
                c.in.f.callArgsOf(first).len != 0 and
                c.in.locs[c.in.f.callArgsOf(first)[0]].tag == .none and
                (c.in.f.callArgsOf(first)[0] >= c.in.vectors.len or c.in.vectors[c.in.f.callArgsOf(first)[0]] == 0);
            const fused_pair_ret = !pair_call and c.in.abi.x86 and !c.in.sfi and
                last == first + 3 and
                c.ops[last - 1] == .ret and
                c.rhs[last - 1] != ssa.TAIL and
                c.in.f.ret_type.isPair() and
                c.in.f.ret_type.parts() == 2 and
                c.lhs[last - 1] < c.ops.len and
                c.in.locs[c.lhs[last - 1]].tag == .none and
                (c.lhs[last - 1] >= c.in.vectors.len or c.in.vectors[c.lhs[last - 1]] == 0);
            if (fused_pair_call) {
                const call_ty = c.in.f.insts.items(.ty)[first];
                const shared = c.in.choice(c.in.f.callConvention(first)).shared;
                const slot_id = c.in.f.callArgsOf(first)[0];
                if ((shared and call_ty != .pair64) or c.in.f.unwinds(first) or c.in.f.tailCall(first) or
                    !c.in.f.pairSlot(slot_id, call_ty))
                {
                    return c.fail(.unsupported, NONE, first, .junk);
                }
                for (c.in.f.physicalArgs(first)) |v| {
                    if (v == slot_id) return c.fail(.unsupported, NONE, first, .junk);
                }
                const tys = c.in.f.insts.items(.ty);
                for (first + 1..last) |idx| {
                    const i: u32 = @intCast(idx);
                    switch (c.ops[i]) {
                        .load8, .load16, .load32, .load64 => {},
                        else => return c.fail(.unsupported, NONE, i, .junk),
                    }
                    if (c.lhs[i] != slot_id or (c.rhs[i] != 0 and c.rhs[i] != 8)) {
                        return c.fail(.unsupported, NONE, i, .junk);
                    }
                    if ((c.ops[i] == .load32 or c.ops[i] == .load64) and tys[i] == .u16) {
                        return c.fail(.unsupported, NONE, i, .junk);
                    }
                    if (c.ops[i] != .load64 and c.in.locs[i].tag == .reg and c.in.locs[i].val >= FP) {
                        return c.fail(.unsupported, NONE, i, .junk);
                    }
                }
                try c.member(first);
            } else if (fused_pair_ret) {
                const slot_id = c.lhs[last - 1];
                const tys = c.in.f.insts.items(.ty);
                if ((c.in.abi.shared and c.in.f.ret_type != .pair64) or
                    !c.in.f.pairSlot(slot_id, c.in.f.ret_type) or
                    c.ops[first] != .store64 or c.ops[first + 1] != .store64 or
                    c.lhs[first] != slot_id or c.lhs[first + 1] != slot_id or
                    tys[c.rhs[first]] == .f32 or tys[c.rhs[first + 1]] == .f32 or
                    !((c.aux[first] == 0 and c.aux[first + 1] == 8) or
                        (c.aux[first] == 8 and c.aux[first + 1] == 0)))
                {
                    return c.fail(.unsupported, NONE, first, .junk);
                }
                _ = try c.operand(c.rhs[first]);
                _ = try c.operand(c.rhs[first + 1]);
            } else {
                for (first..last) |i| try c.member(@intCast(i));
            }
            c.extra = if (extra != NONE) try c.operand(extra) else 0;
            c.must |= c.extra;
            c.own_consts = extra != NONE or c.activeJumpTable() != null or switch (op) {
                .gep, .memchr => true,
                .sdiv,
                .udiv,
                .urem,
                .fcmp_eq,
                .fcmp_ne,
                .fcmp_lt,
                .fcmp_le,
                .fneg,
                .f64_to_u64,
                .f64_to_i64,
                .load8,
                .load16,
                .load32,
                .load64,
                .store8,
                .store16,
                .store32,
                .store64,
                .sfi_load8,
                => c.in.abi.x86,
                else => false,
            };
            if (pair_call and !fused_pair_call) {
                if (last != first + 1) return c.fail(.unsupported, NONE, first, .junk);
                _ = try c.operand(c.in.f.callArgsOf(first)[0]);
            }

            const end_op = c.ops[last - 1];
            if (closes(end_op)) try c.closeBody();
            if (extra != NONE or
                op == .memchr or
                c.inlineCall(first) or
                (op.operands() != .arguments and op.isSideEffecting() and !op.isTerminator() and op.producesValue()))
            {
                try c.findLoops(until);
            }
            const atomic = c.n_stores != 0 and op.isSideEffecting() and op.producesValue();
            var fixed: ?[3]u8 = if (op == .memchr)
                c.in.abi.memchr
            else if (op == .select or op == .gep)
                c.in.abi.staged
            else if (op == .atomic_cas and c.in.abi.x86)
                c.in.abi.cas
            else if (atomic)
                c.in.abi.atomic
            else
                null;
            switch (op) {
                .fn_ptr => if (!c.in.abi.x86) try c.patched("fn_ptr", c.aux[first]),
                .thread_addr => {
                    // What the call loses may be saved first.
                    const list = c.in.patches.thread_addr;
                    const k = c.used[meta.fieldIndex(Patches, "thread_addr").?];
                    while (k < list.len and c.pos < @min(until, list[k].pos)) {
                        const s = try c.next();
                        if (s.kind != .store and s.kind != .vzeroupper) return c.fail(.unsupported, NONE, NONE, .junk);
                        try c.step(s);
                        c.pos = s.next;
                    }
                    c.clobber(c.in.abi.thread);
                    try c.patched("thread_addr", c.lhs[first]);
                },
                inline .str_ptr, .global_addr, .extern_addr => |tag| if (!c.in.abi.x86)
                    try c.patched(@tagName(tag), c.lhs[first]),
                else => {},
            }
            var jt_norm_checked = false;
            while (c.pos < until) {
                if (c.forks.items.len != 0 or c.loops.items.len != 0) try c.arrive();
                if (!c.s.live) return c.fail(.unsupported, NONE, NONE, .junk);
                if (c.activeJumpTable()) |jt| {
                    if (c.pos == jt.norm_pos) {
                        try c.expect(jt.idx_reg, id(jt.scrutinee), .wrong_value);
                        jt_norm_checked = true;
                    }
                }
                const s = try c.next();
                if (fixed) |regs| {
                    const is_rip_remat = s.kind == .op and c.in.abi.x86 and
                        s.a == NO and s.b == NO and s.c == NO and c.hasRipSymPatch();
                    if ((!is_rip_remat and s.kind == .op) or
                        (atomic and (s.kind == .load or s.kind == .store) and s.base == regs[0]))
                    {
                        fixed = null;
                        const args = [_]u32{ c.lhs[first], c.rhs[first], c.aux[first] };
                        for (regs, args, 0..) |r, v, k| {
                            if (k < 2 or op.operands() == .triple) try c.expect(r, id(v), .wrong_argument);
                        }
                    }
                }
                // A tail call's jump ends the function, as its `ret` would.
                const tail_jump = (op == .call or op == .call_indirect) and c.in.f.tailCall(first);
                switch (s.kind) {
                    .jump, .jump_reg => if (tail_jump) {
                        try c.tail(s);
                        c.s.live = false;
                    } else if (s.kind == .jump)
                        try c.branchTo(s, until)
                    else if (c.activeJumpTable()) |jt| blk: {
                        if (c.pos != jt.jmp_pos or !jt_norm_checked) return c.fail(.wrong_edge, NONE, NONE, .junk);
                        const d = try c.read(s.a);
                        const scrut_bit = c.leaf(jt.scrutinee) orelse
                            return c.fail(.wrong_value, s.a, jt.scrutinee, .junk);
                        if (d & scrut_bit == 0) return c.fail(.wrong_value, s.a, jt.scrutinee, c.s.regs[s.a]);
                        if (c.s.sp != 0) return c.fail(.stack_pointer, SP, NONE, .junk);
                        try c.framed();
                        for (jt.targets, 0..) |target, idx| {
                            if (std.mem.findScalar(u32, jt.targets[0..idx], target) != null) continue;
                            try c.record(target);
                        }
                        c.s.live = false;
                        break :blk;
                    } else return c.fail(.unsupported, NONE, NONE, .junk),
                    .cond => try c.branchTo(s, until),
                    .call, .call_reg, .syscall => if (tail_jump)
                        return c.fail(.unsupported, NONE, NONE, .junk)
                    else
                        try c.call(s),
                    .ret => {
                        try c.ret();
                        c.s.live = false;
                    },
                    .trap => c.s.live = false,
                    else => try c.step(s),
                }
                c.pos = s.next;
            }
            if (c.pos != until) return c.fail(.undecodable, NONE, NONE, .junk);
            if (!closes(end_op)) try c.arrive();
            c.loops.clearRetainingCapacity();
            if (c.forks.items.len != 0) {
                // Only the not-taken edge of a branch may start at its end.
                if (!c.in_edge or c.forks.items.len != 1 or c.forks.items[0].pos != until or c.s.live) {
                    return c.fail(.wrong_edge, NONE, NONE, .junk);
                }
                c.unwind();
                c.s = c.forks.pop().?.s;
            }
            try c.commit(pair_call, fused_pair_call);
        }

        fn commit(c: *Self, pair_call: bool, fused_pair_call: bool) Error!void {
            if (c.lane_scalar) |v| return c.fail(.operand_not_read, NONE, v, .junk);
            const end = c.last - 1;
            const missing = c.must & ~c.const_leaves & ~c.seen;
            switch (c.ops[end]) {
                .jump, .branch, .unwind => {
                    if (c.s.live) {
                        const targets = if (c.ops[end] == .branch)
                            [2]u32{ c.rhs[end], c.aux[end] }
                        else
                            [2]u32{ c.aux[end], c.aux[end] };
                        const mine = c.exits.items.len;
                        const taken = if (mine != 0 and c.exits.items[mine - 1].block == c.block)
                            c.exits.items[mine - 1].target
                        else
                            NONE;
                        const rest = if (taken == targets[0]) targets[1] else targets[0];
                        if (rest >= c.in.starts.len or c.in.starts[rest] != c.pos) {
                            return c.fail(.wrong_edge, NONE, rest, .junk);
                        }
                        try c.leave(rest);
                    }
                    if (c.ops[end] != .jump) {
                        if (c.activeJumpTable()) |jt| {
                            const start_k = blk: {
                                var k = c.exits.items.len;
                                while (k > 0 and c.exits.items[k - 1].block == c.block) : (k -= 1) {}
                                break :blk k;
                            };
                            const block_exits = c.exits.items[start_k..];
                            for (jt.targets) |target| {
                                for (block_exits) |e| {
                                    if (e.target == target) break;
                                } else return c.fail(.wrong_edge, NONE, target, .junk);
                            }
                            if (!jt.exhaustive) {
                                for (block_exits) |e| {
                                    if (e.target == jt.default_target) break;
                                } else return c.fail(.wrong_edge, NONE, jt.default_target, .junk);
                            }
                            if (missing != 0) return c.fail(.operand_not_read, NONE, c.ids[@ctz(missing)], .junk);
                            return;
                        }
                        // Every successor needs its own machine edge.
                        var left: [2]bool = .{ false, false };
                        var k = c.exits.items.len;
                        while (k > 0 and c.exits.items[k - 1].block == c.block) : (k -= 1) {
                            left[0] = left[0] or c.exits.items[k - 1].target == c.rhs[end];
                            left[1] = left[1] or c.exits.items[k - 1].target == c.aux[end];
                        }
                        if (!left[0] or !left[1]) return c.fail(.wrong_edge, NONE, end, .junk);
                        if (missing != 0) return c.fail(.operand_not_read, NONE, c.ids[@ctz(missing)], .junk);
                    }
                    return;
                },
                .ret => return if (!c.returned) c.fail(.wrong_return, NONE, end, .junk),
                .trap => return,
                else => {},
            }
            const want_sp: i64 = if (c.inPrePrologue()) c.in.entry_sp else 0;
            if (!c.s.live or c.s.sp != want_sp) return c.fail(.stack_pointer, SP, NONE, .junk);
            if (fused_pair_call) {
                if (!c.called) return c.fail(.unsupported, NONE, c.first, .junk);
                const call_ty = c.in.f.insts.items(.ty)[c.first];
                const shared = c.in.choice(c.in.f.callConvention(c.first)).shared;
                for (c.first + 1..c.last) |idx| {
                    const i: u32 = @intCast(idx);
                    const loc = c.home(i) orelse continue;
                    const cell = c.at(loc);
                    const half: u2 = if (c.rhs[i] == 0) 0 else 1;
                    const want_reg = pairHalfReg(call_ty, shared, half);
                    const want_deps: u28 = FROM_CALL | switch (c.ops[i]) {
                        .load8 => @as(u28, 1),
                        .load16 => 2,
                        .load32 => 4,
                        .load64 => 0,
                        else => unreachable,
                    };
                    if (cell.tag != .res or cell.val >> 4 < c.begin or
                        (cell.val & 15) != want_reg or cell.deps != want_deps)
                    {
                        return c.fail(.result_not_in_home, loc, i, cell);
                    }
                    try c.put(loc, id(i));
                }
                return;
            }
            if (pair_call) {
                return if (@popCount(c.halves) != c.in.f.insts.items(.ty)[c.first].parts())
                    c.fail(.result_not_in_home, NONE, c.first, .junk);
            }

            // Promoted vector slots written by this group.
            var written: u28 = 0;
            if (c.in.vectors.len != 0) {
                for (c.ids[0..c.n], 0..) |v, k| {
                    if (c.in.vectors[v] == 0) continue;
                    const bit = @as(u28, 1) << @intCast(k);
                    const required = c.filledDeps(v, bit) orelse continue;
                    const r = FP + @as(u8, c.in.vectors[v]);
                    const cell = c.s.regs[r];
                    const const_splat_ok = cell.tag == .constant and
                        cell.val >= c.const_begin and
                        if (c.constBits(cell)) |bits|
                            if (c.constSplatMatches(r, bits, v)) |dep| (dep & required == required) else false
                        else
                            false;
                    if (!const_splat_ok and
                        (cell.tag != .temp or cell.val < c.begin * 2 or cell.deps & required != required))
                    {
                        return c.fail(.result_not_in_home, r, v, cell);
                    }
                    if (r < FLAGS) {
                        const fp_bit: u32 = @as(u32, 1) << @intCast(r - FP);
                        const narrow_write = if (c.lhs[v] > 32)
                            (c.s.wide512_fp & fp_bit) == 0
                        else if (c.lhs[v] > 16)
                            (c.s.wide_fp & fp_bit) == 0
                        else
                            false;
                        if (narrow_write) {
                            return c.fail(.result_not_in_home, r, v, cell);
                        }
                    }
                    c.write(r, .{ .tag = .object, .val = v });
                    written |= bit;
                }
            }

            if (c.vec_mem) |vm| {
                if (!vm.consumed) return c.fail(.operand_not_read, NONE, vm.load_inst, .junk);
            }
            if (c.fp_chain_val != NONE and c.fp_chain_pos != c.last) {
                return c.fail(.result_not_in_home, NONE, c.fp_chain_pos, .junk);
            }
            const overflow = c.overflowGroup();
            const flags = c.s.regs[FLAGS];
            const compared = c.answers(overflow != null);
            const tys = c.in.f.insts.items(.ty);
            var i = c.first;
            var loads: u32 = 0;
            while (i < c.last) : (i += 1) {
                const op = c.ops[i];
                if (!op.producesValue() or tys[i] == .void) continue;
                const loc = c.home(i) orelse continue;
                const cell = c.at(loc);
                if (overflow) |ovf| {
                    // Both results depend on the same operands. The arithmetic
                    // writes its word and flags together. A boolean written
                    // after that may reuse any register, even the word's.
                    if (!compared or cell.tag != .temp) continue;
                    const result: ?u32 = if (cell.val > flags.val) c.last - 1 else ovf.value;
                    if (result == null or i != result.?) continue;
                }
                // Forwarded FP chains and narrow32-masked mem-ALU groups certify only the final result.
                if (i < c.last - 1 and (c.fp_chain_val != NONE or c.mem_alu_narrow32)) continue;
                if (i == c.last - 1 and c.fp_chain_val != NONE and
                    (cell.tag != .temp or cell.val != c.fp_chain_val))
                {
                    return c.fail(.result_not_in_home, loc, i, cell);
                }
                if (try c.isResult(i, cell, loads)) {
                    try c.put(loc, id(i));
                } else if (c.last == c.first + 1 and !(compared and op != .select)) {
                    return c.fail(.result_not_in_home, loc, i, cell);
                }
                if (op == .load64) loads += 1;
            }
            const plain = c.last != c.first + 1 or
                !c.ops[c.first].producesValue() or
                c.ops[c.first].operands() == .arguments or
                c.ops[c.first].isSideEffecting();
            if (plain and missing & ~written != 0 and c.n_stores == 0) {
                return c.fail(.operand_not_read, NONE, c.ids[@ctz(missing & ~written)], .junk);
            }
            if (c.n_stores != 0 and (missing != 0 or c.stored == 0)) {
                return c.fail(.operand_not_read, NONE, c.first, .junk);
            }
        }

        fn overflowGroup(c: *const Self) ?struct { value: ?u32 } {
            const last = c.last - 1;
            if (last <= c.first) return null;
            if (ssa.overflow.group(c.in.f, c.first, last) != null) return .{ .value = c.first };
            if (ssa.overflow.group32(c.in.f, c.first, last)) |g| return .{ .value = g.value };
            if (ssa.overflow.mulGroup(c.in.f, c.first, last)) |g| return .{ .value = g.value };
            if (ssa.overflow.unsignedAddSub(c.in.f, c.first, last)) |g| return .{ .value = g.value };
            return null;
        }

        /// Whether the flags say now what one comparison of this group says, or what its select asked. From here on
        /// they are a place of that value.
        fn answers(c: *Self, overflow: bool) bool {
            const i = c.last - 1;
            // Arithmetic can produce its carry or its signed overflow flag alongside its result.
            if (c.first != i and
                !overflow and
                !(c.first + 1 == i and (c.ops[c.first] == .add or c.ops[c.first] == .sub)))
            {
                return false;
            }
            const v = switch (c.ops[i]) {
                .adds_c, .subs_b => i,
                .select => c.lhs[i],
                .cmp_eq,
                .cmp_ne,
                .cmp_lt,
                .cmp_le,
                .cmp_ult,
                .cmp_ule,
                .fcmp_eq,
                .fcmp_ne,
                .fcmp_lt,
                .fcmp_le,
                .bit_and,
                .bit_or,
                => i,
                else => return false,
            };
            const cell = c.s.regs[FLAGS];
            if (cell.tag != .temp or cell.val < c.begin * 2) return false;
            const asks = (if (v == i) c.group_deps[i] else c.asked) & ~c.const_leaves;
            if (cell.deps & ~c.const_leaves != asks) return false;
            c.s.regs[FLAGS] = id(v);
            return true;
        }

        /// The input dependencies required in a promoted vector slot `v` written by this group, or null if none.
        fn filledDeps(c: *const Self, v: u32, dst_bit: u28) ?u28 {
            var found = false;
            var required: u28 = 0;
            for (c.first..c.last) |i| {
                if (!c.inlineCall(@intCast(i))) continue;
                const op = c.vectorOp(@intCast(i)) orelse continue;
                const args = c.in.f.callArgsOf(@intCast(i));
                if (!(op.vectorResult() or op == .vstore128) or args[args.len - 1] != v) continue;
                found = true;
                var deps = c.group_deps[i] & ~c.const_leaves;
                const also_read = op.updates() or for (args[0 .. args.len - 1]) |arg| {
                    if (arg == v) break true;
                } else false;
                if (!also_read) deps &= ~dst_bit;
                required = deps;
            }
            return if (found) required else null;
        }

        /// The source and the destination of a vector copy whose slots share a register.
        fn copied(c: *const Self) ?[2]u32 {
            if (c.in.vectors.len == 0 or c.ops[c.first] != .vector) return null;
            const op = ssa.VectorOp.decode(c.aux[c.first]) orelse return null;
            if (op != .load and op != .vload128 and op != .vstore128) return null;
            const args = c.in.f.callArgsOf(c.first);
            const r = c.in.vectors[args[0]];
            return if (r != 0 and r == c.in.vectors[args[1]]) .{ args[0], args[1] } else null;
        }

        fn isResult(c: *Self, i: u32, cell: Cell, loads: u32) Error!bool {
            const op = c.ops[i];
            const need_deps = c.group_deps[i] & ~c.const_leaves;
            switch (op) {
                .const_u64 => return c.holds(cell, id(i)) == true,
                .fn_ptr, .str_ptr, .global_addr, .extern_addr => if (c.in.abi.x86) return c.holds(cell, id(i)) == true,
                // Untouched since the pad began, which only the unwinder enters.
                .caught => return cell.tag == .in and cell.val == c.in.abi.result[0],
                .copy, .reinterpret => if (try c.isCopy(cell, c.lhs[i])) return true,
                .shl, .lsr, .asr, .ror => if (c.ops[c.rhs[i]] == .const_u64 and
                    c.in.f.constValueAt(c.rhs[i]) & (if (c.in.f.insts.items(.ty)[i] == .u16) @as(u64, 15) else 63) == 0)
                {
                    if (try c.isCopy(cell, c.lhs[i])) return true;
                },
                .select => if (c.leaf(c.rhs[i]) == c.leaf(c.aux[i]) and try c.isCopy(cell, c.rhs[i])) return true,
                // Byte fill leaves the counter at its bound.
                .add => if (c.extra != 0) return cell.tag == .id and c.leaf(cell.val) == c.extra,
                .call, .call_indirect, .syscall => if (!c.inlineCall(i)) {
                    if (cell.tag == .temp) return cell.val >= c.begin * 2 and cell.deps & FROM_CALL != 0;
                    const float = c.in.f.insts.items(.ty)[i].isFloat();
                    return cell.tag == .res and
                        cell.val >> 4 >= c.begin and
                        cell.val & 15 == @as(u32, if (float) 8 else 0);
                },
                else => {},
            }
            if (cell.tag == .addr and (op == .add or op == .sub)) {
                const pairs: []const [2]u32 = if (op == .add)
                    &.{ .{ c.lhs[i], c.rhs[i] }, .{ c.rhs[i], c.lhs[i] } }
                else
                    &.{.{ c.lhs[i], c.rhs[i] }};
                for (pairs) |p| {
                    if (c.ops[p[1]] != .const_u64) continue;
                    const base: u64 = @intCast(c.addrOfValue(p[0]) orelse continue);
                    const k = c.in.f.constValueAt(p[1]);
                    if (cell.val == if (op == .add) base +% k else base -% k) return true;
                }
                return false;
            }
            if (cell.tag != .temp or cell.val < c.begin * 2) return false;
            // A pair load writes both words at once; their order matters.
            if (op == .load64 and c.last > c.first + 1 and cell.val & 1 != loads) return false;
            // An atomic returns the old memory word, not a function of its inputs.
            if (op == .memchr or (op.isSideEffecting() and !c.inlineCall(i))) return cell.deps != 0;
            const have = cell.deps & ~c.const_leaves;
            return need_deps & ~have == 0 and have & ~need_deps == 0;
        }

        fn isCopy(c: *Self, cell: Cell, v: u32) Error!bool {
            if (c.holds(cell, id(v))) |ok| return ok;
            if (!c.entered(v)) return false;
            try c.need(c.block, cell.val, id(v));
            return true;
        }

        // ---- joins ----

        fn lookup(c: *const Self, e: Exit, loc: u32) ?Cell {
            if (loc < 64) {
                const bit = @as(u64, 1) << @intCast(loc);
                return if (e.mask & bit == 0) null else c.cells.items[e.cells + @popCount(e.mask & (bit - 1))];
            }
            for ([_][2]u32{ e.edge, e.body }) |range| {
                const list = c.finals.items[range[0]..range[1]];
                const k = std.sort.lowerBound(Slot, list, loc - SLOTS, struct {
                    fn order(want: u32, x: Slot) math.Order {
                        return math.order(want, x.loc);
                    }
                }.order);
                if (k < list.len and list[k].loc == loc - SLOTS) return list[k].cell;
            }
            return if (e.block == NONE) .junk else null;
        }

        fn settle(c: *Self) Error!void {
            for (c.returns.items) |r| {
                var m = r.regs & c.ever;
                while (m != 0) : (m &= m - 1) try c.need(r.block, @ctz(m), .{ .tag = .entry, .val = @ctz(m) });
            }
            const n = c.in.f.blocks.items.len;
            const first = try c.a.alloc(u32, n + 1);
            @memset(first, 0);
            for (c.exits.items) |e| first[e.target] += 1;
            var sum: u32 = 0;
            for (first) |*x| {
                sum += x.*;
                x.* = sum;
            }
            const into = try c.a.alloc(u32, sum);
            for (c.exits.items, 0..) |e, k| {
                first[e.target] -= 1;
                into[first[e.target]] = @intCast(k);
            }
            const reached = try c.a.alloc(u32, n);
            @memset(reached, NONE);
            const where = try c.a.alloc(u32, n);
            var work: List([2]u32) = .empty;
            // Values away from home are rare; blocks remember one location.
            var away: std.AutoHashMapUnmanaged([3]u32, void) = .empty;
            const size = c.ops.len;
            for (c.heads, 0..) |head, key| {
                if (head == NONE) continue;
                const want: Cell = if (key < size)
                    id(@intCast(key))
                else if (key < size + 64)
                    .{ .tag = .entry, .val = @intCast(key - size) }
                else if (key < size + 128)
                    .{ .tag = .entry_high, .val = @intCast(key - size - 64) }
                else
                    .{ .tag = .object, .val = @intCast(key - size - 128) };
                var k = head;
                while (k != NONE) : (k = c.needs.items[k].next) {
                    try work.append(c.a, .{ c.needs.items[k].block, c.needs.items[k].loc });
                }
                while (work.pop()) |item| {
                    const b, const loc = item;
                    if (reached[b] == key) {
                        if (where[b] == loc) continue;
                        if ((try away.getOrPut(c.a, .{ b, loc, @intCast(key) })).found_existing) continue;
                    } else {
                        reached[b] = @intCast(key);
                        where[b] = loc;
                    }
                    const blk = c.in.f.blocks.items[b];
                    // Blame the last reader; the location is where the walk failed.
                    c.pos = c.needs.items[head].pos;
                    c.first = c.needs.items[head].inst;
                    if (want.tag == .id and
                        c.ops[want.val] != .param and
                        want.val >= blk.inst_start and
                        want.val < blk.inst_end)
                    {
                        // Every edge into the block already proved its phis.
                        if (c.ops[want.val] == .phi and c.home(want.val) == loc) continue;
                        return c.fail(.value_lost_on_path, loc, want.val, .junk);
                    }
                    for (into[first[b]..first[b + 1]]) |e| {
                        const exit = c.exits.items[e];
                        if (want.tag == .object and loc >= FP and loc < FLAGS) {
                            const bit: u32 = @as(u32, 1) << @intCast(loc - FP);
                            const lost_bits = if (c.lhs[want.val] > 32)
                                (exit.upper256_lost & bit) != 0
                            else if (c.lhs[want.val] > 16)
                                (exit.upper_lost & bit) != 0
                            else
                                false;
                            if (lost_bits) {
                                return c.fail(.value_lost_on_path, loc, want.val, .junk);
                            }
                        }
                        const cell = c.lookup(exit, loc) orelse {
                            try work.append(c.a, .{ exit.block, loc });
                            continue;
                        };
                        if (c.holds(cell, want)) |ok| {
                            if (!ok) return c.fail(.value_lost_on_path, loc, want.val, cell);
                        } else try work.append(c.a, .{ exit.block, cell.val });
                    }
                }
            }
        }
    };
}
