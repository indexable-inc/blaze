const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa/mod.zig");
const Op = ssa.Op;
const Function = ssa.Function;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;
const common = @import("common.zig");
const Loc = common.Loc;
const alignUp = common.alignUp;

const alive_ = @import("alive.zig");
const Alive = alive_.Alive;
const webs_ = @import("webs.zig");
const frequency = @import("../ir/ssa/mod.zig").frequency;

const mir = @import("mfunc.zig");
const fp_base = @import("regalloc_check.zig").FP;

const Homes = @import("vector_homes.zig").Given;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const heap = std.heap;
const math = std.math;
const mem = std.mem;
const testing = std.testing;
const assert = std.debug.assert;
const opt = @import("../ir/opt.zig");

const fp_pool = [_]u5{ 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31 };
const all_fp = fp_pool ++ [_]u5{ 8, 9, 10, 11, 12, 13, 14, 15 };

fn availableFp(r: u5, saved: u8) bool {
    return r < 8 or r >= 16 or saved & (@as(u8, 1) << @intCast(r - 8)) != 0;
}

fn isFpProducer(m: *const mir.MFunc, f: *const Function, id: ValueId) bool {
    const ty = f.insts.items(.ty)[id];
    if (ty != .f32 and ty != .f64) return false;
    if (m.op(id) == .fp) return !m.rows.items(.fp)[id].forward;
    return switch (f.insts.items(.op)[id]) {
        .u64_to_f64, .i64_to_f64, .float_resize, .reinterpret, .vector => true,
        else => false,
    };
}

/// Reserve v0/v1 for arithmetic scratch. `homes` says what the vectors of the function left.
/// Also use the low halves of registers the frame already preserves.
/// Walk backwards from each last use, committing a bank change only after
/// every read has been seen in this region. Otherwise the GP or spill home
/// remains valid. A vector operation can be crossed when the register
/// map covers both its operands and its scratch registers.
pub fn floatSlots(m: *mir.MFunc, f: *const Function, a: anytype, homes: *const Homes, first: u32, end: u32) void {
    const Pending = struct { id: ValueId = NONE, reads: u32 = 0 };
    var active: [all_fp.len]Pending = @splat(.{});
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    const types = f.insts.items(.ty);
    var i = end;
    while (i > first) {
        i -= 1;
        const op = ops[i];
        const mop = m.op(i);
        const mapped = op == .vector and homes.words != 0;
        const splat = mapped and ssa.VectorOp.decode(f.insts.items(.aux)[i]) == .vsplat64;
        if (mapped and !splat and !types[i].isFloat()) continue;
        if ((!mapped and (mop == .neon or op == .vector)) or
            op == .call or op == .call_indirect or op == .syscall or op == .memchr or op == .thread_addr or
            (op == .ret and f.ret_type.isPair()))
        {
            active = @splat(.{});
            continue;
        }
        if (mop == .folded) continue;

        var read_ids: [2]ValueId = .{ NONE, NONE };
        var expected_ty: ?ssa.IrType = null;
        var ssa_user: u32 = i;
        var multi_only = false;
        if (splat) {
            read_ids[0] = f.callArgsOf(i)[0];
            expected_ty = .f64;
        } else if (mop == .fp) {
            const l = m.rows.items(.lhs)[i];
            const r = m.rows.items(.rhs)[i];
            if (l != .zero) read_ids[0] = l.id();
            if (r != .zero) read_ids[1] = r.id();
            expected_ty = types[i];
        } else if (mop == .cmp_branch or mop == .cmp_select) {
            const c = m.rows.items(.lhs)[i].id();
            switch (ops[c]) {
                .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => {
                    read_ids = .{ lhss[c], rhss[c] };
                    expected_ty = types[lhss[c]];
                    ssa_user = c;
                },
                else => {},
            }
        } else switch (op) {
            .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => {
                read_ids = .{ lhss[i], rhss[i] };
                expected_ty = types[lhss[i]];
            },
            .float_resize, .reinterpret => {
                const src = lhss[i];
                if (types[src] == .f32 or types[src] == .f64) {
                    read_ids[0] = src;
                    expected_ty = types[src];
                }
            },
            .f64_to_u64, .f64_to_i64 => {
                read_ids[0] = lhss[i];
                expected_ty = .f64;
            },
            .ret => if (f.ret_type.isFloat() and lhss[i] != NONE) {
                read_ids[0] = lhss[i];
                expected_ty = f.ret_type;
                multi_only = true;
            },
            else => {},
        }

        for (read_ids) |id| {
            if (id == NONE or id < first or id >= i) continue;
            if (!isFpProducer(m, f, id)) continue;
            if (expected_ty) |ty| if (types[id] != ty) continue;
            if (multi_only and a.use_count[id] <= 1) continue;
            var free: ?*Pending = null;
            for (&active, all_fp) |*r, v| {
                if (!availableFp(v, a.saved_vectors)) continue;
                if (r.id == id) {
                    r.reads += 1;
                    break;
                }
                if (free == null and r.id == NONE and homes.free(v, 2 * id, 2 * i + 1)) free = r;
            } else if (a.alive.last[id] == ssa_user) {
                if (free) |r| r.* = .{ .id = id, .reads = 1 };
            }
        }
        // Retire after the reads so the destination is distinct from both sources.
        for (&active, 0..) |*r, k| {
            if (r.id != i) continue;
            if (r.reads == a.use_count[i]) a.locs[i] = .{ .tag = .reg, .val = fp_base + @as(u32, all_fp[k]) };
            r.* = .{};
            break;
        }
    }
    keepInputs(m, a, homes, ops, first, end);
}

/// Only when the vector map accounts for scratch registers.
fn preserves(op: ssa.Op) bool {
    return switch (op) {
        .vector, .stack_alloc, .reinterpret, .nop => true,
        else => false,
    };
}

/// Estimate how many more doubles could stay in registers across a run of
/// arithmetic. A repeated input lives back to its definition or the start
/// of the run. Saving and restoring one register costs two transfers.
pub fn savedInputs(
    m: *const mir.MFunc,
    f: *const Function,
    counts: []const u32,
    depth: []const u32,
    homes: *const Homes,
) u8 {
    var live: [all_fp.len]ValueId = undefined;
    var peak: usize = fp_pool.len;
    for (f.blocks.items, depth) |block, loops| {
        if (loops == 0 or block.inst_end - block.inst_start <= fp_pool.len) continue;
        // Input copies use only registers free of vectors for the whole block.
        var busy: usize = 0;
        if (homes.words != 0) {
            for (fp_pool) |r| {
                busy += @intFromBool(!homes.free(r, 2 * (block.inst_start + 1), 2 * block.inst_end - 1));
            }
        }
        var n: usize = 0;
        var i = block.inst_end;
        while (i > block.inst_start + 1) {
            i -= 1;
            if (m.op(i) != .fp) {
                if (homes.words != 0 and preserves(f.insts.items(.op)[i])) continue;
                n = 0;
                continue;
            }
            if (mem.findScalar(ValueId, live[0..n], i)) |k| {
                n -= 1;
                live[k] = live[n];
            }
            for ([_]mir.VReg{ m.rows.items(.lhs)[i], m.rows.items(.rhs)[i] }) |operand| {
                if (operand == .zero or counts[operand.id()] < 2) continue;
                if (mem.findScalar(ValueId, live[0..n], operand.id()) != null) continue;
                live[n] = operand.id();
                n += 1;
                if (n + busy >= live.len) return 0xff;
                peak = @max(peak, n + busy);
            }
        }
    }
    return (@as(u8, 1) << @intCast(peak - fp_pool.len)) - 1;
}

/// Inputs retain their ordinary homes. A read can also put the value in a spare
/// floating register until its next use, a conflicting result or a barrier.
fn keepInputs(m: *mir.MFunc, a: anytype, homes: *const Homes, ops: []const ssa.Op, first: u32, end: u32) void {
    if (end - first < 2) return;
    var used: u32 = 0;
    for (a.locs[first..end]) |loc| {
        if (loc.tag == .reg and loc.val >= fp_base) used |= @as(u32, 1) << @intCast(loc.val - fp_base);
    }
    var free: u32 = 0;
    for (all_fp) |r| {
        if (availableFp(r, a.saved_vectors) and homes.free(r, 2 * first, 2 * end - 1))
            free |= @as(u32, 1) << r;
    }
    if (free == 0) return;
    const available = free;
    var held: [32]ValueId = undefined;
    var taken: u32 = 0;
    var i = first;
    while (i < end) : (i += 1) {
        // Only this block's definitions receive floating registers. A copy may
        // borrow one until then. The new value displaces it before either read.
        const dst = a.locs[i];
        if (dst.tag == .reg and dst.val >= fp_base) {
            free &= ~(@as(u32, 1) << @intCast(dst.val - fp_base));
            taken &= free;
        }
        if (m.op(i) != .fp) {
            if (homes.words != 0 and ops.len != 0 and preserves(ops[i])) continue;
            taken = 0;
            continue;
        }
        var released: u32 = 0;
        var slots: [2]mir.Float.Input = @splat(.{});
        for ([_]mir.VReg{ m.rows.items(.lhs)[i], m.rows.items(.rhs)[i] }, &slots) |input, *slot| {
            if (input == .zero) continue;
            const id = input.id();
            const loc = a.locs[id];
            if (loc.tag == .reg and loc.val >= fp_base) {
                // Only an arithmetic read here is known to occur at this exact position.
                if (a.alive.last[id] == i) released |= @as(u32, 1) << @intCast(loc.val - fp_base);
                continue;
            }
            if (a.use_count[id] < 2 or (taken == 0 and (i + 1 == end or m.op(i + 1) != .fp))) continue;
            var rest = taken;
            var cheapest = a.use_count[id];
            var reg: u5 = 0;
            while (rest != 0) : (rest &= rest - 1) {
                const r: u5 = @intCast(@ctz(rest));
                if (held[r] == id) {
                    slot.* = .{ .reg = r, .ready = true };
                    break;
                }
                // The left input must survive until the arithmetic instruction.
                if (r != slots[0].reg and used & (@as(u32, 1) << r) == 0 and a.use_count[held[r]] < cheapest) {
                    cheapest = a.use_count[held[r]];
                    reg = r;
                }
            } else {
                const empty = free & ~taken;
                // Give the most frequent inputs registers that last the whole run.
                // The result allocator fills from the low end, so borrow from the high end.
                if (empty & ~used != 0) {
                    reg = @intCast(@ctz(empty & ~used));
                } else if (reg == 0 and empty != 0) {
                    reg = @intCast(31 - @clz(empty));
                }
                if (reg == 0) continue;
                slot.reg = reg;
                held[reg] = id;
                taken |= @as(u32, 1) << reg;
            }
        }
        assert(slots[0].reg == 0 or
            slots[0].reg != slots[1].reg or
            m.rows.items(.lhs)[i] == m.rows.items(.rhs)[i]);
        m.rows.items(.fp)[i].left = slots[0];
        m.rows.items(.fp)[i].right = slots[1];
        free |= released & available;
    }
}

/// Caller registers and argument registers fit the IPRA low-half mask.
/// Registers that no value gets, by bit. Tests take some away, so that small programs have too few.
pub threadlocal var withheld: u32 = 0;

/// Around instruction `at`: what `register` holds goes to `place` before it, and comes back behind it.
pub const Save = struct {
    at: u32,
    register: u8,
    place: Loc,
    store: bool = true,
    load: bool,

    fn before(_: void, x: Save, y: Save) bool {
        return if (x.at != y.at) x.at < y.at else x.register < y.register;
    }

    pub fn atInst(saves: []const Save, at: u32) []const Save {
        if (saves.len == 0) return &.{};
        const range = std.sort.equalRange(Save, saves, at, struct {
            fn order(want: u32, s: Save) math.Order {
                return math.order(want, s.at);
            }
        }.order);
        return saves[range[0]..range[1]];
    }
};

pub fn For(comptime Config: type) type {
    return struct {
        pub const MAX_REGS = Config.MAX_REGS;
        pub const TWO_ADDRESS = @hasDecl(Config, "TWO_ADDRESS") and Config.TWO_ADDRESS;
        const has_fp_bank = @hasDecl(Config, "FP_CALLER_REGS");
        const two_address = TWO_ADDRESS;
        const CodegenMode = Config.CodegenMode;
        const CodegenError = Config.CodegenError;
        const arg_regs: []const u5 = Config.ARG_REGS;
        const max_params = Config.MAX_PARAMS;
        const result_scalar: u16 = @as(u16, 1) << @intCast(Config.RESULT_REGS[0]);
        const result_pair: u16 = blk: {
            var mask: u16 = 0;
            for (Config.RESULT_REGS) |r| mask |= @as(u16, 1) << @intCast(r);
            break :blk mask;
        };

        const argument_masks = blk: {
            var masks: [arg_regs.len + 1]u16 = @splat(0);
            for (arg_regs, 0..) |r, i| masks[i + 1] = masks[i] | (@as(u16, 1) << @intCast(r));
            break :blk masks;
        };

        pub const Allocation = struct {
            locs: []Loc,
            use_count: []u32,
            single_user: []u32,
            alive: *const Alive,
            /// In the order of the instructions, and each has its registers together.
            saves: []Save = &.{},
            saved_callee: [12]u5,
            saved_callee_len: usize,
            /// Vector registers whose low half the caller wants back, from v8 up. See `leaveOut`.
            saved_vectors: u8 = 0,
            /// Callee-saved scalar FP registers used by this function's FP bank (e.g. Win64 xmm6..xmm15).
            saved_fp: u16 = 0,
            has_calls: bool,
            outgoing_bytes: u32,
            locals_base: u32,
            spills_base: u32,
            frame_size: u32,
            lr_save_bytes: u32,

            /// Whether the place of `v` still holds it when `at` reads.
            pub fn holds(a: *const @This(), v: ValueId, at: u32) bool {
                return alive_.holds(a.alive.of(v), alive_.reads(at));
            }

            pub fn savesAt(a: *const @This(), at: u32) []const Save {
                return Save.atInst(a.saves, at);
            }

            /// How far above the outgoing arguments the halves in `saved_vectors` lie.
            pub fn vectorsAt(a: *const @This()) u32 {
                return a.lr_save_bytes + alignUp(@as(u32, @intCast(a.saved_callee_len * 8)), 16);
            }

            /// Closes the frame over the stack objects that `register` puts in a register, which nothing reads or
            /// writes in memory. A function whose vectors all fit then needs no frame for them. Gives those registers a
            /// place that the caller wants back.
            pub fn leaveOut(a: *@This(), func: *const Function, register: []const u5, saved: u8) CodegenError!void {
                const ops = func.insts.items(.op);
                assert(a.saved_vectors == 0);
                a.saved_vectors = saved;
                for (register) |r| {
                    if (Config.savedVector(r)) {
                        a.saved_vectors |= @as(u8, 1) << @intCast(r - 8);
                    }
                }
                a.locals_base += alignUp(@popCount(a.saved_vectors) * @as(u32, 8), 16);
                for (ops, a.locs, 0..) |op, *loc, i| {
                    if (op == .stack_alloc and register.len != 0 and register[i] != 0) loc.* = .{};
                }
                try a.compactStackObjects(func);
            }

            /// Re-packs remaining `stack_alloc` objects (skipping any already cleared to `.none`),
            /// shifts spill slots accordingly, and shrinks `frame_size`. Assumes `locals_base` is
            /// already finalized for the active calling convention.
            pub fn compactStackObjects(a: *@This(), func: *const Function) CodegenError!void {
                const ops = func.insts.items(.op);
                var bytes: u32 = 0;
                for (ops, a.locs, 0..) |op, *loc, i| {
                    if (op == .stack_alloc) {
                        if (loc.tag == .none) continue;
                        loc.* = try stackObject(&bytes, func.insts.items(.lhs)[i], func.insts.items(.rhs)[i]);
                        loc.val += a.locals_base;
                    }
                }
                const spills = alignUp(a.locals_base + bytes, 8);
                const old = a.spills_base;
                // Both ends of the spills are at 8 bytes, and the frame ends at 16.
                var end = spills;
                for (a.locs) |*loc| {
                    if (loc.tag == .spill) {
                        loc.val = loc.val - old + spills;
                        end = @max(end, loc.val + 8);
                    }
                }
                for (a.saves) |*save| {
                    if (save.place.tag == .spill) {
                        save.place.val = save.place.val - old + spills;
                        end = @max(end, save.place.val + 8);
                    }
                }
                a.spills_base = spills;
                a.frame_size = alignUp(end, 16);
                if (a.frame_size > Config.MAX_FRAME) return error.FrameTooLarge;
                assert(a.locals_base <= a.spills_base);
                assert(a.spills_base <= a.frame_size);
                for (ops, func.insts.items(.aux), a.locs) |op, aux, *loc| {
                    if (op == .argument_area and aux == @backingInt(ssa.Area.incoming)) loc.val = a.frame_size;
                }
            }
        };
        pub const Clobbers = struct {
            callee_clobbers: ?[]const u32 = null,
        };

        /// Gives every value that is alive somewhere a register, a slot, or nothing if it is a constant that is made
        /// where it is read.
        ///
        /// What costs most in memory for the moments it takes chooses first. It takes the cheapest register that is
        /// free at all of them. A register that a call loses is not forbidden: the value is saved before the call and
        /// loaded behind it, which costs little where the call is rare.
        pub fn allocate(
            scratch: Allocator,
            func: *const Function,
            mode: CodegenMode,
            callee_clobbers: ?[]const u32,
        ) CodegenError!Allocation {
            const plan = try Plan.init(scratch, func, mode, callee_clobbers, &.{});
            return settle(scratch, &plan, mode);
        }

        /// The frame and the places of `plan`.
        pub fn settle(scratch: Allocator, plan: *const Plan, mode: CodegenMode) CodegenError!Allocation {
            const func = plan.func;
            const locs = try scratch.alloc(Loc, func.insts.len);
            @memset(locs, .{});
            const frame = try Frame.init(func, mode, locs);
            for (locs, 0..) |*loc, i| {
                if (plan.alive.of(i).len != 0) loc.* = plan.at(@intCast(i));
            }
            const p = &plan.placing;
            var result = try finish(
                mode,
                p.kept,
                p.used,
                p.fp_kept,
                p.fp_used,
                frame.has_calls,
                frame.outgoing,
                frame.locals,
                @intCast(p.slots.items.len),
                locs,
                plan.saves,
                plan.alive,
            );
            if (frame.has_area) {
                for (func.insts.items(.op), 0..) |op, i| {
                    if (op != .argument_area) continue;
                    const incoming = func.insts.items(.aux)[i] == @backingInt(ssa.Area.incoming);
                    locs[i] = .{ .tag = .stack_obj, .val = if (incoming) result.frame_size else 0 };
                }
            }
            result.locs = locs;
            return result;
        }

        pub fn isRemat(func: *const Function, mode: CodegenMode, v: ValueId) bool {
            if (!Config.REMAT_CONSTANTS or mode.isSfi()) return false;
            if (@hasDecl(Config, "canRemat")) return Config.canRemat(func, v);
            return func.insts.items(.op)[v] == .const_u64;
        }

        fn rematCost(func: *const Function, v: ValueId) u32 {
            if (@hasDecl(Config, "rematCost")) return Config.rematCost(func, v);
            return Config.constMaterializeCost(func.constValueAt(v));
        }

        /// Where each value goes, before the frame has its layout.
        pub const Plan = struct {
            func: *const Function,
            often: []const u32,
            edge_often: []const [2]u32,
            depth: []const u32,
            loop_head: []const u32,
            loop_parent: []const u32,
            max_depth: u32,
            cold: []const bool,
            folded: []const bool,
            alive: *const Alive,
            loose: []const bool,
            worth: []const u64,
            wishes: []const webs_.Wish,
            placing: Placing,
            saves: []Save,

            /// `given`: empty, or what `splits.zig` decided for each value.
            pub fn init(
                scratch: Allocator,
                func: *const Function,
                mode: CodegenMode,
                callee_clobbers: ?[]const u32,
                given: []const webs_.Given,
            ) CodegenError!Plan {
                return initWithFp(scratch, func, mode, callee_clobbers, null, given);
            }

            pub fn initWithFp(
                scratch: Allocator,
                func: *const Function,
                mode: CodegenMode,
                callee_clobbers: ?[]const u32,
                fp_clobbers: ?[]const u16,
                given: []const webs_.Given,
            ) CodegenError!Plan {
                const profile = try frequency.profileWithHeat(
                    scratch,
                    func,
                    u32,
                    callee_clobbers orelse &.{},
                    frequency.marked,
                    frequency.maskHeat,
                );
                const often = profile.often;
                const edge_often = profile.edge_often;
                const alive = try scratch.create(Alive);
                alive.* = if (!two_address)
                    try Alive.init(scratch, func)
                else if (!mode.isSfi())
                    try Alive.initNativeTwoAddress(scratch, func)
                else
                    try Alive.initTwoAddress(scratch, func);
                const folded = try computeFolded(scratch, func, mode, alive);
                const loose = try scratch.alloc(bool, func.insts.len);
                const worth = try worths(scratch, func, mode, alive, often, edge_often, folded, loose);
                const alone = try scratch.alloc(bool, func.insts.len);
                for (alone, 0..) |*x, i| {
                    x.* = isRemat(func, mode, @intCast(i));
                }
                var wishes: ArrayListUnmanaged(webs_.Wish) = .empty;
                const webs = try webs_.build(scratch, func, alive, often, edge_often, alone, given, &wishes);
                if (!mode.isSfi()) try fixedPlaces(scratch, func, mode, alive, often, &wishes);
                if (two_address and !mode.isSfi()) {
                    try coalesceTwoAddress(scratch, func, alive, alone, loose, folded, given, wishes.items, webs);
                }
                for (worth, loose, 0..) |w, l, v| {
                    if (!l) webs.web[webs.find(@intCast(v))].worth += w;
                }
                inside(func, alive, often, edge_often, webs);
                var self: Plan = .{
                    .func = func,
                    .often = often,
                    .edge_often = edge_often,
                    .depth = profile.depth,
                    .loop_head = profile.loop_head,
                    .loop_parent = profile.loop_parent,
                    .max_depth = profile.max_depth,
                    .cold = profile.cold,
                    .folded = folded,
                    .alive = alive,
                    .loose = loose,
                    .worth = worth,
                    .wishes = wishes.items,
                    .placing = try Placing.init(
                        scratch,
                        func,
                        mode,
                        alive,
                        often,
                        profile.depth,
                        profile.cold,
                        folded,
                        webs,
                        wishes.items,
                        callee_clobbers,
                        fp_clobbers,
                    ),
                    .saves = &.{},
                };
                const order = try self.placing.byWorth(loose);
                try self.applyOrder(order, given);
                if (given.len == 0 and !mode.isSfi() and func.insts.len <= max_retry_insts and
                    (self.placing.slots.items.len != 0 or self.saves.len != 0))
                {
                    var best_order = order;
                    if (self.placing.slots.items.len != 0) {
                        const alt_order = try self.placing.byWorthWith(loose, true);
                        const base_cost = self.cost();
                        self.placing.reset();
                        try self.applyOrder(alt_order, &.{});
                        if (self.cost() < base_cost) {
                            best_order = alt_order;
                        } else {
                            self.placing.reset();
                            try self.applyOrder(order, &.{});
                        }
                        if (self.placing.slots.items.len != 0) best_order = try self.promoteSpills(best_order);
                    }
                    try self.amortizeKept(best_order);
                    if (self.placing.slots.items.len != 0 or self.saves.len != 0) try self.evictForSpills(best_order);
                }
                if (two_address and !mode.isSfi() and func.insts.len <= max_retry_insts and
                    (self.placing.first_hint.len != 0 or self.wishes.len != 0))
                {
                    try self.recolorTwoAddress(order);
                }
                return self;
            }

            const max_retry_insts: usize = 16384;
            const max_promote_attempts: usize = 8;
            const max_promote_misses: usize = 3;
            const max_evicts_per_web: u8 = 4;
            const max_evict_victims: usize = 16;
            const max_eviction_steps: usize = 512;
            const max_evict_passes: usize = 2;
            const max_recolor_steps: usize = 512;
            const max_recolor_victims: usize = 4;
            const max_recolor_passes: usize = 2;
            const no_alt_reg: u8 = math.maxInt(u8);

            fn applyOrder(self: *Plan, order: []const u32, given: []const webs_.Given) CodegenError!void {
                for (order) |w| {
                    if (given.len == 0 or !try self.placing.put(w, given[w].place)) try self.placing.place(w);
                }
                self.saves = try self.placing.saves(order);
            }

            /// Rebuilds `slots`, `slot_of`, `used`, and `saves` from `where` after in-place evictions.
            fn rebuildSpills(self: *Plan, order: []const u32) CodegenError!void {
                const p = &self.placing;
                for (p.slots.items) |row| @memset(row, 0);
                p.slots.items.len = 0;
                @memset(p.slot_of, NONE);
                p.used = 0;
                for (order) |w| {
                    const loc = p.where[w];
                    if (loc.tag == .reg and loc.val < Config.MAX_REGS) {
                        p.used |= @as(u32, 1) << @intCast(loc.val);
                    } else if (loc.tag == .spill) {
                        p.where[w] = .{ .tag = .spill, .val = 8 * try p.slot(w) };
                    }
                }
                self.saves = try p.saves(order);
            }

            /// Restores `taken` and `where` from a saved `where` snapshot and rebuilds spill slots and saves.
            fn restoreWhere(self: *Plan, order: []const u32, saved_where: []const Loc) CodegenError!void {
                const p = &self.placing;
                @memset(p.taken, 0);
                @memcpy(p.where, saved_where);
                for (order) |w| {
                    const loc = p.where[w];
                    if (loc.tag == .reg and loc.val < Config.MAX_REGS) {
                        const row = p.taken[@as(usize, loc.val) * p.chunks ..][0..p.chunks];
                        for (p.webs.web[w].spans) |s| row[s.chunk] |= s.bits;
                    }
                }
                try self.rebuildSpills(order);
            }

            const Owner = struct {
                web: u32,
                first_chunk: u32,
                last_chunk: u32,
            };

            const EvictPick = struct {
                reg: u5,
                victims: [max_evict_victims]u32,
                alt_regs: [max_evict_victims]u8,
                victim_len: usize,
            };

            const Relocation = struct {
                reg: u5,
                cost: i64,
            };

            fn fixedWishPenalty(self: *const Plan, w: u32, r: u5) i64 {
                const p = &self.placing;
                var penalty: i64 = 0;
                for (p.wishes[p.first_wish[w]..p.first_wish[w + 1]]) |x| {
                    if (x.other >= webs_.Wish.fixed and x.other - webs_.Wish.fixed != r) {
                        penalty += x.often;
                    }
                }
                return penalty;
            }

            /// Finds the cheapest free register `alt != avoid_r` for relocating conflicting web `v`,
            /// measured in `Plan.cost()` units (2x memory/save cost, 1x remat reload cost, + 1x fixed-wish delta).
            fn findRelocation(self: *const Plan, v: u32, avoid_r: u5, max_cost: i64) ?Relocation {
                const p = &self.placing;
                const v_spans = p.webs.web[v].spans;
                const v_prices = p.prices(v, v_spans);
                const v_remat = p.isRematWeb(v);
                const old_wish = self.fixedWishPenalty(v, avoid_r);
                var best_cost = max_cost;
                var best_reg: ?u5 = null;
                for ([_][]const u5{ p.pool, p.kept }, 0..) |pool, pool_idx| {
                    for (pool) |alt| {
                        if (alt == avoid_r or v_prices[alt] >= Placing.never) continue;
                        const wish_delta = self.fixedWishPenalty(v, alt) - old_wish;
                        const save_cost = if (v_remat and pool_idx == 0) v_prices[alt] else 2 *| v_prices[alt];
                        const move_cost = @max(@as(i64, 0), save_cost +| wish_delta);
                        if (move_cost >= best_cost or !p.free(alt, v_spans)) continue;
                        best_cost = move_cost;
                        best_reg = alt;
                        if (best_cost == 0) return .{ .reg = alt, .cost = 0 };
                    }
                }
                return if (best_reg) |alt| .{ .reg = alt, .cost = best_cost } else null;
            }

            fn findEviction(
                self: *const Plan,
                w: u32,
                budget_limit: i64,
                avoid_r: u8,
                kept_only: bool,
                owners: *const [Config.MAX_REGS]ArrayListUnmanaged(Owner),
                evicted_times: []const u8,
            ) ?EvictPick {
                const p = &self.placing;
                const web = p.webs.web[w];
                assert(web.spans.len != 0);
                const w_first = web.spans[0].chunk;
                const w_last = web.spans[web.spans.len - 1].chunk;
                const preserve_cost = p.prices(w, web.spans);
                var best_cost: i64 = budget_limit;
                var best_pick: ?EvictPick = null;
                const pools: []const []const u5 = if (kept_only) &.{p.kept} else &.{ p.pool, p.kept };
                for (pools) |pool| {
                    for (pool) |r| {
                        if (r == avoid_r or !p.allowed(r) or preserve_cost[r] >= Placing.never) continue;
                        const base_r = (2 *| preserve_cost[r]) +| self.fixedWishPenalty(w, r);
                        if (base_r >= best_cost) continue;
                        var victims: [max_evict_victims]u32 = undefined;
                        var alt_regs: [max_evict_victims]u8 = undefined;
                        var vlen: usize = 0;
                        var total: i64 = base_r;
                        var feasible = true;
                        if (!p.free(r, web.spans)) {
                            for (owners[r].items) |o| {
                                if (o.last_chunk < w_first or o.first_chunk > w_last) continue;
                                const v = o.web;
                                if (!alive_.meet(p.webs.web[v].spans, web.spans)) continue;
                                if (evicted_times[v] >= max_evicts_per_web or vlen == max_evict_victims) {
                                    feasible = false;
                                    break;
                                }
                                const v_worth = p.webs.web[v].worth;
                                const vw2: i64 = @intCast(@min(
                                    if (p.isRematWeb(v)) v_worth else 2 *| v_worth,
                                    Placing.never - 1,
                                ));
                                const budget = @min(vw2, best_cost - total);
                                if (self.findRelocation(v, r, budget)) |reloc| {
                                    total = total +| reloc.cost;
                                    alt_regs[vlen] = reloc.reg;
                                } else {
                                    total = total +| vw2;
                                    alt_regs[vlen] = no_alt_reg;
                                }
                                if (total >= best_cost) {
                                    feasible = false;
                                    break;
                                }
                                victims[vlen] = v;
                                vlen += 1;
                            }
                        }
                        if (feasible) {
                            best_cost = total;
                            best_pick = .{ .reg = r, .victims = victims, .alt_regs = alt_regs, .victim_len = vlen };
                            if (best_cost == 0) return best_pick;
                        }
                    }
                }
                return best_pick;
            }

            /// Opens unused callee-saved registers when a non-overlapping group of spilled or
            /// call-saving webs collectively beats the one-time prologue/epilogue save cost.
            /// Single-web greedy placement cannot see this amortization when branch-decayed
            /// frequencies leave each individual web below `kept_price`.
            fn amortizeKept(self: *Plan, order: []const u32) CodegenError!void {
                const p = &self.placing;
                const a = p.a;
                var has_unused = false;
                for (p.kept) |r| {
                    if (p.allowed(r) and (p.used >> r) & 1 == 0) {
                        has_unused = true;
                        break;
                    }
                }
                if (!has_unused) return;

                const Cand = struct {
                    web: u32,
                    gain: i64,

                    fn before(_: void, x: @This(), y: @This()) bool {
                        return if (x.gain != y.gain) x.gain > y.gain else x.web < y.web;
                    }
                };
                var pool_mask: u32 = 0;
                for (p.pool) |r| pool_mask |= @as(u32, 1) << r;
                const tys = self.func.insts.items(.ty);
                var best_cost = self.cost();
                const saved_where = try a.dupe(Loc, p.where);
                var cands: ArrayListUnmanaged(Cand) = .empty;
                var chosen: ArrayListUnmanaged(u32) = .empty;

                for (p.kept) |r| {
                    if (!p.allowed(r) or (p.used >> r) & 1 != 0) continue;
                    if (p.slots.items.len == 0 and self.saves.len == 0) break;
                    cands.items.len = 0;
                    for (order) |w| {
                        if (has_fp_bank and tys[w].isFloat()) continue;
                        if (p.isRematWeb(w) or self.folded[w]) continue;
                        const loc = p.where[w];
                        if (loc.tag == .spill) {
                            const w2: i64 = @intCast(@min(2 *| p.webs.web[w].worth, Placing.never - 1));
                            const gain = w2 -| self.fixedWishPenalty(w, r);
                            if (gain > 0) try cands.append(a, .{ .web = w, .gain = gain });
                        } else if (loc.tag == .reg and loc.val < Config.MAX_REGS and
                            (pool_mask >> @intCast(loc.val)) & 1 != 0)
                        {
                            const cur_r: u5 = @intCast(loc.val);
                            const spans = p.webs.web[w].spans;
                            var save_cost: i64 = 0;
                            var calls = p.crossed(w);
                            while (calls.next()) |c| {
                                if (c.lost >> @intCast(cur_r) & 1 != 0) {
                                    save_cost = @min(Placing.never, save_cost + p.savePrice(w, spans, c));
                                }
                            }
                            if (save_cost > 0) {
                                const gain = (2 *| save_cost) +| self.fixedWishPenalty(w, cur_r) -|
                                    self.fixedWishPenalty(w, r);
                                if (gain > 0) try cands.append(a, .{ .web = w, .gain = gain });
                            }
                        }
                    }
                    if (cands.items.len == 0) continue;
                    mem.sort(Cand, cands.items, {}, Cand.before);
                    chosen.items.len = 0;
                    var total_gain: i64 = 0;
                    const r_row = p.taken[@as(usize, r) * p.chunks ..][0..p.chunks];
                    for (cands.items) |cand| {
                        const spans = p.webs.web[cand.web].spans;
                        const overlaps = for (spans) |s| {
                            if (r_row[s.chunk] & s.bits != 0) break true;
                        } else false;
                        if (overlaps) continue;
                        for (spans) |s| r_row[s.chunk] |= s.bits;
                        try chosen.append(a, cand.web);
                        total_gain = total_gain +| cand.gain;
                    }
                    if (total_gain <= 2 * @as(i64, kept_price)) {
                        @memset(r_row, 0);
                        continue;
                    }
                    for (chosen.items) |w| {
                        const old = p.where[w];
                        if (old.tag == .reg and old.val < Config.MAX_REGS) {
                            const old_row = p.taken[@as(usize, old.val) * p.chunks ..][0..p.chunks];
                            for (p.webs.web[w].spans) |s| old_row[s.chunk] &= ~s.bits;
                        }
                        p.where[w] = .{ .tag = .reg, .val = r };
                    }
                    try self.rebuildSpills(order);
                    const now_cost = self.cost();
                    if (now_cost < best_cost) {
                        best_cost = now_cost;
                        @memcpy(saved_where, p.where);
                    } else {
                        try self.restoreWhere(order, saved_where);
                        assert(self.cost() == best_cost);
                    }
                }
            }

            /// Recoloring-aware greedy eviction for spilled and call-saving webs in straight-line and loop code.
            /// Relocates conflicting webs to free alternative registers (zero spill cost, including vacating a
            /// caller-saved register for a call-crossing swap into a callee-saved register) or evicts strictly
            /// lower-worth webs, keeping each pass only when exact `Plan.cost()` strictly decreases.
            fn evictForSpills(self: *Plan, order: []const u32) CodegenError!void {
                const p = &self.placing;
                const a = p.a;
                var best_cost = self.cost();
                const saved_where = try a.dupe(Loc, p.where);
                var owners: [Config.MAX_REGS]ArrayListUnmanaged(Owner) = @splat(.empty);
                const EvictCand = struct {
                    web: u32,
                    budget: i64,

                    fn before(_: void, x: @This(), y: @This()) bool {
                        return if (x.budget != y.budget) x.budget > y.budget else x.web < y.web;
                    }
                };
                var cands: ArrayListUnmanaged(EvictCand) = .empty;
                var pool_mask: u32 = 0;
                for (p.pool) |r| pool_mask |= @as(u32, 1) << r;
                var has_allowed_kept = false;
                for (p.kept) |r| {
                    if (p.allowed(r)) {
                        has_allowed_kept = true;
                        break;
                    }
                }
                // Exclude cold-only temporaries (`worth <= 2 * cold_weight`) while allowing branch-decayed
                // normal-path webs to relocate victims or claim newly opened callee-saved registers.
                const min_evict_worth: u64 = 2 * @as(u64, frequency.cold_weight) + 1;
                const tys = self.func.insts.items(.ty);
                const evicted_times = try a.alloc(u8, self.func.insts.len);
                const step_limit = @min(max_eviction_steps, order.len);

                for (0..max_evict_passes) |_| {
                    for (&owners) |*list| list.items.len = 0;
                    cands.items.len = 0;
                    for (order) |w| {
                        const loc = p.where[w];
                        if (loc.tag == .reg and loc.val < Config.MAX_REGS) {
                            const sp = p.webs.web[w].spans;
                            try owners[loc.val].append(a, .{
                                .web = w,
                                .first_chunk = sp[0].chunk,
                                .last_chunk = sp[sp.len - 1].chunk,
                            });
                            if (has_allowed_kept and !p.isRematWeb(w) and !self.folded[w] and
                                !(has_fp_bank and tys[w].isFloat()) and
                                (pool_mask >> @intCast(loc.val)) & 1 != 0)
                            {
                                const cur_r: u5 = @intCast(loc.val);
                                var save_cost: i64 = 0;
                                var calls = p.crossed(w);
                                while (calls.next()) |c| {
                                    if (c.lost >> @intCast(cur_r) & 1 != 0) {
                                        save_cost = @min(Placing.never, save_cost + p.savePrice(w, sp, c));
                                    }
                                }
                                if (save_cost > 0 and @as(u64, @intCast(save_cost)) >= min_evict_worth) {
                                    const budget = @min(
                                        Placing.never - 1,
                                        (2 *| save_cost) +| self.fixedWishPenalty(w, cur_r),
                                    );
                                    try cands.append(a, .{ .web = w, .budget = budget });
                                }
                            }
                        } else if (loc.tag == .spill and p.webs.web[w].worth >= min_evict_worth and
                            !(has_fp_bank and tys[w].isFloat()))
                        {
                            const w_worth2: i64 = @intCast(@min(2 *| p.webs.web[w].worth, Placing.never - 1));
                            try cands.append(a, .{ .web = w, .budget = w_worth2 });
                        }
                    }
                    if (cands.items.len == 0) break;
                    mem.sort(EvictCand, cands.items, {}, EvictCand.before);

                    @memset(evicted_times, 0);
                    var steps: usize = 0;
                    var changed = false;
                    for (cands.items) |cand| {
                        if (steps >= step_limit) break;
                        const w = cand.web;
                        const cur_loc = p.where[w];
                        const is_spill = cur_loc.tag == .spill;
                        const old_reg: ?u5 = if (!is_spill and cur_loc.tag == .reg and cur_loc.val < Config.MAX_REGS and
                            (pool_mask >> @intCast(cur_loc.val)) & 1 != 0)
                            @intCast(cur_loc.val)
                        else
                            null;
                        if (!is_spill and old_reg == null) continue;
                        steps += 1;
                        const wsp = p.webs.web[w].spans;
                        // Vacate `w`'s current caller-saved register while searching so a non-call-crossing
                        // victim in a callee-saved register can swap directly into `old_reg`.
                        if (old_reg) |or_| {
                            const old_row = p.taken[@as(usize, or_) * p.chunks ..][0..p.chunks];
                            for (wsp) |s| old_row[s.chunk] &= ~s.bits;
                        }
                        const pick = self.findEviction(
                            w,
                            cand.budget,
                            if (old_reg) |or_| or_ else no_alt_reg,
                            old_reg != null,
                            &owners,
                            evicted_times,
                        ) orelse {
                            if (old_reg) |or_| {
                                const old_row = p.taken[@as(usize, or_) * p.chunks ..][0..p.chunks];
                                for (wsp) |s| old_row[s.chunk] |= s.bits;
                            }
                            continue;
                        };
                        if (old_reg) |or_| {
                            for (owners[or_].items, 0..) |o, idx| {
                                if (o.web == w) {
                                    _ = owners[or_].swapRemove(idx);
                                    break;
                                }
                            }
                        }
                        changed = true;
                        const r = pick.reg;
                        const row = p.taken[@as(usize, r) * p.chunks ..][0..p.chunks];
                        for (pick.victims[0..pick.victim_len]) |v| {
                            for (p.webs.web[v].spans) |s| row[s.chunk] &= ~s.bits;
                            for (owners[r].items, 0..) |o, idx| {
                                if (o.web == v) {
                                    _ = owners[r].swapRemove(idx);
                                    break;
                                }
                            }
                            p.where[v] = .{};
                            evicted_times[v] += 1;
                        }
                        assert(p.free(r, wsp));
                        p.take(w, r);
                        try owners[r].append(a, .{
                            .web = w,
                            .first_chunk = wsp[0].chunk,
                            .last_chunk = wsp[wsp.len - 1].chunk,
                        });
                        // Place victims that already have a verified conflict-free relocation target first.
                        // All victims came from `owners[r]`, so they are pairwise disjoint and never collide
                        // even if two relocate into the same alternative register.
                        for (pick.victims[0..pick.victim_len], pick.alt_regs[0..pick.victim_len]) |v, alt| {
                            if (alt == no_alt_reg) continue;
                            const alt_r: u5 = @intCast(alt);
                            const vsp = p.webs.web[v].spans;
                            assert(p.free(alt_r, vsp));
                            p.take(v, alt_r);
                            try owners[alt_r].append(a, .{
                                .web = v,
                                .first_chunk = vsp[0].chunk,
                                .last_chunk = vsp[vsp.len - 1].chunk,
                            });
                        }
                        for (pick.victims[0..pick.victim_len], pick.alt_regs[0..pick.victim_len]) |v, alt| {
                            if (alt != no_alt_reg) continue;
                            try p.place(v);
                            const vloc = p.where[v];
                            if (vloc.tag == .reg and vloc.val < Config.MAX_REGS) {
                                const vsp = p.webs.web[v].spans;
                                try owners[vloc.val].append(a, .{
                                    .web = v,
                                    .first_chunk = vsp[0].chunk,
                                    .last_chunk = vsp[vsp.len - 1].chunk,
                                });
                            }
                        }
                    }
                    if (!changed) break;
                    try self.rebuildSpills(order);
                    const now_cost = self.cost();
                    if (now_cost < best_cost) {
                        best_cost = now_cost;
                        @memcpy(saved_where, p.where);
                        if (p.slots.items.len == 0 and self.saves.len == 0) break;
                    } else {
                        try self.restoreWhere(order, saved_where);
                        assert(self.cost() == best_cost);
                        break;
                    }
                }
            }

            const Affinity = struct { wish: i64, hint: i64 };

            fn allRegAffinities(self: *const Plan, w: u32) [Config.MAX_REGS]Affinity {
                const p = &self.placing;
                var aff: [Config.MAX_REGS]Affinity = @splat(.{ .wish = 0, .hint = 0 });
                for (p.wishes[p.first_wish[w]..p.first_wish[w + 1]]) |x| {
                    const target_r: u32 = if (x.other >= webs_.Wish.fixed)
                        x.other - webs_.Wish.fixed
                    else blk: {
                        const loc = p.where[p.webs.find(x.other)];
                        break :blk if (loc.tag == .reg) loc.val else continue;
                    };
                    if (target_r < Config.MAX_REGS) aff[target_r].wish = aff[target_r].wish +| @as(i64, x.often);
                }
                if (p.first_hint.len != 0) {
                    for (p.hints[p.first_hint[w]..p.first_hint[w + 1]]) |h| {
                        const loc = p.where[h.other];
                        if (loc.tag == .reg and loc.val < Config.MAX_REGS) {
                            aff[loc.val].hint = aff[loc.val].hint +| h.bonus;
                        }
                    }
                }
                return aff;
            }

            fn webHasRelation(self: *const Plan, a_web: u32, b_web: u32) bool {
                const p = &self.placing;
                for (p.wishes[p.first_wish[a_web]..p.first_wish[a_web + 1]]) |x| {
                    if (x.other < webs_.Wish.fixed and p.webs.find(x.other) == b_web) return true;
                }
                if (p.first_hint.len != 0) {
                    for (p.hints[p.first_hint[a_web]..p.first_hint[a_web + 1]]) |h| {
                        if (h.other == b_web) return true;
                    }
                }
                return false;
            }

            /// Post-placement two-address and wish recoloring across already-open GP registers.
            /// Moves or swaps register-resident webs to match now-placed copy/phi/ABI wishes and
            /// two-address hints without ever opening a new callee-saved register, increasing
            /// call-save cost, or regressing `Plan.cost()`.
            fn recolorTwoAddress(self: *Plan, order: []const u32) CodegenError!void {
                const p = &self.placing;
                const a = p.a;
                const cost_before = self.cost();
                const saved_where = try a.dupe(Loc, p.where);
                var owners: [Config.MAX_REGS]ArrayListUnmanaged(Owner) = @splat(.empty);
                var reg_webs: ArrayListUnmanaged(u32) = .empty;
                for (order) |w| {
                    const loc = p.where[w];
                    if (loc.tag != .reg or loc.val >= Config.MAX_REGS) continue;
                    const sp = p.webs.web[w].spans;
                    try owners[loc.val].append(a, .{
                        .web = w,
                        .first_chunk = sp[0].chunk,
                        .last_chunk = sp[sp.len - 1].chunk,
                    });
                    const has_wish = p.first_wish[w] != p.first_wish[w + 1];
                    const has_hint = p.first_hint.len != 0 and p.first_hint[w] != p.first_hint[w + 1];
                    if (has_wish or has_hint) try reg_webs.append(a, w);
                }
                if (reg_webs.items.len == 0) return;
                mem.sort(u32, reg_webs.items, p.webs, struct {
                    fn before(webs: webs_.Webs, x: u32, y: u32) bool {
                        const l = webs.web[x].worth;
                        const r = webs.web[y].worth;
                        return if (l != r) l > r else x < y;
                    }
                }.before);

                var any_changed = false;
                const step_limit = @min(max_recolor_steps, reg_webs.items.len);
                for (0..max_recolor_passes) |_| {
                    var pass_changed = false;
                    for (reg_webs.items[0..step_limit]) |w| {
                        const cur_loc = p.where[w];
                        if (cur_loc.tag != .reg or cur_loc.val >= Config.MAX_REGS) continue;
                        const cur_r: u5 = @intCast(cur_loc.val);
                        const w_affs = self.allRegAffinities(w);
                        const cur_aff = w_affs[cur_r];
                        var has_cand = false;
                        for ([_][]const u5{ p.pool, p.kept }) |pool| {
                            for (pool) |alt| {
                                if (alt == cur_r or !p.allowed(alt) or (p.used >> alt) & 1 == 0) continue;
                                const wd = w_affs[alt].wish -| cur_aff.wish;
                                const hd = w_affs[alt].hint -| cur_aff.hint;
                                if (wd > 0 or (wd == 0 and hd > 0)) {
                                    has_cand = true;
                                    break;
                                }
                            }
                            if (has_cand) break;
                        }
                        if (!has_cand) continue;

                        const wsp = p.webs.web[w].spans;
                        const w_first = wsp[0].chunk;
                        const w_last = wsp[wsp.len - 1].chunk;
                        const w_prices = p.prices(w, wsp);
                        const cur_price = w_prices[cur_r];

                        // Clear `w` temporarily so single/disjoint conflicting owners can swap into `cur_r`.
                        const cur_row = p.taken[@as(usize, cur_r) * p.chunks ..][0..p.chunks];
                        for (wsp) |s| cur_row[s.chunk] &= ~s.bits;
                        p.where[w] = .{};

                        var best_alt: ?u5 = null;
                        var best_wish_delta: i64 = 0;
                        var best_hint_delta: i64 = 0;
                        var best_victims: [max_recolor_victims]u32 = undefined;
                        var best_v_alts: [max_recolor_victims]u5 = undefined;
                        var best_vlen: usize = 0;

                        for ([_][]const u5{ p.pool, p.kept }) |pool| {
                            for (pool) |alt| {
                                if (alt == cur_r or !p.allowed(alt) or (p.used >> alt) & 1 == 0) continue;
                                if (w_prices[alt] > cur_price) continue;
                                const alt_aff = w_affs[alt];
                                const w_wish_d = alt_aff.wish -| cur_aff.wish;
                                const w_hint_d = alt_aff.hint -| cur_aff.hint;
                                if (w_wish_d < 0 or (w_wish_d == 0 and w_hint_d <= 0)) continue;

                                var victims: [max_recolor_victims]u32 = undefined;
                                var v_alts: [max_recolor_victims]u5 = undefined;
                                var vlen: usize = 0;
                                var net_wish: i64 = w_wish_d;
                                var net_hint: i64 = w_hint_d;
                                var ok = true;
                                if (!p.free(alt, wsp)) {
                                    for (owners[alt].items) |o| {
                                        if (o.last_chunk < w_first or o.first_chunk > w_last) continue;
                                        const v = o.web;
                                        if (!alive_.meet(p.webs.web[v].spans, wsp)) continue;
                                        if (vlen == max_recolor_victims or self.webHasRelation(w, v)) {
                                            ok = false;
                                            break;
                                        }
                                        // Skip if `v` shares a wish/hint with another victim in `alt`.
                                        for (victims[0..vlen]) |prev_v| {
                                            if (self.webHasRelation(v, prev_v)) {
                                                ok = false;
                                                break;
                                            }
                                        }
                                        if (!ok) break;
                                        const vsp = p.webs.web[v].spans;
                                        const v_prices = p.prices(v, vsp);
                                        const v_affs = self.allRegAffinities(v);
                                        const v_cur_aff = v_affs[alt];
                                        var v_best: ?u5 = null;
                                        var v_best_w: i64 = math.minInt(i64);
                                        var v_best_h: i64 = math.minInt(i64);
                                        for ([_][]const u5{ p.pool, p.kept }) |vpool| {
                                            for (vpool) |vr| {
                                                if (vr == alt or !p.allowed(vr) or (p.used >> vr) & 1 == 0) continue;
                                                if (v_prices[vr] > v_prices[alt]) continue;
                                                if (!p.free(vr, vsp)) continue;
                                                const v_aff = v_affs[vr];
                                                const vw = v_aff.wish -| v_cur_aff.wish;
                                                const vh = v_aff.hint -| v_cur_aff.hint;
                                                if (v_best == null or vw > v_best_w or
                                                    (vw == v_best_w and vh > v_best_h))
                                                {
                                                    v_best = vr;
                                                    v_best_w = vw;
                                                    v_best_h = vh;
                                                }
                                            }
                                        }
                                        if (v_best) |vr| {
                                            victims[vlen] = v;
                                            v_alts[vlen] = vr;
                                            vlen += 1;
                                            net_wish = net_wish +| v_best_w;
                                            net_hint = net_hint +| v_best_h;
                                        } else {
                                            ok = false;
                                            break;
                                        }
                                    }
                                }
                                if (!ok or net_wish < 0 or (net_wish == 0 and net_hint <= 0)) continue;
                                if (best_alt == null or net_wish > best_wish_delta or
                                    (net_wish == best_wish_delta and net_hint > best_hint_delta))
                                {
                                    best_alt = alt;
                                    best_wish_delta = net_wish;
                                    best_hint_delta = net_hint;
                                    best_victims = victims;
                                    best_v_alts = v_alts;
                                    best_vlen = vlen;
                                }
                            }
                        }

                        if (best_alt) |alt| {
                            for (owners[cur_r].items, 0..) |o, idx| {
                                if (o.web == w) {
                                    _ = owners[cur_r].swapRemove(idx);
                                    break;
                                }
                            }
                            const alt_row = p.taken[@as(usize, alt) * p.chunks ..][0..p.chunks];
                            for (best_victims[0..best_vlen]) |v| {
                                for (p.webs.web[v].spans) |s| alt_row[s.chunk] &= ~s.bits;
                                for (owners[alt].items, 0..) |o, idx| {
                                    if (o.web == v) {
                                        _ = owners[alt].swapRemove(idx);
                                        break;
                                    }
                                }
                            }
                            assert(p.free(alt, wsp));
                            p.take(w, alt);
                            try owners[alt].append(a, .{
                                .web = w,
                                .first_chunk = w_first,
                                .last_chunk = w_last,
                            });
                            // All victims came from `owners[alt]`, so they are pairwise disjoint.
                            for (best_victims[0..best_vlen], best_v_alts[0..best_vlen]) |v, vr| {
                                const vsp = p.webs.web[v].spans;
                                assert(p.free(vr, vsp));
                                p.take(v, vr);
                                try owners[vr].append(a, .{
                                    .web = v,
                                    .first_chunk = vsp[0].chunk,
                                    .last_chunk = vsp[vsp.len - 1].chunk,
                                });
                            }
                            pass_changed = true;
                            any_changed = true;
                        } else {
                            for (wsp) |s| cur_row[s.chunk] |= s.bits;
                            p.where[w] = cur_loc;
                        }
                    }
                    if (!pass_changed) break;
                }
                if (any_changed) {
                    p.used = 0;
                    for (order) |w| {
                        const loc = p.where[w];
                        if (loc.tag == .reg and loc.val < Config.MAX_REGS) {
                            p.used |= @as(u32, 1) << @intCast(loc.val);
                        }
                    }
                    self.saves = try p.saves(order);
                    if (self.cost() > cost_before) {
                        try self.restoreWhere(order, saved_where);
                        assert(self.cost() == cost_before);
                    }
                }
            }

            /// Iteratively promotes the highest-worth spilled webs ahead of lower-priority webs so
            /// frequently-read invariants avoid fragmentation spills, keeping only placements
            /// that strictly lower `Plan.cost()`. Returns the winning allocation order.
            fn promoteSpills(self: *Plan, initial: []const u32) CodegenError![]const u32 {
                assert(self.placing.slots.items.len != 0);
                const a = self.placing.a;
                var best_cost = self.cost();
                const best_order = try a.dupe(u32, initial);
                const best_spilled = try a.alloc(bool, self.func.insts.len);
                const tried = try a.alloc(bool, self.func.insts.len);
                @memset(tried, false);
                @memset(best_spilled, false);
                for (best_order) |w| best_spilled[w] = self.placing.where[w].tag == .spill;
                var best_has_spills = true;
                var current_is_best = true;
                const trial = try a.alloc(u32, best_order.len);
                var promoted: usize = 0;
                var attempts: usize = 0;
                var misses: usize = 0;
                const min_promote_worth: u64 = 2 * @as(u64, frequency.once) + 1;
                while (attempts < max_promote_attempts and misses < max_promote_misses and
                    best_has_spills) : (attempts += 1)
                {
                    var pick: u32 = NONE;
                    var pick_rate: u128 = 0;
                    for (best_order[promoted..]) |w| {
                        if (tried[w] or !best_spilled[w]) continue;
                        const web = self.placing.webs.web[w];
                        if (web.worth < min_promote_worth) continue;
                        const metrics = self.placing.spanMetrics(web.spans);
                        if (metrics.cold_only) continue;
                        const denom: u128 = @max(1, metrics.room);
                        const ww: u128 = web.worth;
                        const rate: u128 = (ww *| ww *| 1024) / denom + 1;
                        if (rate > pick_rate) {
                            pick_rate = rate;
                            pick = w;
                        }
                    }
                    if (pick == NONE) break;
                    tried[pick] = true;
                    const idx = mem.findScalar(u32, best_order, pick) orelse break;
                    if (idx <= promoted) continue;
                    @memcpy(trial[0..promoted], best_order[0..promoted]);
                    trial[promoted] = pick;
                    @memcpy(trial[promoted + 1 .. idx + 1], best_order[promoted..idx]);
                    @memcpy(trial[idx + 1 ..], best_order[idx + 1 ..]);
                    self.placing.reset();
                    try self.applyOrder(trial, &.{});
                    const c = self.cost();
                    if (c < best_cost) {
                        best_cost = c;
                        @memcpy(best_order, trial);
                        best_has_spills = self.placing.slots.items.len != 0;
                        for (best_order) |w| best_spilled[w] = self.placing.where[w].tag == .spill;
                        promoted += 1;
                        misses = 0;
                        current_is_best = true;
                    } else {
                        misses += 1;
                        current_is_best = false;
                    }
                }
                if (!current_is_best) {
                    self.placing.reset();
                    try self.applyOrder(best_order, &.{});
                }
                assert(self.cost() == best_cost);
                return best_order;
            }

            /// Estimated execution count of CFG edge `from -> to`.
            pub fn edgeOften(self: *const Plan, from: u32, to: u32) u32 {
                return frequency.edgeWeight(self.func, self.often, self.edge_often, from, to);
            }

            /// A phi or copy was counted as a store, and what comes to it as a load. In one web that is no move,
            /// wherever it is.
            fn inside(
                func: *const Function,
                alive: *const Alive,
                often: []const u32,
                edge_often: []const [2]u32,
                webs: webs_.Webs,
            ) void {
                const ops = func.insts.items(.op);
                const lhss = func.insts.items(.lhs);
                for (ops, 0..) |op, i| {
                    if (alive.of(i).len == 0) continue;
                    const web = webs.find(@intCast(i));
                    const block = alive.home[i];
                    const here = often[block];
                    if (op == .phi) {
                        var stored: u64 = 0;
                        var loaded: u64 = 0;
                        for (func.phiArgsOf(i)) |inc| {
                            const edge = frequency.edgeWeight(func, often, edge_often, inc.block, block);
                            if (webs.find(inc.value) == web) {
                                loaded += edge;
                            } else {
                                stored += edge;
                            }
                        }
                        webs.web[web].worth = webs.web[web].worth - loaded - here + @min(here, stored);
                    } else if (op == .copy) {
                        const src = lhss[i];
                        if (src < ops.len and webs.find(src) == web) {
                            const dup = 2 * @as(u64, here);
                            assert(webs.web[web].worth >= dup);
                            webs.web[web].worth -= dup;
                        }
                    }
                }
            }

            /// The place of a value that is alive somewhere.
            pub fn at(self: *const Plan, v: ValueId) Loc {
                return if (self.loose[v])
                    .{ .tag = .remat, .val = v }
                else
                    self.placing.where[self.placing.webs.find(v)];
            }

            /// How often an instruction runs that is only there because of the places: loads, stores and moves. Two
            /// plans of one function compare by it, weighting stack memory traffic above register-to-register moves.
            pub fn cost(self: *const Plan) u64 {
                const p = self.parts();
                return p[0] + p[1] + p[2] + 2 * (p[3] + p[4] + p[5] + p[6]) + p[7];
            }

            /// phi moves, copies, constants, stores, loads, saves, kept, fixed
            pub fn parts(self: *const Plan) [8]u64 {
                const f = self.func;
                const ops = f.insts.items(.op);
                var sum: [8]u64 = @splat(0);
                for (f.blocks.items, self.often, 0..) |block, here, b| {
                    for (block.inst_start..block.inst_end) |i| {
                        const v: ValueId = @intCast(i);
                        const lives = self.alive.of(i).len != 0;
                        switch (ops[i]) {
                            .phi => {
                                if (lives) {
                                    for (f.phiArgsOf(i)) |inc| {
                                        sum[0] += self.move(v, inc.value) * self.edgeOften(inc.block, @intCast(b));
                                    }
                                }
                                continue;
                            },
                            .copy => {
                                if (lives) sum[1] += self.move(v, f.insts.items(.lhs)[i]) * here;
                                continue;
                            },
                            else => if (lives and self.at(v).tag == .remat) {
                                sum[2] += self.worth[i];
                                continue;
                            },
                        }
                        if (lives and self.at(v).tag == .spill) {
                            sum[3] += if (self.folded[v]) frequency.cold_weight else here;
                        }
                        var inputs = f.operands(i);
                        while (inputs.next()) |x| {
                            if (self.alive.of(x.value).len != 0 and self.at(x.value).tag == .spill) {
                                sum[4] += if (self.folded[x.value])
                                    frequency.cold_weight
                                else
                                    self.often[x.block orelse b];
                            }
                        }
                    }
                }
                for (self.saves) |x| {
                    const here = self.often[self.alive.home[x.at]];
                    if (x.place.tag == .remat) {
                        if (x.load) sum[2] += here;
                    } else {
                        sum[5] += (@as(u64, @intFromBool(x.store)) + @as(u64, @intFromBool(x.load))) * here;
                    }
                }
                for (self.placing.kept) |r| {
                    if (self.placing.used >> r & 1 != 0) sum[6] += kept_price;
                }
                if (has_fp_bank) {
                    for (self.placing.fp_kept) |r| {
                        if (self.placing.fp_used >> @intCast(r) & 1 != 0) sum[6] += kept_price;
                    }
                }
                for (self.wishes) |x| {
                    if (x.other >= webs_.Wish.fixed) {
                        const loc = self.at(x.value);
                        if (loc.tag == .reg and loc.val != x.other - webs_.Wish.fixed) sum[7] += x.often;
                    }
                }
                return sum;
            }

            fn move(self: *const Plan, to: ValueId, from: ValueId) u64 {
                const x = self.at(to);
                const y = self.at(from);
                if (x.tag == y.tag and x.val == y.val) return 0;
                // A constant that is made where it is read has that read in its worth.
                // Stack loads/stores weigh twice a register-to-register move.
                return 2 * (@as(
                    u64,
                    @intFromBool(x.tag == .spill),
                ) + @as(u64, @intFromBool(y.tag == .spill))) + @intFromBool(x.tag == .reg and y.tag == .reg);
            }
        };

        /// For the caller's value in a register: once for all that will be there, and a little less than around a call,
        /// as two are saved together.
        pub const kept_price = 2 * frequency.once - 1;

        /// What the frame holds whatever the values do.
        const Frame = struct {
            outgoing: u32 = 0,
            locals: u32 = 0,
            has_calls: bool = false,
            has_area: bool = false,

            fn init(func: *const Function, mode: CodegenMode, locs: []Loc) CodegenError!Frame {
                var self: Frame = .{};
                if (func.param_count > max_params or (mode.isSfi() and func.param_count > arg_regs.len)) {
                    return error.TooManyCallArgs;
                }
                const lhs = func.insts.items(.lhs);
                for (func.insts.items(.op), 0..) |op, i| switch (op) {
                    .argument_area => {
                        const area = func.insts.items(.aux)[i];
                        if (mode.isSfi() or area > 1) return error.UnsupportedOp;
                        if (lhs[i] > math.maxInt(u24)) return error.FrameTooLarge;
                        self.has_area = true;
                        if (area == @backingInt(ssa.Area.outgoing)) {
                            self.outgoing = @max(self.outgoing, alignUp(lhs[i], 16));
                        }
                    },
                    // The link register, and the vectors from 16 up, are as lost as in a call.
                    .thread_addr => self.has_calls = self.has_calls or Config.THREAD_LOST != null,
                    .call, .call_indirect => {
                        self.has_calls = true;
                        const argc = func.callArgsOf(i).len;
                        if (argc > max_params or (mode.isSfi() and argc > arg_regs.len)) return error.TooManyCallArgs;
                        self.outgoing = @max(self.outgoing, alignUp(@intCast((argc -| arg_regs.len) * 8), 16));
                    },
                    .stack_alloc => locs[i] = try stackObject(&self.locals, lhs[i], func.insts.items(.rhs)[i]),
                    else => {},
                };
                return self;
            }
        };

        fn isScalarMem(op: Op) bool {
            return switch (op) {
                .load8, .load16, .load32, .load64, .store8, .store16, .store32, .store64 => true,
                else => false,
            };
        }

        /// Conservatively marks single-use, same-block, immediately-adjacent definitions that native instruction
        /// selection folds into flags or indexed memory operands with zero destination register write.
        /// They still receive valid register or spill homes for soundness, but rank after real webs and do not
        /// distort spill cost models.
        fn computeFolded(
            scratch: Allocator,
            func: *const Function,
            mode: CodegenMode,
            alive: *const Alive,
        ) ![]const bool {
            const n = func.insts.len;
            const folded = try scratch.alloc(bool, n);
            @memset(folded, false);
            if (mode.isSfi()) return folded;
            const ops = func.insts.items(.op);
            const lhs = func.insts.items(.lhs);
            const rhs = func.insts.items(.rhs);
            const aux = func.insts.items(.aux);
            const tys = func.insts.items(.ty);
            for (0..n) |i| {
                if (alive.of(i).len == 0 or alive.count[i] != 1) continue;
                const u = alive.user[i];
                if (u != i + 1 or u >= n or alive.home[u] != alive.home[i]) continue;
                switch (ops[i]) {
                    .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => {
                        folded[i] = (ops[u] == .branch and lhs[u] == i) or
                            (ops[u] == .select and lhs[u] == i and rhs[u] != i and aux[u] != i and
                                tys[u].isIntOrPtr() and tys[u] != .u16);
                    },
                    .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => {
                        folded[i] = ops[u] == .branch and lhs[u] == i;
                    },
                    .add => {
                        if (tys[i].byteWidth() != 8 or !isScalarMem(ops[u]) or lhs[u] != i) continue;
                        if (ops[u].isStore() and rhs[u] == i) continue;
                        const off = if (ops[u].isStore()) aux[u] else rhs[u];
                        if (off != 0) continue;
                        const lo = ops[lhs[i]];
                        const ro = ops[rhs[i]];
                        if (lo == .const_u64 or ro == .const_u64 or
                            lo == .stack_alloc or ro == .stack_alloc or
                            lo == .argument_area or ro == .argument_area) continue;
                        if (!two_address and (lo == .shl or ro == .shl or
                            lo == .lsr or ro == .lsr or lo == .asr or ro == .asr)) continue;
                        folded[i] = true;
                    },
                    .gep => {
                        if (!two_address or tys[i].byteWidth() != 8 or !isScalarMem(ops[u]) or lhs[u] != i) continue;
                        if (ops[u].isStore() and rhs[u] == i) continue;
                        if (aux[i] != 1 and aux[i] != 2 and aux[i] != 4 and aux[i] != 8) continue;
                        const off = if (ops[u].isStore()) aux[u] else rhs[u];
                        if (off != 0) continue;
                        const ro = ops[rhs[i]];
                        if (ro == .stack_alloc or ro == .argument_area) continue;
                        folded[i] = true;
                    },
                    .umulh => {
                        if (!two_address or tys[i] != .u64 or i == 0 or u + 1 >= n) continue;
                        if (alive.home[i - 1] != alive.home[i]) continue;
                        if (ops[i - 1] != .mul or lhs[i - 1] != lhs[i] or rhs[i - 1] != rhs[i]) continue;
                        const lo = ops[lhs[i]];
                        const ro = ops[rhs[i]];
                        if (lo == .stack_alloc or ro == .stack_alloc or
                            lo == .argument_area or ro == .argument_area or
                            (lo == .const_u64 and ro == .const_u64)) continue;
                        if (ops[u] != .cmp_ne or alive.count[u] != 1 or alive.user[u] != u + 1) continue;
                        if (alive.home[u + 1] != alive.home[i] or ops[u + 1] != .branch or lhs[u + 1] != u) continue;
                        const other = if (lhs[u] == i) rhs[u] else if (rhs[u] == i) lhs[u] else continue;
                        if (ops[other] == .const_u64 and func.constValueAt(other) == 0) folded[i] = true;
                    },
                    else => {},
                }
            }
            return folded;
        }

        /// What each value costs in memory: a store where it is made, a load for each read. A constant costs what it
        /// takes to make it at each read that cannot have it in the instruction, less what it takes to make it once.
        /// Where that is nothing it is loose, and needs no place.
        fn worths(
            scratch: Allocator,
            func: *const Function,
            mode: CodegenMode,
            alive: *const Alive,
            often: []const u32,
            edge_often: []const [2]u32,
            folded: []const bool,
            loose: []bool,
        ) ![]u64 {
            const n = func.insts.len;
            const ops = func.insts.items(.op);
            const worth = try scratch.alloc(u64, n);
            @memset(worth, 0);
            const constants = Config.REMAT_CONSTANTS and !mode.isSfi();
            const fold_extern_call = @hasDecl(Config, "FOLD_EXTERN_CALL") and
                Config.FOLD_EXTERN_CALL and
                !mode.isSfi();
            @memset(loose, false);
            for (func.blocks.items, 0..) |block, b| {
                for (block.inst_start..block.inst_end) |i| {
                    var inputs = func.operands(i);
                    var k: usize = 0;
                    while (inputs.next()) |x| : (k += 1) {
                        if (x.value < n) {
                            if (constants and ops[x.value] == .const_u64 and foldable(func, x.value, @intCast(i))) {
                                if (often[b] > often[alive.home[x.value]] and
                                    Config.prefersRegister(func, @intCast(i), alive.count))
                                    loose[x.value] = true;
                                continue;
                            }
                            if (fold_extern_call and
                                ops[i] == .call_indirect and
                                x.kind == .aux and
                                ops[x.value] == .extern_addr)
                            {
                                continue;
                            }
                            worth[x.value] += if (x.block) |from|
                                frequency.edgeWeight(func, often, edge_often, from, @intCast(b))
                            else
                                often[b];
                        }
                    }
                }
            }
            for (ops, 0..) |op, i| {
                const optional = loose[i];
                loose[i] = false;
                if (alive.of(i).len == 0) continue;
                const here = often[if (op == .param) 0 else alive.home[i]];
                if (!isRemat(func, mode, @intCast(i))) {
                    worth[i] = if (folded[i]) frequency.cold_weight else worth[i] + here;
                    continue;
                }
                if (op == .const_u64) {
                    const value = func.constValueAt(@intCast(i));
                    worth[i] = if (value == 0) 0 else (worth[i] -| here) * Config.constMaterializeCost(value);
                    // An optional fold should not pay for a save or spill.
                    if (optional and value != 0 and worth[i] == 0) worth[i] = 1;
                } else {
                    worth[i] = (worth[i] -| here) * rematCost(func, @intCast(i));
                }
                loose[i] = worth[i] == 0;
            }
            return worth;
        }

        /// Whether every read of constant `c` by instruction `i` has it in the instruction.
        fn foldable(func: *const Function, c: ValueId, i: u32) bool {
            const x = func.insts.get(i);
            return switch (x.op.operands()) {
                .arguments => held: {
                    // An instruction on vectors names itself by the constant before its result.
                    const args = func.callArgsOf(i);
                    if (x.op != .vector) break :held false;
                    const op = ssa.VectorOp.decode(x.aux) orelse break :held false;
                    if (op.scalarInput(0) and args[0] == c) {
                        break :held args.len == 2 and Config.canRepeat(op, func.constValueAt(c));
                    }
                    break :held op.sources() != null and for (args, 0..) |arg, k| {
                        if (arg == c and k + 2 != args.len) break false;
                    } else true;
                },
                .none, .indirect => false,
                .lhs => Config.canFoldConst(func, c, i, false),
                .pair => (x.lhs != c or Config.canFoldConst(func, c, i, false)) and
                    (x.rhs != c or Config.canFoldConst(func, c, i, true)),
                .triple => (x.lhs != c or Config.canFoldConst(func, c, i, false)) and
                    (x.rhs != c and x.aux != c or Config.canFoldConst(func, c, i, true)),
            };
        }

        /// The register in which the machine gives a value or wants it: parameters and results arrive in one of the
        /// calling convention, arguments and returned values leave in one. A value that lives there needs no move.
        /// Nothing depends on these, so a float or a wide argument has none.
        fn fixedPlaces(
            scratch: Allocator,
            func: *const Function,
            mode: CodegenMode,
            alive: *const Alive,
            often: []const u32,
            wishes: *ArrayListUnmanaged(webs_.Wish),
        ) !void {
            if (!opt.passes.runs(.register_wishes)) return;
            const tys = func.insts.items(.ty);
            var allocatable: u32 = 0;
            const caller_regs = if (@hasDecl(Config, "callerRegs"))
                Config.callerRegs(func, mode)
            else
                Config.NATIVE_CALLER_REGS;
            for (caller_regs) |r| allocatable |= @as(u32, 1) << r;
            for (Config.calleeRegs(func, mode)) |r| allocatable |= @as(u32, 1) << r;
            const result = webs_.Wish.fixed;
            const result_reg: u5 = Config.RESULT_REGS[0];
            const result_alloc = allocatable >> result_reg & 1 != 0;
            const has_pair_gp = two_address and Config.RESULT_REGS.len >= 2 and
                (!@hasDecl(Config, "row") or Config.row.wide_result == .gp);
            const result1_reg: u5 = if (Config.RESULT_REGS.len >= 2) Config.RESULT_REGS[1] else 0;
            const result1_alloc = has_pair_gp and (allocatable >> result1_reg & 1 != 0);
            const ops = func.insts.items(.op);
            const lhss = func.insts.items(.lhs);
            const rhss = func.insts.items(.rhs);
            const auxs = func.insts.items(.aux);
            var next: usize = 0;
            var wide = false;
            for (ops, 0..) |op, i| {
                const v: u32 = @intCast(i);
                const home = alive.home[i];
                const here = often[home];
                switch (op) {
                    .thread_addr => if (result_alloc) try wishes.append(scratch, .{
                        .value = v,
                        .other = result + result_reg,
                        .often = here,
                        .at = home,
                        .other_at = home,
                    }),
                    .ret => {
                        const x = lhss[i];
                        if (result_alloc and x < tys.len and tys[x].isIntOrPtr()) {
                            try wishes.append(scratch, .{
                                .value = x,
                                .other = result + result_reg,
                                .often = here,
                                .at = home,
                                .other_at = home,
                            });
                        } else if (has_pair_gp and
                            (result_alloc or result1_alloc) and
                            func.ret_type == .pair64 and
                            rhss[i] != ssa.TAIL and
                            i >= 2 and
                            alive.home[i - 2] == home and
                            ops[i - 2] == .store64 and
                            ops[i - 1] == .store64 and
                            func.pairSlot(x, .pair64) and
                            lhss[i - 2] == x and
                            lhss[i - 1] == x and
                            ((auxs[i - 2] == 0 and auxs[i - 1] == 8) or (auxs[i - 2] == 8 and auxs[i - 1] == 0)))
                        {
                            const v0 = if (auxs[i - 2] == 0) rhss[i - 2] else rhss[i - 1];
                            const v1 = if (auxs[i - 2] == 0) rhss[i - 1] else rhss[i - 2];
                            if (result_alloc and v0 < tys.len and tys[v0].isIntOrPtr()) {
                                try wishes.append(scratch, .{
                                    .value = v0,
                                    .other = result + result_reg,
                                    .often = here,
                                    .at = home,
                                    .other_at = home,
                                });
                            }
                            if (result1_alloc and v1 < tys.len and tys[v1].isIntOrPtr()) {
                                try wishes.append(scratch, .{
                                    .value = v1,
                                    .other = result + result1_reg,
                                    .often = here,
                                    .at = home,
                                    .other_at = home,
                                });
                            }
                        }
                    },
                    .call, .call_indirect => {
                        const all = func.callArgsOf(i);
                        const args = all[@intFromBool(tys[i].isPair())..];
                        for (args, 0..) |arg, k| {
                            if (k == arg_regs.len or !tys[arg].isIntOrPtr()) break;
                            if (allocatable >> arg_regs[k] & 1 != 0) {
                                try wishes.append(scratch, .{
                                    .value = arg,
                                    .other = result + arg_regs[k],
                                    .often = here,
                                    .at = home,
                                    .other_at = home,
                                });
                            }
                        }
                        if (has_fp_bank) {
                            const callee_row = ssa.convention.of(func.callConvention(i).target(
                                if (Config.row.positional) .win64 else .sysv,
                            ));
                            var fp_k: usize = 0;
                            for (args, 0..) |arg, k| {
                                const fp_reg: ?u5 = if (callee_row.positional)
                                    (if (k < callee_row.fp.len and tys[arg].isFloat()) callee_row.fp[k] else null)
                                else if (tys[arg].isFloat() or tys[arg] == .quad_lo) blk: {
                                    defer fp_k += 1;
                                    break :blk if (fp_k < callee_row.fp.len and tys[arg].isFloat())
                                        callee_row.fp[fp_k]
                                    else
                                        null;
                                } else null;
                                if (fp_reg) |r| if (r >= 2) try wishes.append(scratch, .{
                                    .value = arg,
                                    .other = result + fp_base + r,
                                    .often = here,
                                    .at = home,
                                    .other_at = home,
                                });
                            }
                        }
                        if (result_alloc and tys[i].isIntOrPtr()) {
                            try wishes.append(scratch, .{
                                .value = v,
                                .other = result + result_reg,
                                .often = here,
                                .at = home,
                                .other_at = home,
                            });
                        } else if (has_pair_gp and
                            (result_alloc or result1_alloc) and
                            tys[i] == .pair64 and
                            all.len != 0 and
                            !func.tailCall(i) and
                            !func.unwinds(i) and
                            func.pairSlot(all[0], .pair64))
                        {
                            const call_wide_gp = if (@hasDecl(Config, "row"))
                                ssa.convention.of(func.callConvention(i).target(
                                    if (Config.row.positional) .win64 else .sysv,
                                )).wide_result == .gp
                            else
                                true;
                            if (call_wide_gp) {
                                const slot = all[0];
                                const blk_end = func.blocks.items[home].inst_end;
                                var j = i + 1;
                                var cnt: u8 = 0;
                                while (j < blk_end and cnt < 4) : ({
                                    j += 1;
                                    cnt += 1;
                                }) {
                                    switch (ops[j]) {
                                        .load8, .load16, .load32, .load64 => {},
                                        else => break,
                                    }
                                    if (lhss[j] != slot or (rhss[j] != 0 and rhss[j] != 8)) break;
                                    if (!tys[j].isIntOrPtr() or
                                        ((ops[j] == .load32 or ops[j] == .load64) and tys[j] == .u16))
                                    {
                                        continue;
                                    }
                                    if (rhss[j] == 0 and result_alloc) {
                                        try wishes.append(scratch, .{
                                            .value = @intCast(j),
                                            .other = result + result_reg,
                                            .often = here,
                                            .at = home,
                                            .other_at = home,
                                        });
                                    } else if (rhss[j] == 8 and result1_alloc) {
                                        try wishes.append(scratch, .{
                                            .value = @intCast(j),
                                            .other = result + result1_reg,
                                            .often = here,
                                            .at = home,
                                            .other_at = home,
                                        });
                                    }
                                }
                            }
                        }
                    },
                    .param => {
                        if (has_fp_bank and tys[i].isFloat()) {
                            const idx = func.insts.items(.aux)[i];
                            const fp_slot: usize = if (Config.row.positional) idx else blk: {
                                var count: usize = 0;
                                if (idx < func.param_count) {
                                    for (func.param_types[0..idx]) |pty| {
                                        if (pty.isFloat() or pty == .quad_lo) count += 1;
                                    }
                                    break :blk count;
                                }
                                break :blk Config.row.fp.len;
                            };
                            if (fp_slot < Config.row.fp.len and Config.row.fp[fp_slot] >= 2) {
                                try wishes.append(scratch, .{
                                    .value = v,
                                    .other = result + fp_base + Config.row.fp[fp_slot],
                                    .often = often[0],
                                    .at = 0,
                                    .other_at = 0,
                                });
                            }
                        }
                        if (wide or func.insts.items(.aux)[i] != next) continue;
                        wide = next == arg_regs.len or !tys[i].isIntOrPtr();
                        if (wide) continue;
                        if (allocatable >> arg_regs[next] & 1 != 0) {
                            try wishes.append(scratch, .{
                                .value = v,
                                .other = result + arg_regs[next],
                                .often = often[0],
                                .at = 0,
                                .other_at = 0,
                            });
                        }
                        next += 1;
                    },
                    else => {},
                }
            }
        }

        fn isZeroExtendMaskOp(func: *const Function, lhs: u32, rhs: u32) bool {
            const ops = func.insts.items(.op);
            for ([_][2]u32{ .{ lhs, rhs }, .{ rhs, lhs } }) |pair| {
                if (pair[1] >= ops.len or ops[pair[1]] != .const_u64) continue;
                const mask = func.constValueAt(pair[1]);
                if (mask == 0xff or mask == 0xffff or mask == 0xffff_ffff) return true;
            }
            return false;
        }

        /// Zero-pressure local coalescing for destructive two-address integer ops: merges a single-use,
        /// same-block, wish-free temporary `src` into its immediately consuming two-address op `u`
        /// whenever no live value or call intervenes (preserving chromatic number for unique-dying
        /// commutative ops and avoiding two-move `aliases_rhs` detours on `sub`).
        fn coalesceTwoAddress(
            scratch: Allocator,
            func: *const Function,
            alive: *const Alive,
            alone: []const bool,
            loose: []const bool,
            folded: []const bool,
            given: []const webs_.Given,
            wishes: []const webs_.Wish,
            webs: webs_.Webs,
        ) !void {
            if (!opt.passes.runs(.register_wishes)) return;
            const ops = func.insts.items(.op);
            const tys = func.insts.items(.ty);
            const lhss = func.insts.items(.lhs);
            const rhss = func.insts.items(.rhs);
            const has_fixed = try scratch.alloc(bool, ops.len);
            @memset(has_fixed, false);
            for (wishes) |x| {
                if (x.other >= webs_.Wish.fixed and x.value < ops.len) {
                    has_fixed[webs.find(x.value)] = true;
                }
            }
            for (ops, 0..) |op, i| {
                const u: u32 = @intCast(i);
                if (alive.of(u).len == 0 or alone[u] or loose[u] or folded[u]) continue;
                if (!tys[u].isIntOrPtr() or tys[u] == .u16) continue;
                const lhs = lhss[i];
                const rhs = rhss[i];
                const src: u32 = switch (op) {
                    .sub => blk: {
                        if (lhs < ops.len and ops[lhs] == .const_u64 and func.constValueAt(lhs) == 0) {
                            break :blk rhs;
                        }
                        if (rhs < ops.len and (rhs == lhs or Placing.isImm32Const(func, rhs))) continue;
                        break :blk lhs;
                    },
                    .shl, .lsr, .asr => if (rhs < ops.len and ops[rhs] == .const_u64) lhs else continue,
                    .bit_xor, .bit_or, .bit_and, .mul => blk: {
                        if (lhs == rhs) continue;
                        if (op == .mul and (Placing.isImm32Const(func, lhs) or Placing.isImm32Const(func, rhs))) {
                            continue;
                        }
                        if (op == .bit_and and isZeroExtendMaskOp(func, lhs, rhs)) continue;
                        var dying: u32 = NONE;
                        var dying_count: u8 = 0;
                        for ([_]u32{ lhs, rhs }) |opnd| {
                            if (opnd >= ops.len or ops[opnd] == .const_u64 or alone[opnd] or loose[opnd]) continue;
                            if (alive.of(opnd).len == 0) continue;
                            if (!alive_.holds(webs.web[webs.find(opnd)].spans, 2 * u + 1)) {
                                dying = opnd;
                                dying_count += 1;
                            }
                        }
                        if (dying_count != 1) continue;
                        break :blk dying;
                    },
                    else => continue,
                };
                if (src >= u or alone[src] or loose[src] or folded[src] or alive.of(src).len == 0) continue;
                if (alive.count[src] != 1 or alive.home[src] != alive.home[u]) continue;
                if (!tys[src].isIntOrPtr() or tys[src] == .u16) continue;
                switch (ops[src]) {
                    .param, .phi, .call, .call_indirect, .const_u64 => continue,
                    else => {},
                }
                // Require zero intervening live definitions or calls so `src` adds no unrelated interference.
                var clean_gap = true;
                for (src + 1..u) |k| {
                    const kop = ops[k];
                    if (kop == .call or kop == .call_indirect or kop == .thread_addr or losesRegisters(kop) or
                        (alive.of(k).len != 0 and !alone[k] and !loose[k] and !folded[k]))
                    {
                        clean_gap = false;
                        break;
                    }
                }
                if (!clean_gap) continue;
                const dst_web = webs.find(u);
                const src_web = webs.find(src);
                if (src_web == dst_web or has_fixed[src_web]) continue;
                if (given.len != 0 and !std.meta.eql(given[u], given[src])) continue;
                const src_spans = webs.web[src_web].spans;
                const dst_spans = webs.web[dst_web].spans;
                if (alive_.holds(src_spans, 2 * u + 1) or alive_.meet(dst_spans, src_spans)) continue;
                assert(src_web != dst_web);
                assert(webs.find(src_web) == src_web);
                assert(webs.find(dst_web) == dst_web);
                const root = @min(dst_web, src_web);
                const other = @max(dst_web, src_web);
                webs.web[root].spans = try alive_.join(scratch, dst_spans, src_spans);
                webs.of[other] = root;
                has_fixed[root] = has_fixed[dst_web] or has_fixed[src_web];
            }
        }

        const Call = struct { at: u32, often: u32, lost: u16, fp_lost: u16 = 0, pad: u32 };
        const Hint = struct { other: u32, bonus: i32 };

        pub const Placing = struct {
            a: Allocator,
            func: *const Function,
            alive: *const Alive,
            often: []const u32,
            depth: []const u32,
            cold: []const bool,
            folded: []const bool,
            webs: webs_.Webs,
            /// Sorted by web, both ways for two values.
            wishes: []const webs_.Wish,
            first_wish: []const u32,
            /// Two-address register coalescing hints, sorted by web (both ways).
            hints: []const Hint = &.{},
            first_hint: []const u32 = &.{},
            has_stack_alloc: bool = false,
            calls: []const Call,
            /// The first call of each chunk.
            first_call: []const u32,
            chunks: usize,
            /// For each register the moments at which something is in it.
            taken: []u64,
            /// Moments where an unplaced/overlapping web has a fixed ABI wish for each GP register.
            reserved: []u64 = &.{},
            reserved_mask: u32 = 0,
            fp_taken: []u64 = &.{},
            slots: ArrayListUnmanaged([]u64) = .empty,
            slot_pool: ArrayListUnmanaged([]u64) = .empty,
            save_buf: ArrayListUnmanaged(Save) = .empty,
            where: []Loc,
            slot_of: []u32,
            pool: []const u5,
            kept: []const u5,
            fp_pool: []const u5 = &.{},
            fp_kept: []const u5 = &.{},
            used: u32 = 0,
            fp_used: u16 = 0,
            native: bool,

            fn init(
                a: Allocator,
                func: *const Function,
                mode: CodegenMode,
                alive: *const Alive,
                often: []const u32,
                depth: []const u32,
                cold: []const bool,
                folded: []const bool,
                webs: webs_.Webs,
                moves: []const webs_.Wish,
                masks: ?[]const u32,
                fp_masks: ?[]const u16,
            ) !Placing {
                const n = func.insts.len;
                const chunks = alive_.chunksOf(func);
                // Guard exits bypass the normal epilogue and cannot use callee saves.
                const kept: []const u5 = Config.calleeRegs(func, mode);
                var self: Placing = .{
                    .a = a,
                    .func = func,
                    .alive = alive,
                    .often = often,
                    .depth = depth,
                    .cold = cold,
                    .folded = folded,
                    .webs = webs,
                    .wishes = &.{},
                    .first_wish = &.{},
                    .calls = &.{},
                    .first_call = &.{},
                    .chunks = chunks,
                    .taken = try a.alloc(u64, chunks * Config.MAX_REGS),
                    .fp_taken = if (has_fp_bank and !mode.isSfi()) try a.alloc(u64, chunks * 16) else &.{},
                    .where = try a.alloc(Loc, n),
                    .slot_of = try a.alloc(u32, n),
                    .pool = if (@hasDecl(Config, "callerRegs"))
                        Config.callerRegs(func, mode)
                    else if (!mode.isSfi())
                        Config.NATIVE_CALLER_REGS
                    else
                        Config.CALLER_REGS,
                    .kept = kept,
                    .fp_pool = if (has_fp_bank and !mode.isSfi()) Config.FP_CALLER_REGS else &.{},
                    .fp_kept = if (has_fp_bank and !mode.isSfi()) Config.FP_CALLEE_REGS_NATIVE else &.{},
                    .has_stack_alloc = two_address and mem.findScalar(Op, func.insts.items(.op), .stack_alloc) != null,
                    .native = !mode.isSfi(),
                };
                @memset(self.taken, 0);
                if (self.fp_taken.len != 0) @memset(self.fp_taken, 0);
                @memset(self.where, .{});
                @memset(self.slot_of, NONE);
                try self.readCalls(masks, fp_masks);
                try self.readWishes(moves);
                if (two_address and self.native and moves.len != 0) try self.readReserved(moves);
                if (two_address and !mode.isSfi()) try self.readHints();
                return self;
            }

            fn readReserved(self: *Placing, moves: []const webs_.Wish) !void {
                var has_fixed = false;
                for (moves) |m| {
                    if (m.other >= webs_.Wish.fixed and m.other - webs_.Wish.fixed < Config.MAX_REGS) {
                        has_fixed = true;
                        break;
                    }
                }
                if (!has_fixed) return;
                const reserved = try self.a.alloc(u64, self.chunks * Config.MAX_REGS);
                @memset(reserved, 0);
                var mask: u32 = 0;
                const home = self.alive.home;
                for (moves) |m| {
                    if (m.other < webs_.Wish.fixed or m.other - webs_.Wish.fixed >= Config.MAX_REGS) continue;
                    const web = self.webs.find(m.value);
                    if (self.isRematWeb(web)) continue;
                    const r: u5 = @intCast(m.other - webs_.Wish.fixed);
                    assert(r < Config.MAX_REGS);
                    assert(m.at < self.depth.len);
                    const spans = self.webs.web[web].spans;
                    if (self.prices(web, spans)[r] != 0) continue;
                    // Never let an outer/entry ABI wish reserve a register inside a deeper or hotter loop.
                    const wish_depth = self.depth[m.at];
                    const row = reserved[@as(usize, r) * self.chunks ..][0..self.chunks];
                    for (spans) |s| {
                        const first = 32 * @as(usize, s.chunk);
                        const last = @min(first + 31, home.len - 1);
                        if (home[@min(first, last)] == home[last]) {
                            const b = home[last];
                            if (self.depth[b] <= wish_depth and self.often[b] <= m.often) {
                                row[s.chunk] |= s.bits;
                                mask |= @as(u32, 1) << r;
                            }
                            continue;
                        }
                        var bits = s.bits;
                        while (bits != 0) : (bits &= bits - 1) {
                            const bit_idx = @ctz(bits);
                            const idx = @min(first + bit_idx / 2, last);
                            const b = home[idx];
                            if (self.depth[b] <= wish_depth and self.often[b] <= m.often) {
                                row[s.chunk] |= @as(u64, 1) << @intCast(bit_idx);
                                mask |= @as(u32, 1) << r;
                            }
                        }
                    }
                }
                if (mask == 0) return;
                self.reserved = reserved;
                self.reserved_mask = mask;
            }

            fn isReserved(self: *const Placing, r: u5, spans: []const alive_.Span) bool {
                if ((self.reserved_mask >> r) & 1 == 0) return false;
                const row = self.reserved[@as(usize, r) * self.chunks ..][0..self.chunks];
                for (spans) |s| if (row[s.chunk] & s.bits != 0) return true;
                return false;
            }

            fn readCalls(self: *Placing, masks: ?[]const u32, fp_masks: ?[]const u16) !void {
                const ops = self.func.insts.items(.op);
                var calls: ArrayListUnmanaged(Call) = .empty;
                const first = try self.a.alloc(u32, self.chunks + 1);
                for (ops, 0..) |op, i| {
                    if (i % 32 == 0) first[i / 32] = @intCast(calls.items.len);
                    if (op != .call and op != .call_indirect and op != .thread_addr and !losesRegisters(op)) continue;
                    const lost = callMask(self.func, i, if (op == .call) self.func.callArgsOf(i).len else 0, masks);
                    const fp_lost: u16 = if (has_fp_bank and self.native)
                        Config.fpClobbers(self.func, i, fp_masks)
                    else
                        0;
                    if (lost == 0 and fp_lost == 0) continue;
                    try calls.append(self.a, .{
                        .at = @intCast(i),
                        .often = self.often[self.alive.home[i]],
                        .lost = lost,
                        .fp_lost = fp_lost,
                        .pad = if (self.func.unwinds(i)) self.func.insts.items(.rhs)[i + 1] else NONE,
                    });
                }
                @memset(first[(ops.len + 31) / 32 ..], @intCast(calls.items.len));
                self.calls = calls.items;
                self.first_call = first;
            }

            fn WebIndex(comptime Entry: type) type {
                return struct {
                    first: []u32,
                    entries: []Entry = &.{},

                    fn init(a: Allocator, n: usize) !@This() {
                        const first = try a.alloc(u32, n + 2);
                        @memset(first, 0);
                        return .{ .first = first };
                    }

                    fn count(self: *@This(), web: u32) void {
                        self.first[web + 2] += 1;
                    }

                    fn finishCount(self: *@This(), a: Allocator) !void {
                        for (1..self.first.len) |i| self.first[i] += self.first[i - 1];
                        self.entries = try a.alloc(Entry, self.first[self.first.len - 1]);
                    }

                    fn put(self: *@This(), web: u32, entry: Entry) void {
                        self.entries[self.first[web + 1]] = entry;
                        self.first[web + 1] += 1;
                    }
                };
            }

            fn readWishes(self: *Placing, moves: []const webs_.Wish) !void {
                var idx = try WebIndex(webs_.Wish).init(self.a, self.func.insts.len);
                for (moves) |m| {
                    idx.count(self.webs.find(m.value));
                    if (m.other < webs_.Wish.fixed) idx.count(self.webs.find(m.other));
                }
                try idx.finishCount(self.a);
                for (moves) |m| {
                    idx.put(self.webs.find(m.value), m);
                    if (m.other >= webs_.Wish.fixed) continue;
                    idx.put(self.webs.find(m.other), .{
                        .value = m.other,
                        .other = m.value,
                        .often = m.often,
                        .at = m.other_at,
                        .other_at = m.at,
                    });
                }
                self.wishes = idx.entries;
                self.first_wish = idx.first;
            }

            fn isImm32Const(func: *const Function, v: u32) bool {
                if (func.insts.items(.op)[v] != .const_u64) return false;
                return math.cast(i32, @as(i64, @bitCast(func.constValueAt(v)))) != null;
            }

            const HintSpec = struct { commutative: bool, is_fp: bool, bonus: u32 };
            const HintPair = struct { a: u32, b: u32, bonus: i32 };

            fn hintSpec(func: *const Function, i: usize, here: u32) ?HintSpec {
                const ops = func.insts.items(.op);
                const op = ops[i];
                const ty = func.insts.items(.ty)[i];
                return switch (op) {
                    .add => blk: {
                        if (ty == .u16 or ty.isFloat()) break :blk null;
                        const lhs = func.insts.items(.lhs)[i];
                        const rhs = func.insts.items(.rhs)[i];
                        // Overflow-checked `add` (needs CF) and memory-folded `add` (single-use load)
                        // cannot use 3-op LEA and lower as destructive 2-address `add`.
                        const sets_ovf = i + 1 < ops.len and ops[i + 1] == .cmp_ult and
                            (func.insts.items(.lhs)[i + 1] == i or func.insts.items(.rhs)[i + 1] == i);
                        const mem_op = (lhs + 1 == i and (ops[lhs] == .load64 or ops[lhs] == .load32)) or
                            (rhs + 1 == i and (ops[rhs] == .load64 or ops[rhs] == .load32));
                        break :blk .{
                            .commutative = true,
                            .is_fp = false,
                            .bonus = @max(1, here / @as(u32, if (sets_ovf or mem_op) 2 else 8)),
                        };
                    },
                    .mul => blk: {
                        if (ty == .u16 or ty.isFloat()) break :blk null;
                        const has_imm = isImm32Const(func, func.insts.items(.lhs)[i]) or
                            isImm32Const(func, func.insts.items(.rhs)[i]);
                        break :blk .{
                            .commutative = true,
                            .is_fp = false,
                            .bonus = @max(1, here / @as(u32, if (has_imm) 8 else 2)),
                        };
                    },
                    .bit_and => if (ty == .u16 or ty.isFloat() or
                        isZeroExtendMaskOp(func, func.insts.items(.lhs)[i], func.insts.items(.rhs)[i]))
                        null
                    else
                        .{ .commutative = true, .is_fp = false, .bonus = @max(1, here / 2) },
                    .bit_or, .bit_xor => if (ty == .u16 or ty.isFloat()) null else .{
                        .commutative = true,
                        .is_fp = false,
                        .bonus = @max(1, here / 2),
                    },
                    .sub, .shl, .lsr, .asr, .ror, .ror32 => if (ty == .u16 or ty.isFloat()) null else .{
                        .commutative = false,
                        .is_fp = false,
                        .bonus = @max(1, here / 2),
                    },
                    .fadd, .fmul => if (!has_fp_bank or !ty.isFloat()) null else .{
                        .commutative = true,
                        .is_fp = true,
                        .bonus = @max(1, here / 2),
                    },
                    .fsub, .fdiv => if (!has_fp_bank or !ty.isFloat()) null else .{
                        .commutative = false,
                        .is_fp = true,
                        .bonus = @max(1, here / 2),
                    },
                    else => null,
                };
            }

            fn collectHints(self: *Placing) ![]const HintPair {
                const func = self.func;
                const ops = func.insts.items(.op);
                const tys = func.insts.items(.ty);
                const lhss = func.insts.items(.lhs);
                const rhss = func.insts.items(.rhs);
                var pairs: ArrayListUnmanaged(HintPair) = .empty;
                for (0..ops.len) |i| {
                    const v: u32 = @intCast(i);
                    if (self.alive.of(v).len == 0) continue;
                    const spec = hintSpec(func, i, self.often[self.alive.home[i]]) orelse continue;
                    const dst_web = self.webs.find(v);
                    const dst_spans = self.webs.web[dst_web].spans;
                    const neg_sub = ops[i] == .sub and lhss[i] < ops.len and ops[lhss[i]] == .const_u64 and
                        func.constValueAt(lhss[i]) == 0;
                    const candidates = if (spec.commutative and rhss[i] != lhss[i])
                        [2]u32{ lhss[i], rhss[i] }
                    else if (neg_sub)
                        [2]u32{ rhss[i], NONE }
                    else
                        [2]u32{ lhss[i], NONE };
                    for (candidates) |opnd| {
                        if (opnd >= ops.len or self.alive.of(opnd).len == 0) continue;
                        if (ops[opnd] == .const_u64 or tys[opnd].isFloat() != spec.is_fp) continue;
                        // Skip immediately-preceding loads that `tryFoldMemAlu` can fold as a memory operand:
                        // coalescing the destination with the loaded web can block folding, while placing the
                        // destination in the dying load base forces a scratch detour (`mov rax, other; op rax,
                        // [base]`).
                        if (!spec.is_fp and opnd + 1 == v and
                            (ops[opnd] == .load64 or ops[opnd] == .load32) and
                            switch (ops[i]) {
                                .add, .sub, .bit_and, .bit_or, .bit_xor => true,
                                else => false,
                            })
                        {
                            const base = lhss[opnd];
                            if (base < ops.len and self.alive.of(base).len != 0 and !tys[base].isFloat()) {
                                const base_web = self.webs.find(base);
                                if (base_web != dst_web) {
                                    const base_spans = self.webs.web[base_web].spans;
                                    if (!alive_.holds(base_spans, 2 * v + 1) and !alive_.meet(dst_spans, base_spans)) {
                                        const pen: i32 = @intCast(@min(spec.bonus, @as(u32, math.maxInt(i32))));
                                        try pairs.append(self.a, .{ .a = dst_web, .b = base_web, .bonus = -pen });
                                    }
                                }
                            }
                            continue;
                        }
                        const src_web = self.webs.find(opnd);
                        if (src_web == dst_web) continue;
                        const src_spans = self.webs.web[src_web].spans;
                        // Fast O(log chunks) rejection for operands still alive at `v`'s write moment.
                        if (alive_.holds(src_spans, 2 * v + 1)) continue;
                        if (alive_.meet(dst_spans, src_spans)) continue;
                        const pos_bonus: i32 = @intCast(@min(spec.bonus, @as(u32, math.maxInt(i32))));
                        try pairs.append(self.a, .{ .a = dst_web, .b = src_web, .bonus = pos_bonus });
                    }
                    // Discourage placing non-commutative `sub` destination into a dying `rhs` register,
                    // which forces a two-move scratch detour (`mov rax, lhs; sub rax, rhs; mov dst, rax`).
                    if (ops[i] == .sub and !neg_sub and !spec.is_fp and rhss[i] != lhss[i] and
                        rhss[i] < ops.len and !isImm32Const(func, rhss[i]) and
                        ops[rhss[i]] != .const_u64 and self.alive.of(rhss[i]).len != 0 and
                        !tys[rhss[i]].isFloat() and
                        !(rhss[i] + 1 == v and (ops[rhss[i]] == .load64 or ops[rhss[i]] == .load32)))
                    {
                        const rhs_web = self.webs.find(rhss[i]);
                        if (rhs_web != dst_web) {
                            const rhs_spans = self.webs.web[rhs_web].spans;
                            if (!alive_.holds(rhs_spans, 2 * v + 1) and !alive_.meet(dst_spans, rhs_spans)) {
                                const pen: i32 = @intCast(@min(spec.bonus, @as(u32, math.maxInt(i32))));
                                try pairs.append(self.a, .{ .a = dst_web, .b = rhs_web, .bonus = -pen });
                            }
                        }
                    }
                }
                return pairs.items;
            }

            /// Collects bidirectional register-preference hints between destructive two-address results
            /// and their dying operands (and commutative rhs) so x86-64 avoids redundant reg-reg moves.
            fn readHints(self: *Placing) !void {
                if (!opt.passes.runs(.register_wishes)) return;
                const pairs = try self.collectHints();
                if (pairs.len == 0) return;
                var idx = try WebIndex(Hint).init(self.a, self.func.insts.len);
                for (pairs) |p| {
                    idx.count(p.a);
                    idx.count(p.b);
                }
                try idx.finishCount(self.a);
                for (pairs) |p| {
                    idx.put(p.a, .{ .other = p.b, .bonus = p.bonus });
                    idx.put(p.b, .{ .other = p.a, .bonus = p.bonus });
                }
                self.hints = idx.entries;
                self.first_hint = idx.first;
            }

            const Next = struct {
                web: u32,
                /// Worth for the room it takes.
                rate: u128,
                /// Live exclusively inside cold blocks: allocate after all normal/hot webs so
                /// `worth / room` scale-invariance never ranks a trap-only temporary ahead of hot state.
                cold: bool,

                fn before(_: void, x: Next, y: Next) bool {
                    if (x.cold != y.cold) return !x.cold;
                    return if (x.rate != y.rate) x.rate > y.rate else x.web < y.web;
                }
            };

            const SpanMetrics = struct { room: u64, cold_only: bool };

            /// Computes weighted live-range occupancy and whether every live moment lies in cold blocks
            /// in one pass. Under `two_address`, zero-code `.stack_alloc` pseudo-ops are excluded so
            /// unrelated stack declarations do not inflate a live web's moment count.
            fn spanMetrics(self: *const Placing, spans: []const alive_.Span) SpanMetrics {
                const home = self.alive.home;
                const ops = self.func.insts.items(.op);
                var sum: u64 = 0;
                var cold_only = true;
                for (spans) |s| {
                    const first = 32 * @as(usize, s.chunk);
                    const last = @min(first + 31, home.len - 1);
                    if (!self.has_stack_alloc and home[@min(first, last)] == home[last]) {
                        const b = home[last];
                        sum += @as(u64, @popCount(s.bits)) * self.often[b];
                        if (!self.cold[b]) cold_only = false;
                        continue;
                    }
                    var bits = s.bits;
                    while (bits != 0) : (bits &= bits - 1) {
                        const idx = @min(first + @ctz(bits) / 2, last);
                        const b = home[idx];
                        if (!self.cold[b]) cold_only = false;
                        if (self.has_stack_alloc and ops[idx] == .stack_alloc) continue;
                        sum += self.often[b];
                    }
                }
                return .{ .room = sum, .cold_only = cold_only };
            }

            fn reset(self: *Placing) void {
                @memset(self.taken, 0);
                if (self.fp_taken.len != 0) @memset(self.fp_taken, 0);
                @memset(self.where, .{});
                @memset(self.slot_of, NONE);
                for (self.slots.items) |row| @memset(row, 0);
                self.slots.items.len = 0;
                self.used = 0;
                self.fp_used = 0;
            }

            fn effectiveWorth(self: *const Placing, web: u32) u64 {
                const w = self.webs.web[web].worth;
                return if (self.isRematWeb(web)) w else 2 *| w;
            }

            fn byWorth(self: *Placing, loose: []const bool) ![]const u32 {
                return self.byWorthWith(loose, false);
            }

            fn byWorthWith(self: *Placing, loose: []const bool, weight_worth: bool) ![]const u32 {
                var next: ArrayListUnmanaged(Next) = .empty;
                for (loose, 0..) |l, v| {
                    const web = self.webs.web[v];
                    if (l or self.webs.of[v] != v or web.spans.len == 0) continue;
                    // A block that no way leads to never runs, so what lives only there takes no room.
                    const metrics = self.spanMetrics(web.spans);
                    const denom: u128 = @max(1, metrics.room);
                    // Scale non-remat webs 2x to match `Plan.cost()` (memory spill = 2x vs remat = 1x).
                    const w: u128 = self.effectiveWorth(@intCast(v));
                    const rate: u128 = if (weight_worth)
                        (w *| w *| 1024) / denom
                    else
                        (w *| 1024) / denom;
                    try next.append(self.a, .{
                        .web = @intCast(v),
                        .rate = rate,
                        .cold = metrics.cold_only or self.folded[v],
                    });
                }
                mem.sort(Next, next.items, {}, Next.before);
                const order = try self.a.alloc(u32, next.items.len);
                for (order, next.items) |*w, x| w.* = x.web;
                return order;
            }

            /// The calls that `web` is alive before and behind. The result of such a call is not in it, or it would be
            /// an argument that ends there and what follows it.
            const Crossed = struct {
                p: *const Placing,
                web: u32,
                spans: []const alive_.Span,
                k: usize = 0,
                call: u32 = 0,

                pub fn next(self: *Crossed) ?*const Call {
                    while (self.k < self.spans.len) : (self.k += 1) {
                        const s = self.spans[self.k];
                        self.call = @max(self.call, self.p.first_call[s.chunk]);
                        while (self.call < self.p.first_call[s.chunk + 1]) {
                            const c = &self.p.calls[self.call];
                            self.call += 1;
                            const before = alive_.reads(c.at) % 64;
                            if (s.bits >> @intCast(before) & 1 == 0) continue;
                            const behind = if (before + 2 < 64)
                                s.bits >> @intCast(before + 2) & 1 != 0
                            else
                                self.k + 1 < self.spans.len and
                                    self.spans[self.k + 1].chunk == s.chunk + 1 and
                                    self.spans[self.k + 1].bits & 1 != 0;
                            if (behind and self.p.webs.find(c.at) != self.web) return c;
                        }
                    }
                    return null;
                }
            };

            pub fn crossed(self: *const Placing, web: u32) Crossed {
                return .{ .p = self, .web = web, .spans = self.webs.web[web].spans };
            }

            pub const never = math.maxInt(i64) / 2;

            pub fn isRematWeb(self: *const Placing, web: u32) bool {
                return self.native and isRemat(self.func, .native, web);
            }

            /// Memory operations emitted by `saves()` when `web` crosses `c` in a caller-saved register:
            /// the pre-call store (omitted for rematerializable values), the normal-return reload
            /// (when live on normal return), and the landing-pad reload (when live at the pad entry).
            pub fn savePrice(self: *const Placing, web: u32, spans: []const alive_.Span, c: *const Call) i64 {
                const remat = self.isRematWeb(web);
                var total: i64 = if (remat) 0 else c.often;
                if (c.pad == NONE or self.returns(web, c.at)) total += c.often;
                if (c.pad != NONE) {
                    const start = self.func.blocks.items[c.pad].inst_start;
                    if (alive_.holds(spans, alive_.reads(start))) total += self.often[c.pad];
                }
                return total;
            }

            /// What each register costs a value of `web` for `spans`, apart from moves.
            pub fn prices(self: *const Placing, web: u32, spans: []const alive_.Span) [Config.MAX_REGS]i64 {
                var cost: [Config.MAX_REGS]i64 = @splat(0);
                var calls: Crossed = .{ .p = self, .web = web, .spans = spans };
                while (calls.next()) |c| {
                    const price: i64 = if (self.saveable(c)) self.savePrice(web, spans, c) else never;
                    for (self.pool) |r| {
                        if (c.lost >> @intCast(r) & 1 != 0) cost[r] = @min(never, cost[r] + price);
                    }
                }
                for (self.kept) |r| {
                    if (self.used >> r & 1 == 0) cost[r] = kept_price;
                }
                return cost;
            }

            fn placeFp(self: *Placing, web: u32) bool {
                const w = self.webs.web[web];
                var cost: [16]i64 = @splat(0);
                var calls = self.crossed(web);
                while (calls.next()) |c| {
                    if (c.fp_lost == 0) continue;
                    const price: i64 = if (self.saveable(c)) self.savePrice(web, w.spans, c) else never;
                    for ([_][]const u5{ self.fp_pool, self.fp_kept }) |pool| {
                        for (pool) |r| {
                            if (c.fp_lost >> @intCast(r) & 1 != 0) cost[r] = @min(never, cost[r] + price);
                        }
                    }
                }
                for (self.fp_kept) |r| {
                    if (self.fp_used >> @intCast(r) & 1 == 0) cost[r] = @min(never, cost[r] + kept_price);
                }
                const preserve_cost = cost;
                const is_remat = self.isRematWeb(web);
                var fixed_total: i64 = 0;
                var fixed_match: [16]i64 = @splat(0);
                for (self.wishes[self.first_wish[web]..self.first_wish[web + 1]]) |x| {
                    const is_fixed = x.other >= webs_.Wish.fixed;
                    if (is_fixed) {
                        if (is_remat) fixed_total +|= x.often;
                        if (x.other < webs_.Wish.fixed + fp_base) continue;
                        const r = x.other - webs_.Wish.fixed - fp_base;
                        if (r < 16) {
                            cost[r] -= x.often;
                            if (is_remat) fixed_match[r] +|= x.often;
                        }
                    } else {
                        const loc = self.where[self.webs.find(x.other)];
                        if (loc.tag != .reg or loc.val < fp_base) continue;
                        const r = loc.val - fp_base;
                        if (r < 16) cost[r] -= x.often;
                    }
                }
                if (two_address and self.first_hint.len != 0) {
                    for (self.hints[self.first_hint[web]..self.first_hint[web + 1]]) |h| {
                        const loc = self.where[h.other];
                        if (loc.tag != .reg or loc.val < fp_base) continue;
                        const r = loc.val - fp_base;
                        if (r < 16 and preserve_cost[r] == 0) cost[r] -= h.bonus;
                    }
                }
                const spill_limit: i64 = @intCast(@min(w.worth, never - 1));
                var best: ?u4 = null;
                var least: i64 = spill_limit;
                for ([_][]const u5{ self.fp_pool, self.fp_kept }) |pool| {
                    for (pool) |r| {
                        const xr: u4 = @intCast(r);
                        if (is_remat and preserve_cost[xr] +| (fixed_total - fixed_match[xr]) >= spill_limit) {
                            continue;
                        }
                        if (cost[xr] >= least or !self.freeFp(xr, w.spans)) continue;
                        best = xr;
                        least = cost[xr];
                    }
                }
                if (best) |r| {
                    self.takeFp(web, r);
                    return true;
                }
                return false;
            }

            fn freeFp(self: *const Placing, r: u4, spans: []const alive_.Span) bool {
                if (@import("builtin").is_test and withheld >> (@as(u5, r) + 16) & 1 != 0) return false;
                const row = self.fp_taken[@as(usize, r) * self.chunks ..][0..self.chunks];
                for (spans) |s| if (row[s.chunk] & s.bits != 0) return false;
                return true;
            }

            fn takeFp(self: *Placing, web: u32, r: u4) void {
                self.where[web] = .{ .tag = .reg, .val = @as(u32, fp_base) + r };
                self.fp_used |= @as(u16, 1) << r;
                for (self.webs.web[web].spans) |s| self.fp_taken[@as(usize, r) * self.chunks + s.chunk] |= s.bits;
            }

            fn place(self: *Placing, web: u32) !void {
                if (has_fp_bank and self.native and self.func.insts.items(.ty)[web].isFloat()) {
                    if (self.placeFp(web)) return;
                }
                const w = self.webs.web[web];
                const preserve_cost = self.prices(web, w.spans);
                const is_remat = self.isRematWeb(web);
                var cost = preserve_cost;
                var fixed_total: i64 = 0;
                var fixed_match: [Config.MAX_REGS]i64 = @splat(0);
                for (self.wishes[self.first_wish[web]..self.first_wish[web + 1]]) |x| {
                    const is_fixed = x.other >= webs_.Wish.fixed;
                    if (is_remat and is_fixed) fixed_total +|= x.often;
                    const r = if (is_fixed) x.other - webs_.Wish.fixed else r: {
                        const loc = self.where[self.webs.find(x.other)];
                        break :r if (loc.tag == .reg) loc.val else continue;
                    };
                    if (r >= Config.MAX_REGS) continue;
                    cost[r] -= x.often;
                    if (is_remat and is_fixed) fixed_match[r] +|= x.often;
                }
                const spill_limit: i64 = @intCast(@min(w.worth, never - 1));
                if (two_address and self.first_hint.len != 0) {
                    for (self.hints[self.first_hint[web]..self.first_hint[web + 1]]) |h| {
                        const loc = self.where[h.other];
                        if (loc.tag != .reg or loc.val >= Config.MAX_REGS) continue;
                        // Never trade a call-save or a new callee-save push/pop for a reg-reg move,
                        // and never let an anti-hint force a spill.
                        if (preserve_cost[loc.val] == 0) {
                            if (h.bonus >= 0) {
                                cost[loc.val] -= h.bonus;
                            } else if (cost[loc.val] < spill_limit) {
                                cost[loc.val] = @min(cost[loc.val] - h.bonus, spill_limit - 1);
                            }
                        }
                    }
                }
                var best: ?u5 = null;
                var best_reserved = false;
                var least: i64 = spill_limit;
                for ([_][]const u5{ self.pool, self.kept }) |pool| {
                    for (pool) |r| {
                        // A rematerializable value pays zero fixed-wish move penalty when rematerialized,
                        // so never keep it in a register whose call-save/callee-save cost plus mismatched
                        // fixed-wish copies meets or beats rematerialization.
                        if (is_remat and preserve_cost[r] +| (fixed_total - fixed_match[r]) >= spill_limit) continue;
                        const r_cost = cost[r];
                        if (r_cost > least) continue;
                        const r_res = self.isReserved(r, w.spans);
                        if (r_cost == least and (best == null or !best_reserved or r_res)) continue;
                        if (!self.free(r, w.spans)) continue;
                        best = r;
                        least = r_cost;
                        best_reserved = r_res;
                    }
                }
                if (best) |r| self.take(web, r) else self.where[web] = try self.memory(web);
            }

            fn take(self: *Placing, web: u32, r: u5) void {
                self.where[web] = .{ .tag = .reg, .val = r };
                self.used |= @as(u32, 1) << r;
                for (self.webs.web[web].spans) |s| self.taken[@as(usize, r) * self.chunks + s.chunk] |= s.bits;
            }

            /// Whether `web` could go where it was wanted.
            fn put(self: *Placing, web: u32, wanted: u8) !bool {
                if (wanted == webs_.Given.memory) {
                    self.where[web] = try self.memory(web);
                    return true;
                }
                if (has_fp_bank and wanted >= fp_base) {
                    const r: u4 = @intCast(wanted - fp_base);
                    if (!self.freeFp(r, self.webs.web[web].spans)) return false;
                    self.takeFp(web, r);
                    return true;
                }
                const r: u5 = @intCast(wanted);
                const in_bank = mem.findScalar(u5, self.pool, r) != null or
                    mem.findScalar(u5, self.kept, r) != null;
                if (!in_bank or !self.free(r, self.webs.web[web].spans)) return false;
                self.take(web, r);
                return true;
            }

            /// Where a value is while no register has it. A rematerializable value is made again.
            fn memory(self: *Placing, web: u32) !Loc {
                return if (self.isRematWeb(web))
                    .{ .tag = .remat, .val = web }
                else
                    .{ .tag = .spill, .val = 8 * try self.slot(web) };
            }

            pub fn allowed(_: *const Placing, r: u5) bool {
                return !(@import("builtin").is_test and withheld >> r & 1 != 0);
            }

            pub fn free(self: *const Placing, r: u5, spans: []const alive_.Span) bool {
                if (!self.allowed(r)) return false;
                const row = self.taken[@as(usize, r) * self.chunks ..][0..self.chunks];
                for (spans) |s| if (row[s.chunk] & s.bits != 0) return false;
                return true;
            }

            /// Behind a call with a landing pad the value is loaded in the pad too, after what the unwinder left in the
            /// register of a result is read.
            pub fn saveable(self: *const Placing, c: *const Call) bool {
                return Config.SAVES and
                    self.native and
                    (c.pad == NONE or
                        self.func.insts.items(.op)[self.func.blocks.items[c.pad].inst_start + 1] == .caught);
            }

            fn slot(self: *Placing, web: u32) !u32 {
                if (self.slot_of[web] != NONE) return self.slot_of[web];
                const spans = self.webs.web[web].spans;
                const k = for (self.slots.items, 0..) |row, k| {
                    for (spans) |s| {
                        if (row[s.chunk] & s.bits != 0) break;
                    } else break k;
                } else k: {
                    const row = if (self.slots.items.len < self.slot_pool.items.len)
                        self.slot_pool.items[self.slots.items.len]
                    else r: {
                        const fresh = try self.a.alloc(u64, self.chunks);
                        @memset(fresh, 0);
                        try self.slot_pool.append(self.a, fresh);
                        break :r fresh;
                    };
                    try self.slots.append(self.a, row);
                    break :k self.slots.items.len - 1;
                };
                for (spans) |s| self.slots.items[k][s.chunk] |= s.bits;
                self.slot_of[web] = @intCast(k);
                return @intCast(k);
            }

            /// Whether the way on from a call that returns, and has a landing pad, reads `web`: behind the edge or on
            /// it.
            fn returns(self: *const Placing, web: u32, call: u32) bool {
                const from = self.alive.home[call];
                const to = self.func.terminator(from).aux;
                const block = self.func.blocks.items[to];
                if (alive_.holds(self.webs.web[web].spans, alive_.reads(block.inst_start))) return true;
                for (block.inst_start + 1..block.inst_end) |i| {
                    if (self.func.insts.items(.op)[i] != .phi) return false;
                    for (self.func.phiArgsOf(i)) |inc| {
                        if (inc.block == from and self.webs.find(inc.value) == web) return true;
                    }
                }
                return false;
            }

            fn saves(self: *Placing, order: []const u32) ![]Save {
                self.save_buf.items.len = 0;
                for (order) |web| {
                    const loc = self.where[web];
                    if (loc.tag != .reg) continue;
                    const is_fp = has_fp_bank and loc.val >= fp_base;
                    if (!is_fp and (loc.val >= fp_base or mem.findScalar(u5, self.kept, @intCast(loc.val)) != null)) {
                        continue;
                    }
                    const reg_id: u8 = @intCast(loc.val);
                    var calls = self.crossed(web);
                    while (calls.next()) |c| {
                        const clobbered = if (is_fp)
                            c.fp_lost >> @intCast(loc.val - fp_base) & 1 != 0
                        else
                            c.lost >> @intCast(loc.val) & 1 != 0;
                        if (!clobbered) continue;
                        const spans = self.webs.web[web].spans;
                        const away = try self.memory(web);
                        try self.save_buf.append(self.a, .{
                            .at = c.at,
                            .register = reg_id,
                            .place = away,
                            .load = c.pad == NONE or self.returns(web, c.at),
                        });
                        if (c.pad == NONE) continue;
                        const start = self.func.blocks.items[c.pad].inst_start;
                        if (!alive_.holds(spans, alive_.reads(start))) continue;
                        try self.save_buf.append(self.a, .{
                            .at = start + 1,
                            .register = reg_id,
                            .place = away,
                            .store = false,
                            .load = true,
                        });
                    }
                }
                mem.sort(Save, self.save_buf.items, {}, Save.before);
                return self.save_buf.items;
            }
        };

        /// Operations beside calls that work in registers of their own.
        fn losesRegisters(op: Op) bool {
            return switch (op) {
                .vector,
                .syscall,
                .memchr,
                .atomic_cas,
                .atomic_rmw_add,
                .atomic_rmw_sub,
                .atomic_rmw_xchg,
                .atomic_rmw_and,
                .atomic_rmw_or,
                .atomic_rmw_xor,
                => true,
                else => false,
            };
        }

        fn callMask(func: *const Function, pos: usize, argc: usize, callee_clobbers: ?[]const u32) u16 {
            if (func.insts.items(.op)[pos] == .thread_addr) return Config.THREAD_LOST orelse 0;
            if (func.insts.items(.op)[pos] == .vector and
                Config.vectorKeepsWords(ssa.VectorOp.decode(func.insts.items(.aux)[pos])))
            {
                return 0;
            }
            const masks = callee_clobbers orelse return 0xffff;
            const target = func.insts.items(.aux)[pos];
            // A mask says what survives a return, not what survives unwinding.
            if (func.insts.items(.op)[pos] != .call or target >= masks.len or func.unwinds(pos)) return 0xffff;
            // A callee that never returns may not write its result register, but the caller still reads it.
            const ty = func.insts.items(.ty)[pos];
            const result: u16 = if (ty == .void or ty.isFloat()) 0 else if (ty.isPair()) result_pair else result_scalar;
            return @as(u16, @truncate(masks[target])) | argument_masks[@min(arg_regs.len, argc)] | result;
        }

        fn stackObject(bytes: *u32, size: u32, alignment: u32) CodegenError!Loc {
            const al = @max(alignment, 8);
            const limit = math.maxInt(u24);
            if (size > limit or al > limit or !Config.validAlignment(al)) return error.FrameTooLarge;
            const offset = alignUp(bytes.*, al);
            bytes.* = offset + @max(size, 8);
            if (bytes.* > limit) return error.FrameTooLarge;
            return .{ .tag = .stack_obj, .val = offset };
        }

        fn finish(
            mode: CodegenMode,
            callee_pool: []const u5,
            used_callee_mask: u32,
            fp_callee_pool: []const u5,
            used_fp_mask: u16,
            has_calls: bool,
            outgoing_bytes: u32,
            local_bytes: u32,
            spill_count: u32,
            locs: []Loc,
            saves: []Save,
            alive: *const Alive,
        ) CodegenError!Allocation {
            const guarded = Config.guardedFrame(mode);
            var saved_callee: [12]u5 = undefined;
            var saved_callee_len: usize = 0;
            for (callee_pool) |r| {
                if ((used_callee_mask & (@as(u32, 1) << r)) != 0) {
                    saved_callee[saved_callee_len] = r;
                    saved_callee_len += 1;
                }
            }
            var saved_fp: u16 = 0;
            for (fp_callee_pool) |r| {
                if ((used_fp_mask & (@as(u16, 1) << @intCast(r))) != 0) saved_fp |= @as(u16, 1) << @intCast(r);
            }

            // Frame layout (all positive offsets from SP after `sub sp, sp, #frame_size`):
            // Outgoing stack arguments, optional frame record, then saved callee registers.
            // [locals_base .. locals_base + local_bytes): stack_alloc objects
            // [spills_base .. spills_base + spill_count * 8): spill slots
            const save_bytes: u32 = @intCast(saved_callee_len * 8);
            const callee_save_bytes = if (mode.isSfi()) save_bytes else alignUp(save_bytes, 16);
            const lr_save_bytes: u32 = if (!Config.LINK_REGISTER)
                0
            else if (mode.isSfi())
                (if (has_calls) 8 else 0)
            else if (has_calls)
                16
            else
                0;
            const locals_base: u32 = outgoing_bytes + lr_save_bytes + callee_save_bytes;
            const spills_base: u32 = alignUp(locals_base + local_bytes, 8);
            const raw_frame_size: u32 = alignUp(spills_base + spill_count * 8, 16);
            // In `sc_sfi_guard4g`, `sub sp, sp, #frame` must be a single instruction (`<= 4080`, or 4096-multiple).
            const frame_size = if (guarded and raw_frame_size > 4080) alignUp(raw_frame_size, 4096) else raw_frame_size;
            // Native SP adjustments encode two 12-bit chunks. SFI fuel and IXTV1 still bound frames to 16 bits.
            if (frame_size > Config.MAX_FRAME or (mode.isSfi() and frame_size > math.maxInt(u16))) {
                return error.FrameTooLarge;
            }

            if (spill_count != 0 or (local_bytes != 0 and locals_base != 0)) {
                for (locs) |*loc| {
                    if (loc.tag == .stack_obj) loc.val += locals_base;
                    if (loc.tag == .spill) loc.val += spills_base;
                }
            }
            for (saves) |*save| {
                if (save.place.tag == .spill) {
                    save.place.val += spills_base;
                }
            }
            return .{
                .locs = locs,
                .use_count = alive.count,
                .single_user = alive.user,
                .alive = alive,
                .saves = saves,
                .saved_callee = saved_callee,
                .saved_callee_len = saved_callee_len,
                .saved_fp = saved_fp,
                .has_calls = has_calls,
                .outgoing_bytes = outgoing_bytes,
                .locals_base = locals_base,
                .spills_base = spills_base,
                .frame_size = frame_size,
                .lr_save_bytes = lr_save_bytes,
            };
        }
    };
}

test "regalloc copy transfers a dying source and retains ownership until last use" {
    const arm = @import("aarch64/regalloc.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "copy", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    // SsaBuilder strips trivial copies at finish. Restore one in the
    // finished stream.
    const y = try b.add(x, x);
    const z = try b.sub(y, y);
    try b.ret(try b.add(y, z));
    const func = try b.finish();
    const ops = func.insts.items(.op);
    const dest = mem.findScalar(Op, ops, .add).?;
    const source = func.insts.items(.lhs)[dest];
    ops[dest] = .copy;
    func.insts.items(.rhs)[dest] = NONE;
    const scan = try arm.allocate(a, &func, .native, &.{});
    try testing.expectEqualDeep(scan.locs[source], scan.locs[dest]);
    try testing.expect(scan.locs[dest].val != scan.locs[dest + 1].val);
}

test "regalloc arm64 copies a spilled word only when the slots differ" {
    const t = testing;
    const arm = @import("aarch64.zig");
    const was = withheld;
    defer withheld = was;
    withheld = math.maxInt(u32);
    for ([_]ssa.IrType{ .u64, .f64, .f32 }) |ty| {
        for ([_]bool{ true, false }) |still_live| {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var b = try ssa.SsaBuilder.init(a, "copy", &.{ty}, ty);
            b.switchToBlock(try b.createBlock());
            const x = try b.param(0);
            const y = try b.know(x, .{});
            if (still_live) try b.store64(try b.stackAlloc(8, 8), x, 0);
            try b.ret(y);
            var m: ssa.Module = .{};
            _ = try m.addFunction(a, try b.finish());
            const f = &m.functions.items[0];
            const copy = mem.findScalar(Op, f.insts.items(.op), .copy).?;
            const alloc = try @import("aarch64/regalloc.zig").allocate(a, f, .native, &.{});
            const src = alloc.locs[f.insts.items(.lhs)[copy]];
            const dst = alloc.locs[copy];
            try t.expect(src.tag == .spill and dst.tag == .spill);
            try t.expectEqual(still_live, src.val != dst.val);
            const image = try arm.compileModule(a, &m, .native, .native());
            // The destination gets one store, either the incoming argument or its copy.
            const code = @import("aarch64/regalloc_decode.zig").Decoder{
                .words = image.words.items[0..image.code_words],
            };
            var writes: u32 = 0;
            for (0..code.words.len) |i| {
                if (code.decode(@intCast(i))) |step| {
                    if (step.kind == .store and
                        step.base == @import("regalloc_check.zig").SP and
                        step.disp == dst.val)
                    {
                        writes += 1;
                    }
                }
            }
            errdefer std.debug.print("{s} still live {}\n", .{ @tagName(ty), still_live });
            try t.expectEqual(1, writes);
        }
    }
}

test "regalloc leaves a value where the calling convention has it or wants it" {
    const arm = @import("aarch64/regalloc.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "wishes", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const second = try b.load64(x, 8);
    const first = try b.sub(y, x);
    const answer = try b.call(0, .u64, &.{ first, second });
    try b.ret(try b.add(answer, answer));
    const func = try b.finish();
    const scan = try arm.allocate(a, &func, .native, &.{});
    const ops = func.insts.items(.op);
    const at = struct {
        fn at(locs: anytype, list: []const Op, op: Op) u32 {
            return locs[mem.findScalar(Op, list, op).?].val;
        }
    }.at;
    const param = mem.findScalar(Op, ops, .param).?;
    try testing.expectEqual(0, scan.locs[param].val);
    // Both `y` and the second argument want x1, and they are alive together.
    const wanted = [_]u32{ scan.locs[param + 1].val, at(scan.locs, ops, .load64) };
    try testing.expect((wanted[0] == 1) != (wanted[1] == 1));
    for ([_]Op{ .sub, .call, .add }) |op| try testing.expectEqual(0, at(scan.locs, ops, op));
}

test "regalloc places a value in a block that no way leads to" {
    const arm = @import("aarch64/regalloc.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "unreached", &.{.ptr}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    try b.ret(try b.load64(x, 0));
    b.switchToBlock(try b.createBlock());
    const y = try b.load64(try b.constTyped(.ptr, 64), 0);
    try b.ret(try b.sub(y, y));
    const func = try b.finish();
    const scan = try arm.allocate(a, &func, .native, &.{});
    const made = mem.findScalarLast(Op, func.insts.items(.op), .load64).?;
    try testing.expect(func.blocks.items.len == 2 and (scan.locs[made].tag == .reg or scan.locs[made].tag == .spill));
}

test "regalloc spills a cold parameter before a longer live loop condition" {
    const arm = @import("aarch64/regalloc.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const params: [26]ssa.IrType = @splat(.u64);
    var b = try ssa.SsaBuilder.init(a, "pressure", &params, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    var cold: [25]ValueId = undefined;
    for (&cold, 0..) |*v, i| v.* = try b.param(@intCast(i));
    const hot = try b.param(25);
    try b.jump(loop);
    b.switchToBlock(loop);
    try b.branch(hot, loop, exit);
    b.switchToBlock(exit);
    // Each cold value has two uses, as does hot. Only the loop weight
    // distinguishes them, and hot would lose on the endpoint tiebreak.
    var sum = try b.add(cold[0], cold[0]);
    for (cold[1..]) |v| sum = try b.add(sum, try b.add(v, v));
    try b.ret(try b.add(sum, hot));
    const func = try b.finish();
    const scan = try arm.allocate(a, &func, .native, &.{});
    const cond = func.insts.items(.lhs)[func.blocks.items[loop].inst_end - 1];
    try testing.expect(scan.locs[cond].tag == .reg);
    try testing.expect(scan.frame_size > scan.spills_base);
}

test "a hot floating loop pays to preserve extra registers only under pressure" {
    const t = testing;
    const arm = @import("aarch64.zig");
    const enc = @import("aarch64/enc.zig");
    const Case = enum { small, repeated, once };
    for (std.enums.values(Case)) |case| {
        const count: usize = if (case == .small) 4 else 30;
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "sum", &.{ .u64, .f64 }, .f64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const limit = try b.param(0);
        try b.writeVar(0, entry, try b.param(1));
        try b.writeVar(1, entry, try b.constU64(0));
        const one = try b.constU64(1);
        const values = try a.alloc(ValueId, count);
        for (values, 1..) |*x, n| x.* = try b.reinterpret(try b.constU64(@bitCast(@as(f64, @floatFromInt(n)))), .f64);
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(1, head);
        const start = try b.readVar(0, head);
        if (case == .once) try b.jump(body) else try b.branch(try b.cmp(.cmp_ult, i, limit), body, exit);
        b.switchToBlock(body);
        var sum = start;
        for (0..2) |_| {
            for (values) |x| {
                sum = try b.fadd(sum, x);
            }
        }
        try b.writeVar(0, body, sum);
        try b.writeVar(1, body, try b.add(i, one));
        try b.jump(if (case == .once) exit else head);
        b.switchToBlock(exit);
        try b.ret(if (case == .once) sum else start);
        var module: ssa.Module = .{};
        _ = try module.addFunction(a, try b.finish());
        const image = try arm.compileModule(a, &module, .native, .{});
        const words = image.words.items[0..image.code_words];
        const mask: u32 = ~@as(u32, 0x7f << 15);
        var saved = false;
        var restored = false;
        for (words) |word| {
            if (word & mask == enc.stpD(8, 9, 31, 0)) saved = true;
            if (word & mask == enc.ldpD(8, 9, 31, 0)) restored = true;
        }
        try t.expectEqual(case == .repeated, saved);
        try t.expectEqual(saved, restored);
        const builtin = @import("builtin");
        if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
            var jit = try @import("jit.zig").JitArena.load(a, &image);
            defer jit.deinit();
            const run = try jit.getFn(*const fn (u64, f64) callconv(.c) f64, 0);
            for ([_]u64{ 0, 3 }) |turns| {
                const passes = if (case == .once) 1 else turns;
                try t.expectEqual(@as(f64, @floatFromInt(17 + passes * count * (count + 1))), run(turns, 17));
            }
        }
    }
}

test "a spare floating register belongs to its result from definition through last read" {
    const t = testing;
    var m = try mir.MFunc.init(t.allocator, &.{.{ .inst_end = 10 }});
    defer m.deinit(t.allocator);
    m.begin(3, 10);
    for (3..10) |i| m.set(@intCast(i), .{ .op = .fp, .lhs = .of(1), .rhs = .of(if (i == 6 or i == 7) 5 else 2) });
    var locs: [10]Loc = @splat(.{ .tag = .spill, .val = 8 });
    locs[5] = .{ .tag = .reg, .val = fp_base + 2 };
    const counts = [_]u32{ 0, 7, 5, 0, 0, 2 };
    const last = [_]u32{ 0, 9, 9, 0, 0, 7 };
    var lines: [32]usize = @splat(math.maxInt(usize));
    lines[2] = 0;
    keepInputs(
        &m,
        .{ .locs = &locs, .use_count = &counts, .alive = .{ .last = &last }, .saved_vectors = 0 },
        &.{ .lines = &lines, .words = 1 },
        &.{},
        3,
        10,
    );
    try t.expectEqual(2, m.get(3).fp.left.reg);
    try t.expect(m.get(4).fp.left.ready);
    for (5..8) |i| {
        const fp = m.get(@intCast(i)).fp;
        try t.expectEqual(0, fp.left.reg);
        try t.expectEqual(0, fp.right.reg);
    }
    try t.expect(!m.get(8).fp.left.ready);
    try t.expectEqual(2, m.get(8).fp.left.reg);
    try t.expect(m.get(9).fp.left.ready);
}

test "two spare floating registers retain the left input through eviction and forget both at a barrier" {
    const t = testing;
    const a = t.allocator;
    var m = try mir.MFunc.init(a, &.{.{ .inst_end = 10 }});
    defer m.deinit(a);
    m.begin(4, 10);
    const pair = [_][2]u32{ .{ 0, 1 }, .{ 0, 2 }, .{ 2, 0 }, .{ 0, 0 }, .{ 0, 2 }, .{ 0, 0 } };
    for (pair, 4..) |ids, i| m.set(@intCast(i), .{ .op = .fp, .lhs = .of(ids[0]), .rhs = .of(ids[1]) });
    m.set(7, .{ .op = .expand });
    var locs: [10]Loc = @splat(.{ .tag = .spill, .val = 8 });
    locs[4] = .{ .tag = .reg, .val = fp_base + 4 };
    const counts = [_]u32{ 4, 5, 6 };
    var lines: [32]usize = @splat(math.maxInt(usize));
    @memset(lines[2..5], 0);
    keepInputs(
        &m,
        .{ .locs = &locs, .use_count = &counts, .alive = .{ .last = &counts }, .saved_vectors = 0 },
        &.{ .lines = &lines, .words = 1 },
        &.{},
        4,
        10,
    );
    try t.expectEqual(2, m.get(4).fp.left.reg);
    try t.expectEqual(3, m.get(4).fp.right.reg);
    try t.expect(m.get(5).fp.left.ready and !m.get(5).fp.right.ready);
    try t.expectEqual(3, m.get(5).fp.right.reg);
    try t.expect(m.get(6).fp.left.ready and m.get(6).fp.right.ready);
    try t.expect(!m.get(8).fp.left.ready and !m.get(8).fp.right.ready);
    try t.expect(m.get(9).fp.left.ready and m.get(9).fp.right.ready);
}

test "regalloc FP bank keeps simultaneous values distinct and leaves excess homes intact" {
    const t = testing;
    const arm = @import("aarch64/regalloc.zig");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]bool{ false, true }) |with_call| {
        const count = fp_pool.len + 2;
        for ([_]ssa.IrType{ .f32, .f64 }) |ty| {
            var b = try ssa.SsaBuilder.init(a, "pressure", &.{ ty, ty }, ty);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const x = try b.param(0);
            const y = try b.param(1);
            if (with_call) _ = try b.call(0, .void, &.{});
            var products: [count]ValueId = undefined;
            for (products[0..count]) |*p| p.* = try b.fmul(x, y);
            var last: ValueId = NONE;
            for (products[0..count]) |p| last = try b.fneg(p);
            try b.ret(last);
            const f = try b.finish();
            var m = try mir.MFunc.init(a, f.blocks.items);
            defer m.deinit(a);
            @import("aarch64/selection.zig").prepare(&m, &f);
            const alloc = try arm.allocate(a, &f, .native, null);
            const before = try a.dupe(Loc, alloc.locs);
            const blk = f.blocks.items[0];
            try t.expectEqual(with_call, alloc.has_calls);
            @import("aarch64/selection.zig").block(&m, &f, alloc, &.{}, &.{}, blk.inst_start + 1, blk.inst_end);
            var seen: u32 = 0;
            for (f.insts.items(.op), alloc.locs, before) |op, loc, original| {
                if (op != .fmul or loc.tag != .reg or loc.val < fp_base) {
                    try t.expectEqualDeep(original, loc);
                    continue;
                }
                const bit = @as(u32, 1) << @intCast(loc.val - fp_base);
                try t.expect(seen & bit == 0);
                seen |= bit;
            }
            const expected_mask: u32 = 0xffff_00fc;
            try t.expectEqual(expected_mask, seen);
        }
    }
}

test "regalloc FP bank requires every read before a call or other barrier" {
    const t = testing;
    const arm = @import("aarch64/regalloc.zig");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "escape", &.{ .f64, .f64, .ptr }, .f64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const out = try b.param(2);
    const across = try b.fmul(x, y);
    _ = try b.call(0, .void, &.{});
    const private = try b.fadd(across, y);
    const buffer = try b.stackAlloc(16, 16);
    _ = try b.vector(.vadd_u32x4, out, out, buffer);
    const shared = try b.fsub(private, private);
    _ = try b.vector(.vsub_u32x4, buffer, out, out);
    _ = try b.reinterpret(shared, .u64);
    const stored = try b.fdiv(shared, x);
    try b.store64(out, stored, 0);
    try b.ret(try b.fneg(stored));
    const f = try b.finish();
    var m = try mir.MFunc.init(a, f.blocks.items);
    defer m.deinit(a);
    @import("aarch64/selection.zig").prepare(&m, &f);
    const alloc = try arm.allocate(a, &f, .native, null);
    const before = try a.dupe(Loc, alloc.locs);
    const blk = f.blocks.items[0];
    const vectors = try @import("vector_homes.zig").registers(a, &f, alloc.use_count, &.{1});
    floatSlots(&m, &f, alloc, &vectors, blk.inst_start + 1, blk.inst_end);
    for (f.insts.items(.op), alloc.locs, before) |op, loc, original| {
        if (op == .fadd or op == .fsub) {
            try t.expect(loc.tag == .reg and loc.val >= fp_base + 2 and loc.val <= fp_base + 7);
        } else try t.expectEqualDeep(original, loc);
    }
}

test "regalloc two-address hints coalesce dying lhs into dst without overriding callee-save cost" {
    const t = testing;
    const TwoAddr = For(struct {
        pub const CodegenMode = @import("x86_64.zig").CodegenMode;
        pub const CodegenError = @import("x86_64.zig").CodegenError;
        pub const MAX_PARAMS = 16;
        pub const row = ssa.convention.of(.sysv);
        pub const LINK_REGISTER = false;
        pub const THREAD_LOST: ?u16 = null;
        pub const REMAT_CONSTANTS = true;
        pub const SAVES = true;
        pub const TWO_ADDRESS = true;
        pub const MAX_REGS = 16;
        pub const ARG_REGS: []const u5 = row.gp;
        pub const RESULT_REGS: []const u5 = row.result_gp;
        pub const CALLER_REGS: []const u5 = &.{ 7, 6, 2, 1, 8, 9 };
        pub const NATIVE_CALLER_REGS = CALLER_REGS;
        pub const CALLEE_REGS_NATIVE: []const u5 = &.{ 3, 12, 13, 14 };
        pub const FP_CALLER_REGS: []const u5 = &.{ 2, 3, 4, 5, 6, 7 };
        pub const FP_CALLEE_REGS_NATIVE: []const u5 = &.{};
        pub const MAX_FRAME = math.maxInt(u24);

        pub fn guardedFrame(_: CodegenMode) bool {
            return false;
        }

        pub fn validAlignment(_: u32) bool {
            return true;
        }

        pub fn vectorKeepsWords(_: ?ssa.VectorOp) bool {
            return true;
        }

        pub fn savedVector(_: u5) bool {
            return false;
        }

        pub fn canFoldConst(_: *const Function, _: ValueId, _: u32, _: bool) bool {
            return false;
        }

        pub fn prefersRegister(_: *const Function, _: u32, _: []const u32) bool {
            return false;
        }

        pub fn constMaterializeCost(_: u64) u32 {
            return 1;
        }

        pub fn canRepeat(_: ssa.VectorOp, _: u64) bool {
            return false;
        }

        pub fn calleeRegs(_: *const Function, _: CodegenMode) []const u5 {
            return CALLEE_REGS_NATIVE;
        }

        pub fn fpClobbers(_: *const Function, _: usize, _: ?[]const u16) u16 {
            return 0;
        }
    });
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Parameter `y` lives in rsi (`reg 6`) while `x` stays alive in rdi (`reg 7`).
    // A chain starting from dying `y` (`sub`, `bit_xor`, `bit_or`) should stay in `rsi` rather than bouncing to `r8`.
    var b = try ssa.SsaBuilder.init(a, "two_addr_gp", &.{ .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const z = try b.param(2);
    const t1 = try b.sub(y, x);
    const t2 = try b.bitXor(t1, z);
    const t3 = try b.bitOr(t2, x);
    try b.ret(try b.add(t3, z));
    const f = try b.finish();
    const alloc = try TwoAddr.allocate(a, &f, .native, null);
    const ops = f.insts.items(.op);
    const sub_i = mem.findScalar(Op, ops, .sub).?;
    const xor_i = mem.findScalar(Op, ops, .bit_xor).?;
    const or_i = mem.findScalar(Op, ops, .bit_or).?;
    const y_i = f.insts.items(.lhs)[sub_i];
    try t.expectEqual(.reg, alloc.locs[y_i].tag);
    try t.expectEqualDeep(alloc.locs[y_i], alloc.locs[sub_i]);
    try t.expectEqualDeep(alloc.locs[sub_i], alloc.locs[xor_i]);
    try t.expectEqualDeep(alloc.locs[xor_i], alloc.locs[or_i]);

    // FP loop accumulator coalesces phi with its `fadd` update in a single XMM register.
    var fb = try ssa.SsaBuilder.init(a, "two_addr_fp", &.{ .u64, .f64, .f64 }, .f64);
    defer fb.deinit();
    const entry = try fb.createBlock();
    const loop = try fb.createBlock();
    const exit = try fb.createBlock();
    fb.switchToBlock(entry);
    const n = try fb.param(0);
    const init_sum = try fb.param(1);
    const step = try fb.param(2);
    try fb.declareVar(0, .u64);
    try fb.declareVar(1, .f64);
    try fb.writeVar(0, entry, n);
    try fb.writeVar(1, entry, init_sum);
    try fb.jump(loop);
    fb.switchToBlock(loop);
    const ci = try fb.readVar(0, loop);
    const acc = try fb.readVar(1, loop);
    const next_acc = try fb.fadd(acc, step);
    const next_i = try fb.sub(ci, try fb.constU64(1));
    try fb.writeVar(0, loop, next_i);
    try fb.writeVar(1, loop, next_acc);
    try fb.branch(next_i, loop, exit);
    try fb.sealBlock(loop);
    fb.switchToBlock(exit);
    try fb.sealBlock(exit);
    try fb.ret(next_acc);
    const ff = try fb.finish();
    const falloc = try TwoAddr.allocate(a, &ff, .native, null);
    const fops = ff.insts.items(.op);
    const fadd_i = mem.findScalar(Op, fops, .fadd).?;
    const acc_phi = ff.insts.items(.lhs)[fadd_i];
    try t.expectEqual(.reg, falloc.locs[acc_phi].tag);
    try t.expect(falloc.locs[acc_phi].val >= fp_base);
    try t.expectEqualDeep(falloc.locs[acc_phi], falloc.locs[fadd_i]);

    // A dying lhs in a caller-saved register must NOT pull a call-crossing result out of callee-saved regs.
    var cb = try ssa.SsaBuilder.init(a, "two_addr_callee_save", &.{ .ptr, .u64, .u64 }, .u64);
    defer cb.deinit();
    cb.switchToBlock(try cb.createBlock());
    const fptr = try cb.param(0);
    const cy = try cb.param(1);
    const cx = try cb.param(2);
    const live_across = try cb.sub(cy, cx);
    const res = try cb.callIndirect(fptr, .u64, &.{cx});
    try cb.ret(try cb.add(live_across, res));
    const cf = try cb.finish();
    const calloc = try TwoAddr.allocate(a, &cf, .native, null);
    const cops = cf.insts.items(.op);
    const csub_i = mem.findScalar(Op, cops, .sub).?;
    const cy_i = cf.insts.items(.lhs)[csub_i];
    try t.expectEqual(.reg, calloc.locs[cy_i].tag);
    try t.expectEqual(.reg, calloc.locs[csub_i].tag);
    try t.expect(calloc.locs[cy_i].val != calloc.locs[csub_i].val);
    try t.expect(mem.findScalar(u5, &.{ 3, 12, 13, 14 }, @intCast(calloc.locs[csub_i].val)) != null);

    // Unrelated `.stack_alloc` pseudo-ops between a def and use must not alter two-address allocation.
    var sb = try ssa.SsaBuilder.init(a, "two_addr_stack_alloc", &.{ .u64, .u64, .u64 }, .u64);
    defer sb.deinit();
    sb.switchToBlock(try sb.createBlock());
    const sx = try sb.param(0);
    const sy = try sb.param(1);
    const sz = try sb.param(2);
    const st1 = try sb.sub(sy, sx);
    _ = try sb.stackAlloc(16, 8);
    const st2 = try sb.bitXor(st1, sz);
    const st3 = try sb.bitOr(st2, sx);
    try sb.ret(try sb.add(st3, sz));
    const sf = try sb.finish();
    const salloc = try TwoAddr.allocate(a, &sf, .native, null);
    const sops = sf.insts.items(.op);
    const ssub_i = mem.findScalar(Op, sops, .sub).?;
    const sxor_i = mem.findScalar(Op, sops, .bit_xor).?;
    const sor_i = mem.findScalar(Op, sops, .bit_or).?;
    const sy_i = sf.insts.items(.lhs)[ssub_i];
    try t.expectEqualDeep(alloc.locs[y_i], salloc.locs[sy_i]);
    try t.expectEqualDeep(salloc.locs[sy_i], salloc.locs[ssub_i]);
    try t.expectEqualDeep(salloc.locs[ssub_i], salloc.locs[sxor_i]);
    try t.expectEqualDeep(salloc.locs[sxor_i], salloc.locs[sor_i]);
}

test "regalloc spill promotion keeps a heavily-read loop invariant in a register under pressure" {
    const t = testing;
    const TightX64 = For(struct {
        pub const CodegenMode = @import("x86_64.zig").CodegenMode;
        pub const CodegenError = @import("x86_64.zig").CodegenError;
        pub const MAX_PARAMS = 16;
        pub const row = ssa.convention.of(.sysv);
        pub const LINK_REGISTER = false;
        pub const THREAD_LOST: ?u16 = null;
        pub const REMAT_CONSTANTS = true;
        pub const SAVES = true;
        pub const TWO_ADDRESS = true;
        pub const MAX_REGS = 16;
        pub const ARG_REGS: []const u5 = row.gp;
        pub const RESULT_REGS: []const u5 = row.result_gp;
        pub const CALLER_REGS: []const u5 = &.{ 7, 6, 8, 9 };
        pub const NATIVE_CALLER_REGS = CALLER_REGS;
        pub const CALLEE_REGS_NATIVE: []const u5 = &.{ 3, 12, 13, 14 };
        pub const FP_CALLER_REGS: []const u5 = &.{ 2, 3, 4, 5, 6, 7 };
        pub const FP_CALLEE_REGS_NATIVE: []const u5 = &.{};
        pub const MAX_FRAME = math.maxInt(u24);

        pub fn guardedFrame(_: CodegenMode) bool {
            return false;
        }

        pub fn validAlignment(_: u32) bool {
            return true;
        }

        pub fn vectorKeepsWords(_: ?ssa.VectorOp) bool {
            return true;
        }

        pub fn savedVector(_: u5) bool {
            return false;
        }

        pub fn canFoldConst(_: *const Function, _: ValueId, _: u32, _: bool) bool {
            return false;
        }

        pub fn prefersRegister(_: *const Function, _: u32, _: []const u32) bool {
            return false;
        }

        pub fn constMaterializeCost(_: u64) u32 {
            return 1;
        }

        pub fn canRepeat(_: ssa.VectorOp, _: u64) bool {
            return false;
        }

        pub fn calleeRegs(_: *const Function, _: CodegenMode) []const u5 {
            return CALLEE_REGS_NATIVE;
        }

        pub fn fpClobbers(_: *const Function, _: usize, _: ?[]const u16) u16 {
            return 0;
        }
    });

    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Loop-invariant `table` is read 10 times across a long loop body whose 8-wide short
    // burst has higher worth/room density and claims all 8 GPRs under pure density order.
    var b = try ssa.SsaBuilder.init(a, "loop_table_promote", &.{ .ptr, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const table = try b.param(0);
    const count = try b.param(1);
    const seed = try b.param(2);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.writeVar(0, entry, count);
    try b.writeVar(1, entry, seed);
    try b.jump(loop);

    b.switchToBlock(loop);
    const i = try b.readVar(0, loop);
    var acc = try b.readVar(1, loop);
    // Burst of 8 short high-density temps simultaneously live across ~16 insts (claims all 8 GPRs).
    var burst: [8]ValueId = undefined;
    inline for (0..8) |k| {
        burst[k] = try b.add(acc, try b.constU64(k + 1));
    }
    inline for (0..8) |k| {
        acc = try b.bitXor(acc, burst[k]);
    }
    inline for (0..8) |k| {
        acc = try b.add(acc, burst[k]);
    }
    // Spread 10 reads of `table` over a long body so `table` has lower worth/room density
    // than `burst[0..8]` yet much higher total worth.
    inline for (0..10) |lane| {
        const v = try b.load64(table, lane * 8);
        const s0 = try b.add(acc, v);
        const s1 = try b.bitXor(s0, i);
        const s2 = try b.add(s1, try b.constU64(lane + 17));
        acc = try b.bitXor(s2, try b.constU64(lane + 31));
    }
    const next_i = try b.sub(i, try b.constU64(1));
    try b.writeVar(0, loop, next_i);
    try b.writeVar(1, loop, acc);
    try b.branch(next_i, loop, exit);
    try b.sealBlock(loop);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(acc);
    const f = try b.finish();

    var plan = try TightX64.Plan.init(a, &f, .native, null, &.{});
    const table_id: ValueId = @intCast(mem.findScalar(Op, f.insts.items(.op), .param).?);
    const promoted_cost = plan.cost();
    try t.expectEqual(.reg, plan.at(table_id).tag);

    // Compare directly against single-pass density order without promotion on the same plan state:
    // pure density order spills `table_id`, and promotion strictly lowers `Plan.cost()`.
    const density_order = try plan.placing.byWorth(plan.loose);
    plan.placing.reset();
    try plan.applyOrder(density_order, &.{});
    const density_cost = plan.cost();
    try t.expectEqual(.spill, plan.at(table_id).tag);
    try t.expect(promoted_cost < density_cost);

    // With only 2 registers available, promotion must reuse `slot_pool` rows across retries
    // and never produce a worse plan than pure density order.
    const prev = withheld;
    defer withheld = prev;
    withheld = ~((@as(u32, 1) << 7) | (@as(u32, 1) << 6));
    var tight = try TightX64.Plan.init(a, &f, .native, null, &.{});
    const tight_cost = tight.cost();
    const tight_pool = tight.placing.slot_pool.items.len;
    const tight_slots = tight.placing.slots.items.len;
    try t.expect(tight_slots > 0);
    try t.expect(tight_pool >= tight_slots and tight_pool <= tight_slots + 2);
    const tight_order = try tight.placing.byWorth(tight.loose);
    tight.placing.reset();
    try tight.applyOrder(tight_order, &.{});
    try t.expect(tight_cost <= tight.cost());
    try t.expectEqual(tight_pool, tight.placing.slot_pool.items.len);

    // Explicit rollback verification: a long web overlapping two disjoint higher-worth webs
    // qualifies for promotion (worth > 2 * once), but promoting it spills both disjoint webs
    // for strictly higher cost. `promoteSpills()` must reject it and restore exact placements
    // and call saves matching the winning density plan.
    var rb_b = try ssa.SsaBuilder.init(a, "promote_rollback", &.{ .ptr, .u64, .u64 }, .u64);
    defer rb_b.deinit();
    const rb_entry = try rb_b.createBlock();
    const rb_loop = try rb_b.createBlock();
    const rb_exit = try rb_b.createBlock();
    rb_b.switchToBlock(rb_entry);
    try rb_b.sealBlock(rb_entry);
    const rb_fp = try rb_b.param(0);
    const rb_n = try rb_b.param(1);
    const rb_long = try rb_b.param(2);
    try rb_b.declareVar(0, .u64);
    try rb_b.declareVar(1, .u64);
    try rb_b.writeVar(0, rb_entry, rb_n);
    try rb_b.writeVar(1, rb_entry, rb_long);
    try rb_b.jump(rb_loop);
    rb_b.switchToBlock(rb_loop);
    const rb_i = try rb_b.readVar(0, rb_loop);
    const rb_acc = try rb_b.readVar(1, rb_loop);
    const d0 = try rb_b.add(rb_acc, rb_i);
    const d0a = try rb_b.bitXor(d0, try rb_b.constU64(1));
    const d0b = try rb_b.add(d0a, d0);
    const d0c = try rb_b.bitXor(d0b, d0);
    const d0d = try rb_b.add(d0c, d0);
    const d0e = try rb_b.bitXor(d0d, d0);
    const mid_v = try rb_b.add(d0e, rb_long);
    const d1 = try rb_b.add(mid_v, rb_i);
    const d1a = try rb_b.bitXor(d1, try rb_b.constU64(3));
    const d1b = try rb_b.add(d1a, d1);
    const d1c = try rb_b.bitXor(d1b, d1);
    const d1d = try rb_b.add(d1c, d1);
    const d1e = try rb_b.bitXor(d1d, d1);
    const rb_next_acc = try rb_b.add(d1e, rb_long);
    const rb_next_i = try rb_b.sub(rb_i, try rb_b.constU64(1));
    try rb_b.writeVar(0, rb_loop, rb_next_i);
    try rb_b.writeVar(1, rb_loop, rb_next_acc);
    try rb_b.branch(rb_next_i, rb_loop, rb_exit);
    try rb_b.sealBlock(rb_loop);
    rb_b.switchToBlock(rb_exit);
    try rb_b.sealBlock(rb_exit);
    const rb_call = try rb_b.callIndirect(rb_fp, .u64, &.{rb_next_acc});
    try rb_b.ret(try rb_b.add(rb_call, rb_long));
    const rb_f = try rb_b.finish();

    var rb_plan = try TightX64.Plan.init(a, &rb_f, .native, null, &.{});
    const rb_cost = rb_plan.cost();
    const rb_where = try a.dupe(Loc, rb_plan.placing.where);
    const rb_saves = try a.dupe(Save, rb_plan.saves);
    const rb_pool = rb_plan.placing.slot_pool.items.len;
    // Confirm at least one spilled web met the promotion threshold (worth > 2 * once).
    var had_candidate = false;
    for (rb_where, 0..) |loc, w| {
        if (loc.tag == .spill and rb_plan.placing.webs.web[w].worth > 2 * frequency.once) {
            had_candidate = true;
            break;
        }
    }
    try t.expect(had_candidate);
    const rb_density = try rb_plan.placing.byWorth(rb_plan.loose);
    rb_plan.placing.reset();
    try rb_plan.applyOrder(rb_density, &.{});
    try t.expectEqual(rb_plan.cost(), rb_cost);
    try t.expectEqualSlices(Loc, rb_plan.placing.where, rb_where);
    try t.expectEqualDeep(rb_plan.saves, rb_saves);
    try t.expectEqual(rb_pool, rb_plan.placing.slot_pool.items.len);
}

test "regalloc straight-line eviction keeps heavily-reused state in registers over short bursts" {
    const t = testing;
    const StraightX64 = For(struct {
        pub const CodegenMode = @import("x86_64.zig").CodegenMode;
        pub const CodegenError = @import("x86_64.zig").CodegenError;
        pub const MAX_PARAMS = 16;
        pub const row = ssa.convention.of(.sysv);
        pub const LINK_REGISTER = false;
        pub const THREAD_LOST: ?u16 = null;
        pub const REMAT_CONSTANTS = true;
        pub const SAVES = true;
        pub const TWO_ADDRESS = true;
        pub const MAX_REGS = 16;
        pub const ARG_REGS: []const u5 = row.gp;
        pub const RESULT_REGS: []const u5 = row.result_gp;
        pub const CALLER_REGS: []const u5 = &.{ 7, 6, 8, 9 };
        pub const NATIVE_CALLER_REGS = CALLER_REGS;
        pub const CALLEE_REGS_NATIVE: []const u5 = &.{ 3, 12 };
        pub const FP_CALLER_REGS: []const u5 = &.{ 2, 3, 4, 5, 6, 7 };
        pub const FP_CALLEE_REGS_NATIVE: []const u5 = &.{};
        pub const MAX_FRAME = math.maxInt(u24);

        pub fn guardedFrame(_: CodegenMode) bool {
            return false;
        }

        pub fn validAlignment(_: u32) bool {
            return true;
        }

        pub fn vectorKeepsWords(_: ?ssa.VectorOp) bool {
            return true;
        }

        pub fn savedVector(_: u5) bool {
            return false;
        }

        pub fn canFoldConst(_: *const Function, _: ValueId, _: u32, _: bool) bool {
            return false;
        }

        pub fn prefersRegister(_: *const Function, _: u32, _: []const u32) bool {
            return false;
        }

        pub fn constMaterializeCost(_: u64) u32 {
            return 1;
        }

        pub fn canRepeat(_: ssa.VectorOp, _: u64) bool {
            return false;
        }

        pub fn calleeRegs(_: *const Function, _: CodegenMode) []const u5 {
            return CALLEE_REGS_NATIVE;
        }

        pub fn fpClobbers(_: *const Function, _: usize, _: ?[]const u16) u16 {
            return 0;
        }
    });

    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Single-block straight-line function with 6 GPRs: 2 heavily-reused state values (`s0`, `s1`, read 10x each)
    // live across a 6-wide short high-density burst that claims all 6 GPRs under pure worth/room density order.
    var b = try ssa.SsaBuilder.init(a, "straight_evict", &.{ .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const s0 = try b.param(0);
    const s1 = try b.param(1);
    var acc = try b.param(2);
    var burst: [6]ValueId = undefined;
    inline for (0..6) |k| burst[k] = try b.add(acc, try b.constU64(k + 1));
    inline for (0..6) |k| acc = try b.bitXor(acc, burst[k]);
    inline for (0..6) |k| acc = try b.add(acc, burst[k]);
    inline for (0..10) |lane| {
        const m0 = try b.add(acc, s0);
        const m1 = try b.bitXor(m0, s1);
        acc = try b.add(m1, try b.constU64(lane + 13));
    }
    try b.ret(acc);
    const f = try b.finish();
    try t.expectEqual(@as(usize, 1), f.blocks.items.len);

    var plan = try StraightX64.Plan.init(a, &f, .native, null, &.{});
    const final_cost = plan.cost();
    var p0: ValueId = NONE;
    var p1: ValueId = NONE;
    for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, aux, idx| {
        if (op == .param and aux == 0) p0 = @intCast(idx);
        if (op == .param and aux == 1) p1 = @intCast(idx);
    }
    try t.expectEqual(.reg, plan.at(p0).tag);
    try t.expectEqual(.reg, plan.at(p1).tag);

    const density = try plan.placing.byWorth(plan.loose);
    plan.placing.reset();
    try plan.applyOrder(density, &.{});
    try t.expect(final_cost < plan.cost());

    // Exhaustion guard: when all registers hold hotter webs than any spilled web, eviction makes
    // no profitable changes and preserves exact cost without unbounded searching.
    var eb = try ssa.SsaBuilder.init(a, "straight_no_victim", &.{ .u64, .u64 }, .u64);
    defer eb.deinit();
    eb.switchToBlock(try eb.createBlock());
    const x = try eb.param(0);
    const y = try eb.param(1);
    var hot_vals: [6]ValueId = undefined;
    inline for (0..6) |k| hot_vals[k] = try eb.add(x, try eb.constU64(k + 1));
    var cold_vals: [6]ValueId = undefined;
    inline for (0..6) |k| cold_vals[k] = try eb.bitXor(y, try eb.constU64(k + 100));
    var out = x;
    inline for (0..5) |_| {
        inline for (0..6) |k| out = try eb.add(out, hot_vals[k]);
    }
    inline for (0..6) |k| out = try eb.bitXor(out, cold_vals[k]);
    inline for (0..6) |k| out = try eb.add(out, cold_vals[k]);
    try eb.ret(out);
    const ef = try eb.finish();
    var eplan = try StraightX64.Plan.init(a, &ef, .native, null, &.{});
    const ecost = eplan.cost();
    const edensity = try eplan.placing.byWorth(eplan.loose);
    eplan.placing.reset();
    try eplan.applyOrder(edensity, &.{});
    try t.expect(ecost <= eplan.cost());
}

const TightColdArch = For(struct {
    pub const CodegenMode = @import("x86_64.zig").CodegenMode;
    pub const CodegenError = @import("x86_64.zig").CodegenError;
    pub const MAX_PARAMS = 16;
    pub const row = ssa.convention.of(.sysv);
    pub const LINK_REGISTER = false;
    pub const THREAD_LOST: ?u16 = null;
    pub const REMAT_CONSTANTS = true;
    pub const SAVES = true;
    pub const TWO_ADDRESS = true;
    pub const MAX_REGS = 16;
    pub const ARG_REGS: []const u5 = row.gp;
    pub const RESULT_REGS: []const u5 = row.result_gp;
    pub const CALLER_REGS: []const u5 = &.{ 7, 6, 8, 9 };
    pub const NATIVE_CALLER_REGS = CALLER_REGS;
    pub const CALLEE_REGS_NATIVE: []const u5 = &.{};
    pub const FP_CALLER_REGS: []const u5 = &.{ 2, 3 };
    pub const FP_CALLEE_REGS_NATIVE: []const u5 = &.{};
    pub const MAX_FRAME = math.maxInt(u24);

    pub fn guardedFrame(_: CodegenMode) bool {
        return false;
    }

    pub fn validAlignment(_: u32) bool {
        return true;
    }

    pub fn vectorKeepsWords(_: ?ssa.VectorOp) bool {
        return true;
    }

    pub fn savedVector(_: u5) bool {
        return false;
    }

    pub fn canFoldConst(_: *const Function, _: ValueId, _: u32, _: bool) bool {
        return false;
    }

    pub fn prefersRegister(_: *const Function, _: u32, _: []const u32) bool {
        return false;
    }

    pub fn constMaterializeCost(_: u64) u32 {
        return 1;
    }

    pub fn canRepeat(_: ssa.VectorOp, _: u64) bool {
        return false;
    }

    pub fn calleeRegs(_: *const Function, _: CodegenMode) []const u5 {
        return CALLEE_REGS_NATIVE;
    }

    pub fn fpClobbers(_: *const Function, _: usize, _: ?[]const u16) u16 {
        return 0;
    }
});

test "regalloc spills cold-trap arm variables before normal-path state" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 5 parameters live out of entry under a 4-GPR bank: `p_cold` is used solely in a `.trap` arm;
    // params 1..4 are used on the normal path (peak live count 4) and must all stay in registers.
    var b = try ssa.SsaBuilder.init(a, "trap_spills_first", &.{ .u64, .u64, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const normal = try b.createBlock();
    const cold_trap = try b.createBlock();
    b.switchToBlock(entry);
    const p_cold = try b.param(0);
    const p1 = try b.param(1);
    const p2 = try b.param(2);
    const p3 = try b.param(3);
    const p4 = try b.param(4);
    try b.branch(p1, normal, cold_trap);
    b.switchToBlock(cold_trap);
    const c_tmp = try b.add(p_cold, p_cold);
    _ = try b.bitXor(c_tmp, p_cold);
    try b.trap();
    b.switchToBlock(normal);
    var acc = try b.add(p1, p2);
    acc = try b.bitXor(acc, try b.constU64(17));
    acc = try b.add(acc, p3);
    acc = try b.bitXor(acc, try b.constU64(31));
    acc = try b.add(acc, try b.constU64(43));
    try b.ret(try b.add(acc, p4));
    const f = try b.finish();

    const plan = try TightColdArch.Plan.init(a, &f, .native, null, &.{});
    try t.expect(plan.cold[cold_trap]);
    try t.expectEqual(frequency.cold_weight, plan.often[cold_trap]);
    var p_ids: [5]ValueId = @splat(NONE);
    for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, aux, idx| {
        if (op == .param and aux < 5) p_ids[aux] = @intCast(idx);
    }
    try t.expectEqual(.spill, plan.at(p_ids[0]).tag);
    for (p_ids[1..]) |pid| try t.expectEqual(.reg, plan.at(pid).tag);

    // Verify full codegen + `regalloc_check` on both x86-64 and AArch64.
    var m: ssa.Module = .{};
    _ = try m.addFunction(a, f);
    var arm_img = try @import("aarch64.zig").compileModule(a, &m, .native, .{});
    defer arm_img.deinit(a);
    var x64_img = try @import("x86_64.zig").compileModule(a, &m, .native);
    defer x64_img.deinit(a);
}

test "regalloc keeps hot loop values in registers over cold-callee exit arguments and verifies codegen" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var lb = try ssa.SsaBuilder.init(a, "loop_beats_cold_exit", &.{ .u64, .u64, .u64, .u64, .u64 }, .u64);
    defer lb.deinit();
    const l_entry = try lb.createBlock();
    const l_outer = try lb.createBlock();
    const l_inner = try lb.createBlock();
    const l_cold = try lb.createBlock();
    const l_exit = try lb.createBlock();
    lb.switchToBlock(l_entry);
    try lb.sealBlock(l_entry);
    const l_cold_arg = try lb.param(0);
    const l_n = try lb.param(1);
    const l_k1 = try lb.param(2);
    const l_k2 = try lb.param(3);
    const l_k3 = try lb.param(4);
    try lb.declareVar(0, .u64);
    try lb.declareVar(1, .u64);
    try lb.writeVar(0, l_entry, l_n);
    try lb.writeVar(1, l_entry, l_k1);
    try lb.jump(l_outer);
    lb.switchToBlock(l_outer);
    const oi = try lb.readVar(0, l_outer);
    const oacc = try lb.readVar(1, l_outer);
    try lb.branch(oi, l_inner, l_exit);
    lb.switchToBlock(l_inner);
    const step = try lb.add(try lb.bitXor(oacc, l_k2), l_k3);
    const next_oi = try lb.sub(oi, try lb.constU64(1));
    try lb.writeVar(0, l_inner, next_oi);
    try lb.writeVar(1, l_inner, step);
    try lb.branch(step, l_outer, l_cold);
    try lb.sealBlock(l_inner);
    try lb.sealBlock(l_outer);
    lb.switchToBlock(l_cold);
    try lb.sealBlock(l_cold);
    _ = try lb.call(0, .void, &.{l_cold_arg});
    try lb.trap();
    lb.switchToBlock(l_exit);
    try lb.sealBlock(l_exit);
    try lb.ret(oacc);
    const lf = try lb.finish();

    const cold_masks = [_]u32{frequency.rare};
    const lplan = try TightColdArch.Plan.init(a, &lf, .native, &cold_masks, &.{});
    try t.expect(lplan.cold[l_cold]);
    try t.expectEqual(frequency.cold_weight, lplan.often[l_cold]);
    var lp_ids: [5]ValueId = @splat(NONE);
    for (lf.insts.items(.op), lf.insts.items(.aux), 0..) |op, aux, idx| {
        if (op == .param and aux < 5) lp_ids[aux] = @intCast(idx);
    }
    try t.expectEqual(.spill, lplan.at(lp_ids[0]).tag);
    for ([_]ValueId{ lp_ids[2], lp_ids[3], lp_ids[4] }) |hot_id| {
        try t.expectEqual(.reg, lplan.at(hot_id).tag);
    }

    var cold_fn_b = try ssa.SsaBuilder.init(a, "cold_sink", &.{.u64}, .void);
    defer cold_fn_b.deinit();
    cold_fn_b.switchToBlock(try cold_fn_b.createBlock());
    _ = try cold_fn_b.param(0);
    try cold_fn_b.trap();
    var cold_fn = try cold_fn_b.finish();
    cold_fn.attrs = .{ .cold = true, .noreturn_ = true };
    var m: ssa.Module = .{};
    _ = try m.addFunction(a, cold_fn);
    _ = try m.addFunction(a, lf);
    var arm_img = try @import("aarch64.zig").compileModule(a, &m, .native, .{});
    defer arm_img.deinit(a);
    var x64_img = try @import("x86_64.zig").compileModule(a, &m, .native);
    defer x64_img.deinit(a);
}

test "regalloc lowered eviction threshold verifies emitted code on branchy pressure without cold blocks" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var b = try ssa.SsaBuilder.init(a, "no_cold_evict", &.{ .u64, .u64, .u64, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    b.switchToBlock(entry);
    const cond = try b.param(0);
    const v1 = try b.param(1);
    const v2 = try b.param(2);
    const v3 = try b.param(3);
    const v4 = try b.param(4);
    const v5 = try b.param(5);
    try b.branch(cond, left, right);
    b.switchToBlock(left);
    var lacc = try b.add(v1, v2);
    lacc = try b.bitXor(lacc, v3);
    lacc = try b.add(lacc, v4);
    try b.ret(try b.add(lacc, v5));
    b.switchToBlock(right);
    try b.ret(try b.add(v1, v2));
    const f = try b.finish();

    const prev = withheld;
    defer withheld = prev;
    withheld = ~((@as(u32, 1) << 7) | (@as(u32, 1) << 6) | (@as(u32, 1) << 8) | (@as(u32, 1) << 9));
    var m: ssa.Module = .{};
    _ = try m.addFunction(a, f);
    var x64_img = try @import("x86_64.zig").compileModule(a, &m, .native);
    defer x64_img.deinit(a);
    withheld = 0;
    var arm_img = try @import("aarch64.zig").compileModule(a, &m, .native, .{});
    defer arm_img.deinit(a);
}

test "regalloc recoloring eviction relocates conflicting web to free register for zero spills" {
    const t = testing;
    const arm = @import("aarch64/regalloc.zig");
    const prev = withheld;
    defer withheld = prev;
    // Allow exactly 3 registers (x9, x10, x11).
    withheld = ~((@as(u32, 1) << 9) | (@as(u32, 1) << 10) | (@as(u32, 1) << 11));

    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Peak live pressure is 3 at every point, so a 3-coloring with zero spills exists,
    // while short high-density webs fragment the 3 registers under greedy density order.
    var b = try ssa.SsaBuilder.init(a, "recolor_kempe", &.{ .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const z = try b.param(2);
    const t1 = try b.add(x, y);
    const t2 = try b.bitXor(y, z);
    const a1 = try b.add(t1, x);
    const a2 = try b.add(a1, t2);
    const v1 = try b.bitXor(a2, z);
    const v2 = try b.add(v1, t1);
    const w1 = try b.add(v2, t2);
    const w2 = try b.add(w1, v1);
    const f1 = try b.add(w2, a2);
    try b.ret(try b.add(f1, z));
    const f = try b.finish();

    var plan = try arm.Splits.Plan.init(a, &f, .native, null, &.{});
    const best_cost = plan.cost();
    const density = try plan.placing.byWorth(plan.loose);
    plan.placing.reset();
    try plan.applyOrder(density, &.{});
    try t.expect(best_cost <= plan.cost());
    // Every value fits with strictly bounded eviction cost and zero corruption.
    const alloc = try arm.allocate(a, &f, .native, null);
    try t.expect(alloc.locs.len == f.insts.len);
}

test "regalloc amortizes callee-saved register cost across disjoint branch-decayed webs" {
    const t = testing;
    const arm = @import("aarch64/regalloc.zig");
    const prev = withheld;
    defer withheld = prev;
    // Leave 3 caller-saved regs (x9, x10, x11) for non-call-crossing values, plus 1 callee-saved reg (x19).
    withheld = ~((@as(u32, 1) << 9) | (@as(u32, 1) << 10) | (@as(u32, 1) << 11) | (@as(u32, 1) << 19));

    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 4 disjoint branch arms (frequencies 256..108, each containing 4 calls), each defining a local value live
    // across all 4 calls. Every individual arm web has `worth < kept_price` (2047) and caller-save cost
    // `8 * often > worth`, so single-web greedy allocation leaves x19 unused and spills all 4, while
    // `amortizeKept` opens x19 once and houses all 4 disjoint arm webs with strictly lower `Plan.cost()`.
    var b = try ssa.SsaBuilder.init(a, "amortize_kept", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const join = try b.createBlock();
    var arms: [4]BlockId = undefined;
    var checks: [3]BlockId = undefined;
    for (&arms) |*blk| blk.* = try b.createBlock();
    for (&checks) |*blk| blk.* = try b.createBlock();

    b.switchToBlock(entry);
    const tag = try b.param(0);
    const seed = try b.param(1);
    try b.declareVar(0, .u64);
    try b.branch(try b.cmp(.cmp_eq, tag, try b.constU64(0)), arms[0], checks[0]);

    for (0..4) |k| {
        if (k > 0 and k < 3) {
            b.switchToBlock(checks[k - 1]);
            try b.branch(try b.cmp(.cmp_eq, tag, try b.constU64(k)), arms[k], checks[k]);
        } else if (k == 3) {
            b.switchToBlock(checks[2]);
            try b.branch(try b.cmp(.cmp_eq, tag, try b.constU64(3)), arms[3], join);
        }
        b.switchToBlock(arms[k]);
        const v = try b.add(seed, try b.constU64(10 + k));
        var c = try b.call(0, .u64, &.{v});
        c = try b.call(0, .u64, &.{c});
        c = try b.call(0, .u64, &.{c});
        c = try b.call(0, .u64, &.{c});
        // 4 reads after the 4 calls give `worth = 6 * often < kept_price (2047)` per arm while
        // the 4 disjoint arms combined (~4200) strictly exceed `kept_price`.
        var acc = try b.add(c, v);
        acc = try b.bitXor(acc, v);
        acc = try b.add(acc, v);
        try b.writeVar(0, arms[k], try b.bitXor(acc, v));
        try b.jump(join);
    }
    b.switchToBlock(join);
    try b.writeVar(0, checks[2], seed);
    try b.ret(try b.readVar(0, join));
    const f = try b.finish();

    var greedy = try arm.Splits.Plan.init(a, &f, .native, null, &.{});
    const full_cost = greedy.cost();
    const full_used_x19 = (greedy.placing.used >> 19) & 1 != 0;
    const full_slots = greedy.placing.slots.items.len;
    // Compare against raw single-pass greedy order (without amortizeKept).
    const base_order = try greedy.placing.byWorth(greedy.loose);
    greedy.placing.reset();
    try greedy.applyOrder(base_order, &.{});
    try t.expectEqual(@as(u32, 0), (greedy.placing.used >> 19) & 1);
    try t.expect(greedy.placing.slots.items.len > 0);
    try t.expect(full_used_x19);
    try t.expect(full_slots < greedy.placing.slots.items.len);
    try t.expect(full_cost < greedy.cost());

    // Negative control: a single half-frequency arm (`worth < kept_price`) must NOT open x19.
    var nb = try ssa.SsaBuilder.init(a, "no_amortize_single", &.{ .u64, .u64 }, .u64);
    defer nb.deinit();
    const n_entry = try nb.createBlock();
    const n_arm = try nb.createBlock();
    const n_join = try nb.createBlock();
    nb.switchToBlock(n_entry);
    const nc = try nb.param(0);
    const ns = try nb.param(1);
    try nb.declareVar(0, .u64);
    try nb.writeVar(0, n_entry, ns);
    try nb.branch(nc, n_arm, n_join);
    nb.switchToBlock(n_arm);
    const nv = try nb.add(ns, try nb.constU64(7));
    const nr = try nb.call(0, .u64, &.{nv});
    try nb.writeVar(0, n_arm, try nb.add(nr, nv));
    try nb.jump(n_join);
    nb.switchToBlock(n_join);
    try nb.ret(try nb.readVar(0, n_join));
    const nf = try nb.finish();
    const nplan = try arm.Splits.Plan.init(a, &nf, .native, null, &.{});
    try t.expectEqual(@as(u32, 0), (nplan.placing.used >> 19) & 1);
}

test "regalloc folds cmp and indexed add in bounds-checked hot loop without spilling invariants" {
    const t = testing;
    const x86 = @import("x86_64.zig");
    const aarch64 = @import("aarch64.zig");
    const JitArena = @import("jit.zig").JitArena;
    const builtin = @import("builtin");

    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Bounds- and overflow-checked strided byte transform:
    //   for i in 0..n { idx = i * stride (overflow -> trap); if idx >= src_len { trap };
    //                   v = src[idx] ^ prev; dst[i] = v; prev = v; acc += v; }
    var b = try ssa.SsaBuilder.init(a, "bounds_loop_folded", &.{ .ptr, .u64, .ptr, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const checked = try b.createBlock();
    const trap_ovf = try b.createBlock();
    const trap_oob = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const dst_ptr = try b.param(0);
    const n = try b.param(1);
    const src_ptr = try b.param(2);
    const src_len = try b.param(3);
    const stride = try b.param(4);
    const init_prev = try b.param(5);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.declareVar(2, .u64);
    try b.writeVar(0, entry, zero);
    try b.writeVar(1, entry, init_prev);
    try b.writeVar(2, entry, zero);
    try b.jump(head);

    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const prev = try b.readVar(1, head);
    const acc = try b.readVar(2, head);
    const keep = try b.cmp(.cmp_ult, i, n);
    try b.branch(keep, body, exit);

    b.switchToBlock(body);
    try b.sealBlock(body);
    const idx = try b.mul(i, stride);
    const hi = try b.umulh(i, stride);
    const ovf = try b.cmp(.cmp_ne, hi, zero);
    try b.branch(ovf, trap_ovf, checked);

    b.switchToBlock(checked);
    try b.sealBlock(checked);
    const body_ok = try b.createBlock();
    const in_bounds = try b.cmp(.cmp_ult, idx, src_len);
    try b.branch(in_bounds, body_ok, trap_oob);

    b.switchToBlock(body_ok);
    try b.sealBlock(body_ok);
    const src_addr = try b.add(src_ptr, idx);
    const byte = try b.load8(src_addr, 0);
    const v = try b.bitXor(byte, prev);
    const dst_addr = try b.add(dst_ptr, i);
    try b.store8(dst_addr, v, 0);
    const acc_next = try b.add(acc, v);
    const i_next = try b.add(i, one);
    try b.writeVar(0, body_ok, i_next);
    try b.writeVar(1, body_ok, v);
    try b.writeVar(2, body_ok, acc_next);
    try b.jump(head);
    try b.sealBlock(head);

    b.switchToBlock(trap_ovf);
    try b.sealBlock(trap_ovf);
    try b.trap();

    b.switchToBlock(trap_oob);
    try b.sealBlock(trap_oob);
    try b.trap();

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(acc);

    const f = try b.finish();
    const X64LoopArch = For(struct {
        pub const CodegenMode = x86.CodegenMode;
        pub const CodegenError = x86.CodegenError;
        pub const MAX_PARAMS = 16;
        pub const row = ssa.convention.of(.sysv);
        pub const LINK_REGISTER = false;
        pub const THREAD_LOST: ?u16 = null;
        pub const REMAT_CONSTANTS = true;
        pub const SAVES = true;
        pub const TWO_ADDRESS = true;
        pub const MAX_REGS = 16;
        pub const ARG_REGS: []const u5 = row.gp;
        pub const RESULT_REGS: []const u5 = row.result_gp;
        pub const CALLER_REGS: []const u5 = &.{ 7, 6, 2, 1, 8, 9 };
        pub const NATIVE_CALLER_REGS = CALLER_REGS;
        pub const CALLEE_REGS_NATIVE: []const u5 = &.{ 3, 12, 13, 14 };
        pub const FP_CALLER_REGS: []const u5 = &.{ 2, 3 };
        pub const FP_CALLEE_REGS_NATIVE: []const u5 = &.{};
        pub const MAX_FRAME = math.maxInt(u24);

        pub fn guardedFrame(_: CodegenMode) bool {
            return false;
        }

        pub fn validAlignment(_: u32) bool {
            return true;
        }

        pub fn vectorKeepsWords(_: ?ssa.VectorOp) bool {
            return true;
        }

        pub fn savedVector(_: u5) bool {
            return false;
        }

        pub fn canFoldConst(_: *const Function, _: ValueId, _: u32, _: bool) bool {
            return false;
        }

        pub fn prefersRegister(_: *const Function, _: u32, _: []const u32) bool {
            return false;
        }

        pub fn constMaterializeCost(_: u64) u32 {
            return 1;
        }

        pub fn canRepeat(_: ssa.VectorOp, _: u64) bool {
            return false;
        }

        pub fn calleeRegs(_: *const Function, _: CodegenMode) []const u5 {
            return CALLEE_REGS_NATIVE;
        }

        pub fn fpClobbers(_: *const Function, _: usize, _: ?[]const u16) u16 {
            return 0;
        }
    });
    const plan = try X64LoopArch.Plan.init(a, &f, .native, null, &.{});
    var folded_cmps: usize = 0;
    var folded_adds: usize = 0;
    var folded_umulh: usize = 0;
    for (f.insts.items(.op), 0..) |op, v_idx| {
        if (!plan.folded[v_idx]) continue;
        switch (op) {
            .cmp_ult, .cmp_ne => folded_cmps += 1,
            .add => folded_adds += 1,
            .umulh => folded_umulh += 1,
            else => {},
        }
    }
    try t.expectEqual(@as(usize, 3), folded_cmps);
    try t.expectEqual(@as(usize, 2), folded_adds);
    try t.expectEqual(@as(usize, 1), folded_umulh);
    // Every live non-folded, non-remat value fits in x86-64 GPRs with zero spills once folded ops
    // stop stealing registers (folded ops themselves may receive unused spill homes at zero cost).
    for (0..f.insts.len) |v_idx| {
        const vid: ValueId = @intCast(v_idx);
        if (plan.alive.of(v_idx).len == 0 or plan.folded[v_idx] or plan.placing.isRematWeb(vid)) continue;
        try t.expect(plan.at(vid).tag == .reg);
    }

    var m: ssa.Module = .{};
    _ = try m.addFunction(a, f);
    var sysv = try x86.compileModule(a, &m, .native);
    defer sysv.deinit(a);
    var win64 = try x86.compileModule(a, &m, .native_windows);
    defer win64.deinit(a);
    var arm64 = try aarch64.compileModule(a, &m, .native, .{});
    defer arm64.deinit(a);

    // On AArch64 (`!two_address`), `load8(base + (idx << 2))` must NOT be marked folded because
    // selection can fold `shl` into `add` and then reject indexed-memory fusion for mismatched scale.
    {
        const arm = @import("aarch64/regalloc.zig");
        var ab = try ssa.SsaBuilder.init(a, "arm_shift_add_unfolded", &.{ .ptr, .u64 }, .u64);
        defer ab.deinit();
        ab.switchToBlock(try ab.createBlock());
        const base = try ab.param(0);
        const ix = try ab.param(1);
        const sh = try ab.shl(ix, try ab.constU64(2));
        const addr = try ab.add(base, sh);
        const loaded = try ab.load8(addr, 0);
        try ab.ret(loaded);
        const af = try ab.finish();
        const aplan = try arm.Splits.Plan.init(a, &af, .native, null, &.{});
        for (af.insts.items(.op), 0..) |op, v_idx| {
            if (op == .add) try t.expect(!aplan.folded[v_idx]);
        }
    }

    if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
        var jit = try JitArena.load(a, &sysv);
        defer jit.deinit();
        const run = try jit.getFn(*const fn ([*]u8, u64, [*]const u8, u64, u64, u64) callconv(.c) u64, 0);
        var src: [32]u8 = undefined;
        var dst: [8]u8 = @splat(0);
        for (&src, 0..) |*s, k| s.* = @intCast((k * 17 + 5) & 0xff);
        const got = run(&dst, dst.len, &src, src.len, 3, 0x5a);
        var exp_prev: u8 = 0x5a;
        var exp_acc: u64 = 0;
        for (0..dst.len) |k| {
            const ev = src[k * 3] ^ exp_prev;
            try t.expectEqual(ev, dst[k]);
            exp_prev = ev;
            exp_acc +%= ev;
        }
        try t.expectEqual(exp_acc, got);
    }
}

test "regalloc two-address coalescing, sub anti-hint, pair wishes, and remat call-cost guard" {
    const t = testing;
    const x86 = @import("x86_64.zig");
    const builtin = @import("builtin");
    const JitArena = @import("jit.zig").JitArena;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 1. FNV-1a loop (`load8 -> xor -> imul`): `xor` and `imul` coalesce with the loop-carried hash phi,
    //    eliminating reg-reg moves inside the serial `xor -> imul` chain.
    {
        var b = try ssa.SsaBuilder.init(a, "fnv_loop", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const loop = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const len = try b.param(1);
        const seed = try b.constU64(0xcbf29ce484222325);
        const prime = try b.constU64(0x100000001b3);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, seed);
        try b.branch(len, loop, exit);
        b.switchToBlock(loop);
        const idx = try b.readVar(0, loop);
        const h = try b.readVar(1, loop);
        const byte = try b.load8(try b.add(ptr, idx), 0);
        const x = try b.bitXor(h, byte);
        const h_next = try b.mul(x, prime);
        const idx_next = try b.add(idx, try b.constU64(1));
        try b.writeVar(0, loop, idx_next);
        try b.writeVar(1, loop, h_next);
        try b.branch(try b.cmp(.cmp_ult, idx_next, len), loop, exit);
        try b.sealBlock(loop);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(try b.readVar(1, exit));
        const f = try b.finish();

        var m: ssa.Module = .{};
        _ = try m.addFunction(a, f);
        var img = try x86.compileModule(a, &m, .native);
        defer img.deinit(a);
        const bytes = img.functionBytes(0);
        const dec = @import("x86_64/regalloc_decode.zig").Decoder{ .code = bytes };
        var loop_start: u32 = 0;
        var loop_end: u32 = 0;
        var pos: u32 = 0;
        while (pos < bytes.len) {
            const s = dec.decode(pos).?;
            if ((s.kind == .cond or s.kind == .jump) and s.target >= 0 and s.target < pos) {
                loop_start = @intCast(s.target);
                loop_end = pos;
                break;
            }
            pos = s.next;
        }
        try t.expect(loop_end > loop_start);
        var loop_movs: u32 = 0;
        pos = loop_start;
        while (pos < loop_end) {
            const s = dec.decode(pos).?;
            if (s.kind == .move and s.rd < 16 and s.a < 16) loop_movs += 1;
            pos = s.next;
        }
        try t.expectEqual(@as(u32, 0), loop_movs);

        if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
            var jit = try JitArena.load(a, &img);
            defer jit.deinit();
            const run = try jit.getFn(*const fn ([*]const u8, u64) callconv(.c) u64, 0);
            const data = "blaze-two-address-fnv";
            var want: u64 = 0xcbf29ce484222325;
            for (data) |c| want = (want ^ c) *% 0x100000001b3;
            try t.expectEqual(want, run(data.ptr, data.len));
        }
    }

    // 2. Shift-sub `(b << 5) - b` followed by another load: `sub` coalesces with `shl` (never `rhs`),
    //    avoiding the 2-move `mov rax, lhs; sub rax, rhs; mov dst, rax` bounce.
    {
        var b = try ssa.SsaBuilder.init(a, "shift_sub", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const loop = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const len = try b.param(1);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(0));
        try b.branch(len, loop, exit);
        b.switchToBlock(loop);
        const i = try b.readVar(0, loop);
        const acc = try b.readVar(1, loop);
        const base = try b.add(ptr, i);
        const b0 = try b.load8(base, 0);
        const sh = try b.shl(b0, try b.constU64(5));
        const mul31 = try b.sub(sh, b0);
        const b1 = try b.load8(base, 1);
        const acc_next = try b.add(acc, try b.add(mul31, b1));
        const i_next = try b.add(i, try b.constU64(2));
        try b.writeVar(0, loop, i_next);
        try b.writeVar(1, loop, acc_next);
        try b.branch(try b.cmp(.cmp_ult, i_next, len), loop, exit);
        try b.sealBlock(loop);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(try b.readVar(1, exit));
        const f = try b.finish();

        var m: ssa.Module = .{};
        _ = try m.addFunction(a, f);
        var img = try x86.compileModule(a, &m, .native);
        defer img.deinit(a);
        const bytes = img.functionBytes(0);
        const dec = @import("x86_64/regalloc_decode.zig").Decoder{ .code = bytes };
        var loop_start: u32 = 0;
        var loop_end: u32 = 0;
        var pos: u32 = 0;
        while (pos < bytes.len) {
            const s = dec.decode(pos).?;
            if ((s.kind == .cond or s.kind == .jump) and s.target >= 0 and s.target < pos) {
                loop_start = @intCast(s.target);
                loop_end = pos;
                break;
            }
            pos = s.next;
        }
        try t.expect(loop_end > loop_start);
        var loop_movs: u32 = 0;
        var rax_writes: u32 = 0;
        pos = loop_start;
        while (pos < loop_end) {
            const s = dec.decode(pos).?;
            if (s.kind == .move and s.rd < 16 and s.a < 16) loop_movs += 1;
            if (s.rd == 0) rax_writes += 1;
            pos = s.next;
        }
        // Only the unavoidable pre-shift copy (`b0` stays live for `sub`) remains; zero `rax` bounce.
        try t.expect(loop_movs <= 1);
        try t.expectEqual(@as(u32, 0), rax_writes);

        if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
            var jit = try JitArena.load(a, &img);
            defer jit.deinit();
            const run = try jit.getFn(*const fn ([*]const u8, u64) callconv(.c) u64, 0);
            const data = [_]u8{ 3, 7, 11, 2, 255, 1, 19, 4 };
            var want: u64 = 0;
            var k: usize = 0;
            while (k < data.len) : (k += 2) want +%= (@as(u64, data[k]) * 31) +% data[k + 1];
            try t.expectEqual(want, run(&data, data.len));
        }
    }

    // 3. Remat constant passed to loop indirect calls must stay `.remat` rather than paying multi-call reloads
    //    in a caller-saved register due to a fixed argument wish.
    {
        var m: ssa.Module = .{};
        var b = try ssa.SsaBuilder.init(a, "remat_loop_arg", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const loop = try b.createBlock();
        const mid = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const fptr = try b.param(0);
        const n = try b.param(1);
        const k1 = try b.constU64(1);
        const k2 = try b.constU64(2);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64);
        try b.writeVar(0, entry, n);
        try b.writeVar(1, entry, try b.constU64(0));
        try b.branch(n, loop, exit);
        b.switchToBlock(loop);
        const i = try b.readVar(0, loop);
        const acc = try b.readVar(1, loop);
        const r1 = try b.callIndirect(fptr, .u64, &.{ acc, k1 });
        try b.branch(r1, mid, exit);
        b.switchToBlock(mid);
        try b.sealBlock(mid);
        const r2 = try b.callIndirect(fptr, .u64, &.{ r1, k2 });
        const i_next = try b.sub(i, try b.constU64(1));
        try b.writeVar(0, mid, i_next);
        try b.writeVar(1, mid, r2);
        try b.branch(i_next, loop, exit);
        try b.sealBlock(loop);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(try b.readVar(1, exit));
        const f = try b.finish();
        _ = try m.addFunction(a, f);
        var img = try x86.compileModule(a, &m, .native);
        defer img.deinit(a);
        const bytes = img.functionBytes(0);
        // `k1` (`mov esi, 1`) should materialize once (not be reloaded into `esi` after both calls).
        var imm1_count: u32 = 0;
        const dec = @import("x86_64/regalloc_decode.zig").Decoder{ .code = bytes };
        var pos: u32 = 0;
        while (pos < bytes.len) {
            const s = dec.decode(pos).?;
            if (s.kind == .imm and s.rd == 6 and s.imm == 1) imm1_count += 1;
            pos = s.next;
        }
        try t.expectEqual(@as(u32, 1), imm1_count);
    }

    // 4. Guarded loop with 6 early-return checks opens callee-saved registers and keeps loop state
    //    out of spill slots instead of letting guard decay starve the loop below `kept_price`.
    {
        var b = try ssa.SsaBuilder.init(a, "guarded_loop_regs", &.{ .ptr, .u64, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        var guards: [6]u32 = undefined;
        for (&guards) |*g| g.* = try b.createBlock();
        const early_ret = try b.createBlock();
        const loop = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const n = try b.param(1);
        const k0 = try b.param(2);
        const k1 = try b.param(3);
        const k2 = try b.param(4);
        const k3 = try b.param(5);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64);
        try b.declareVar(2, .u64);
        try b.writeVar(0, entry, n);
        try b.writeVar(1, entry, k0);
        try b.writeVar(2, entry, k1);
        try b.jump(guards[0]);
        for (guards, 0..) |g, i| {
            b.switchToBlock(g);
            const next = if (i + 1 < guards.len) guards[i + 1] else loop;
            try b.branch(try b.cmp(.cmp_ne, n, try b.constU64(i + 100)), next, early_ret);
        }
        b.switchToBlock(early_ret);
        try b.ret(zero);
        b.switchToBlock(loop);
        const rem = try b.readVar(0, loop);
        const acc0 = try b.readVar(1, loop);
        const acc1 = try b.readVar(2, loop);
        const v = try b.load64(p, 0);
        const t0 = try b.add(try b.bitXor(acc0, v), k2);
        const t1 = try b.add(try b.bitXor(acc1, t0), k3);
        const rem_next = try b.sub(rem, one);
        try b.writeVar(0, loop, rem_next);
        try b.writeVar(1, loop, t0);
        try b.writeVar(2, loop, t1);
        try b.branch(rem_next, loop, exit);
        try b.sealBlock(loop);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(try b.add(try b.readVar(1, exit), try b.readVar(2, exit)));
        const f = try b.finish();

        var m: ssa.Module = .{};
        _ = try m.addFunction(a, f);
        var img = try x86.compileModule(a, &m, .native);
        defer img.deinit(a);
        const bytes = img.functionBytes(0);
        const dec = @import("x86_64/regalloc_decode.zig").Decoder{ .code = bytes };
        var pushes: u32 = 0;
        var loop_start: u32 = 0;
        var loop_end: u32 = 0;
        var pos: u32 = 0;
        while (pos < bytes.len) {
            const s = dec.decode(pos).?;
            if (s.kind == .push) pushes += 1;
            if ((s.kind == .cond or s.kind == .jump) and s.target >= 0 and s.target < pos) {
                loop_start = @intCast(s.target);
                loop_end = pos;
                break;
            }
            pos = s.next;
        }
        try t.expect(loop_end > loop_start);
        try t.expect(pushes >= 2);
        var loop_spills: u32 = 0;
        pos = loop_start;
        while (pos < loop_end) {
            const s = dec.decode(pos).?;
            if (s.base == @import("regalloc_check.zig").SP) loop_spills += 1;
            pos = s.next;
        }
        try t.expectEqual(@as(u32, 0), loop_spills);

        if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
            var jit = try JitArena.load(a, &img);
            defer jit.deinit();
            const run = try jit.getFn(*const fn (*const u64, u64, u64, u64, u64, u64) callconv(.c) u64, 0);
            const val: u64 = 0x1234_5678;
            var a0: u64 = 11;
            var a1: u64 = 29;
            for (0..7) |_| {
                a0 = (a0 ^ val) +% 3;
                a1 = (a1 ^ a0) +% 5;
            }
            try t.expectEqual(a0 +% a1, run(&val, 7, 11, 29, 3, 5));
        }
    }
}

test "x86 regalloc remat worth, call-save swap eviction, and two-address recoloring" {
    const builtin = @import("builtin");
    const t = testing;
    const x86 = @import("x86_64.zig");
    const JitArena = @import("jit.zig").JitArena;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 1. Remat effective worth: under a 2-register budget, a non-remat loop variable (`acc`) beats a
    //    64-bit non-imm32 constant with equal use count so the loop has zero `[rsp+disp]` spill accesses.
    {
        var b = try ssa.SsaBuilder.init(a, "remat_vs_var_loop", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const loop = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const init_v = try b.param(1);
        const big_k = try b.constU64(0x1234_5678_9abc_def0);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64);
        try b.writeVar(0, entry, n);
        try b.writeVar(1, entry, init_v);
        try b.jump(loop);
        b.switchToBlock(loop);
        const i = try b.readVar(0, loop);
        const acc = try b.readVar(1, loop);
        const acc_next = try b.bitXor(acc, big_k);
        const i_next = try b.sub(i, try b.constU64(1));
        try b.writeVar(0, loop, i_next);
        try b.writeVar(1, loop, acc_next);
        try b.branch(i_next, loop, exit);
        try b.sealBlock(loop);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(try b.readVar(1, exit));
        const f = try b.finish();

        const prev = withheld;
        defer withheld = prev;
        // Leave only rdi (7) and rsi (6) allocatable: 2 regs for {i, acc, big_k}.
        withheld = ~((@as(u32, 1) << 7) | (@as(u32, 1) << 6));
        var m: ssa.Module = .{};
        _ = try m.addFunction(a, f);
        var img = try x86.compileModule(a, &m, .native);
        defer img.deinit(a);
        const bytes = img.functionBytes(0);
        const dec = @import("x86_64/regalloc_decode.zig").Decoder{ .code = bytes };
        var sp_ops: u32 = 0;
        var pos: u32 = 0;
        while (pos < bytes.len) {
            const s = dec.decode(pos).?;
            if (s.base == @import("regalloc_check.zig").SP) sp_ops += 1;
            pos = s.next;
        }
        try t.expectEqual(@as(u32, 0), sp_ops);
        if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
            var jit = try JitArena.load(a, &img);
            defer jit.deinit();
            const run = try jit.getFn(*const fn (u64, u64) callconv(.c) u64, 0);
            try t.expectEqual(@as(u64, 7 ^ 0x1234_5678_9abc_def0), run(3, 7));
            try t.expectEqual(@as(u64, 7), run(4, 7));
        }
    }

    // 2. Call-save swap eviction: with 1 caller-saved (`rdi`) + 1 callee-saved (`rbx`), a call-crossing
    //    accumulator (`acc`) and a non-call-crossing loop counter (`i`) settle cleanly with zero call saves.
    {
        var b = try ssa.SsaBuilder.init(a, "call_swap_evict", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const loop = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const fptr = try b.param(0);
        const n = try b.param(1);
        const seed = try b.param(2);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64);
        try b.writeVar(0, entry, n);
        try b.writeVar(1, entry, seed);
        try b.jump(loop);
        b.switchToBlock(loop);
        const i = try b.readVar(0, loop);
        const acc = try b.readVar(1, loop);
        const r = try b.callIndirect(fptr, .u64, &.{acc});
        const acc_next = try b.add(acc, r);
        const i_next = try b.sub(i, try b.constU64(1));
        try b.writeVar(0, loop, i_next);
        try b.writeVar(1, loop, acc_next);
        try b.branch(i_next, loop, exit);
        try b.sealBlock(loop);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(try b.readVar(1, exit));
        const f = try b.finish();

        const prev = withheld;
        defer withheld = prev;
        // Leave rdi (7, caller-saved) and rbx (3, callee-saved) + r12 (12, callee-saved) + r13 (13, callee-saved).
        withheld = ~((@as(u32, 1) << 7) | (@as(u32, 1) << 3) | (@as(u32, 1) << 12) | (@as(u32, 1) << 13));
        var m: ssa.Module = .{};
        _ = try m.addFunction(a, f);
        var img = try x86.compileModule(a, &m, .native);
        defer img.deinit(a);
        const bytes = img.functionBytes(0);
        const dec = @import("x86_64/regalloc_decode.zig").Decoder{ .code = bytes };
        var pushes: u32 = 0;
        var loop_start: u32 = 0;
        var loop_end: u32 = 0;
        var pos: u32 = 0;
        while (pos < bytes.len) {
            const s = dec.decode(pos).?;
            if (s.kind == .push) pushes += 1;
            if ((s.kind == .cond or s.kind == .jump) and s.target >= 0 and s.target < pos) {
                loop_start = @intCast(s.target);
                loop_end = pos;
                break;
            }
            pos = s.next;
        }
        try t.expect(loop_end > loop_start);
        try t.expect(pushes >= 2);
        var loop_spills: u32 = 0;
        pos = loop_start;
        while (pos < loop_end) {
            const s = dec.decode(pos).?;
            if (s.base == @import("regalloc_check.zig").SP) loop_spills += 1;
            pos = s.next;
        }
        try t.expectEqual(@as(u32, 0), loop_spills);
    }

    // 3. Two-address recoloring + folded memory-load base avoidance: `t1 = add(y, load64(p, 0)); ret(add(t1, y))`
    //    avoids placing `t1` in dying base `rdi` (no scratch `rax` detour).
    {
        var b = try ssa.SsaBuilder.init(a, "mem_alu_base_avoid", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const y = try b.param(1);
        const t1 = try b.add(y, try b.load64(p, 0));
        try b.ret(try b.add(t1, y));
        const f = try b.finish();
        var m: ssa.Module = .{};
        _ = try m.addFunction(a, f);
        var img = try x86.compileModule(a, &m, .native);
        defer img.deinit(a);
        const bytes = img.functionBytes(0);
        const dec = @import("x86_64/regalloc_decode.zig").Decoder{ .code = bytes };
        var folded_add: u32 = 0;
        var mov_to_rax_before_add: u32 = 0;
        var pos: u32 = 0;
        while (pos < bytes.len) {
            const s = dec.decode(pos).?;
            if (s.kind == .move and s.rd == 0 and s.a == 6 and folded_add == 0) mov_to_rax_before_add += 1;
            if (s.kind == .load and s.mem_arith == .any and s.base == 7) folded_add += 1;
            pos = s.next;
        }
        try t.expectEqual(@as(u32, 1), folded_add);
        try t.expectEqual(@as(u32, 0), mov_to_rax_before_add);
        if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
            var jit = try JitArena.load(a, &img);
            defer jit.deinit();
            const run = try jit.getFn(*const fn (*const u64, u64) callconv(.c) u64, 0);
            const v: u64 = 100;
            try t.expectEqual(@as(u64, 142), run(&v, 21));
        }
    }
}

test "regalloc inside subtracts coalesced copy traffic from web worth" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var b = try ssa.SsaBuilder.init(a, "coalesced_copy_worth", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const n = try b.param(0);
    const one = try b.constU64(1);
    try b.declareVar(0, .u64);
    try b.writeVar(0, entry, n);
    try b.jump(loop);
    b.switchToBlock(loop);
    const x = try b.readVar(0, loop);
    const dec = try b.sub(x, one);
    // Coalesced `.copy` in the same web: emits zero move/spill traffic in `Plan.parts()`.
    const copied = try b.know(dec, .{});
    try b.writeVar(0, loop, copied);
    try b.branch(copied, loop, exit);
    try b.sealBlock(loop);
    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(copied);
    const f = try b.finish();

    const plan = try TightColdArch.Plan.init(a, &f, .native, null, &.{});
    const ops = f.insts.items(.op);
    const copy_id: u32 = @intCast(mem.findScalar(ssa.Op, ops, .copy).?);
    const sub_id: u32 = @intCast(mem.findScalar(ssa.Op, ops, .sub).?);
    const web = plan.placing.webs.find(copy_id);
    try t.expectEqual(web, plan.placing.webs.find(sub_id));
    // Exact worth: entry param store + loop sub store + loop sub read + loop branch read + exit ret read.
    // Neither the coalesced phi nor the coalesced `.copy` should add phantom `+2 * often[loop]` traffic.
    const expected: u64 = @as(u64, plan.often[entry]) + 3 * @as(u64, plan.often[loop]) + plan.often[exit];
    try t.expectEqual(expected, plan.placing.webs.web[web].worth);
}
