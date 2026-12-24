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

const fp_pool = [_]u5{ 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31 };

fn isFpProducer(m: *const mir.MFunc, f: *const Function, id: ValueId) bool {
    const ty = f.insts.items(.ty)[id];
    if (ty != .f32 and ty != .f64) return false;
    if (m.op(id) == .fp) return !m.rows.items(.fp)[id].forward;
    return switch (f.insts.items(.op)[id]) {
        .u64_to_f64, .i64_to_f64, .float_resize, .reinterpret => true,
        else => false,
    };
}

/// Reserve v0/v1 for arithmetic scratch and v16..v31 for promoted vectors
/// (reused for scalar floats when `allow_high` is true: no vectors and no calls).
/// Walk backwards from each last use, committing a bank change only after
/// every read has been seen in this region. Otherwise the GP or spill home
/// remains valid. Calls and NEON/vector operations split regions.
pub fn floatSlots(m: *mir.MFunc, f: *const Function, a: anytype, allow_high: bool, first: u32, end: u32) void {
    const Pending = struct { id: ValueId = NONE, reads: u32 = 0 };
    var active: [fp_pool.len]Pending = @splat(.{});
    const pool_len: usize = if (allow_high) fp_pool.len else 6;
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    const types = f.insts.items(.ty);
    var i = end;
    while (i > first) {
        i -= 1;
        const op = ops[i];
        const mop = m.op(i);
        if (mop == .neon or op == .call or op == .call_indirect or op == .syscall or
            op == .memchr or op == .thread_addr or op == .vector or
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
        if (mop == .fp) {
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
            for (active[0..pool_len]) |*r| {
                if (r.id == id) {
                    r.reads += 1;
                    break;
                }
                if (free == null and r.id == NONE) free = r;
            } else if (a.alive.last[id] == ssa_user) {
                if (free) |r| r.* = .{ .id = id, .reads = 1 };
            }
        }
        // Retire after the reads so the destination is distinct from both sources.
        for (active[0..pool_len], 0..) |*r, k| {
            if (r.id != i) continue;
            if (r.reads == a.use_count[i]) a.locs[i] = .{ .tag = .reg, .val = fp_base + @as(u32, fp_pool[k]) };
            r.* = .{};
            break;
        }
    }
}

/// Caller registers and argument registers fit the IPRA low-half mask.
/// Registers that no value gets, by bit. Tests take some away, so that small programs have too few.
pub threadlocal var told = false;
pub threadlocal var tellgiven: []const webs_.Given = &.{};
pub threadlocal var withheld: u32 = 0;

pub fn For(comptime Config: type) type {
    return struct {
        pub const MAX_REGS = Config.MAX_REGS;
        const CodegenMode = Config.CodegenMode;
        const CodegenError = Config.CodegenError;
        const arg_regs: []const u5 = Config.ARG_REGS;
        const max_params = Config.MAX_PARAMS;

        const argument_masks = blk: {
            var masks: [arg_regs.len + 1]u16 = @splat(0);
            for (arg_regs, 0..) |r, i| masks[i + 1] = masks[i] | (@as(u16, 1) << @intCast(r));
            break :blk masks;
        };

        /// Around instruction `at`: what `register` holds goes to `place` before it, and comes back behind it.
        pub const Save = struct {
            at: u32,
            register: u5,
            place: Loc,
            store: bool = true,
            load: bool,

            fn before(_: void, x: Save, y: Save) bool {
                return if (x.at != y.at) x.at < y.at else x.register < y.register;
            }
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
                if (a.saves.len == 0) return &.{};
                const range = std.sort.equalRange(Save, a.saves, at, struct {
                    fn order(want: u32, s: Save) std.math.Order {
                        return std.math.order(want, s.at);
                    }
                }.order);
                return a.saves[range[0]..range[1]];
            }

            /// Closes the frame over the stack objects that `register` puts in a register, which nothing reads or
            /// writes in memory. A function whose vectors all fit then needs no frame for them.
            pub fn leaveOut(a: *@This(), func: *const Function, register: []const u5) CodegenError!void {
                const ops = func.insts.items(.op);
                var bytes: u32 = 0;
                for (ops, a.locs, register, 0..) |op, *loc, r, i| if (op == .stack_alloc) {
                    if (r != 0) {
                        loc.* = .{};
                        continue;
                    }
                    loc.* = try stackObject(&bytes, func.insts.items(.lhs)[i], func.insts.items(.rhs)[i]);
                    loc.val += a.locals_base;
                };
                const spills = alignUp(a.locals_base + bytes, 8);
                const less = a.spills_base - spills;
                // Both ends of the spills are at 8 bytes, and the frame ends at 16.
                var end = spills;
                for (a.locs) |*loc| if (loc.tag == .spill) {
                    loc.val -= less;
                    end = @max(end, loc.val + 8);
                };
                for (a.saves) |*save| if (save.place.tag == .spill) {
                    save.place.val -= less;
                    end = @max(end, save.place.val + 8);
                };
                a.spills_base = spills;
                a.frame_size = alignUp(end, 16);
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
        pub fn allocate(scratch: Allocator, func: *const Function, mode: CodegenMode, callee_clobbers: ?[]const u32, given: []const webs_.Given) CodegenError!Allocation {
            const locs = try scratch.alloc(Loc, func.insts.len);
            @memset(locs, .{});
            const frame = try Frame.init(func, mode, locs);
            const plan = try Plan.init(scratch, func, mode, callee_clobbers, given);
            for (locs, 0..) |*loc, i| {
                if (plan.alive.of(i).len != 0) loc.* = plan.at(@intCast(i));
            }
            const p = &plan.placing;
            var result = try finish(mode, p.kept, p.used, frame.has_calls, frame.outgoing, frame.locals, @intCast(p.slots.items.len), locs, plan.saves, plan.alive);
            if (frame.has_area) for (func.insts.items(.op), 0..) |op, i| {
                if (op != .argument_area) continue;
                const incoming = func.insts.items(.aux)[i] == @backingInt(ssa.Area.incoming);
                locs[i] = .{ .tag = .stack_obj, .val = if (incoming) result.frame_size else 0 };
            };
            result.locs = locs;
            return result;
        }

        /// Where each value goes, before the frame has its layout.
        pub const Plan = struct {
            func: *const Function,
            often: []const u32,
            alive: *const Alive,
            loose: []const bool,
            worth: []const u64,
            wishes: []const webs_.Wish,
            placing: Placing,
            saves: []Save,

            /// `given`: empty, or what `splits.zig` decided for each value.
            pub fn init(scratch: Allocator, func: *const Function, mode: CodegenMode, callee_clobbers: ?[]const u32, given: []const webs_.Given) CodegenError!Plan {
                const often = try frequency.run(scratch, func, u32, callee_clobbers orelse &.{}, frequency.marked);
                @import("oracle.zig").counts(often);
                const alive = try scratch.create(Alive);
                alive.* = try Alive.init(scratch, func);
                const loose = try scratch.alloc(bool, func.insts.len);
                const worth = try worths(scratch, func, mode, alive, often, loose);
                const alone = try scratch.alloc(bool, func.insts.len);
                for (alone, func.insts.items(.op)) |*x, op| x.* = Config.REMAT_CONSTANTS and mode == .native and op == .const_u64;
                var wishes: std.ArrayListUnmanaged(webs_.Wish) = .empty;
                const webs = try webs_.build(scratch, func, alive, often, alone, given, &wishes);
                for (worth, loose, 0..) |w, l, v| {
                    if (!l) webs.web[webs.find(@intCast(v))].worth += w;
                }
                inside(func, alive, often, webs);
                if (mode == .native) try fixedPlaces(scratch, func, alive, often, &wishes);
                var self: Plan = .{
                    .func = func,
                    .often = often,
                    .alive = alive,
                    .loose = loose,
                    .worth = worth,
                    .wishes = wishes.items,
                    .placing = try Placing.init(scratch, func, mode, alive, often, webs, wishes.items, callee_clobbers),
                    .saves = &.{},
                };
                const order = try self.placing.byWorth(loose);
                told = false;
                tellgiven = given;
                for (order) |w| {
                    if (given.len == 0 or !try self.placing.put(w, given[w].place)) try self.placing.settle(w);
                }
                self.placing.count();
                self.saves = try self.placing.saves(order);
                if (std.c.getenv("WEBS")) |w| if (std.fmt.parseInt(u32, std.mem.span(w), 10) catch 0 == @import("oracle.zig").id) {
                    std.debug.print("PLAN insts {d}\n", .{func.insts.len});
                    for (order, 0..) |x, k| {
                        const web = self.placing.webs.web[x];
                        var crossed: u64 = 0;
                        var calls = self.placing.crossed(x);
                        while (calls.next()) |c| crossed += c.often;
                        std.debug.print("WEB {d} %{d} {t} {t} {d} worth {d} paid {d} rate {d} length {d} calls {d}\n", .{ k, x, func.insts.items(.op)[x], self.placing.where[x].tag, self.placing.where[x].val, web.worth, self.placing.paid[x], web.worth *| 1024 / @max(1, self.placing.room(web.spans)), n: {
                            var n: usize = 0;
                            for (web.spans) |sp| n += @popCount(sp.bits);
                            break :n n;
                        }, crossed });
                    }
                };
                if (std.c.getenv("BRANCHES") != null) @import("oracle.zig").describe(func, often, callee_clobbers orelse &.{});
                if (std.c.getenv("JUDGE") != null) {
                    const real = try scratch.dupe(u32, often);
                    if (@import("oracle.zig").judge(real)) |runs| {
                        var other = self;
                        other.often = real;
                        other.worth = try worths(scratch, func, mode, alive, real, try scratch.alloc(bool, func.insts.len));
                        std.debug.print("JUDGE {d} {d} {any} {d}\n", .{ @import("oracle.zig").id, runs, other.parts(), other.cost() });
                    }
                }
                return self;
            }

            /// A phi was counted as a store, and what comes to it as a load. In one web that is no move, wherever it is.
            fn inside(func: *const Function, alive: *const Alive, often: []const u32, webs: webs_.Webs) void {
                for (func.insts.items(.op), 0..) |op, i| {
                    if (op != .phi or alive.of(i).len == 0) continue;
                    const web = webs.find(@intCast(i));
                    const here = often[alive.home[i]];
                    var stored: u64 = 0;
                    var loaded: u64 = 0;
                    for (func.phiArgsOf(i)) |inc| {
                        if (webs.find(inc.value) == web) loaded += often[inc.block] else stored += @min(here, often[inc.block]);
                    }
                    webs.web[web].worth = webs.web[web].worth - loaded - here + @min(here, stored);
                }
            }

            /// The place of a value that is alive somewhere.
            pub fn at(self: *const Plan, v: ValueId) Loc {
                return if (self.loose[v]) .{ .tag = .remat, .val = v } else self.placing.where[self.placing.webs.find(v)];
            }

            /// How often an instruction runs that is only there because of the places: loads, stores and moves. Two
            /// plans of one function compare by it.
            pub fn cost(self: *const Plan) u64 {
                var sum: u64 = 0;
                for (self.parts()) |x| sum += x;
                return sum;
            }

            /// phi moves, copies, constants, stores, loads, saves, kept, fixed
            pub fn parts(self: *const Plan) [8]u64 {
                const f = self.func;
                const ops = f.insts.items(.op);
                var sum: [8]u64 = @splat(0);
                for (f.blocks.items, self.often, 0..) |block, here, b| for (block.inst_start..block.inst_end) |i| {
                    const v: ValueId = @intCast(i);
                    const lives = self.alive.of(i).len != 0;
                    switch (ops[i]) {
                        .phi => {
                            if (lives) for (f.phiArgsOf(i)) |inc| {
                                sum[0] += self.move(v, inc.value) * @min(self.often[inc.block], here);
                            };
                            continue;
                        },
                        .copy => {
                            if (lives) sum[1] += self.move(v, f.insts.items(.lhs)[i]) * here;
                            continue;
                        },
                        .const_u64 => if (lives and self.at(v).tag == .remat) {
                            sum[2] += self.worth[i];
                            continue;
                        },
                        else => {},
                    }
                    if (lives and self.at(v).tag == .spill) sum[3] += here;
                    var inputs = f.operands(i);
                    while (inputs.next()) |x| {
                        if (self.alive.of(x.value).len != 0 and self.at(x.value).tag == .spill) sum[4] += self.often[x.block orelse b];
                    }
                };
                for (self.saves) |x| sum[5] += @as(u64, @intFromBool(x.store and x.place.tag == .spill)) * self.often[self.alive.home[x.at]] + @as(u64, @intFromBool(x.load)) * self.often[self.alive.home[x.at]];
                for (self.placing.kept) |r| {
                    if (self.placing.used >> r & 1 != 0) sum[6] += @intCast(keptPrice());
                }
                for (self.wishes) |x| if (x.other >= webs_.Wish.fixed) {
                    const loc = self.at(x.value);
                    if (loc.tag == .reg and loc.val != x.other - webs_.Wish.fixed) sum[7] += x.often;
                };
                return sum;
            }

            fn move(self: *const Plan, to: ValueId, from: ValueId) u64 {
                const x = self.at(to);
                const y = self.at(from);
                if (x.tag == y.tag and x.val == y.val) return 0;
                // A constant that is made where it is read has that read in its worth.
                return @as(u64, @intFromBool(x.tag == .spill)) + @as(u64, @intFromBool(y.tag == .spill)) + @intFromBool(x.tag == .reg and y.tag == .reg);
            }
        };

        /// For the caller's value in a register: once for all that will be there, and a little less than around a call,
        /// as two are saved together.
        const kept_price_ = 2 * frequency.once - 1;
        pub fn keptPrice() i64 {
            const w = std.c.getenv("KEPT") orelse return kept_price_;
            return std.fmt.parseInt(i64, std.mem.span(w), 10) catch unreachable;
        }

        /// What the frame holds whatever the values do.
        const Frame = struct {
            outgoing: u32 = 0,
            locals: u32 = 0,
            has_calls: bool = false,
            has_area: bool = false,

            fn init(func: *const Function, mode: CodegenMode, locs: []Loc) CodegenError!Frame {
                var self: Frame = .{};
                if (func.param_count > max_params or (mode.isSfi() and func.param_count > arg_regs.len)) return error.TooManyCallArgs;
                const lhs = func.insts.items(.lhs);
                for (func.insts.items(.op), 0..) |op, i| switch (op) {
                    .argument_area => {
                        const area = func.insts.items(.aux)[i];
                        if (mode.isSfi() or area > 1) return error.UnsupportedOp;
                        if (lhs[i] > std.math.maxInt(u24)) return error.FrameTooLarge;
                        self.has_area = true;
                        if (area == @backingInt(ssa.Area.outgoing)) self.outgoing = @max(self.outgoing, alignUp(lhs[i], 16));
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

        /// What each value costs in memory: a store where it is made, a load for each read. A constant costs what it
        /// takes to make it at each read that cannot have it in the instruction, less what it takes to make it once.
        /// Where that is nothing it is loose, and needs no place.
        fn worths(scratch: Allocator, func: *const Function, mode: CodegenMode, alive: *const Alive, often: []const u32, loose: []bool) ![]u64 {
            const n = func.insts.len;
            const ops = func.insts.items(.op);
            const worth = try scratch.alloc(u64, n);
            @memset(worth, 0);
            const constants = Config.REMAT_CONSTANTS and mode == .native;
            for (func.blocks.items, 0..) |block, b| for (block.inst_start..block.inst_end) |i| {
                var inputs = func.operands(i);
                var k: usize = 0;
                while (inputs.next()) |x| : (k += 1) if (x.value < n) {
                    if (constants and ops[x.value] == .const_u64 and foldable(func, x.value, @intCast(i))) continue;
                    worth[x.value] += often[x.block orelse b];
                };
            };
            for (ops, 0..) |op, i| {
                loose[i] = false;
                if (alive.of(i).len == 0) continue;
                const here = often[if (op == .param) 0 else alive.home[i]];
                if (!constants or op != .const_u64) {
                    worth[i] += here;
                    continue;
                }
                const value = func.constValueAt(@intCast(i));
                worth[i] = if (value == 0) 0 else (worth[i] -| here) * Config.constMaterializeCost(value);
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
                    const own = x.op == .vector and if (ssa.VectorOp.decode(x.aux)) |v| v.sources() != null else false;
                    break :held own and for (args, 0..) |arg, k| {
                        if (arg == c and k + 2 != args.len) break false;
                    } else true;
                },
                .none, .indirect => false,
                .lhs => Config.canFoldConst(func, c, i, false),
                .pair => (x.lhs != c or Config.canFoldConst(func, c, i, false)) and (x.rhs != c or Config.canFoldConst(func, c, i, true)),
                .triple => (x.lhs != c or Config.canFoldConst(func, c, i, false)) and (x.rhs != c and x.aux != c or Config.canFoldConst(func, c, i, true)),
            };
        }

        /// The register in which the machine gives a value or wants it: parameters and results arrive in one of the
        /// calling convention, arguments and returned values leave in one. A value that lives there needs no move.
        /// Nothing depends on these, so a float or a wide argument has none.
        fn fixedPlaces(scratch: Allocator, func: *const Function, alive: *const Alive, often: []const u32, wishes: *std.ArrayListUnmanaged(webs_.Wish)) !void {
            if (!@import("../ir/opt.zig").passes.runs(.register_wishes)) return;
            const tys = func.insts.items(.ty);
            const result = webs_.Wish.fixed;
            var next: usize = 0;
            var wide = false;
            for (func.insts.items(.op), 0..) |op, i| {
                const v: u32 = @intCast(i);
                const home = alive.home[i];
                const here = often[home];
                switch (op) {
                    .thread_addr => try wishes.append(scratch, .{ .value = v, .other = result, .often = here, .at = home, .other_at = home }),
                    .ret => {
                        const x = func.insts.items(.lhs)[i];
                        if (x < tys.len and tys[x].isIntOrPtr()) try wishes.append(scratch, .{ .value = x, .other = result, .often = here, .at = home, .other_at = home });
                    },
                    .call, .call_indirect => {
                        for (func.callArgsOf(i)[@intFromBool(tys[i].isPair())..], 0..) |arg, k| {
                            if (k == arg_regs.len or !tys[arg].isIntOrPtr()) break;
                            try wishes.append(scratch, .{ .value = arg, .other = result + arg_regs[k], .often = here, .at = home, .other_at = home });
                        }
                        if (tys[i].isIntOrPtr()) try wishes.append(scratch, .{ .value = v, .other = result, .often = here, .at = home, .other_at = home });
                    },
                    .param => {
                        if (wide or func.insts.items(.aux)[i] != next) continue;
                        wide = next == arg_regs.len or !tys[i].isIntOrPtr();
                        if (wide) continue;
                        try wishes.append(scratch, .{ .value = v, .other = result + arg_regs[next], .often = often[0], .at = 0, .other_at = 0 });
                        next += 1;
                    },
                    else => {},
                }
            }
        }

        const Call = struct { at: u32, often: u32, lost: u16, pad: u32 };

        pub const Placing = struct {
            a: Allocator,
            func: *const Function,
            alive: *const Alive,
            often: []const u32,
            webs: webs_.Webs,
            /// Sorted by web, both ways for two values.
            wishes: []const webs_.Wish,
            first_wish: []const u32,
            calls: []const Call,
            /// The first call of each chunk.
            first_call: []const u32,
            chunks: usize,
            /// For each register the moments at which something is in it.
            taken: []u64,
            slots: std.ArrayListUnmanaged([]u64) = .empty,
            where: []Loc,
            slot_of: []u32,
            pool: []const u5,
            kept: []const u5,
            used: u32 = 0,
            native: bool,
            /// What each web pays for its register: calls, moves, the first use of one that is saved.
            paid: []i64,
            homeless: std.ArrayListUnmanaged(u32) = .empty,
            /// How often a web lost its register again.
            moved: u32 = 0,

            /// Those that lost their register since the last web was placed, and what they had.
            trail: std.ArrayListUnmanaged(struct { web: u32, register: u5, paid: i64, value: i64 }) = .empty,

            settling: u32 = NONE,

            const most_moves = 1 << 14;
            const longest_trail = 64;

            fn init(a: Allocator, func: *const Function, mode: CodegenMode, alive: *const Alive, often: []const u32, webs: webs_.Webs, moves: []const webs_.Wish, masks: ?[]const u32) !Placing {
                const n = func.insts.len;
                const chunks = alive_.chunksOf(func);
                // Guard exits bypass the normal epilogue and cannot use callee saves.
                const kept: []const u5 = if (Config.guardedFrame(mode)) &.{} else if (mode.isSfi()) Config.CALLEE_REGS_SFI else Config.CALLEE_REGS_NATIVE;
                var self: Placing = .{
                    .a = a,
                    .func = func,
                    .alive = alive,
                    .often = often,
                    .webs = webs,
                    .wishes = &.{},
                    .first_wish = &.{},
                    .calls = &.{},
                    .first_call = &.{},
                    .chunks = chunks,
                    .taken = try a.alloc(u64, chunks * Config.MAX_REGS),
                    .where = try a.alloc(Loc, n),
                    .slot_of = try a.alloc(u32, n),
                    .paid = try a.alloc(i64, n),
                    .pool = if (mode == .native) Config.NATIVE_CALLER_REGS else Config.CALLER_REGS,
                    .kept = kept,
                    .native = mode == .native,
                };
                @memset(self.taken, 0);
                @memset(self.where, .{});
                @memset(self.slot_of, NONE);
                @memset(self.paid, 0);
                try self.readCalls(masks);
                try self.readWishes(moves);
                return self;
            }

            fn readCalls(self: *Placing, masks: ?[]const u32) !void {
                const ops = self.func.insts.items(.op);
                var calls: std.ArrayListUnmanaged(Call) = .empty;
                const first = try self.a.alloc(u32, self.chunks + 1);
                for (ops, 0..) |op, i| {
                    if (i % 32 == 0) first[i / 32] = @intCast(calls.items.len);
                    if (op != .call and op != .call_indirect and op != .thread_addr and !losesRegisters(op)) continue;
                    const lost = callMask(self.func, i, if (op == .call) self.func.callArgsOf(i).len else 0, masks);
                    if (lost == 0) continue;
                    try calls.append(self.a, .{ .at = @intCast(i), .often = self.often[self.alive.home[i]], .lost = lost, .pad = if (self.func.unwinds(i)) self.func.insts.items(.rhs)[i + 1] else NONE });
                }
                @memset(first[(ops.len + 31) / 32 ..], @intCast(calls.items.len));
                self.calls = calls.items;
                self.first_call = first;
            }

            fn readWishes(self: *Placing, moves: []const webs_.Wish) !void {
                const n = self.func.insts.len;
                const first = try self.a.alloc(u32, n + 2);
                @memset(first, 0);
                for (moves) |m| {
                    first[self.webs.find(m.value) + 2] += 1;
                    if (m.other < webs_.Wish.fixed) first[self.webs.find(m.other) + 2] += 1;
                }
                for (1..first.len) |i| first[i] += first[i - 1];
                const wishes = try self.a.alloc(webs_.Wish, first[n + 1]);
                for (moves) |m| {
                    const x = self.webs.find(m.value);
                    wishes[first[x + 1]] = m;
                    first[x + 1] += 1;
                    if (m.other >= webs_.Wish.fixed) continue;
                    const y = self.webs.find(m.other);
                    wishes[first[y + 1]] = .{ .value = m.other, .other = m.value, .often = m.often, .at = m.other_at, .other_at = m.at };
                    first[y + 1] += 1;
                }
                self.wishes = wishes;
                self.first_wish = first;
            }

            const Next = struct {
                web: u32,
                /// Worth for the room it takes.
                rate: u64,

                fn before(_: void, x: Next, y: Next) bool {
                    return if (x.rate != y.rate) x.rate > y.rate else x.web < y.web;
                }
            };

            /// The moments, each as often as it passes: a register that is taken where nothing runs is no loss.
            fn room(self: *const Placing, spans: []const alive_.Span) u64 {
                const home = self.alive.home;
                var sum: u64 = 0;
                for (spans) |s| {
                    const first = 32 * @as(usize, s.chunk);
                    const last = @min(first + 31, home.len - 1);
                    if (home[@min(first, last)] == home[last]) {
                        sum += @as(u64, @popCount(s.bits)) * self.often[home[last]];
                        continue;
                    }
                    var bits = s.bits;
                    while (bits != 0) : (bits &= bits - 1) sum += self.often[home[@min(first + @ctz(bits) / 2, last)]];
                }
                return sum;
            }

            fn byWorth(self: *Placing, loose: []const bool) ![]const u32 {
                var next: std.ArrayListUnmanaged(Next) = .empty;
                for (loose, 0..) |l, v| {
                    const web = self.webs.web[v];
                    if (l or self.webs.of[v] != v or web.spans.len == 0) continue;
                    // A block that no way leads to never runs, so what lives only there takes no room.
                    try next.append(self.a, .{ .web = @intCast(v), .rate = web.worth *| 1024 / @max(1, self.room(web.spans)) });
                }
                std.mem.sort(Next, next.items, {}, Next.before);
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
                                self.k + 1 < self.spans.len and self.spans[self.k + 1].chunk == s.chunk + 1 and self.spans[self.k + 1].bits & 1 != 0;
                            if (behind and self.p.webs.find(c.at) != self.web) return c;
                        }
                    }
                    return null;
                }
            };

            pub fn crossed(self: *const Placing, web: u32) Crossed {
                return .{ .p = self, .web = web, .spans = self.webs.web[web].spans };
            }

            pub const never = std.math.maxInt(i64) / 2;

            /// What each register costs a value of `web` for `spans`, apart from moves.
            pub fn prices(self: *const Placing, web: u32, spans: []const alive_.Span) [Config.MAX_REGS]i64 {
                var cost: [Config.MAX_REGS]i64 = @splat(0);
                var calls: Crossed = .{ .p = self, .web = web, .spans = spans };
                while (calls.next()) |c| {
                    const price: i64 = if (self.saveable(c)) 2 * @as(i64, c.often) else never;
                    for (self.pool) |r| {
                        if (c.lost >> @intCast(r) & 1 != 0) cost[r] = @min(never, cost[r] + price);
                    }
                }
                for (self.kept) |r| {
                    if (self.used >> r & 1 == 0) cost[r] = keptPrice();
                }
                return cost;
            }

            /// Finds a place for `web`, and new ones for those that gave theirs up for it. If all of them together save less
            /// than before, everything stays as it was.
            fn settle(self: *Placing, web: u32) !void {
                std.debug.assert(self.homeless.items.len == 0 and self.trail.items.len == 0);
                defer self.trail.clearRetainingCapacity();
                self.settling = web;
                try self.place(web, true);
                if (self.homeless.items.len == 0) return;
                const kept = self.used;
                while (self.homeless.pop()) |w| try self.place(w, self.trail.items.len < longest_trail);
                var gain = self.value(web);
                for (self.trail.items) |x| gain += self.value(x.web) - x.value;
                if (gain > 0) return;
                self.used = kept;
                self.leave(web);
                for (self.trail.items) |x| self.leave(x.web);
                for (self.trail.items) |x| {
                    self.take(x.web, x.register);
                    self.paid[x.web] = x.paid;
                }
                self.where[web] = try self.memory(web);
            }

            fn followed(self: *const Placing, web: u32) bool {
                if (web == self.settling) return true;
                for (self.trail.items) |x| if (x.web == web) return true;
                return false;
            }

            /// What the register of `web` saves.
            fn value(self: *const Placing, web: u32) i64 {
                return if (self.where[web].tag != .reg) 0 else @as(i64, @intCast(@min(self.webs.web[web].worth, never - 1))) - self.paid[web];
            }

            fn leave(self: *Placing, web: u32) void {
                const loc = self.where[web];
                self.where[web] = .{};
                if (loc.tag != .reg) return;
                for (self.webs.web[web].spans) |s| self.taken[@as(usize, loc.val) * self.chunks + s.chunk] &= ~s.bits;
            }

            /// Which registers hold something in the end.
            fn count(self: *Placing) void {
                self.used = 0;
                for (self.where, 0..) |loc, w| {
                    if (loc.tag == .reg and self.webs.of[w] == w) self.used |= @as(u32, 1) << @intCast(loc.val);
                }
            }

            fn place(self: *Placing, web: u32, evicts: bool) !void {
                const w = self.webs.web[web];
                var cost = self.prices(web, w.spans);
                for (self.wishes[self.first_wish[web]..self.first_wish[web + 1]]) |x| {
                    const r = if (x.other >= webs_.Wish.fixed) x.other - webs_.Wish.fixed else r: {
                        const loc = self.where[self.webs.find(x.other)];
                        break :r if (loc.tag == .reg) loc.val else continue;
                    };
                    cost[r] -= x.often;
                }
                var best: ?u5 = null;
                var least: i64 = @intCast(@min(w.worth, never - 1));
                for ([_][]const u5{ self.pool, self.kept }) |pool| for (pool) |r| {
                    if (cost[r] >= least or !self.free(r, w.spans)) continue;
                    best = r;
                    least = cost[r];
                };
                if (best) |r| {
                    self.paid[web] = cost[r];
                    return self.take(web, r);
                }
                if (evicts) if (self.weakest(web, &cost)) |r| {
                    try self.clear(r, w.spans);
                    self.paid[web] = cost[r];
                    return self.take(web, r);
                };
                self.where[web] = try self.memory(web);
            }

            /// The register where all that is in the way of `web` saves less than `web` would, or finds another one. A value of
            /// code that seldom runs came first if it takes little room, but it must not keep out one that a loop reads.
            fn weakest(self: *Placing, web: u32, cost: *const [Config.MAX_REGS]i64) ?u5 {
                if (self.moved >= most_moves or !@import("../ir/opt.zig").passes.runs(.evictions)) return null;
                const w = self.webs.web[web];
                const margin: i64 = if (std.c.getenv("MARGIN")) |m| std.fmt.parseInt(i64, std.mem.span(m), 10) catch unreachable else 1;
                var left: [Config.MAX_REGS]i64 = @splat(0);
                const worth: i64 = @intCast(@min(w.worth, never - 1));
                for ([_][]const u5{ self.pool, self.kept }) |pool| for (pool) |r| {
                    left[r] = worth - cost[r];
                };
                for (self.where, 0..) |loc, x| {
                    if (loc.tag != .reg or left[loc.val] <= 0 or self.webs.of[x] != x) continue;
                    if (alive_.meet(self.webs.web[x].spans, w.spans)) left[loc.val] -= margin * self.loss(@intCast(x));
                }
                const r = std.mem.findMax(i64, &left);
                return if (left[r] > 0) @intCast(r) else null;
            }

            /// What is lost if `web` goes from its register to the best one that is free, or to memory.
            fn loss(self: *const Placing, web: u32) i64 {
                const spans = self.webs.web[web].spans;
                var least = self.value(web);
                const costs = self.prices(web, spans);
                for ([_][]const u5{ self.pool, self.kept }) |pool| for (pool) |r| {
                    const more = costs[r] - self.paid[web];
                    if (more < least and self.free(r, spans)) least = more;
                };
                return @max(0, least);
            }

            fn clear(self: *Placing, r: u5, spans: []const alive_.Span) !void {
                for (self.where, 0..) |loc, x| {
                    if (loc.tag != .reg or loc.val != r or self.webs.of[x] != x) continue;
                    if (!alive_.meet(self.webs.web[x].spans, spans)) continue;
                    if (!self.followed(@intCast(x))) try self.trail.append(self.a, .{ .web = @intCast(x), .register = r, .paid = self.paid[x], .value = self.value(@intCast(x)) });
                    try self.homeless.append(self.a, @intCast(x));
                    self.leave(@intCast(x));
                    self.moved += 1;
                }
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
                const r: u5 = @intCast(wanted);
                if (!self.free(r, self.webs.web[web].spans)) {
                    if (std.c.getenv("SPLITS") != null and !told) {
                        told = true;
                        for (self.where, 0..) |l, x| if (self.webs.of[x] == x and l.tag == .reg and l.val == r and alive_.meet(self.webs.web[x].spans, self.webs.web[web].spans)) {
                            std.debug.print("TAKEN insts {d} web {d} reg {d} by {d}:", .{ self.func.insts.len, web, r, x });
                            for (self.webs.web[web].spans) |sp| for (self.webs.web[x].spans) |sq| if (sq.chunk == sp.chunk and sq.bits & sp.bits != 0) std.debug.print(" at {d}+{x}", .{ sp.chunk * 32, sq.bits & sp.bits });
                            std.debug.print("\n", .{});
                            for ([_]usize{ x, web }) |y| {
                                std.debug.print("  web {d} given {any}:", .{ y, tellgiven[y] });
                                for (0..self.func.insts.len) |z| if (self.webs.find(@intCast(z)) == y) std.debug.print(" %{d}={t}@b{d}", .{ z, self.func.insts.items(.op)[z], self.alive.home[z] });
                                for (self.webs.web[y].spans) |sp| std.debug.print(" {d}+{x}", .{ sp.chunk * 32, sp.bits });
                                std.debug.print("\n", .{});
                            }
                        };
                    }
                    return false;
                }
                self.take(web, r);
                return true;
            }

            /// Where a value is while no register has it. A constant is made again.
            fn memory(self: *Placing, web: u32) !Loc {
                const constant = Config.REMAT_CONSTANTS and self.native and self.func.insts.items(.op)[web] == .const_u64;
                return if (constant) .{ .tag = .remat, .val = web } else .{ .tag = .spill, .val = 8 * try self.slot(web) };
            }

            pub fn free(self: *const Placing, r: u5, spans: []const alive_.Span) bool {
                if (@import("builtin").is_test and withheld >> r & 1 != 0) return false;
                const row = self.taken[@as(usize, r) * self.chunks ..][0..self.chunks];
                for (spans) |s| if (row[s.chunk] & s.bits != 0) return false;
                return true;
            }

            /// Behind a call with a landing pad the value is loaded in the pad too, after what the unwinder left in the
            /// register of a result is read.
            fn saveable(self: *const Placing, c: *const Call) bool {
                return Config.SAVES and self.native and (c.pad == NONE or self.func.insts.items(.op)[self.func.blocks.items[c.pad].inst_start + 1] == .caught);
            }

            fn slot(self: *Placing, web: u32) !u32 {
                if (self.slot_of[web] != NONE) return self.slot_of[web];
                const spans = self.webs.web[web].spans;
                const k = for (self.slots.items, 0..) |row, k| {
                    for (spans) |s| {
                        if (row[s.chunk] & s.bits != 0) break;
                    } else break k;
                } else k: {
                    const row = try self.a.alloc(u64, self.chunks);
                    @memset(row, 0);
                    try self.slots.append(self.a, row);
                    break :k self.slots.items.len - 1;
                };
                for (spans) |s| self.slots.items[k][s.chunk] |= s.bits;
                self.slot_of[web] = @intCast(k);
                return @intCast(k);
            }

            /// Whether the way on from a call that returns, and has a landing pad, reads `web`: behind the edge or on it.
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
                var all: std.ArrayListUnmanaged(Save) = .empty;
                for (order) |web| {
                    const loc = self.where[web];
                    if (loc.tag != .reg or std.mem.findScalar(u5, self.kept, @intCast(loc.val)) != null) continue;
                    const r: u5 = @intCast(loc.val);
                    var calls = self.crossed(web);
                    while (calls.next()) |c| {
                        if (c.lost >> @intCast(r) & 1 == 0) continue;
                        const spans = self.webs.web[web].spans;
                        const away = try self.memory(web);
                        try all.append(self.a, .{
                            .at = c.at,
                            .register = r,
                            .place = away,
                            .load = c.pad == NONE or self.returns(web, c.at),
                        });
                        if (c.pad == NONE) continue;
                        const start = self.func.blocks.items[c.pad].inst_start;
                        if (!alive_.holds(spans, alive_.reads(start))) continue;
                        try all.append(self.a, .{ .at = start + 1, .register = r, .place = away, .store = false, .load = true });
                    }
                }
                std.mem.sort(Save, all.items, {}, Save.before);
                return all.items;
            }
        };

        /// Operations beside calls that work in registers of their own.
        fn losesRegisters(op: Op) bool {
            return switch (op) {
                .vector, .syscall, .memchr, .atomic_cas, .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor => true,
                else => false,
            };
        }

        fn callMask(func: *const Function, pos: usize, argc: usize, callee_clobbers: ?[]const u32) u16 {
            if (func.insts.items(.op)[pos] == .thread_addr) return Config.THREAD_LOST orelse 0;
            if (func.insts.items(.op)[pos] == .vector and Config.vectorKeepsWords(ssa.VectorOp.decode(func.insts.items(.aux)[pos]))) return 0;
            const masks = callee_clobbers orelse return 0xffff;
            const target = func.insts.items(.aux)[pos];
            // A mask says what survives a return, not what survives unwinding.
            if (func.insts.items(.op)[pos] != .call or target >= masks.len or func.unwinds(pos)) return 0xffff;
            // A callee that never returns may not write its result register, but the caller still reads it.
            const ty = func.insts.items(.ty)[pos];
            const result: u16 = if (ty == .void or ty.isFloat()) 0 else if (ty.isPair()) 3 else 1;
            return @as(u16, @truncate(masks[target])) | argument_masks[@min(arg_regs.len, argc)] | result;
        }

        fn stackObject(bytes: *u32, size: u32, alignment: u32) CodegenError!Loc {
            const al = @max(alignment, 8);
            const limit = std.math.maxInt(u24);
            if (size > limit or al > limit or !Config.validAlignment(al)) return error.FrameTooLarge;
            const offset = alignUp(bytes.*, al);
            bytes.* = offset + @max(size, 8);
            if (bytes.* > limit) return error.FrameTooLarge;
            return .{ .tag = .stack_obj, .val = offset };
        }

        fn finish(mode: CodegenMode, callee_pool: []const u5, used_callee_mask: u32, has_calls: bool, outgoing_bytes: u32, local_bytes: u32, spill_count: u32, locs: []Loc, saves: []Save, alive: *const Alive) CodegenError!Allocation {
            const guarded = Config.guardedFrame(mode);
            var saved_callee: [12]u5 = undefined;
            var saved_callee_len: usize = 0;
            for (callee_pool) |r| {
                if ((used_callee_mask & (@as(u32, 1) << r)) != 0) {
                    saved_callee[saved_callee_len] = r;
                    saved_callee_len += 1;
                }
            }

            // Frame layout (all positive offsets from SP after `sub sp, sp, #frame_size`):
            // Outgoing stack arguments, optional frame record, then saved callee registers.
            // [locals_base .. locals_base + local_bytes): stack_alloc objects
            // [spills_base .. spills_base + spill_count * 8): spill slots
            const save_bytes: u32 = @intCast(saved_callee_len * 8);
            const callee_save_bytes = if (mode.isSfi()) save_bytes else alignUp(save_bytes, 16);
            const lr_save_bytes: u32 = if (!Config.LINK_REGISTER) 0 else if (mode.isSfi()) (if (has_calls) 8 else 0) else if (has_calls) 16 else 0;
            const locals_base: u32 = outgoing_bytes + lr_save_bytes + callee_save_bytes;
            const spills_base: u32 = alignUp(locals_base + local_bytes, 8);
            const raw_frame_size: u32 = alignUp(spills_base + spill_count * 8, 16);
            // In `sc_sfi_guard4g`, `sub sp, sp, #frame` must be a single instruction (`<= 4080`, or 4096-multiple).
            const frame_size = if (guarded and raw_frame_size > 4080) alignUp(raw_frame_size, 4096) else raw_frame_size;
            // Native SP adjustments encode two 12-bit chunks. SFI fuel and IXTV1 still bound frames to 16 bits.
            if (frame_size > Config.MAX_FRAME or (mode.isSfi() and frame_size > std.math.maxInt(u16))) return error.FrameTooLarge;

            if (spill_count != 0 or (local_bytes != 0 and locals_base != 0)) for (locs) |*loc| {
                if (loc.tag == .stack_obj) loc.val += locals_base;
                if (loc.tag == .spill) loc.val += spills_base;
            };
            for (saves) |*save| if (save.place.tag == .spill) {
                save.place.val += spills_base;
            };
            return .{
                .locs = locs,
                .use_count = alive.count,
                .single_user = alive.user,
                .alive = alive,
                .saves = saves,
                .saved_callee = saved_callee,
                .saved_callee_len = saved_callee_len,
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
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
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
    const dest = std.mem.findScalar(Op, ops, .add).?;
    const source = func.insts.items(.lhs)[dest];
    ops[dest] = .copy;
    func.insts.items(.rhs)[dest] = NONE;
    const scan = try arm.allocate(a, &func, .native, &.{}, &.{});
    try std.testing.expectEqualDeep(scan.locs[source], scan.locs[dest]);
    try std.testing.expect(scan.locs[dest].val != scan.locs[dest + 1].val);
}

test "regalloc leaves a value where the calling convention has it or wants it" {
    const arm = @import("aarch64/regalloc.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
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
    const scan = try arm.allocate(a, &func, .native, &.{}, &.{});
    const ops = func.insts.items(.op);
    const at = struct {
        fn at(locs: anytype, list: []const Op, op: Op) u32 {
            return locs[std.mem.findScalar(Op, list, op).?].val;
        }
    }.at;
    const param = std.mem.findScalar(Op, ops, .param).?;
    try std.testing.expectEqual(0, scan.locs[param].val);
    // Both `y` and the second argument want x1, and they are alive together.
    const wanted = [_]u32{ scan.locs[param + 1].val, at(scan.locs, ops, .load64) };
    try std.testing.expect((wanted[0] == 1) != (wanted[1] == 1));
    for ([_]Op{ .sub, .call, .add }) |op| try std.testing.expectEqual(0, at(scan.locs, ops, op));
}

test "regalloc places a value in a block that no way leads to" {
    const arm = @import("aarch64/regalloc.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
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
    const scan = try arm.allocate(a, &func, .native, &.{}, &.{});
    const made = std.mem.findScalarLast(Op, func.insts.items(.op), .load64).?;
    try std.testing.expect(func.blocks.items.len == 2 and (scan.locs[made].tag == .reg or scan.locs[made].tag == .spill));
}

test "regalloc spills a cold parameter before a longer live loop condition" {
    const arm = @import("aarch64/regalloc.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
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
    const scan = try arm.allocate(a, &func, .native, &.{}, &.{});
    const cond = func.insts.items(.lhs)[func.blocks.items[loop].inst_end - 1];
    try std.testing.expect(scan.locs[cond].tag == .reg);
    try std.testing.expect(scan.frame_size > scan.spills_base);
}

test "regalloc FP bank keeps simultaneous values distinct and leaves excess homes intact" {
    const t = std.testing;
    const arm = @import("aarch64/regalloc.zig");
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]bool{ false, true }) |allow_high| {
        const limit: usize = if (allow_high) fp_pool.len else 6;
        const count = limit + 2;
        for ([_]ssa.IrType{ .f32, .f64 }) |ty| {
            var b = try ssa.SsaBuilder.init(a, "pressure", &.{ ty, ty }, ty);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const x = try b.param(0);
            const y = try b.param(1);
            var products: [fp_pool.len + 2]ValueId = undefined;
            for (products[0..count]) |*p| p.* = try b.fmul(x, y);
            var last: ValueId = NONE;
            for (products[0..count]) |p| last = try b.fneg(p);
            try b.ret(last);
            const f = try b.finish();
            var m = try mir.MFunc.init(a, f.blocks.items);
            defer m.deinit(a);
            @import("aarch64/selection.zig").prepare(&m, &f);
            const alloc = try arm.allocate(a, &f, .native, null, &.{});
            const before = try a.dupe(Loc, alloc.locs);
            const blk = f.blocks.items[0];
            floatSlots(&m, &f, alloc, allow_high, blk.inst_start + 1, blk.inst_end);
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
            const expected_mask: u32 = if (allow_high) 0xffff_00fc else 0xfc;
            try t.expectEqual(expected_mask, seen);
        }
    }
}

test "regalloc FP bank requires every read before a call or other barrier" {
    const t = std.testing;
    const arm = @import("aarch64/regalloc.zig");
    var arena = std.heap.ArenaAllocator.init(t.allocator);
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
    const shared = try b.fsub(private, private);
    _ = try b.reinterpret(shared, .u64);
    const stored = try b.fdiv(shared, x);
    try b.store64(out, stored, 0);
    try b.ret(try b.fneg(stored));
    const f = try b.finish();
    var m = try mir.MFunc.init(a, f.blocks.items);
    defer m.deinit(a);
    @import("aarch64/selection.zig").prepare(&m, &f);
    const alloc = try arm.allocate(a, &f, .native, null, &.{});
    const before = try a.dupe(Loc, alloc.locs);
    const blk = f.blocks.items[0];
    floatSlots(&m, &f, alloc, false, blk.inst_start + 1, blk.inst_end);
    for (f.insts.items(.op), alloc.locs, before) |op, loc, original| {
        if (op == .fadd or op == .fsub) {
            try t.expect(loc.tag == .reg and loc.val >= fp_base + 2 and loc.val <= fp_base + 7);
        } else try t.expectEqualDeep(original, loc);
    }
}
