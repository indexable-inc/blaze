const ssa = @import("../ssa/mod.zig");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Bitset = @import("../../fast/bitset.zig").Bitset;
const Op = ssa.Op;
const IrType = ssa.IrType;
const Inst = ssa.Inst;
const Function = ssa.Function;
const ValueId = ssa.ValueId;
const NONE = ssa.NONE;
const gvnLookup = @import("gvn.zig").gvnLookup;
const gvnInsert = @import("gvn.zig").gvnInsert;
const GvnKey = @import("gvn.zig").GvnKey;
const GvnSlot = @import("gvn.zig").GvnSlot;
/// Constants that one pass can add. They get the ids after the last instruction.
pub const max_hoisted = 128;
const rules = @import("rules.zig");
const vector_rules = @import("vector_rules.zig");
const passes = @import("../passes.zig");
const OptStats = @import("pipeline.zig").OptStats;

/// A constant a debug build already has in this block.
pub const DevConst = struct { val: u64 = 0, ty: IrType = .void, id: ValueId = NONE };

/// Shared scalar facts for one pass. Only release mode owns a value table.
/// The pass itself sees `canonical` as read-only: every replacement of a value
/// is made here, and an algebraic one comes from `rules.zig`.
const explain = @import("../explain.zig");
pub fn Scalar(comptime release: bool, comptime tracing: bool) type {
    return struct {
        const Self = @This();
        func: *Function,
        log: if (tracing) *explain.Scalar else void,
        scratch: Allocator,
        canonical: []ValueId,
        is_const: Bitset,
        const_val: []u64,
        hoisted: *std.ArrayListUnmanaged(Inst),
        stats: *OptStats,
        gvn: if (release) struct {
            slots: []GvnSlot,
            undo: *std.ArrayListUnmanaged(u32),
            is_bool: Bitset,
            small: *[64]ValueId,
        } else void,

        /// Return true on insertion. Only newly interned entry constants may
        /// populate the small constant cache.
        pub fn intern(self: *const Self, i: ValueId, key: GvnKey) !bool {
            const slots = self.gvn.slots;
            const mask = slots.len - 1;
            const existing = gvnLookup(slots, mask, key);
            if (existing != NONE) {
                if ((key.op == @backingInt(Op.call) or key.op == @backingInt(Op.encoded)) and !std.mem.eql(ValueId, self.func.callArgsOf(existing), self.func.callArgsOf(i))) return true;
                self.canonical[i] = existing;
                self.stats.cse_hits += 1;
                return false;
            }
            try gvnInsert(slots, mask, self.gvn.undo, self.scratch, key, i);
            return true;
        }

        /// `intern` for an instruction with a list of arguments.
        pub fn interned(self: *const Self, i: ValueId) !bool {
            const x = self.func.insts.get(i);
            // The hash only selects a candidate. Compare every argument in intern.
            var hash: u32 = 0;
            for (self.func.callArgsOf(i)) |arg| hash = (hash *% 16777619) ^ arg;
            return self.intern(i, .{ .op = @backingInt(x.op), .ty = @backingInt(x.ty), .lhs = hash, .rhs = x.rhs, .aux = x.aux });
        }

        pub fn identity(a: Allocator, n: usize) ![]ValueId {
            const map = try a.alloc(ValueId, n);
            for (map, 0..) |*id, i| id.* = @intCast(i);
            return map;
        }

        fn alias(self: *const Self, i: ValueId, id: ValueId) void {
            self.canonical[i] = id;
            if (self.is_const.get(id)) {
                self.is_const.set(i);
                self.const_val[i] = self.const_val[id];
            }
        }

        fn facts(self: *const Self) rules.Facts {
            const n = self.func.insts.len;
            const insts = &self.func.insts;
            return .{
                .ops = insts.items(.op)[0..n],
                .tys = insts.items(.ty)[0..n],
                .lhs = insts.items(.lhs)[0..n],
                .rhs = insts.items(.rhs)[0..n],
                .aux = insts.items(.aux)[0..n],
                .is_const = self.is_const,
                .is_bool = if (release) self.gvn.is_bool else .{ .words = &.{}, .bit_len = 0 },
                .values = self.const_val,
            };
        }

        pub fn copy(self: *const Self, i: ValueId) void {
            const insts = &self.func.insts;
            const source = self.canonical[insts.items(.lhs)[i]];
            const knows = ssa.Known.decode(insts.get(i)) != null;
            if (insts.items(.rhs)[i] == NONE or knows and !release or self.localObject(source)) return self.alias(i, source);
            // It says something of the value from here on.
            insts.items(.lhs)[i] = source;
        }

        /// The word itself. Whoever goes to an address has no use for what a copy says of it.
        fn plain(self: *const Self, id: ValueId) ValueId {
            const insts = &self.func.insts;
            var v = self.canonical[id];
            while (v < insts.len and insts.items(.op)[v] == .copy and ssa.Known.decode(insts.get(v)) != null) v = self.canonical[insts.items(.lhs)[v]];
            return v;
        }

        /// Passes that ask whether an object escapes must see each use of its address.
        fn localObject(self: *const Self, id: ValueId) bool {
            const insts = &self.func.insts;
            var v = id;
            for (0..4) |_| {
                if (v >= insts.len or insts.items(.op)[v] != .gep and insts.items(.op)[v] != .reinterpret) break;
                v = self.canonical[insts.items(.lhs)[v]];
            }
            return v < insts.len and insts.items(.op)[v] == .stack_alloc;
        }

        /// A phi is its only incoming value, if it has only one besides itself.
        /// `f` and `phi(f, 0)` are the same question, so no second test makes a boolean of it.
        pub fn phi(self: *const Self, i: ValueId) void {
            const start = self.func.insts.items(.lhs)[i];
            const count = self.func.insts.items(.rhs)[i];
            var same: ValueId = NONE;
            var trivial = true;
            for (self.func.phi_incomings.items[start .. start + count]) |*inc| {
                // Only canonicalize values that are already strictly dominated/processed;
                // back-edge values have canonical[v] == v initially so this is always safe.
                inc.value = self.canonical[inc.value];
                if (inc.value == i or inc.value == same) continue;
                if (same == NONE) same = inc.value else trivial = false;
            }
            if (!trivial or same == NONE) {
                if (!release) return;
                const known = self.facts();
                for (self.func.phi_incomings.items[start .. start + count]) |inc| if (inc.value != i and !rules.atMostOne(&known, inc.value)) return;
                return self.gvn.is_bool.set(i);
            }
            self.alias(i, same);
            self.stats.folded += 1;
        }

        fn unwrapLocalAddr(self: *const Self, start: ValueId, extra: u32) ?struct { base: ValueId, disp: u32 } {
            const known = self.facts();
            var v = start;
            var disp: u64 = extra;
            for (0..12) |_| {
                if (v >= known.ops.len) return null;
                switch (known.ops[v]) {
                    .stack_alloc, .str_ptr => {
                        if (v == start or disp > std.math.maxInt(u32)) return null;
                        return .{ .base = v, .disp = @intCast(disp) };
                    },
                    .copy => v = self.canonical[known.lhs[v]],
                    .reinterpret => {
                        if ((known.tys[v] == .u64 or known.tys[v] == .ptr) and known.lhs[v] < known.tys.len and (known.tys[known.lhs[v]] == .ptr or known.tys[known.lhs[v]] == .u64)) {
                            v = self.canonical[known.lhs[v]];
                        } else return null;
                    },
                    .add => {
                        const l = self.canonical[known.lhs[v]];
                        const r = self.canonical[known.rhs[v]];
                        if (self.is_const.get(r)) {
                            disp = std.math.add(u64, disp, self.const_val[r]) catch return null;
                            v = l;
                        } else if (self.is_const.get(l)) {
                            disp = std.math.add(u64, disp, self.const_val[l]) catch return null;
                            v = r;
                        } else return null;
                    },
                    .gep => {
                        const r = self.canonical[known.rhs[v]];
                        if (!self.is_const.get(r)) return null;
                        const delta = std.math.mul(u64, self.const_val[r], known.aux[v]) catch return null;
                        disp = std.math.add(u64, disp, delta) catch return null;
                        v = self.canonical[known.lhs[v]];
                    },
                    else => return null,
                }
            }
            return null;
        }

        fn unwrapLocalBase(self: *const Self, start: ValueId) ?ValueId {
            const addr = self.unwrapLocalAddr(start, 0) orelse return null;
            return if (addr.disp == 0) addr.base else null;
        }

        /// Select and gep: three operands, of which gep's last is its scale.
        pub fn ternary(self: *const Self, i: ValueId, comptime op: Op, ty: IrType) std.mem.Allocator.Error!void {
            const insts = &self.func.insts;
            var a = if (op == .gep) self.plain(insts.items(.lhs)[i]) else self.canonical[insts.items(.lhs)[i]];
            if (op == .gep) {
                if (self.unwrapLocalBase(a)) |root| {
                    a = root;
                    self.stats.folded += 1;
                }
            }
            const b = self.canonical[insts.items(.rhs)[i]];
            const c = if (op == .gep) insts.items(.aux)[i] else self.canonical[insts.items(.aux)[i]];
            insts.items(.lhs)[i] = a;
            insts.items(.rhs)[i] = b;
            insts.items(.aux)[i] = c;
            const known = self.facts();
            var proof: explain.Rule = undefined;
            if (rules.rewriteWith(&known, .{ .op = op }, .{ a, b, c }, if (tracing) &proof else {})) |found| replaced: {
                switch (found) {
                    .value => |v| {
                        if (tracing) try self.log.rule(i, insts.get(i), proof, v);
                        self.stats.folded += 1;
                        return self.alias(i, v);
                    },
                    .constant => |v| {
                        try self.constant(i, ty, v);
                        if (tracing) try self.log.rule(i, insts.get(i), proof, i);
                        return;
                    },
                    // One instruction takes the place of one, so an address stays as it is.
                    .address => unreachable,
                    .op => |to| {
                        const l = try self.materialize(to.l) orelse break :replaced;
                        const r = try self.materialize(to.r) orelse break :replaced;
                        const third = if (to.third) |operand| try self.materialize(operand) orelse break :replaced else NONE;
                        if (tracing) try self.log.rule(i, insts.get(i), proof, null);
                        self.stats.folded += 1;
                        const result: ssa.IrType = if (to.op.isCompare()) .i1 else ty;
                        insts.set(i, .{ .op = to.op, .ty = result, .lhs = l, .rhs = r, .aux = third });
                        return if (to.third == null) self.binary(i, to.op, result) else self.ternary(i, .select, result);
                    },
                }
            }
            if (!release) return;
            if (op != .gep and rules.isBool(&known, op, b, c)) self.gvn.is_bool.set(i);
            _ = try self.intern(i, .{ .op = @backingInt(op), .ty = @backingInt(ty), .lhs = a, .rhs = b, .aux = c });
        }

        /// Moves constant steps of the address into the access's displacement.
        pub fn address(self: *const Self, i: ValueId, disp: *u32) void {
            const base = &self.func.insts.items(.lhs)[i];
            base.* = self.plain(base.*);
            const known = self.facts();
            for (0..8) |_| {
                // Inlined calls pass stack homes through word registers and scoped borrow copies.
                // A local stack slot or rodata literal already carries stronger provenance.
                const v = base.*;
                if (self.unwrapLocalAddr(v, disp.*)) |addr| {
                    base.* = addr.base;
                    disp.* = addr.disp;
                    self.stats.folded += 1;
                    continue;
                }
                if (v < known.ops.len and known.ops[v] == .reinterpret and known.tys[v] == .u64 and known.lhs[v] < known.tys.len and known.tys[known.lhs[v]] == .ptr) {
                    base.* = self.plain(known.lhs[v]);
                    self.stats.folded += 1;
                    continue;
                }
                const found = rules.rewrite(&known, .address, .{ base.*, disp.*, NONE }) orelse return;
                base.* = self.plain(found.address.base);
                disp.* = found.address.disp;
                self.stats.folded += 1;
            }
        }

        /// The words of a vector that was made of words, a vector of the two words of another, and `vector_rules`.
        /// True when nothing is left of the instruction.
        pub fn vector(self: *const Self, i: ValueId) !bool {
            const insts = &self.func.insts;
            const x = insts.get(i);
            const op = ssa.VectorOp.decode(x.aux) orelse return false;
            const known = self.facts();
            if (if (passes.runs(.masks)) vector_rules.rewrite(&known, x.aux, x.lhs, x.rhs) else null) |found| switch (found) {
                .value => |id| {
                    self.alias(i, self.canonical[id]);
                    self.stats.folded += 1;
                    return true;
                },
                .word => |value| {
                    try self.constant(i, x.ty, value);
                    return true;
                },
                .turned => |turned| {
                    // A vector has the type of its operation. Sixteen bytes are the same register under each.
                    insts.items(.aux)[i] = turned.aux;
                    insts.items(.ty)[i] = ssa.VectorOp.decode(turned.aux).?.valueType();
                    insts.items(.lhs)[i] = self.canonical[turned.of];
                    insts.items(.rhs)[i] = self.canonical[turned.of];
                    self.stats.folded += 1;
                    return false;
                },
                .joined => |joined| {
                    insts.items(.aux)[i] = joined.op.encode();
                    insts.items(.ty)[i] = joined.op.valueType();
                    insts.items(.lhs)[i] = self.canonical[joined.x];
                    insts.items(.rhs)[i] = self.canonical[joined.y];
                    self.stats.folded += 1;
                    return false;
                },
                .zeros, .ones => {
                    const same = vector_rules.spelled(found);
                    insts.items(.aux)[i] = same.encode();
                    insts.items(.ty)[i] = same.valueType();
                    insts.items(.rhs)[i] = x.lhs;
                    self.stats.folded += 1;
                    return false;
                },
            };
            const from = insts.get(x.lhs);
            switch (op) {
                .vword0, .vword1 => {
                    if (from.op != .v128) return false;
                    const word = switch (ssa.VectorOp.decode(from.aux) orelse return false) {
                        .vwords => if (op == .vword0) from.lhs else from.rhs,
                        .vsplat64 => from.lhs,
                        else => return false,
                    };
                    if (insts.items(.ty)[word] != .u64) return false;
                    self.alias(i, self.canonical[word]);
                },
                .vwords => {
                    const other = insts.get(x.rhs);
                    if (from.op == .v128 and other.op == .v128 and from.lhs == other.lhs and
                        from.aux == ssa.VectorOp.vword0.encode() and other.aux == ssa.VectorOp.vword1.encode())
                    {
                        self.alias(i, self.canonical[from.lhs]);
                    } else {
                        if (x.lhs == x.rhs) insts.items(.aux)[i] = ssa.VectorOp.vsplat64.encode();
                        return false;
                    }
                },
                else => return false,
            }
            self.stats.folded += 1;
            return true;
        }

        /// Load i of `width` bytes reads what a store of v of that width left.
        pub fn loaded(self: *const Self, i: ValueId, v: ValueId, width: u8, ty: IrType) !void {
            const insts = &self.func.insts;
            if (width == 16) {
                self.alias(i, v);
                self.stats.folded += 1;
                return;
            }
            const from = insts.items(.ty)[v];
            if (from != ty and (from.isFloat() or ty.isFloat())) {
                // The same bits in the other file of registers. A mask is for words alone.
                insts.items(.op)[i] = .reinterpret;
                insts.items(.lhs)[i] = v;
                insts.items(.rhs)[i] = NONE;
                self.stats.folded += 1;
                return self.unary(i, .reinterpret, ty);
            }
            const known = self.facts();
            const found = switch (width) {
                inline 1, 2, 4, 8 => |bytes| rules.rewrite(&known, comptime switch (bytes) {
                    1 => .low8,
                    2 => .low16,
                    4 => .low32,
                    8 => .low64,
                    else => unreachable,
                }, .{ v, NONE, NONE }).?,
                else => unreachable,
            };
            if (found == .value) {
                self.alias(i, v);
                self.stats.folded += 1;
                return;
            }
            const to = found.op;
            if (self.is_const.get(v)) {
                const old = self.const_val[v];
                const mask = switch (to.r) {
                    .value => |id| self.const_val[id],
                    .constant => |c| c,
                };
                const new = ssa.meaning.binary(to.op, old, mask).?;
                if (new != old) return self.constant(i, ty, new);
                self.alias(i, v);
                self.stats.folded += 1;
                return;
            }
            const mask = try self.materialize(to.r) orelse return;
            insts.items(.op)[i] = to.op;
            insts.items(.lhs)[i] = v;
            insts.items(.rhs)[i] = mask;
            self.stats.folded += 1;
            try self.binary(i, to.op, ty);
        }

        /// Debug builds share equal constants of one block, without a table.
        pub fn shareConst(self: *const Self, i: ValueId, ty: IrType, block: *[64]DevConst) void {
            const c = self.const_val[i];
            const entry = &block[@as(usize, @truncate(c ^ (c >> 17) ^ @as(u64, @backingInt(ty)) *% 0x9e3779b9)) & 63];
            if (entry.id != NONE and entry.ty == ty and entry.val == c) {
                self.canonical[i] = entry.id;
                self.stats.cse_hits += 1;
            } else entry.* = .{ .val = c, .ty = ty, .id = i };
        }

        /// Forward block references can leave chains. Flatten once before DCE.
        /// Reuses the dead constant flags as marks.
        pub fn flatten(self: *const Self) !void {
            const canonical = self.canonical;
            const visited = self.is_const;
            visited.clearAll();
            var path: std.ArrayListUnmanaged(ValueId) = .empty;
            for (canonical[0..self.func.insts.len], 0..) |parent, id| {
                if (parent == id) continue;
                var root: ValueId = @intCast(id);
                // Unreachable cycles of trivial phis may have no external value.
                while (canonical[root] != root and !visited.get(root)) {
                    visited.set(root);
                    try path.append(self.scratch, root);
                    root = canonical[root];
                }
                if (visited.get(root)) canonical[root] = root;
                for (path.items) |v| {
                    canonical[v] = root;
                    visited.clear(v);
                }
                path.clearRetainingCapacity();
            }
            for (self.func.phi_incomings.items) |*inc| inc.value = canonical[inc.value];
        }

        fn constant(self: *const Self, i: ValueId, ty: IrType, value: u64) !void {
            const inst = Inst.makeConst(ty, value);
            self.func.insts.set(i, inst);
            self.is_const.set(i);
            self.const_val[i] = value;
            self.stats.folded += 1;
            if (release) _ = try self.intern(i, .{ .op = @backingInt(inst.op), .ty = @backingInt(ty), .lhs = inst.lhs, .rhs = inst.rhs, .aux = NONE });
        }

        /// Whether `id` is the sum of the bytes of a word, which is how a count of its bits ends.
        fn total(self: *const Self, id: ValueId) bool {
            const insts = &self.func.insts;
            if (id >= insts.len or insts.items(.op)[id] != .lsr) return false;
            const by = self.canonical[insts.items(.rhs)[id]];
            const sum = self.canonical[insts.items(.lhs)[id]];
            if (!self.is_const.get(by) or self.const_val[by] != 56 or sum >= insts.len or insts.items(.op)[sum] != .mul) return false;
            for ([_]ValueId{ self.canonical[insts.items(.lhs)[sum]], self.canonical[insts.items(.rhs)[sum]] }) |side| {
                if (self.is_const.get(side) and self.const_val[side] == 0x0101_0101_0101_0101) return true;
            }
            return false;
        }

        pub fn binary(self: *const Self, i: ValueId, op: Op, ty: IrType) !void {
            const func = self.func;
            const orig_n = func.insts.len;
            const canonical = self.canonical;
            const is_const = self.is_const;
            const const_val = self.const_val;
            const stats = self.stats;
            const ops = func.insts.items(.op);
            const tys = func.insts.items(.ty);
            const lhss = func.insts.items(.lhs);
            const rhss = func.insts.items(.rhs);
            var a = canonical[lhss[i]];
            var b = canonical[rhss[i]];
            var cur_op = op;

            // Commutative canonicalization: place constants on RHS, otherwise smaller id on LHS.
            if (cur_op.isCommutative()) {
                const a_is_c = is_const.get(a);
                const b_is_c = is_const.get(b);
                if ((a_is_c and !b_is_c) or (a_is_c == b_is_c and a > b)) {
                    const tmp = a;
                    a = b;
                    b = tmp;
                }
            }
            lhss[i] = a;
            rhss[i] = b;

            // The word folder interprets floating bits as f64, and the
            // backends disagree on what 16-bit arithmetic wraps to.
            if (ty == .f32 or ty == .u16 or (a < orig_n and (tys[a] == .f32 or tys[a] == .u16))) return;

            if (is_const.get(a) and is_const.get(b)) {
                if (ssa.meaning.binary(cur_op, const_val[a], const_val[b])) |folded| return self.constant(i, ty, folded);
            }
            if (!release) return;

            const known = self.facts();
            // Rust reference validity excludes zero and fixes low address bits.
            if (a < orig_n and is_const.get(b) and (cur_op == .cmp_eq or cur_op == .cmp_ne or cur_op == .bit_and)) {
                if (func.borrow(a)) |proof| {
                    if (proof.alignment != 0) {
                        if (cur_op == .bit_and and const_val[b] < proof.alignment) return self.constant(i, ty, 0);
                        if (cur_op != .bit_and and const_val[b] == 0) return self.constant(i, ty, @intFromBool(cur_op == .cmp_ne));
                    }
                }
            }
            const root = @import("root");
            if (!(@hasDecl(root, "keep_bounds") and root.keep_bounds) and cur_op == .cmp_ult and a < orig_n and tys[a] == .u64 and is_const.get(b) and known.below(a, const_val[b]))
                return self.constant(i, ty, 1);
            var proof: explain.Rule = undefined;
            if (cur_op == .bit_and and ty == .u64 and is_const.get(b) and known.fitsMask(a, const_val[b])) {
                // Bounds alone are not a rule. Only claim a table match
                // when it produces the very value we are forwarding.
                if (tracing) {
                    const match = rules.applyWith(&known, cur_op, a, b, &proof);
                    const proven = if (match) |r| switch (r) {
                        .value => |v| v == a,
                        .op => |o| o.op == ops[a] and o.l == .value and o.l.value == lhss[a] and o.r == .value and o.r.value == rhss[a],
                        else => false,
                    } else false;
                    try self.log.rule(i, func.insts.get(i), if (proven) proof else null, a);
                }
                self.alias(i, a);
                stats.folded += 1;
                return;
            }
            // The target has one instruction for a count of bits, whose last step is a shift. It stays apart from the next one.
            while (if (cur_op == .lsr and self.total(a)) null else rules.applyWith(&known, cur_op, a, b, if (tracing) &proof else {})) |found| switch (found) {
                .value => |id| {
                    if (tracing) try self.log.rule(i, func.insts.get(i), proof, id);
                    canonical[i] = id;
                    stats.folded += 1;
                    return;
                },
                .constant => |v| {
                    if (tracing) try self.log.rule(i, func.insts.get(i), proof, null);
                    return self.constant(i, ty, v);
                },
                .op => |to| {
                    const l = try self.materialize(to.l) orelse break;
                    const r = try self.materialize(to.r) orelse break;
                    if (to.third) |operand| {
                        const third = try self.materialize(operand) orelse break;
                        if (tracing) try self.log.rule(i, func.insts.get(i), proof, null);
                        func.insts.set(i, .{ .op = .select, .ty = ty, .lhs = l, .rhs = r, .aux = third });
                        stats.strength_reduced += 1;
                        return self.ternary(i, .select, ty);
                    }
                    if (tracing) try self.log.rule(i, func.insts.get(i), proof, null);
                    cur_op = to.op;
                    a = l;
                    b = r;
                    ops[i] = cur_op;
                    if (cur_op.isCompare()) tys[i] = .i1;
                    lhss[i] = a;
                    rhss[i] = b;
                    stats.strength_reduced += 1;
                },
                .address => unreachable,
            };

            if (rules.isBool(&known, cur_op, b, NONE)) self.gvn.is_bool.set(i);
            _ = try self.intern(i, .{ .op = @backingInt(cur_op), .ty = @backingInt(tys[i]), .lhs = a, .rhs = b, .aux = NONE });
        }

        /// Null when the pass has no room for another constant.
        fn materialize(self: *const Self, operand: rules.Replacement.Operand) !?ValueId {
            const v = switch (operand) {
                .value => |id| return id,
                .constant => |v| v,
            };
            const base = self.canonical.len - max_hoisted;
            const hoisted = self.hoisted;
            const small = release and v < 64;
            if (small and self.gvn.small[@intCast(v)] != NONE) return self.gvn.small[@intCast(v)];
            // At most max_hoisted words, so this scan is of bounded cost.
            if (std.mem.findScalar(u64, self.const_val[base..][0..hoisted.items.len], v)) |k| return @intCast(base + k);
            if (hoisted.items.len >= max_hoisted) return null;
            const id: ValueId = @intCast(base + hoisted.items.len);
            try hoisted.append(self.scratch, Inst.makeConst(.u64, v));
            self.is_const.set(id);
            self.const_val[id] = v;
            if (small) self.gvn.small[@intCast(v)] = id;
            return id;
        }

        pub fn unary(self: *const Self, i: ValueId, op: Op, ty: IrType) !void {
            const canonical = self.canonical;
            const lhss = self.func.insts.items(.lhs);
            const is_const = self.is_const;
            const const_val = self.const_val;
            const a = canonical[lhss[i]];
            lhss[i] = a;
            // A forwarded scalar field may still carry its storage mask.
            // Reinterpreting the bits as f32 observes only the low word.
            if (op == .reinterpret and ty.isFloat() and a < self.func.insts.len) {
                const ops = self.func.insts.items(.op);
                const tys = self.func.insts.items(.ty);
                var bits = a;
                if (ty == .f32 and ops[bits] == .bit_and) {
                    const mask = self.func.insts.items(.rhs)[bits];
                    if (is_const.get(mask) and const_val[mask] == 0xffffffff) bits = lhss[bits];
                }
                if (bits < ops.len and tys[bits] == ty) {
                    self.alias(i, bits);
                    self.stats.folded += 1;
                    return;
                }
                if (bits < ops.len and ops[bits] == .reinterpret and tys[bits] == .u64 and lhss[bits] < tys.len and tys[lhss[bits]] == ty) {
                    self.alias(i, lhss[bits]);
                    self.stats.folded += 1;
                    return;
                }
            }
            if (op != .reinterpret and is_const.get(a)) {
                const from = if (a < self.func.insts.len) self.func.insts.items(.ty)[a] else .u64;
                if (ssa.meaning.unary(op, from, ty, const_val[a])) |v| return self.constant(i, ty, v);
            }
            if (!release or ty == .f32) return;
            const key: GvnKey = .{ .op = @backingInt(op), .ty = @backingInt(ty), .lhs = a, .rhs = NONE, .aux = NONE };

            _ = try self.intern(i, key);
        }
    };
}

test "inliner recovers field addresses and exact float bits after word argument casts" {
    const a = std.testing.allocator;
    for ([_]u64{ 0xffffffff, 0x7fffffff }) |mask| {
        var b = try ssa.SsaBuilder.init(a, "field", &.{ .ptr, .f32 }, .f32);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const base = try b.param(0);
        const x = try b.param(1);
        const word = try b.reinterpret(x, .u64);
        try b.store32(try b.reinterpret(base, .u64), word, 4);
        try b.ret(try b.reinterpret(try b.bitAnd(word, try b.constU64(mask)), .f32));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const store = std.mem.findScalar(Op, f.insts.items(.op), .store32).?;
        try std.testing.expectEqual(Op.param, f.insts.get(f.insts.get(store).lhs).op);
        const result = f.insts.get(f.insts.get(f.insts.len - 1).lhs);
        try std.testing.expectEqual(mask == 0xffffffff, result.op == .param);
    }
}

test "a shift of lanes by a number, and one by the whole width, have the type of what they become" {
    const a = std.testing.allocator;
    const Shift = struct { op: ssa.VectorOp, by: u64, twice: bool };
    for ([_]Shift{ .{ .op = .vshl_u32x4, .by = 5, .twice = false }, .{ .op = .vshr_u16x8, .by = 9, .twice = true }, .{ .op = .vshr_i64x2, .by = 40, .twice = true } }) |x| {
        var b = try ssa.SsaBuilder.init(a, "shift", &.{ .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const ty = x.op.valueType();
        var v = try b.load128(ty, try b.param(0), 0);
        const lane: u64 = switch (x.op.shifts().?) {
            2 => 0x0001_0001_0001_0001,
            4 => 0x0000_0001_0000_0001,
            else => 1,
        };
        const by = try b.v128(.vsplat64, try b.constU64(lane * x.by), NONE);
        for (0..if (x.twice) 2 else 1) |_| v = try b.v128(x.op, v, by);
        try b.store128(try b.param(1), v, 0);
        try b.ret(null);
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| if (op == .v128) try std.testing.expect(ssa.VectorOp.decode(aux) != x.op);
    }
}

test "a float that a store left is read as a word through its bits" {
    const a = std.testing.allocator;
    for ([_]IrType{ .f32, .f64 }) |ty| {
        var b = try ssa.SsaBuilder.init(a, "word", &.{ty}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const at = try b.stackAlloc(8, 8);
        const x = try b.param(0);
        if (ty == .f32) try b.store32(at, x, 0) else try b.store64(at, x, 0);
        const word = if (ty == .f32) try b.load32(at, 0) else try b.load64(at, 0);
        try b.ret(try b.add(word, try b.constU64(1)));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        for (ops) |op| try std.testing.expect(!op.isLoad());
        const bits = f.insts.get(std.mem.findScalar(Op, ops, .reinterpret).?);
        try std.testing.expectEqual(ty, f.insts.items(.ty)[bits.lhs]);
    }
}

test "borrow copy over stack slot unwraps for memory access and promotes" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "borrowed_slot", &.{.u64}, .u64);
    defer b.deinit();
    const bb0 = try b.createBlock();
    b.switchToBlock(bb0);
    const slot = try b.stackAlloc(8, 8);
    try b.store64(slot, try b.param(0), 0);
    const word = try b.reinterpret(slot, .u64);
    const one = try b.constU64(1);
    const scoped = try b.bitXor(word, one);
    const loaded = try b.load64(scoped, 0);
    try b.ret(loaded);
    var f = try b.finish();
    defer f.deinit(a);
    const xor_id = std.mem.findScalar(Op, f.insts.items(.op), .bit_xor).?;
    const word_id = f.insts.items(.lhs)[xor_id];
    f.insts.set(xor_id, .{ .op = .copy, .ty = .u64, .lhs = word_id, .rhs = @bitCast(ssa.Borrow{ .input = 0, .exclusive = true, .alignment = 8, .bytes = 8 }), .aux = 1 });
    _ = try @import("pipeline.zig").optimizeFunc(a, &f);
    try ssa.validateFunc(a, &f, null);
    try std.testing.expect(std.mem.findScalar(Op, f.insts.items(.op), .stack_alloc) == null);
    try std.testing.expect(std.mem.findScalar(Op, f.insts.items(.op), .load64) == null);
}

test "only a reference folds a null test and the low bits implied by alignment" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |known| {
        var b = try ssa.SsaBuilder.init(a, "address", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        if (known) b.insts.items(.rhs)[p] = @bitCast(ssa.Borrow{ .input = 0, .alignment = 8 });
        const zero = try b.cmp(.cmp_eq, p, try b.constU64(0));
        const low = try b.bitAnd(p, try b.constU64(7));
        try b.ret(try b.select(.u64, zero, try b.constU64(1), low));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const result = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
        try std.testing.expectEqual(known, result.op == .const_u64);
        if (known) try std.testing.expectEqual(0, result.constVal());
    }
}

test "select of one and zero needs a proven boolean to reuse its condition" {
    const a = std.testing.allocator;
    const pipeline = @import("pipeline.zig");
    for ([_]bool{ false, true }) |release| {
        for ([_]bool{ false, true }) |proven| {
            var b = try ssa.SsaBuilder.init(a, "tag", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const value = try b.param(0);
            const flag = if (proven) try b.cmp(.cmp_ult, value, try b.constU64(42)) else value;
            try b.ret(try b.select(.u64, flag, try b.constU64(1), try b.constU64(0)));
            var f = try b.finish();
            defer f.deinit(a);
            _ = if (release) try pipeline.optimizeFunc(a, &f) else try pipeline.optimizeFuncDev(a, &f);
            try ssa.validateFunc(a, &f, null);
            const result = f.insts.get(f.insts.get(f.insts.len - 1).lhs);
            try std.testing.expectEqual(if (release and proven) Op.cmp_ult else Op.select, result.op);
        }
    }
}

test "unsigned bounds remove only redundant low masks" {
    const a = std.testing.allocator;
    for ([_]struct { factor: u64, mask: u64, redundant: bool }{
        .{ .factor = 65537, .mask = 0xffffffff, .redundant = true },
        .{ .factor = 65538, .mask = 0xffffffff, .redundant = false },
        .{ .factor = 3, .mask = 0xfffffffe, .redundant = false },
        .{ .factor = std.math.maxInt(u64), .mask = 0xffffffff, .redundant = false },
    }) |case| {
        var b = try ssa.SsaBuilder.init(a, "unsigned", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const word = try b.bitAnd(try b.param(0), try b.constU64(65535));
        const product = try b.mul(word, try b.constU64(case.factor));
        const mixed = try b.bitXor(product, word);
        try b.ret(try b.bitAnd(mixed, try b.constU64(case.mask)));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const result = f.insts.get(f.insts.get(f.insts.len - 1).lhs);
        try std.testing.expectEqual(if (case.redundant) Op.bit_xor else Op.bit_and, result.op);
    }
}

test "a remainder plus an offset fits only up to the last slot" {
    const a = std.testing.allocator;
    for ([_]u64{ 10, 11 }) |len| {
        var b = try ssa.SsaBuilder.init(a, "slot", &.{.u64}, .i1);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const remainder = try b.urem(try b.param(0), try b.constU64(10));
        const slot = try b.add(remainder, try b.constU64(1));
        try b.ret(try b.cmp(.cmp_ult, slot, try b.constU64(len)));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const result = f.insts.get(f.insts.get(f.insts.len - 1).lhs);
        try std.testing.expectEqual(if (len == 11) Op.const_u64 else Op.cmp_ult, result.op);
        if (len == 11) try std.testing.expectEqual(@as(u64, 1), result.constVal());
    }
}
