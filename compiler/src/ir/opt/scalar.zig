const ssa = @import("../ssa/mod.zig");
const std = @import("std");
const Allocator = std.mem.Allocator;
const l1 = @import("../../l1_frontier.zig");
const Op = ssa.Op;
const IrType = ssa.IrType;
const Inst = ssa.Inst;
const Function = ssa.Function;
const ValueId = ssa.ValueId;
const NONE = ssa.NONE;
const gvnLookup = @import("gvn.zig").gvnLookup;
const gvnInsert = @import("gvn.zig").gvnInsert;
const getSmallConst = @import("const_fold.zig").getSmallConst;
const GvnKey = @import("gvn.zig").GvnKey;
const GvnSlot = @import("gvn.zig").GvnSlot;
const max_hoisted = @import("const_fold.zig").max_hoisted;
const foldBinop = @import("const_fold.zig").foldBinop;
const rules = @import("rules.zig");
const OptStats = @import("driver.zig").OptStats;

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
        is_const: l1.DenseBitset,
        const_val: []u64,
        hoisted: *std.ArrayListUnmanaged(Inst),
        stats: *OptStats,
        gvn: if (release) struct {
            slots: []GvnSlot,
            undo: *std.ArrayListUnmanaged(u32),
            is_bool: l1.DenseBitset,
            small: *[64]ValueId,
        } else void,

        /// Return true on insertion. Only newly interned entry constants may
        /// populate the small constant cache.
        pub fn intern(self: *const Self, i: ValueId, key: GvnKey) !bool {
            const slots = self.gvn.slots;
            const mask = slots.len - 1;
            const existing = gvnLookup(slots, mask, key);
            if (existing != NONE) {
                if (key.op == @backingInt(Op.call) and !std.mem.eql(ValueId, self.func.callArgsOf(existing), self.func.callArgsOf(i))) return true;
                self.canonical[i] = existing;
                self.stats.cse_hits += 1;
                return false;
            }
            try gvnInsert(slots, mask, self.gvn.undo, self.scratch, key, i);
            return true;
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
            if (ssa.Borrow.decode(self.func.insts.get(i)) != null) {
                const source = &self.func.insts.items(.lhs)[i];
                source.* = self.canonical[source.*];
                return;
            }
            self.alias(i, self.canonical[self.func.insts.items(.lhs)[i]]);
        }

        /// A phi is its only incoming value, if it has only one besides itself.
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
            if (!trivial or same == NONE) return;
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
        pub fn ternary(self: *const Self, i: ValueId, comptime op: Op, ty: IrType) !void {
            const insts = &self.func.insts;
            var a = self.canonical[insts.items(.lhs)[i]];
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
            if (rules.rewriteWith(&known, .{ .op = op }, .{ a, b, c }, if (tracing) &proof else {})) |found| {
                switch (found) {
                    .value => |v| {
                        if (tracing) try self.log.rule(i, insts.get(i), proof, v);
                        self.alias(i, v);
                        self.stats.folded += 1;
                    },
                    .constant => |v| {
                        try self.constant(i, ty, v);
                        if (tracing) try self.log.rule(i, insts.get(i), proof, i);
                    },
                    else => unreachable,
                }
                return;
            }
            if (!release) return;
            if (op != .gep and rules.isBool(&known, op, b, c)) self.gvn.is_bool.set(i);
            _ = try self.intern(i, .{ .op = @backingInt(op), .ty = @backingInt(ty), .lhs = a, .rhs = b, .aux = c });
        }

        /// Moves constant steps of the address into the access's displacement.
        pub fn address(self: *const Self, i: ValueId, disp: *u32) void {
            const base = &self.func.insts.items(.lhs)[i];
            base.* = self.canonical[base.*];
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
                    base.* = self.canonical[known.lhs[v]];
                    self.stats.folded += 1;
                    continue;
                }
                const found = rules.rewrite(&known, .address, .{ base.*, disp.*, NONE }) orelse return;
                base.* = self.canonical[found.address.base];
                disp.* = found.address.disp;
                self.stats.folded += 1;
            }
        }

        /// The words of a vector that was made of words, and a vector of the two words of another.
        pub fn vector(self: *const Self, i: ValueId) bool {
            const insts = &self.func.insts;
            const x = insts.get(i);
            const op = ssa.VectorOp.decode(x.aux) orelse return false;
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
                const new = foldBinop(to.op, old, mask).?;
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

        /// A load's SSA id is its epoch. Never match two loads by address.
        /// A dominating branch contributes only on a single-entry successor.
        pub fn guarded(self: *const Self, i: ValueId, block: u32, parents: []const u32) !bool {
            const root = @import("root");
            if (@hasDecl(root, "keep_bounds") and root.keep_bounds) return false;
            const f = self.func;
            const cmp = f.insts.get(i);
            const positive = cmp.op == .cmp_ult;
            const x = self.canonical[if (positive) cmp.lhs else cmp.rhs];
            const y = self.canonical[if (positive) cmp.rhs else cmp.lhs];
            if (x >= f.insts.len or y >= f.insts.len or f.insts.items(.ty)[x] != .u64 or f.insts.items(.ty)[y] != .u64) return false;
            const value = f.insts.get(x);
            const modulo = value.op == .urem and value.rhs == y;
            const Edge = struct { a: u32, b: u32, strict: bool };
            var edges: [16]Edge = undefined;
            var n: usize = 0;
            var child = block;
            for (0..8) |_| {
                if (child == 0 or parents[child] == NONE) break;
                const parent = parents[child];
                defer child = parent;
                const preds = f.predsOf(child);
                if (preds.len != 1 or preds[0] != parent) continue;
                const branch = f.terminator(parent);
                if (branch.op != .branch or branch.rhs == branch.aux or branch.lhs >= f.insts.len) continue;
                const yes = branch.rhs == child;
                if (!yes and branch.aux != child) continue;
                const guard = f.insts.get(branch.lhs);
                if (guard.op == .cmp_eq or guard.op == .cmp_ne) {
                    if ((guard.op == .cmp_eq) == yes) {
                        edges[n] = .{ .a = guard.lhs, .b = guard.rhs, .strict = false };
                        n += 1;
                        edges[n] = .{ .a = guard.rhs, .b = guard.lhs, .strict = false };
                        n += 1;
                    } else if (modulo and guard.lhs == y and self.is_const.get(guard.rhs) and self.const_val[guard.rhs] == 0) {
                        try self.constant(i, cmp.ty, @intFromBool(positive));
                        return true;
                    }
                } else if (guard.op == .cmp_ult or guard.op == .cmp_ule) {
                    edges[n] = .{ .a = if (yes) guard.lhs else guard.rhs, .b = if (yes) guard.rhs else guard.lhs, .strict = (guard.op == .cmp_ult) == yes };
                    n += 1;
                }
            }
            for (edges[0..n]) |first| {
                if (first.a != x) continue;
                if (first.b == y and first.strict) break;
                for (edges[0..n]) |second| {
                    if (second.a == first.b and second.b == y and (first.strict or second.strict)) break;
                } else continue;
                break;
            } else return false;
            try self.constant(i, cmp.ty, @intFromBool(positive));
            return true;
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
                if (foldBinop(cur_op, const_val[a], const_val[b])) |folded| return self.constant(i, ty, folded);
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
            while (rules.applyWith(&known, cur_op, a, b, if (tracing) &proof else {})) |found| switch (found) {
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
                    if (tracing) try self.log.rule(i, func.insts.get(i), proof, null);
                    cur_op = to.op;
                    a = l;
                    b = r;
                    ops[i] = cur_op;
                    lhss[i] = a;
                    rhss[i] = b;
                    stats.strength_reduced += 1;
                },
                .address => unreachable,
            };

            if (rules.isBool(&known, cur_op, b, NONE)) self.gvn.is_bool.set(i);
            _ = try self.intern(i, .{ .op = @backingInt(cur_op), .ty = @backingInt(ty), .lhs = a, .rhs = b, .aux = NONE });
        }

        /// Null when the pass has no room for another constant.
        fn materialize(self: *const Self, operand: rules.Replacement.Operand) !?ValueId {
            const v = switch (operand) {
                .value => |id| return id,
                .constant => |v| v,
            };
            const base = self.canonical.len - max_hoisted;
            const hoisted = self.hoisted;
            if (release and v < 64) {
                const id = try getSmallConst(self.scratch, base, hoisted, self.gvn.small, self.is_const, self.const_val, @intCast(v));
                return if (id == NONE) null else id;
            }
            // At most max_hoisted words, so this scan is of bounded cost.
            if (std.mem.findScalar(u64, self.const_val[base..][0..hoisted.items.len], v)) |k| return @intCast(base + k);
            if (hoisted.items.len >= max_hoisted) return null;
            const id: ValueId = @intCast(base + hoisted.items.len);
            try hoisted.append(self.scratch, Inst.makeConst(.u64, v));
            self.is_const.set(id);
            self.const_val[id] = v;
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
            if (ty == .f32) return;
            if (is_const.get(a)) {
                const cv = const_val[a];
                const folded: ?u64 = switch (op) {
                    .fneg => @bitCast(-@as(f64, @bitCast(cv))),
                    .fsqrt => blk: {
                        const fv: f64 = @bitCast(cv);
                        break :blk if (fv >= 0.0) @bitCast(@sqrt(fv)) else null;
                    },
                    .u64_to_f64 => @bitCast(@as(f64, @floatFromInt(cv))),
                    .i64_to_f64 => @bitCast(@as(f64, @floatFromInt(@as(i64, @bitCast(cv))))),
                    .f64_to_u64 => blk: {
                        const fv: f64 = @bitCast(cv);
                        break :blk if (std.math.isFinite(fv) and fv >= 0.0 and fv < 18446744073709551616.0) @as(u64, @intFromFloat(fv)) else null;
                    },
                    .f64_to_i64 => blk: {
                        const fv: f64 = @bitCast(cv);
                        break :blk if (std.math.isFinite(fv) and fv >= -9223372036854775808.0 and fv < 9223372036854775808.0) @bitCast(@as(i64, @intFromFloat(fv))) else null;
                    },
                    else => null,
                };
                if (folded) |folded_val| {
                    return self.constant(i, ty, folded_val);
                }
            }
            if (!release) return;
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
        _ = try @import("driver.zig").optimizeFunc(a, &f);
        try @import("validate.zig").validateFunc(a, &f, null);
        const store = std.mem.findScalar(Op, f.insts.items(.op), .store32).?;
        try std.testing.expectEqual(Op.param, f.insts.get(f.insts.get(store).lhs).op);
        const result = f.insts.get(f.insts.get(f.insts.len - 1).lhs);
        try std.testing.expectEqual(mask == 0xffffffff, result.op == .param);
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
    _ = try @import("driver.zig").optimizeFunc(a, &f);
    try @import("validate.zig").validateFunc(a, &f, null);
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
        _ = try @import("driver.zig").optimizeFunc(a, &f);
        try @import("validate.zig").validateFunc(a, &f, null);
        const result = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
        try std.testing.expectEqual(known, result.op == .const_u64);
        if (known) try std.testing.expectEqual(0, result.constVal());
    }
}

test "select of one and zero needs a proven boolean to reuse its condition" {
    const a = std.testing.allocator;
    const driver = @import("driver.zig");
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
            _ = if (release) try driver.optimizeFunc(a, &f) else try driver.optimizeFuncDev(a, &f);
            try @import("validate.zig").validateFunc(a, &f, null);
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
        _ = try @import("driver.zig").optimizeFunc(a, &f);
        try @import("validate.zig").validateFunc(a, &f, null);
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
        _ = try @import("driver.zig").optimizeFunc(a, &f);
        try @import("validate.zig").validateFunc(a, &f, null);
        const result = f.insts.get(f.insts.get(f.insts.len - 1).lhs);
        try std.testing.expectEqual(if (len == 11) Op.const_u64 else Op.cmp_ult, result.op);
        if (len == 11) try std.testing.expectEqual(@as(u64, 1), result.constVal());
    }
}

/// Execute the acyclic integer subset used by the generated guard programs.
fn runGuards(f: *const Function, args: [5]u64) u64 {
    var values: [64]u64 = undefined;
    var lengths = [2]u64{ args[1], 0 };
    std.debug.assert(f.insts.len <= values.len);
    var block: u32 = 0;
    for (0..f.blocks.items.len) |_| {
        const info = f.blocks.items[block];
        for (info.inst_start + 1..info.inst_end) |i| {
            const x = f.insts.get(i);
            if (x.op == .branch) {
                block = if (values[x.lhs] != 0) x.rhs else x.aux;
                break;
            }
            if (x.op == .ret) return values[x.lhs];
            if (x.op == .store64) {
                lengths[values[x.lhs]] = values[x.rhs];
                continue;
            }
            if (x.op == .load64) {
                values[i] = lengths[values[x.lhs]];
                continue;
            }
            values[i] = if (x.op == .param) args[x.aux] else if (x.op == .const_u64) x.constVal() else foldBinop(x.op, values[x.lhs], values[x.rhs]).?;
        }
    }
    unreachable; // Every path in these graphs ends in a return.
}

test "random slot programs agree with the original checks across changing lengths" {
    const a = std.testing.allocator;
    var seed: u64 = 0xb17d_2027;
    var folded: usize = 0;
    for (0..64) |_| {
        seed = seed *% 6364136223846793005 +% 1;
        var b = try ssa.SsaBuilder.init(a, "guards", &.{ .u64, .u64, .u64, .ptr, .ptr }, .i1);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const change = try b.createBlock();
        const read = try b.createBlock();
        const miss = try b.createBlock();
        const i = try b.param(0);
        const place = try b.param(3);
        const alias = try b.param(4);
        const replace = seed & 16 != 0;
        const old = if (replace) try b.load64(place, 0) else try b.param(1);
        const new = try b.param(2);
        const modulo = seed & 1 != 0;
        const condition = if (modulo) try b.cmp(.cmp_ne, old, try b.constU64(0)) else try b.cmp(.cmp_ult, i, old);
        try b.branch(condition, change, miss);
        b.switchToBlock(change);
        const grow = seed & 2 != 0;
        const relation: Op = if (seed & 4 != 0) .cmp_eq else .cmp_ule;
        try b.branch(try b.cmp(relation, if (grow) old else new, if (grow) new else old), read, miss);
        b.switchToBlock(read);
        if (replace) try b.store64(alias, new, 0);
        const current = if (replace) try b.load64(place, 0) else if (seed & 8 != 0) new else old;
        const slot = if (modulo) try b.urem(i, old) else i;
        try b.ret(try b.cmp(.cmp_ult, slot, current));
        b.switchToBlock(miss);
        try b.ret(try b.constTyped(.i1, 0));
        var f = try b.finish();
        defer f.deinit(a);
        const inputs = [_]u64{ 0, 1, 2, 3, seed, std.math.maxInt(u64) };
        var cases: [432]struct { args: [5]u64, result: u64 } = undefined;
        var n: usize = 0;
        for (inputs) |x| for (inputs) |y| for (inputs) |z| for (0..2) |target| {
            const args = [5]u64{ x, y, z, 0, target };
            cases[n] = .{ .args = args, .result = runGuards(&f, args) };
            n += 1;
        };
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const stats = try @import("pass.zig").optimizePass(.release, a, &f, arena.allocator(), &.{}, false, null);
        folded += stats.folded;
        try @import("validate.zig").validateFunc(a, &f, null);
        for (cases) |case| try std.testing.expectEqual(case.result, runGuards(&f, case.args));
    }
    try std.testing.expect(folded != 0);
}
