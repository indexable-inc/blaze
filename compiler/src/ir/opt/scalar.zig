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
const math = std.math;
const mem = std.mem;
const testing = std.testing;
/// Instructions that one pass can add. They get the ids after the last one of the function.
pub const max_added = 128;
/// A constant stands at the start of the function, any other instruction before the one it was made for.
pub const Added = struct { inst: Inst, before: ValueId = NONE };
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
        added: *std.ArrayListUnmanaged(Added),
        /// How many read each value, counted when a rule asks for the first time.
        uses: *[]u32,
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
                if ((key.op == @backingInt(Op.call) or key.op == @backingInt(Op.encoded)) and
                    !mem.eql(ValueId, self.func.callArgsOf(existing), self.func.callArgsOf(i)))
                {
                    return true;
                }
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
            return self.intern(i, .{
                .op = @backingInt(x.op),
                .ty = @backingInt(x.ty),
                .lhs = hash,
                .rhs = x.rhs,
                .aux = x.aux,
            });
        }

        pub fn identity(a: Allocator, n: usize) ![]ValueId {
            const map = try a.alloc(ValueId, n);
            for (map, 0..) |*id, i| id.* = @intCast(i);
            return map;
        }

        /// Of the function, or added.
        fn at(self: *const Self, id: ValueId) Inst {
            const n = self.func.insts.len;
            return if (id < n) self.func.insts.get(id) else self.added.items[id - n].inst;
        }

        fn alias(self: *const Self, i: ValueId, id: ValueId) void {
            self.canonical[i] = id;
            if (self.is_const.get(id)) {
                self.is_const.set(i);
                self.const_val[i] = self.const_val[id];
            }
        }

        /// An operand of which an instruction reads only the low end may be what that end was taken from. A value of
        /// less than a register goes from one instruction to the next through a word, which none of them needs.
        pub fn lowEnds(self: *const Self, i: ValueId) void {
            const code: ssa.Encoded = @bitCast(self.func.insts.items(.aux)[i]);
            const vectors = self.func.insts.items(.ty)[i].isVector();
            const start = self.func.insts.items(.lhs)[i];
            for (self.func.call_args.items[start..][0..self.func.insts.items(.rhs)[i]], 0..) |*arg, j| {
                const bytes = code.reads(j) orelse continue;
                while (true) {
                    const x = self.at(arg.*);
                    const word = if (!vectors)
                        arg.*
                    else switch (if (x.op == .v128) ssa.VectorOp.decode(x.aux) orelse break else break) {
                        .vsplat64, .vwords => x.lhs,
                        .vsplat32 => if (bytes == 4) x.lhs else break,
                        else => break,
                    };
                    const low = self.lowEnd(word, bytes);
                    if (vectors) {
                        const from = self.at(low);
                        if (from.op != .v128 or from.aux != ssa.VectorOp.vword0.encode()) break;
                        arg.* = self.canonical[from.lhs];
                    } else {
                        if (low == arg.*) break;
                        arg.* = low;
                    }
                    self.stats.folded += 1;
                }
            }
        }

        /// A word with the same low bytes, without what only clears the ones above.
        fn lowEnd(self: *const Self, word: ValueId, bytes: u32) ValueId {
            const keeps = (@as(u64, 1) << @intCast(8 * bytes - 1) << 1) -% 1;
            var v = word;
            while (true) {
                const x = self.at(v);
                if (x.op != .bit_and or !self.is_const.get(x.rhs) or self.const_val[x.rhs] & keeps != keeps) return v;
                if (!self.at(x.lhs).ty.isInt()) return v;
                v = self.canonical[x.lhs];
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
            if (insts.items(.rhs)[i] == NONE or knows and !release or self.localObject(source)) {
                return self.alias(i, source);
            }
            // It says something of the value from here on.
            insts.items(.lhs)[i] = source;
        }

        /// The word itself. Whoever goes to an address has no use for what a copy says of it.
        fn plain(self: *const Self, id: ValueId) ValueId {
            const insts = &self.func.insts;
            var v = self.canonical[id];
            while (v < insts.len and insts.items(.op)[v] == .copy and ssa.Known.decode(insts.get(v)) != null) {
                v = self.canonical[insts.items(.lhs)[v]];
            }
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
                for (self.func.phi_incomings.items[start .. start + count]) |inc| {
                    if (inc.value != i and !rules.atMostOne(&known, inc.value)) return;
                }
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
                        if (v == start or disp > math.maxInt(u32)) return null;
                        return .{ .base = v, .disp = @intCast(disp) };
                    },
                    .copy => v = self.canonical[known.lhs[v]],
                    .reinterpret => {
                        if ((known.tys[v] == .u64 or known.tys[v] == .ptr) and
                            known.lhs[v] < known.tys.len and
                            (known.tys[known.lhs[v]] == .ptr or known.tys[known.lhs[v]] == .u64))
                        {
                            v = self.canonical[known.lhs[v]];
                        } else return null;
                    },
                    .add => {
                        const l = self.canonical[known.lhs[v]];
                        const r = self.canonical[known.rhs[v]];
                        if (self.is_const.get(r)) {
                            disp = math.add(u64, disp, self.const_val[r]) catch return null;
                            v = l;
                        } else if (self.is_const.get(l)) {
                            disp = math.add(u64, disp, self.const_val[l]) catch return null;
                            v = r;
                        } else return null;
                    },
                    .gep => {
                        const r = self.canonical[known.rhs[v]];
                        if (!self.is_const.get(r)) return null;
                        const delta = math.mul(u64, self.const_val[r], known.aux[v]) catch return null;
                        disp = math.add(u64, disp, delta) catch return null;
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
        pub fn ternary(self: *const Self, i: ValueId, comptime op: Op, ty: IrType) Allocator.Error!void {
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
                        if (!try self.worth(to)) break :replaced;
                        const l = try self.materialize(i, to.l) orelse break :replaced;
                        const r = try self.materialize(i, to.r) orelse break :replaced;
                        const third = if (to.third) |operand|
                            try self.materialize(i, operand) orelse break :replaced
                        else
                            NONE;
                        if (tracing) try self.log.rule(i, insts.get(i), proof, null);
                        self.stats.folded += 1;
                        const result: ssa.IrType = if (to.op.isCompare()) .i1 else ty;
                        insts.set(i, .{ .op = to.op, .ty = result, .lhs = l, .rhs = r, .aux = third });
                        return if (to.third == null)
                            self.binary(i, to.op, result)
                        else
                            self.ternary(i, .select, result);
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
                if (v < known.ops.len and
                    known.ops[v] == .reinterpret and
                    known.tys[v] == .u64 and
                    known.lhs[v] < known.tys.len and
                    known.tys[known.lhs[v]] == .ptr)
                {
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
        pub fn vector(self: *const Self, i: ValueId, block_start: ValueId) !bool {
            const insts = &self.func.insts;
            const x = insts.get(i);
            const op = ssa.VectorOp.decode(x.aux) orelse return false;
            const known = self.facts();
            if (if (passes.runs(.masks)) vector_rules.rewrite(&known, x.aux, x.lhs, x.rhs) else null) |found| {
                switch (found) {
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
                        // Folding `or`/`xor` of two shifts into `vroli` is only profitable when neither shift
                        // stays live for another reader (except half-width rotations, which lower to a single
                        // `REV` instruction on AArch64).
                        if (release and
                            (op == .vor128 or op == .vxor128) and
                            ssa.VectorOp.decode(turned.aux) == .vroli and
                            !isHalfRotate(ssa.VectorOp.turn(turned.aux).?) and
                            (try self.useCount(x.lhs) > 1 or try self.useCount(x.rhs) > 1))
                        {
                            return false;
                        }
                        // A vector has the type of its operation. Sixteen bytes are the same register under each.
                        insts.items(.aux)[i] = turned.aux;
                        insts.items(.ty)[i] = ssa.VectorOp.decode(turned.aux).?.valueType();
                        insts.items(.lhs)[i] = self.canonical[turned.of];
                        insts.items(.rhs)[i] = self.canonical[turned.of];
                        self.stats.folded += 1;
                        return false;
                    },
                    .turned_twice => |turned| {
                        const of = self.canonical[turned.of];
                        const first_ty = ssa.VectorOp.decode(turned.first).?.valueType();
                        const existing = if (release) self.lookupTurn(first_ty, of, turned.first) else NONE;
                        // A live half-width rotation lowers to a single `REV` on AArch64 and cannot
                        // share a materialized shift; keep the rotation operand while still lowering
                        // any variable outer shift to its immediate form (`turned.aux`).
                        const keep_half_rot = existing == NONE and
                            release and
                            x.lhs < insts.len and
                            insts.items(.op)[x.lhs] == .v128 and
                            ssa.VectorOp.decode(insts.items(.aux)[x.lhs]) == .vroli and
                            isHalfRotate(ssa.VectorOp.turn(insts.items(.aux)[x.lhs]).?) and
                            try self.useCount(x.lhs) > 1;
                        const first_id = if (existing != NONE)
                            existing
                        else if (keep_half_rot)
                            x.lhs
                        else blk: {
                            const anchor = self.shiftAnchor(i, block_start, x.lhs, of);
                            break :blk try self.turnedBefore(anchor, first_ty, of, turned.first) orelse x.lhs;
                        };
                        if (first_id == x.lhs and x.aux == turned.aux) return false;
                        insts.items(.aux)[i] = turned.aux;
                        insts.items(.ty)[i] = ssa.VectorOp.decode(turned.aux).?.valueType();
                        insts.items(.lhs)[i] = first_id;
                        insts.items(.rhs)[i] = first_id;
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
                }
            }
            const from = self.at(x.lhs);
            switch (op) {
                .vroli => if (release) {
                    // If one half of a non-half-width rotation is already computed above `i`, reuse it via
                    // `vor128` instead of lowering `vroli` and recomputing the same shift twice.
                    // Half-width rotations stay `vroli` because AArch64 lowers them to a single `REV`.
                    if (ssa.VectorOp.turn(x.aux)) |t| {
                        std.debug.assert(t.by > 0);
                        std.debug.assert(t.by < t.width);
                        if (isHalfRotate(t)) return false;
                        const ty = ssa.VectorOp.vshli.valueType();
                        const shl_aux = (ssa.VectorOp.Turn{ .width = t.width, .by = t.by }).encode(.vshli);
                        const shr_aux = (ssa.VectorOp.Turn{ .width = t.width, .by = t.width - t.by }).encode(.vshri);
                        const has_shl = self.lookupTurn(ty, x.lhs, shl_aux);
                        const has_shr = self.lookupTurn(ty, x.lhs, shr_aux);
                        if (has_shl != NONE or has_shr != NONE) {
                            const left = if (has_shl != NONE)
                                has_shl
                            else
                                try self.turnedBefore(i, ty, x.lhs, shl_aux) orelse return false;
                            const right = if (has_shr != NONE)
                                has_shr
                            else
                                try self.turnedBefore(i, ty, x.lhs, shr_aux) orelse return false;
                            insts.items(.aux)[i] = ssa.VectorOp.vor128.encode();
                            insts.items(.ty)[i] = ssa.VectorOp.vor128.valueType();
                            insts.items(.lhs)[i] = left;
                            insts.items(.rhs)[i] = right;
                            self.stats.folded += 1;
                            return false;
                        }
                    }
                    return false;
                } else return false,
                .vword0, .vword1 => {
                    if (from.op != .v128) return false;
                    const word = switch (ssa.VectorOp.decode(from.aux) orelse return false) {
                        .vwords => if (op == .vword0) from.lhs else from.rhs,
                        .vsplat64 => from.lhs,
                        else => return false,
                    };
                    if (self.at(word).ty != .u64) return false;
                    self.alias(i, self.canonical[word]);
                },
                .vwords => {
                    const other = self.at(x.rhs);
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
            const from = self.at(v).ty;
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
                    .inner => unreachable,
                };
                const new = ssa.meaning.binary(to.op, old, mask).?;
                if (new != old) return self.constant(i, ty, new);
                self.alias(i, v);
                self.stats.folded += 1;
                return;
            }
            const mask = try self.materialize(i, to.r) orelse return;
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
            if (release) {
                _ = try self.intern(i, .{
                    .op = @backingInt(inst.op),
                    .ty = @backingInt(ty),
                    .lhs = inst.lhs,
                    .rhs = inst.rhs,
                    .aux = NONE,
                });
            }
        }

        /// Whether `id` is the sum of the bytes of a word, which is how a count of its bits ends.
        fn total(self: *const Self, id: ValueId) bool {
            const insts = &self.func.insts;
            if (id >= insts.len or insts.items(.op)[id] != .lsr) return false;
            const by = self.canonical[insts.items(.rhs)[id]];
            const sum = self.canonical[insts.items(.lhs)[id]];
            if (!self.is_const.get(by) or
                self.const_val[by] != 56 or
                sum >= insts.len or
                insts.items(.op)[sum] != .mul)
            {
                return false;
            }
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
                if (ssa.meaning.binary(cur_op, const_val[a], const_val[b])) |folded| {
                    return self.constant(i, ty, folded);
                }
            }
            if (!release) return;

            const known = self.facts();
            // Rust reference validity excludes zero and fixes low address bits.
            if (a < orig_n and is_const.get(b) and (cur_op == .cmp_eq or cur_op == .cmp_ne or cur_op == .bit_and)) {
                if (func.borrow(a)) |proof| {
                    if (proof.alignment != 0) {
                        if (cur_op == .bit_and and const_val[b] < proof.alignment) return self.constant(i, ty, 0);
                        if (cur_op != .bit_and and const_val[b] == 0) {
                            return self.constant(i, ty, @intFromBool(cur_op == .cmp_ne));
                        }
                    }
                }
            }
            const root = @import("root");
            if (!(@hasDecl(root, "keep_bounds") and root.keep_bounds) and
                cur_op == .cmp_ult and
                a < orig_n and
                tys[a] == .u64 and
                is_const.get(b) and
                known.below(a, const_val[b]))
                return self.constant(i, ty, 1);
            var proof: explain.Rule = undefined;
            if (cur_op == .bit_and and ty == .u64 and is_const.get(b) and known.fitsMask(a, const_val[b])) {
                // Bounds alone are not a rule. Only claim a table match
                // when it produces the very value we are forwarding.
                if (tracing) {
                    const match = rules.applyWith(&known, cur_op, a, b, &proof);
                    const proven = if (match) |r| switch (r) {
                        .value => |v| v == a,
                        .op => |o| o.op == ops[a] and
                            o.l == .value and
                            o.l.value == lhss[a] and
                            o.r == .value and
                            o.r.value == rhss[a],
                        else => false,
                    } else false;
                    try self.log.rule(i, func.insts.get(i), if (proven) proof else null, a);
                }
                self.alias(i, a);
                stats.folded += 1;
                return;
            }
            // The target has one instruction for a count of bits, whose last step is a shift. It stays apart from the
            // next one.
            while (if (cur_op == .lsr and self.total(a))
                null
            else
                rules.applyWith(&known, cur_op, a, b, if (tracing) &proof else {})) |found|
            {
                switch (found) {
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
                        if (!try self.worth(to)) break;
                        const l = try self.materialize(i, to.l) orelse break;
                        const r = try self.materialize(i, to.r) orelse break;
                        if (to.third) |operand| {
                            const third = try self.materialize(i, operand) orelse break;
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
                }
            }

            // Test the same addend in both orderings so a no-carry branch also settles a carry test.
            if (cur_op == .cmp_ult or cur_op == .cmp_ule) {
                const sum, const old = if (cur_op == .cmp_ult) .{ a, b } else .{ b, a };
                if (otherAddend(&known, sum, old)) |other| {
                    if (cur_op == .cmp_ult) b = other else a = other;
                    lhss[i] = a;
                    rhss[i] = b;
                    stats.strength_reduced += 1;
                }
            }
            if (rules.isBool(&known, cur_op, b, NONE)) self.gvn.is_bool.set(i);
            _ = try self.intern(i, .{
                .op = @backingInt(cur_op),
                .ty = @backingInt(tys[i]),
                .lhs = a,
                .rhs = b,
                .aux = NONE,
            });
        }

        fn ensureUses(self: *const Self) !void {
            if (self.uses.len != 0) return;
            const f = self.func;
            self.uses.* = try self.scratch.alloc(u32, f.insts.len);
            @memset(self.uses.*, 0);
            for (0..f.insts.len) |i| {
                var inputs = f.operands(i);
                while (inputs.next()) |input| {
                    if (input.value < f.insts.len) {
                        self.uses.*[input.value] += 1;
                    }
                }
            }
        }

        fn useCount(self: *const Self, id: ValueId) !u32 {
            try self.ensureUses();
            return if (id < self.uses.len) self.uses.*[id] else 0;
        }

        /// Two instructions for one are worth it if one of those that the old one read goes with it.
        fn worth(self: *const Self, to: @FieldType(rules.Replacement, "op")) !bool {
            if (to.l != .inner and to.r != .inner and (to.third orelse to.l) != .inner) return true;
            try self.ensureUses();
            for (to.freed) |id| if (id < self.uses.len and self.uses.*[id] <= 1) return true;
            return false;
        }

        /// What instruction `i` can read. Null when the pass has no room for another one.
        fn materialize(self: *const Self, i: ValueId, operand: rules.Replacement.Operand) Allocator.Error!?ValueId {
            return switch (operand) {
                .value => |id| id,
                .constant => |v| self.shared(v),
                .inner => |to| self.before(i, to),
            };
        }

        fn room(self: *const Self) ?ValueId {
            return if (self.added.items.len < max_added) @intCast(self.func.insts.len + self.added.items.len) else null;
        }

        fn shared(self: *const Self, v: u64) !?ValueId {
            const small = release and v < 64;
            if (small and self.gvn.small[@intCast(v)] != NONE) return self.gvn.small[@intCast(v)];
            // At most max_added of them, so this scan is of bounded cost.
            const base = self.func.insts.len;
            for (self.added.items, base..) |x, id| {
                if (x.before == NONE and self.const_val[id] == v) return @intCast(id);
            }
            const id = self.room() orelse return null;
            try self.added.append(self.scratch, .{ .inst = Inst.makeConst(.u64, v) });
            self.is_const.set(id);
            self.const_val[id] = v;
            if (small) self.gvn.small[@intCast(v)] = id;
            return id;
        }

        /// The inner instruction of a rule: one of the same value that stands above `i`, or a new one before it.
        fn before(self: *const Self, i: ValueId, to: rules.Replacement.Inner) !?ValueId {
            var sides: [2]ValueId = undefined;
            for (&sides, [_]rules.Replacement.Plain{ to.l, to.r }) |*id, side| {
                id.* = try self.materialize(i, .of(side)) orelse return null;
                // The rules are about words. A pointer or a float is not one.
                if (!self.is_const.get(id.*) and self.at(id.*).ty != .u64) return null;
            }
            if (to.op.isCommutative() and
                (self.is_const.get(sides[0]) or !self.is_const.get(sides[1]) and sides[0] > sides[1]))
            {
                mem.swap(ValueId, &sides[0], &sides[1]);
            }
            const x: Inst = .{
                .op = to.op,
                .ty = if (to.op.isCompare()) .i1 else .u64,
                .lhs = sides[0],
                .rhs = sides[1],
            };
            const key: GvnKey = .{
                .op = @backingInt(x.op),
                .ty = @backingInt(x.ty),
                .lhs = x.lhs,
                .rhs = x.rhs,
                .aux = NONE,
            };
            if (release) {
                const same = gvnLookup(self.gvn.slots, self.gvn.slots.len - 1, key);
                if (same != NONE) return same;
            }
            // The table has twice the places that the function's own values need. It must not fill up.
            if (release and self.added.items.len >= self.gvn.slots.len / 2) return null;
            const id = self.room() orelse return null;
            try self.added.append(self.scratch, .{ .inst = x, .before = i });
            if (release) {
                try gvnInsert(self.gvn.slots, self.gvn.slots.len - 1, self.gvn.undo, self.scratch, key, id);
                if (x.op.isCompare()) self.gvn.is_bool.set(id);
            }
            return id;
        }

        fn isHalfRotate(turn: ssa.VectorOp.Turn) bool {
            return turn.width != 8 and 2 * turn.by == turn.width;
        }

        /// Place a newly materialized inner shift before a same-block `vroli` of `of` when
        /// `dce_layout`'s per-block ascending `before` order allows it, so the next pass can share it.
        fn shiftAnchor(self: *const Self, i: ValueId, block_start: ValueId, src: ValueId, of: ValueId) ValueId {
            const ops = self.func.insts.items(.op);
            if (src <= block_start or src >= i or src >= ops.len or ops[src] != .v128) return i;
            if (ssa.VectorOp.decode(self.func.insts.items(.aux)[src]) != .vroli) return i;
            if (self.func.insts.items(.lhs)[src] != of) return i;
            for (self.added.items) |entry| if (entry.before > src and entry.before <= i) return i;
            return src;
        }

        fn lookupTurn(self: *const Self, ty: IrType, of: ValueId, aux: u32) ValueId {
            return gvnLookup(self.gvn.slots, self.gvn.slots.len - 1, .{
                .op = @backingInt(Op.v128),
                .ty = @backingInt(ty),
                .lhs = of,
                .rhs = of,
                .aux = aux,
            });
        }

        /// The inner vector shift of a rule: an identical one standing above `i`, or a new one before it.
        fn turnedBefore(self: *const Self, i: ValueId, ty: IrType, of: ValueId, aux: u32) !?ValueId {
            const x: Inst = .{ .op = .v128, .ty = ty, .lhs = of, .rhs = of, .aux = aux };
            const key: GvnKey = .{
                .op = @backingInt(x.op),
                .ty = @backingInt(ty),
                .lhs = of,
                .rhs = of,
                .aux = aux,
            };
            if (release) {
                const same = gvnLookup(self.gvn.slots, self.gvn.slots.len - 1, key);
                if (same != NONE) return same;
            }
            if (release and self.added.items.len >= self.gvn.slots.len / 2) return null;
            const id = self.room() orelse return null;
            try self.added.append(self.scratch, .{ .inst = x, .before = i });
            if (release) try gvnInsert(self.gvn.slots, self.gvn.slots.len - 1, self.gvn.undo, self.scratch, key, id);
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
                if (bits < ops.len and
                    ops[bits] == .reinterpret and
                    tys[bits] == .u64 and
                    lhss[bits] < tys.len and
                    tys[lhss[bits]] == ty)
                {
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
    const a = testing.allocator;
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
        const store = mem.findScalar(Op, f.insts.items(.op), .store32).?;
        try testing.expectEqual(Op.param, f.insts.get(f.insts.get(store).lhs).op);
        const result = f.insts.get(f.insts.get(f.insts.len - 1).lhs);
        try testing.expectEqual(mask == 0xffffffff, result.op == .param);
    }
}

test "a shift of lanes by a number, and one by the whole width, have the type of what they become" {
    const a = testing.allocator;
    const Shift = struct { op: ssa.VectorOp, by: u64, twice: bool };
    for ([_]Shift{
        .{ .op = .vshl_u32x4, .by = 5, .twice = false },
        .{ .op = .vshr_u16x8, .by = 9, .twice = true },
        .{ .op = .vshr_i64x2, .by = 40, .twice = true },
    }) |x| {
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
        for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| {
            if (op == .v128) try testing.expect(ssa.VectorOp.decode(aux) != x.op);
        }
    }
}

test "a float that a store left is read as a word through its bits" {
    const a = testing.allocator;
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
        for (ops) |op| try testing.expect(!op.isLoad());
        const bits = f.insts.get(mem.findScalar(Op, ops, .reinterpret).?);
        try testing.expectEqual(ty, f.insts.items(.ty)[bits.lhs]);
    }
}

test "borrow copy over stack slot unwraps for memory access and promotes" {
    const a = testing.allocator;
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
    const xor_id = mem.findScalar(Op, f.insts.items(.op), .bit_xor).?;
    const word_id = f.insts.items(.lhs)[xor_id];
    f.insts.set(xor_id, .{
        .op = .copy,
        .ty = .u64,
        .lhs = word_id,
        .rhs = @bitCast(ssa.Borrow{ .input = 0, .exclusive = true, .alignment = 8, .bytes = 8 }),
        .aux = 1,
    });
    _ = try @import("pipeline.zig").optimizeFunc(a, &f);
    try ssa.validateFunc(a, &f, null);
    try testing.expect(mem.findScalar(Op, f.insts.items(.op), .stack_alloc) == null);
    try testing.expect(mem.findScalar(Op, f.insts.items(.op), .load64) == null);
}

test "only a reference folds a null test and the low bits implied by alignment" {
    const a = testing.allocator;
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
        try testing.expectEqual(known, result.op == .const_u64);
        if (known) try testing.expectEqual(0, result.constVal());
    }
}

test "select of one and zero needs a proven boolean to reuse its condition" {
    const a = testing.allocator;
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
            try testing.expectEqual(if (release and proven) Op.cmp_ult else Op.select, result.op);
        }
    }
}

test "the overflow comparison lets the sum replace its accumulator" {
    const a = testing.allocator;
    for ([_]Op{ .cmp_ult, .cmp_lt, .cmp_ule, .cmp_le }) |op| {
        var b = try ssa.SsaBuilder.init(a, "carry", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const amount = try b.param(0);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(body);
        b.switchToBlock(body);
        const old = try b.readVar(0, body);
        const sum = try b.add(old, amount);
        try b.writeVar(0, body, sum);
        const inverse = op == .cmp_ule or op == .cmp_le;
        if (inverse) {
            try b.branch(try b.cmp(op, old, sum), body, exit);
        } else {
            try b.branch(try b.cmp(op, sum, old), exit, body);
        }
        b.switchToBlock(exit);
        try b.ret(sum);
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const cmp = mem.findScalar(Op, f.insts.items(.op), op) orelse return error.MissingComparison;
        const operand = if (inverse) f.insts.items(.lhs)[cmp] else f.insts.items(.rhs)[cmp];
        try testing.expectEqual(
            if (op == .cmp_ult or op == .cmp_ule) Op.param else Op.phi,
            f.insts.items(.op)[operand],
        );
    }
}

test "unsigned bounds remove only redundant low masks" {
    const a = testing.allocator;
    for ([_]struct { factor: u64, mask: u64, redundant: bool }{
        .{ .factor = 65537, .mask = 0xffffffff, .redundant = true },
        .{ .factor = 65538, .mask = 0xffffffff, .redundant = false },
        .{ .factor = 3, .mask = 0xfffffffe, .redundant = false },
        .{ .factor = math.maxInt(u64), .mask = 0xffffffff, .redundant = false },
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
        try testing.expectEqual(if (case.redundant) Op.bit_xor else Op.bit_and, result.op);
    }
}

test "a remainder plus an offset fits only up to the last slot" {
    const a = testing.allocator;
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
        try testing.expectEqual(if (len == 11) Op.const_u64 else Op.cmp_ult, result.op);
        if (len == 11) try testing.expectEqual(@as(u64, 1), result.constVal());
    }
}

/// Whether `x` is from 48 to 57, with `more` of the two comparisons read by something else as well. `again` asks for
/// the distance from 48 a second time, and keeps it in memory on the way if `kept`.
fn digit(a: Allocator, more: u2, again: bool, kept: bool) !Function {
    var b = try ssa.SsaBuilder.init(a, "digit", &.{ .u64, .ptr }, .u64);
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const low = try b.constU64(48);
    const sides = [_]ValueId{ try b.cmp(.cmp_ule, low, x), try b.cmp(.cmp_ule, x, try b.constU64(57)) };
    const inside = try b.reinterpret(try b.bitAnd(sides[0], sides[1]), .u64);
    for (sides, 0..) |side, i| {
        if (i < more) try b.store64(try b.param(1), try b.reinterpret(side, .u64), @intCast(8 * i));
    }
    if (!again) {
        try b.ret(inside);
        return b.finish();
    }
    var distance = try b.sub(x, low);
    if (kept) {
        const slot = try b.stackAlloc(8, 8);
        try b.store64(slot, distance, 0);
        distance = try b.load64(slot, 0);
    }
    const lanes = try b.v128(.vsplat64, distance, NONE);
    try b.ret(try b.add(inside, try b.v128(.vword0, lanes, NONE)));
    return b.finish();
}

test "an inner instruction of a rule is a value like any other" {
    const t = testing;
    for (0..3) |more| {
        for ([_][2]bool{ .{ false, false }, .{ true, false }, .{ true, true } }) |way| {
            var arena = std.heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var f = try digit(a, @intCast(more), way[0], way[1]);
            _ = try @import("pass.zig").optimizePass(.release, a, &f, a, &.{}, false, null);
            try ssa.validateFunc(a, &f, null);
            var count: std.EnumArray(Op, u32) = .initFill(0);
            for (f.insts.items(.op)) |op| count.getPtr(op).* += 1;
            // Where both comparisons stay, the new form would be one instruction more.
            const both = more == 2;
            try t.expectEqual(@as(u32, @intFromBool(!both)) + @as(u32, @intCast(more)), count.get(.cmp_ule));
            // The distance is computed once, whoever asked for it.
            try t.expectEqual(@intFromBool(!both or way[0]), count.get(.sub));
            const m: ssa.Module = .{};
            if (more == 0) {
                for ([_]u64{ 0, 47, 48, 57, 58, math.maxInt(u64) }) |x| {
                    var i = ssa.Interp.init(a, &m, .{});
                    const inside = @intFromBool(x >= 48 and x <= 57);
                    try t.expectEqual(
                        if (way[0]) inside +% (x -% 48) else inside,
                        try (try i.run(&f, &.{ .{ .word = x }, .unknown })).bits(),
                    );
                }
            }
        }
    }
}

/// An unsigned sum wraps exactly when it is less than either addend.
/// Test against the non-accumulator so the sum can reuse the old register.
fn otherAddend(f: *const rules.Facts, sum: ValueId, old: ValueId) ?ValueId {
    // A preceding rewrite may refer to an instruction still waiting for insertion.
    if (sum >= f.ops.len or old >= f.ops.len) return null;
    if (f.ops[sum] != .add or f.tys[sum] != .u64 or f.ops[old] != .phi or f.tys[old] != .u64) return null;
    const other = if (f.lhs[sum] == old) f.rhs[sum] else if (f.rhs[sum] == old) f.lhs[sum] else return null;
    if (other >= f.ops.len or f.ops[other] == .phi or f.tys[other] != .u64 or f.is_const.get(other)) return null;
    return other;
}

test "a masked threshold drops only bits below a power of two" {
    const a = testing.allocator;
    for ([_]Op{ .cmp_ult, .cmp_ule }) |op| {
        for ([_]u64{ 32, 33 }) |bound| {
            var b = try ssa.SsaBuilder.init(a, "threshold", &.{.u64}, .i1);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const value = try b.bitAnd(try b.param(0), try b.constU64(0x1b7));
            const limit = try b.constU64(bound);
            try b.ret(if (op == .cmp_ult) try b.cmp(op, value, limit) else try b.cmp(op, limit, value));
            var f = try b.finish();
            defer f.deinit(a);
            _ = try @import("pipeline.zig").optimizeFunc(a, &f);
            try ssa.validateFunc(a, &f, null);
            const result = f.insts.get(f.insts.get(f.insts.len - 1).lhs);
            if (bound == 33) {
                try testing.expectEqual(op, result.op);
                continue;
            }
            try testing.expectEqual(if (op == .cmp_ult) Op.cmp_eq else Op.cmp_ne, result.op);
            const mask = f.insts.get(result.lhs);
            try testing.expectEqual(Op.bit_and, mask.op);
            try testing.expectEqual(@as(u64, 0x1a0), f.insts.get(mask.rhs).constVal());
        }
    }
}

test "a right shift of a rotation shares the left shift without duplicating it" {
    for ([_]bool{ false, true }) |direct_roli| {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "shift_rot", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.load128(.u32x4, try b.param(0), 0);
        const s13 = try b.v128(.vsplat64, try b.constU64(0x0000_000d_0000_000d), NONE);
        const rot = if (direct_roli)
            try b.turned(.vroli, x, .{ .width = 32, .by = 7 })
        else blk: {
            const s7 = try b.v128(.vsplat64, try b.constU64(0x0000_0007_0000_0007), NONE);
            const s25 = try b.v128(.vsplat64, try b.constU64(0x0000_0019_0000_0019), NONE);
            break :blk try b.v128(.vor128, try b.v128(.vshl_u32x4, x, s7), try b.v128(.vshr_u32x4, x, s25));
        };
        const shifted = try b.v128(.vshr_u32x4, rot, s13);
        try b.store128(try b.param(1), rot, 0);
        try b.store128(try b.param(2), shifted, 0);
        try b.ret(null);
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        // Pass 1 rewrites `shri(roli)` to `shri(shli)` (anchored before `roli`); pass 2 expands `roli`
        // to `vor128(shli, shri)`; pass 3 verifies fixed-point stability with no refolding oscillation.
        _ = try @import("pass.zig").optimizePass(.release, a, f, a, &.{}, false, null);
        _ = try @import("pass.zig").optimizePass(.release, a, f, a, &.{}, false, null);
        const stable = try @import("pass.zig").optimizePass(.release, a, f, a, &.{}, false, null);
        try testing.expectEqual(@as(u32, 0), stable.folded);
        try ssa.validateFunc(a, f, null);
        var shli_count: u32 = 0;
        var roli_count: u32 = 0;
        for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| {
            if (op != .v128) continue;
            const vop = ssa.VectorOp.decode(aux) orelse continue;
            if (vop == .vshli) shli_count += 1;
            if (vop == .vroli) roli_count += 1;
        }
        try testing.expectEqual(@as(u32, 1), shli_count);
        try testing.expectEqual(@as(u32, 0), roli_count);
        var interp = ssa.Interp.init(a, &m, .{});
        const in_slot = try interp.allocate(16, 16);
        const out_rot_a = try interp.allocate(16, 16);
        const out_sh_a = try interp.allocate(16, 16);
        const out_rot_b = try interp.allocate(16, 16);
        const out_sh_b = try interp.allocate(16, 16);
        try interp.store(.{ .slot = in_slot }, 0, 8, .{ .word = 0x8123_4567_89ab_cdef });
        try interp.store(.{ .slot = in_slot }, 8, 8, .{ .word = 0x0f1e_2d3c_4b5a_6978 });
        _ = try interp.call(orig_id, &.{ .{ .slot = in_slot }, .{ .slot = out_rot_a }, .{ .slot = out_sh_a } });
        _ = try interp.call(opt_id, &.{ .{ .slot = in_slot }, .{ .slot = out_rot_b }, .{ .slot = out_sh_b } });
        for ([_]u32{ 0, 8 }) |off| {
            try testing.expectEqual(
                try (try interp.load(.{ .slot = out_rot_a }, off, 8)).bits(),
                try (try interp.load(.{ .slot = out_rot_b }, off, 8)).bits(),
            );
            try testing.expectEqual(
                try (try interp.load(.{ .slot = out_sh_a }, off, 8)).bits(),
                try (try interp.load(.{ .slot = out_sh_b }, off, 8)).bits(),
            );
        }
    }
    // Half-width rotations lower to a single REV on AArch64 and must stay `vroli` without
    // materializing a redundant `vshli`, while still converting a constant-splat outer shift to `vshri`.
    for ([_]bool{ false, true }) |splat_shift| {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "half_rot", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.load128(.u32x4, try b.param(0), 0);
        const rot = try b.turned(.vroli, x, .{ .width = 32, .by = 16 });
        const shifted = if (splat_shift)
            try b.v128(.vshr_u32x4, rot, try b.v128(.vsplat64, try b.constU64(0x0000_0014_0000_0014), NONE))
        else
            try b.turned(.vshri, rot, .{ .width = 32, .by = 20 });
        try b.store128(try b.param(1), rot, 0);
        try b.store128(try b.param(2), shifted, 0);
        try b.ret(null);
        var f = try b.finish();
        _ = try @import("pass.zig").optimizePass(.release, a, &f, a, &.{}, false, null);
        _ = try @import("pass.zig").optimizePass(.release, a, &f, a, &.{}, false, null);
        try ssa.validateFunc(a, &f, null);
        var roli_count: u32 = 0;
        var shli_count: u32 = 0;
        var shri_count: u32 = 0;
        for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| {
            if (op != .v128) continue;
            const vop = ssa.VectorOp.decode(aux) orelse continue;
            if (vop == .vroli) roli_count += 1;
            if (vop == .vshli) shli_count += 1;
            if (vop == .vshri) shri_count += 1;
        }
        try testing.expectEqual(@as(u32, 1), roli_count);
        try testing.expectEqual(@as(u32, 0), shli_count);
        try testing.expectEqual(@as(u32, 1), shri_count);
    }
}
