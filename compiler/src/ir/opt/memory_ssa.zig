//! Sparse memory versions for disjoint bases. Each byte is an alias
//! class. A block entry is an implicit memory phi over predecessor exits.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Address = @import("address.zig");
const derived = @import("derived.zig");
const Bits = @import("../../fast/bitset.zig").Bitset;
const Allocator = std.mem.Allocator;
const Id = ssa.ValueId;
const NONE = ssa.NONE;
const mem = std.mem;
const assert = std.debug.assert;
pub const UNWRITTEN: Id = NONE - 1;
const Memory = @This();

/// How far an address is followed to the value it was made from.
const hops = 64;

/// An address as the value it was made from and a distance. Two of them with the same `from` and known distances
/// are compared by arithmetic alone, so nothing has to be known of the pointer itself.
pub const Place = struct {
    from: Id,
    at: u64 = 0,
    /// Null when the distance is not known.
    known: bool = true,

    /// `through` also passes the copies that mark a borrow of an inlined call. They forward the same address.
    pub fn of(f: *const ssa.Function, ptr: Id, through: bool) Place {
        return ofMode(f, ptr, through, true);
    }

    /// Like `of`, but refuses `reinterpret` ptr<->int casts at every derivation and phi step.
    pub fn ofDirect(f: *const ssa.Function, ptr: Id, through: bool) Place {
        return ofMode(f, ptr, through, false);
    }

    fn ofMode(f: *const ssa.Function, ptr: Id, through: bool, allow_reinterpret: bool) Place {
        const p = linear(f, ptr, through, allow_reinterpret);
        if (p.from >= f.insts.len or f.insts.items(.op)[p.from] != .phi) return p;
        if (phiRoot(f, p.from, through, allow_reinterpret)) |root| {
            return .{ .from = root, .at = 0, .known = false };
        }
        return p;
    }

    fn linear(f: *const ssa.Function, ptr: Id, through: bool, allow_reinterpret: bool) Place {
        var p: Place = .{ .from = ptr };
        for (0..hops) |_| {
            if (p.from >= f.insts.len) return p;
            const x = f.insts.get(p.from);
            if (!isWord(f, p.from)) return p;
            switch (x.op) {
                .reinterpret => {
                    if (!allow_reinterpret or !isWord(f, x.lhs)) return p;
                    p.from = x.lhs;
                },
                .copy => {
                    if (!through and ssa.Borrow.decode(x) != null) return p;
                    if (!isWord(f, x.lhs)) return p;
                    p.from = x.lhs;
                },
                .add => if (constant(f, x.rhs)) |n| {
                    if (!isWord(f, x.lhs)) return p;
                    p.move(x.lhs, n);
                } else if (constant(f, x.lhs)) |n| {
                    if (!isWord(f, x.rhs)) return p;
                    p.move(x.rhs, n);
                } else {
                    const next = pointer(f, x.lhs, x.rhs) orelse return p;
                    if (!isWord(f, next)) return p;
                    p.from = next;
                    p.known = false;
                },
                .sub => if (constant(f, x.rhs)) |n| {
                    if (!isWord(f, x.lhs)) return p;
                    p.move(x.lhs, 0 -% n);
                } else return p,
                .gep => if (constant(f, x.rhs)) |n| {
                    if (!isWord(f, x.lhs)) return p;
                    p.move(x.lhs, n *% x.aux);
                } else {
                    if (!isWord(f, x.lhs)) return p;
                    p.from = x.lhs;
                    p.known = false;
                },
                else => return p,
            }
        }
        return .{ .from = ptr, .known = false };
    }

    /// Resolves single-root pointer phis (such as induction pointers `p = phi(base, p + stride)` or
    /// `gap = phi(base, p)`) to their unique common base when every non-cyclic incoming edge agrees.
    fn phiRoot(f: *const ssa.Function, start: Id, through: bool, allow_reinterpret: bool) ?Id {
        assert(start < f.insts.len);
        assert(f.insts.items(.op)[start] == .phi);
        var seen: [16]Id = undefined;
        var seen_len: usize = 1;
        seen[0] = start;
        var head: usize = 0;
        var root: ?Id = null;
        while (head < seen_len) : (head += 1) {
            const args = f.phiArgsOf(seen[head]);
            if (args.len == 0) return null;
            for (args) |inc| {
                if (inc.value >= f.insts.len or !isWord(f, inc.value)) return null;
                const step = linear(f, inc.value, through, allow_reinterpret);
                if (step.from >= f.insts.len or !isWord(f, step.from)) return null;
                if (f.insts.items(.op)[step.from] == .phi) {
                    if (mem.findScalar(Id, seen[0..seen_len], step.from) != null) continue;
                    if (seen_len >= seen.len) return null;
                    seen[seen_len] = step.from;
                    seen_len += 1;
                } else if (root) |r| {
                    if (!Private.sameRoot(f, r, step.from)) return null;
                } else {
                    root = step.from;
                }
            }
        }
        return root;
    }

    fn isWord(f: *const ssa.Function, id: Id) bool {
        if (id >= f.insts.len) return false;
        const ty = f.insts.items(.ty)[id];
        return ty == .u64 or ty == .ptr;
    }

    fn move(p: *Place, from: Id, by: u64) void {
        p.from = from;
        p.at +%= by;
    }

    /// Which operand of a sum is the pointer: one side must be a guaranteed non-null provenance base while the other
    /// is either a real scaled index (`shl`/`mul` by a non-trivial constant) or cannot carry an address derivation.
    fn pointer(f: *const ssa.Function, a: Id, b: Id) ?Id {
        const base = [2]bool{ isProvenanceBase(f, a), isProvenanceBase(f, b) };
        if (base[0] and (!mayCarryAddress(f, b) or isScaledIndex(f, b))) return a;
        if (base[1] and (!mayCarryAddress(f, a) or isScaledIndex(f, a))) return b;
        return null;
    }

    fn isScaledIndex(f: *const ssa.Function, v: Id) bool {
        if (v >= f.insts.len) return false;
        const x = f.insts.get(v);
        return switch (x.op) {
            .shl => if (constant(f, x.rhs)) |n| (n & 63) != 0 and !mayCarryAddress(f, x.lhs) else false,
            .mul => (if (constant(f, x.rhs)) |n| n >= 2 and !mayCarryAddress(f, x.lhs) else false) or
                (if (constant(f, x.lhs)) |n| n >= 2 and !mayCarryAddress(f, x.rhs) else false),
            else => false,
        };
    }

    fn isProvenanceBase(f: *const ssa.Function, v: Id) bool {
        if (v >= f.insts.len) return false;
        // Only guaranteed non-null bases qualify for ambiguous `add(a, b)`; nullable `malloc` does not.
        return switch (f.insts.items(.op)[v]) {
            .stack_alloc, .global_addr, .str_ptr => true,
            else => f.borrow(v) != null,
        };
    }

    /// True if `start` might carry a pointer address (or pointer provenance through integer arithmetic).
    /// Walks pure integer expressions iteratively with a fixed worklist so integer counters such as
    /// `num_lt + (cmp as u64)` are recognized as address-free, while anything reaching `.ptr`, a provenance
    /// base, `.param`, `.gep`, `.reinterpret`, memory loads, calls, or worklist overflow conservatively
    /// returns `true`.
    fn mayCarryAddress(f: *const ssa.Function, start: Id) bool {
        var work: [16]Id = undefined;
        var seen: [16]Id = undefined;
        if (start >= f.insts.len) return true;
        work[0] = start;
        seen[0] = start;
        var seen_len: usize = 1;
        var head: usize = 0;
        while (head < seen_len) : (head += 1) {
            const v = work[head];
            if (v >= f.insts.len) return true;
            if (f.insts.items(.ty)[v] == .ptr or isProvenanceBase(f, v)) return true;
            const x = f.insts.get(v);
            switch (x.op) {
                .const_u64,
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
                => continue,
                .phi => {
                    const args = f.phiArgsOf(v);
                    if (args.len == 0) return true;
                    for (args) |inc| {
                        if (!pushWork(&work, &seen, &seen_len, inc.value)) return true;
                    }
                },
                .copy => {
                    if (!pushWork(&work, &seen, &seen_len, x.lhs)) return true;
                },
                .add, .sub, .shl, .mul, .lsr, .asr, .bit_and, .bit_or, .bit_xor, .udiv, .sdiv, .urem => {
                    if (!pushWork(&work, &seen, &seen_len, x.lhs)) return true;
                    if (!pushWork(&work, &seen, &seen_len, x.rhs)) return true;
                },
                .select => {
                    if (!pushWork(&work, &seen, &seen_len, x.rhs)) return true;
                    if (!pushWork(&work, &seen, &seen_len, x.aux)) return true;
                },
                else => return true,
            }
        }
        return false;
    }

    fn pushWork(work: *[16]Id, seen: *[16]Id, len: *usize, id: Id) bool {
        if (mem.findScalar(Id, seen[0..len.*], id) != null) return true;
        if (len.* >= work.len) return false;
        work[len.*] = id;
        seen[len.*] = id;
        len.* += 1;
        return true;
    }

    fn constant(f: *const ssa.Function, id: Id) ?u64 {
        if (id >= f.insts.len) return null;
        const x = f.insts.get(id);
        return if (x.op == .const_u64) x.constVal() else null;
    }

    /// Whether [a, a + n) and [b, b + m) share a byte, where addresses wrap around.
    fn meet(a: u64, n: u32, b: u64, m: u32) bool {
        return b -% a < n or a -% b < m;
    }
};

/// Whether `i` is a non-unwinding C-library `call_indirect` that writes no memory
/// (`memcmp`, `bcmp`, `strlen`, or a zero-length `memcpy`/`memmove`/`memset`).
pub fn isReadOnlyLibrary(module: ?*const ssa.Module, f: *const ssa.Function, i: usize) bool {
    if (f.unwinds(i)) return false;
    const kind = derived.library(module, f, i) orelse return false;
    if (kind.isReadOnly()) return true;
    const args = f.callArgsOf(i);
    return args.len >= 3 and args[2] < f.insts.len and
        f.insts.items(.op)[args[2]] == .const_u64 and f.constValueAt(args[2]) == 0;
}

const Base = enum { slot, parameter, scoped, global, literal, heap, unknown };

pub const Access = struct {
    /// NONE for all that a call may write through a pointer.
    ptr: Id,
    offset: u32,
    width: u32,
    base: Base,
    /// The nearest value that says something of who else has this address: a slot, an input or a marked copy.
    root: Id,
    origin: Place,

    pub fn init(f: *const ssa.Function, ptr: Id, offset: u32, width: u32) Access {
        const near = Place.of(f, ptr, false);
        var origin = Place.of(f, near.from, true);
        origin.at +%= near.at +% offset;
        origin.known = origin.known and near.known;
        const at = near.at +% offset;
        const base: Base = if (near.from >= f.insts.len) .unknown else switch (f.insts.items(.op)[near.from]) {
            .stack_alloc => if (!near.known or @as(u128, at) + width <= f.insts.items(.lhs)[near.from])
                .slot
            else
                .unknown,
            // At an unknown distance this may be an integer that was added to the pointer, unless its type says no.
            .param => if (near.known or isPointer(f, near.from)) .parameter else .unknown,
            .copy => if (f.borrow(near.from) != null) .scoped else .unknown,
            .global_addr => .global,
            .str_ptr => if (!near.known or @as(u128, at) + width <= f.insts.items(.rhs)[near.from])
                .literal
            else
                .unknown,
            .call_indirect => if (near.known and
                @as(u128, at) + width <= ssa.smallest_page and
                isFreshHeap(f, near.from))
                .heap
            else
                .unknown,
            else => .unknown,
        };
        return .{ .ptr = ptr, .offset = offset, .width = width, .base = base, .root = near.from, .origin = origin };
    }

    /// Whether the type of an input says that it is an address, and not a number that was added to one.
    pub fn isPointer(f: *const ssa.Function, input: Id) bool {
        return f.insts.items(.ty)[input] == .ptr or f.borrow(input) != null;
    }

    /// Whether `id` is a direct default-allocator heap allocation (`malloc`).
    pub fn isFreshHeap(f: *const ssa.Function, id: Id) bool {
        if (id >= f.insts.len) return false;
        const x = f.insts.get(id);
        if (x.op != .call_indirect or x.rhs != 1 or x.aux >= f.insts.len) return false;
        const to = f.insts.get(x.aux);
        return to.op == .extern_addr and to.rhs == @backingInt(ssa.SystemHeap.allocate);
    }

    fn isExclusiveParam(f: *const ssa.Function, id: Id) bool {
        const x = f.insts.get(id);
        return x.op == .param and x.aux < ssa.MAX_PARAMS and
            f.param_noalias_mask & (@as(u32, 1) << @intCast(x.aux)) != 0;
    }

    /// Byte range accessed behind `ptr` for an optional length operand. Positive constant lengths
    /// within `u32` produce an exact span; dynamic, zero, or oversized lengths yield a whole-root access.
    pub fn ofRange(f: *const ssa.Function, ptr: Id, len_id: ?Id) Access {
        if (len_id) |lid| {
            if (lid < f.insts.len and f.insts.items(.op)[lid] == .const_u64) {
                const len = f.constValueAt(lid);
                if (len > 0 and len <= std.math.maxInt(u32)) {
                    return Access.init(f, ptr, 0, @intCast(len));
                }
            }
        }
        var access = Access.init(f, ptr, 0, 0);
        access.ptr = NONE;
        access.origin.known = false;
        // Unknown-range accesses behind a nullable heap pointer may reach outside the null guard page.
        if (access.base == .heap) access.base = .unknown;
        return access;
    }

    /// What call `i` writes when its callee writes only through the first argument (direct `.call` with
    /// `writes_only_arg0`, or mutating C-library `.call_indirect` such as `memcpy`/`memmove`/`memset`).
    /// Null: anything.
    pub fn ofCall(
        f: *const ssa.Function,
        i: usize,
        callees: ssa.CalleeFacts,
        module: ?*const ssa.Module,
    ) ?Access {
        const x = f.insts.get(i);
        // What a callee wrote before it unwinds is not among its facts.
        if (x.ty.isPair() or x.rhs == 0 or f.unwinds(i)) return null;
        if (x.op == .call_indirect) {
            const kind = derived.library(module, f, i) orelse return null;
            if (!kind.writesDst()) return null;
            const args = f.callArgsOf(i);
            assert(args.len >= 3);
            return Access.ofRange(f, args[0], args[2]);
        }
        if (x.op != .call or x.aux >= callees.len) return null;
        const does = callees[x.aux];
        if (!does.writes_only_arg0) return null;
        const ptr = f.callArgsOf(i)[0];
        const some = does.written_end != 0;
        var access = Access.init(
            f,
            ptr,
            if (some) does.written_first else 0,
            if (some) does.written_end - does.written_first else 0,
        );
        if (some) return access;
        access.ptr = NONE;
        access.origin.known = false;
        // Unknown-range writes behind a nullable heap pointer may reach outside the null guard page.
        if (access.base == .heap) access.base = .unknown;
        return access;
    }

    fn end(self: Access) u64 {
        return @as(u64, self.offset) + self.width;
    }

    /// Wrapping byte distance `self - base` when both share a known linear address expression.
    pub fn offsetFrom(self: Access, base: Access, f: *const ssa.Function) ?u64 {
        if (self.ptr == NONE or base.ptr == NONE) return null;
        if (self.ptr == base.ptr) return @as(u64, self.offset) -% @as(u64, base.offset);
        if (self.origin.known and base.origin.known and Private.sameRoot(f, self.origin.from, base.origin.from)) {
            return self.origin.at -% base.origin.at;
        }
        if ((self.base == .global and base.base == .global or self.base == .literal and base.base == .literal) and
            self.origin.known and base.origin.known)
        {
            const lhs = f.insts.items(.lhs);
            return (@as(u64, lhs[self.root]) +% self.origin.at) -% (@as(u64, lhs[base.root]) +% base.origin.at);
        }
        if (Address.of(f, self.ptr)) |sa| {
            if (Address.of(f, base.ptr)) |sb| {
                if (sa.parts[0] == sb.parts[0] and sa.parts[1] == sb.parts[1] and sa.scale == sb.scale) {
                    return (sa.at +% self.offset) -% (sb.at +% base.offset);
                }
            }
        }
        return null;
    }

    /// The writes and reads of one activation of `f`. An address made inside a loop is another one in each turn, so
    /// whoever compares over the way back of a loop must know that neither was made in it.
    pub fn overlaps(a: Access, b: Access, f: *const ssa.Function) bool {
        if (a.ptr == b.ptr and a.ptr != NONE) return a.offset < b.end() and b.offset < a.end();
        if (a.origin.from == b.origin.from and a.origin.known and b.origin.known)
            return Place.meet(a.origin.at, a.width, b.origin.at, b.width);
        // Rodata cannot be written through any non-literal pointer.
        if (a.base == .literal or b.base == .literal) return a.base == .literal and b.base == .literal;
        if (a.base == .unknown or b.base == .unknown) return true;
        if (a.root == b.root) return true;
        // An incoming pointer cannot denote storage in this activation. The borrow of an inlined call can.
        if (a.base == .slot or b.base == .slot) return a.base == .scoped or b.base == .scoped;
        // A fresh heap allocation cannot alias any live parameter, global, or other fresh allocation.
        if (a.base == .heap or b.base == .heap) return a.base == .scoped or b.base == .scoped;
        // Two globals share one segment and may lie in one array; an exclusive input cannot alias a global.
        if (a.base == .global or b.base == .global) {
            if (a.base == .parameter) return !isExclusiveParam(f, a.root);
            if (b.base == .parameter) return !isExclusiveParam(f, b.root);
            return true;
        }
        return !separateAncestors(f, a.root, b.root);
    }

    /// Walks enclosing Borrow scopes (e.g. `slice::as_mut_ptr` nested inside `partition(v: &mut [T], pivot: &T)`)
    /// without crossing `reinterpret` ptr<->int casts; two pointers are separate if any pair of their
    /// enclosing borrows are distinct inputs of the same call scope (with at least one exclusive) or
    /// distinct exclusive parameters.
    fn separateAncestors(f: *const ssa.Function, a_root: Id, b_root: Id) bool {
        if (f.separate(a_root, b_root)) return true;
        var ac: [8]Id = undefined;
        var bc: [8]Id = undefined;
        const an = borrowChain(f, a_root, &ac);
        const bn = borrowChain(f, b_root, &bc);
        for (ac[0..an]) |x| {
            for (bc[0..bn]) |y| {
                if (f.separate(x, y)) return true;
            }
        }
        return false;
    }

    fn borrowChain(f: *const ssa.Function, start: Id, out: *[8]Id) usize {
        var cur = start;
        var n: usize = 0;
        while (n < out.len and cur < f.insts.len) {
            out[n] = cur;
            n += 1;
            const inst = f.insts.get(cur);
            if (inst.op != .copy or ssa.Borrow.decode(inst) == null) break;
            // Step to the enclosing borrow/param without crossing ptr<->int reinterpret anywhere in the chain.
            const next = Place.ofDirect(f, inst.lhs, false).from;
            if (next == cur or next >= f.insts.len) break;
            cur = next;
        }
        return n;
    }

    /// Byte-exact overlap for fixed-width accesses in the same activation (not for whole-object separation).
    pub fn overlapsExact(a: Access, b: Access, f: *const ssa.Function) bool {
        if (a.offsetFrom(b, f)) |delta| return Place.meet(delta, a.width, 0, b.width);
        return a.overlaps(b, f);
    }

    pub fn covers(a: Access, b: Access, f: *const ssa.Function) bool {
        const delta = b.offsetFrom(a, f) orelse return false;
        return delta <= a.width and b.width <= a.width - delta;
    }

    /// An input `&T` without a cell inside promises that nobody writes the bytes of that T while the function runs,
    /// not even through a raw pointer. It promises nothing of what lies behind them, which an address made from it
    /// can reach, and of a slice no byte is known to be there. The borrow of an inlined call promises it for that call
    /// only, and nothing here says where it ends.
    pub fn frozen(self: Access, f: *const ssa.Function) bool {
        const from = self.origin.from;
        if (self.literal(f)) return true;
        if (!self.origin.known or f.insts.items(.op)[from] != .param) return false;
        const proof = f.borrow(from) orelse return false;
        return proof.frozen and self.origin.at <= proof.whole() and self.width <= proof.whole() - self.origin.at;
    }

    /// Bytes of a constant of the program. They are always there, and no write may reach them.
    pub fn literal(self: Access, f: *const ssa.Function) bool {
        const x = f.insts.get(self.origin.from);
        return x.op == .str_ptr and
            self.origin.known and
            self.origin.at <= x.rhs and
            self.width <= x.rhs - self.origin.at;
    }

    /// Whether reading these bytes cannot trap or race with another thread, even on a path that did not reach the load.
    pub fn safe(self: Access, f: *const ssa.Function) bool {
        if (self.literal(f)) return true;
        if (!self.origin.known) return false;
        const from = self.origin.from;
        const x = f.insts.get(from);
        if (x.op == .stack_alloc) return self.origin.at <= x.lhs and self.width <= x.lhs - self.origin.at;
        if (x.op != .param) return false;
        const proof = f.borrow(from) orelse return false;
        return (proof.frozen or proof.exclusive) and
            proof.alignment != 0 and
            self.origin.at <= proof.whole() and
            self.width <= proof.whole() - self.origin.at;
    }
};

const max_zero_ext_nodes = 128;
const max_zero_ext_or_depth: u8 = 2;

/// Whether `id` is already proven zero-extended to `width` bytes (1, 2, or 4) on a 64-bit word.
/// Uses a bounded, deduplicated worklist so shared `select` DAGs resolve without tree blowup.
/// SSA shift counts wrap modulo 64, so `lsr` must test the effective 6-bit shift count.
pub fn zeroExtended(f: *const ssa.Function, id: Id, width: u32) bool {
    assert(width == 1 or width == 2 or width == 4 or width == 8);
    if (width >= 8) return true;
    return zeroExtendedWalk(f, id, width, max_zero_ext_or_depth);
}

fn isLeafZeroExt(f: *const ssa.Function, id: Id, width: u32, mask: u64) bool {
    if (id >= f.insts.len) return false;
    const x = f.insts.get(id);
    if (!x.ty.isInt()) return false;
    return switch (x.op) {
        .const_u64 => x.constVal() <= mask,
        .load8, .load16, .load32 => x.op.accessWidth() <= width,
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => true,
        .ror32 => width >= 4,
        .lsr => blk: {
            if (x.ty != .u64 or x.rhs >= f.insts.len or f.insts.items(.op)[x.rhs] != .const_u64) break :blk false;
            const by: u6 = @truncate(f.constValueAt(x.rhs));
            break :blk by >= 64 - width * 8;
        },
        else => false,
    };
}

fn pushZeroExt(work: *[max_zero_ext_nodes]Id, len: *usize, id: Id) bool {
    if (mem.findScalar(Id, work[0..len.*], id) != null) return true;
    if (len.* >= work.len) return false;
    work[len.*] = id;
    len.* += 1;
    return true;
}

fn zeroExtendedWalk(f: *const ssa.Function, start: Id, width: u32, or_depth: u8) bool {
    var work: [max_zero_ext_nodes]Id = undefined;
    var seen_len: usize = 1;
    work[0] = start;
    var head: usize = 0;
    const mask = (@as(u64, 1) << @intCast(width * 8)) - 1;
    while (head < seen_len) : (head += 1) {
        const cur = work[head];
        if (cur >= f.insts.len) return false;
        const x = f.insts.get(cur);
        if (!x.ty.isInt()) return false;
        if (isLeafZeroExt(f, cur, width, mask)) continue;
        switch (x.op) {
            .copy => {
                if (!pushZeroExt(&work, &seen_len, x.lhs)) return false;
            },
            .select => {
                if (!pushZeroExt(&work, &seen_len, x.rhs)) return false;
                if (!pushZeroExt(&work, &seen_len, x.aux)) return false;
            },
            .bit_or, .bit_xor => {
                if (!pushZeroExt(&work, &seen_len, x.lhs)) return false;
                if (!pushZeroExt(&work, &seen_len, x.rhs)) return false;
            },
            .bit_and => {
                if (isLeafZeroExt(f, x.lhs, width, mask) or isLeafZeroExt(f, x.rhs, width, mask)) continue;
                if (or_depth == 0) return false;
                if (!zeroExtendedWalk(f, x.lhs, width, or_depth - 1) and
                    !zeroExtendedWalk(f, x.rhs, width, or_depth - 1))
                {
                    return false;
                }
            },
            else => return false,
        }
    }
    return true;
}

/// Objects whose address never escapes beyond direct loads/stores, address arithmetic, comparisons, and `.lent` calls:
/// exclusive input parameters (`params`) plus local stack slots and fresh heap allocations (`locals`).
pub const Private = struct {
    params: u32 = 0,
    locals: Bits = .{ .words = &.{}, .bit_len = 0 },

    pub fn init(
        a: Allocator,
        f: *const ssa.Function,
        callees: ssa.CalleeFacts,
        module: ?*const ssa.Module,
    ) !Private {
        const n = f.insts.len;
        var params = f.param_noalias_mask;
        var locals = try Bits.init(a, n);
        errdefer locals.deinit(a);
        var any_local = false;
        var need_uses = false;
        for (f.insts.items(.op), f.insts.items(.ty), 0..) |op, ty, i| {
            if (op == .stack_alloc or (op == .call_indirect and Access.isFreshHeap(f, @intCast(i)))) {
                locals.set(i);
                any_local = true;
            }
            if (op == .call_indirect and ty != .void and module != null) {
                if (derived.library(module, f, i)) |kind| {
                    if (kind.returnsDst()) need_uses = true;
                }
            }
        }
        if (params != 0 or any_local) {
            var used: ?Bits = null;
            defer if (used) |*u| u.deinit(a);
            if (need_uses) {
                var bits = try Bits.init(a, n);
                for (0..n) |i| {
                    var inputs = f.operands(i);
                    while (inputs.next()) |use| if (use.value < n) bits.set(use.value);
                }
                used = bits;
            }
            scanEscapes(f, callees, module, &params, if (any_local) locals else null, used);
        }
        return .{ .params = params, .locals = locals };
    }

    /// Zero-allocation parameter-only slice of `Private.init`.
    pub fn unsharedParams(
        f: *const ssa.Function,
        callees: ssa.CalleeFacts,
        module: ?*const ssa.Module,
    ) u32 {
        var params = f.param_noalias_mask;
        if (params != 0) scanEscapes(f, callees, module, &params, null, null);
        return params;
    }

    fn hasUse(f: *const ssa.Function, id: Id, used: ?Bits) bool {
        if (used) |bits| return bits.get(id);
        const n = f.insts.len;
        if (n > 2048) return true;
        for (0..n) |j| {
            var inputs = f.operands(j);
            while (inputs.next()) |use| if (use.value == id) return true;
        }
        return false;
    }

    fn scanEscapes(
        f: *const ssa.Function,
        callees: ssa.CalleeFacts,
        module: ?*const ssa.Module,
        params: *u32,
        locals: ?Bits,
        used: ?Bits,
    ) void {
        const n = f.insts.len;
        for (0..n) |i| {
            const x = f.insts.get(i);
            var inputs = f.operands(i);
            while (inputs.next()) |use| {
                if (use.value >= n) continue;
                const origin = Place.of(f, use.value, true).from;
                const from = f.insts.get(origin);
                const is_param = from.op == .param and from.aux < ssa.MAX_PARAMS and
                    (params.* & (@as(u32, 1) << @intCast(from.aux)) != 0);
                const is_local = if (locals) |bits| bits.get(origin) else false;
                if (!is_param and !is_local) continue;
                switch (x.op) {
                    .load8, .load16, .load32, .load64, .load128 => continue,
                    .store8, .store16, .store32, .store64, .store128 => if (use.kind == .lhs) continue,
                    .copy, .reinterpret, .add, .sub, .gep, .phi => {
                        const next = Place.of(f, @intCast(i), true);
                        if (next.from == origin and
                            (from.op != .call_indirect or (next.known and next.at < ssa.smallest_page)))
                        {
                            continue;
                        }
                    },
                    .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => continue,
                    .call => if (callBorrows(f, callees, i, use.value)) continue,
                    .call_indirect => if (use.kind == .argument and !f.unwinds(i)) {
                        if (derived.library(module, f, i)) |kind| {
                            assert(use.index >= x.lhs);
                            const arg_idx = use.index - x.lhs;
                            const dst_unused = x.ty == .void or !hasUse(f, @intCast(i), used);
                            const safe_arg = (arg_idx == 0 and (kind.isReadOnly() or dst_unused)) or
                                (arg_idx == 1 and kind.readsSrc());
                            if (safe_arg) continue;
                        }
                    },
                    else => {},
                }
                if (is_param) params.* &= ~(@as(u32, 1) << @intCast(from.aux));
                if (locals) |bits| if (is_local) bits.clear(origin);
            }
        }
    }

    /// Whether the address belongs to a private object that nobody outside this function has while no call borrows it.
    pub fn alone(p: *const Private, f: *const ssa.Function, access: Access) bool {
        const id = access.origin.from;
        if (id >= f.insts.len) return false;
        const from = f.insts.get(id);
        if (id < p.locals.bit_len and p.locals.get(id)) {
            return from.op != .call_indirect or access.base == .heap;
        }
        return from.op == .param and
            from.aux < ssa.MAX_PARAMS and
            p.params & (@as(u32, 1) << @intCast(from.aux)) != 0;
    }

    /// Whether call `i` forgets address `v` when it returns, at every argument slot where `v` is passed.
    pub fn callBorrows(f: *const ssa.Function, callees: ssa.CalleeFacts, i: usize, v: Id) bool {
        for (f.callArgsOf(i), 0..) |arg, k| {
            if (arg == v and !ssa.Attributes.takes(callees, .lent, f, i, k)) return false;
        }
        return true;
    }

    /// Whether two origin ValueIds denote the same root object (accounting for duplicate `.param` instructions).
    pub fn sameRoot(f: *const ssa.Function, a: Id, b: Id) bool {
        if (a == b) return true;
        const ops = f.insts.items(.op);
        return ops[a] == .param and ops[b] == .param and f.insts.items(.aux)[a] == f.insts.items(.aux)[b];
    }

    /// Whether call `i` (direct `.call` or C-library `.call_indirect`) may write through
    /// an address derived from `access.origin.from`.
    pub fn clobberedByCall(
        f: *const ssa.Function,
        callees: ssa.CalleeFacts,
        module: ?*const ssa.Module,
        i: Id,
        access: Access,
    ) bool {
        const op = f.insts.items(.op)[i];
        if (op == .call_indirect) {
            const kind = derived.library(module, f, i) orelse return false;
            if (!kind.writesDst()) return false;
            const args = f.callArgsOf(i);
            return args.len != 0 and sameRoot(f, Place.of(f, args[0], true).from, access.origin.from);
        }
        assert(op == .call);
        for (f.callArgsOf(i), 0..) |arg, k| {
            if (sameRoot(f, Place.of(f, arg, true).from, access.origin.from) and
                !ssa.Attributes.takes(callees, .unwritten, f, i, k))
            {
                return true;
            }
        }
        return false;
    }
};

const Key = struct { block: Id, slot: Id, word: u32 };
const Word = struct {
    exit: [8]Id = @splat(NONE),
    cursor: [8]Id = @splat(NONE),
};
const Visit = struct { block: Id, seen: u64 = 0 };

a: Allocator,
f: *ssa.Function,
tracked: Bits,
words: std.AutoHashMapUnmanaged(Key, Word) = .empty,
visits: []Visit,
live: Bits,
fuel: usize,
epoch: u64 = 0,

/// Caller proved direct, disjoint accesses and representable byte intervals.
pub fn init(a: Allocator, f: *ssa.Function, tracked: Bits) !Memory {
    const visits = try a.alloc(Visit, f.blocks.items.len);
    errdefer a.free(visits);
    @memset(visits, .{ .block = undefined });
    var m: Memory = .{
        .a = a,
        .f = f,
        .tracked = tracked,
        .visits = visits,
        .live = try Bits.init(a, f.insts.len),
        .fuel = 32 * (f.insts.len + f.block_preds.items.len),
    };
    errdefer m.live.deinit(a);
    errdefer m.words.deinit(a);
    if (f.block_preds.items.len != 0) {
        for (f.blocks.items, 0..) |blk, block| {
            for (blk.inst_start..blk.inst_end) |i| {
                if (!f.insts.items(.op)[i].isStore() or !tracked.get(f.insts.items(.lhs)[i])) continue;
                try m.record(@intCast(i), @intCast(block), true);
            }
        }
    }
    return m;
}

pub fn deinit(m: *Memory) void {
    m.words.deinit(m.a);
    m.live.deinit(m.a);
    m.a.free(m.visits);
}

pub fn record(m: *Memory, i: Id, block: Id, comptime exit: bool) !void {
    const inst = m.f.insts.get(i);
    var off = inst.aux;
    const end = off + inst.op.accessWidth();
    while (off < end) {
        const entry = try m.words.getOrPut(m.a, .{ .block = block, .slot = inst.lhs, .word = off >> 3 });
        const word = entry.value_ptr;
        if (!entry.found_existing) word.* = .{};
        const start = off & 7;
        const count = @min(8 - start, end - off);
        const versions = if (exit) &word.exit else &word.cursor;
        @memset(versions[start..][0..count], i);
        off += count;
    }
}

pub fn read(m: *Memory, inst: ssa.Inst, block: Id) [16]Id {
    var writers: [16]Id = @splat(NONE);
    const width = inst.op.accessWidth();
    var k: u32 = 0;
    while (k < width) {
        const off = inst.rhs + k;
        const lane = off & 7;
        const count = @min(width - k, 8 - lane);
        const key: Key = .{ .block = block, .slot = inst.lhs, .word = off >> 3 };
        const part = writers[k..][0..count];
        if (m.words.getPtr(key)) |w| @memcpy(part, w.cursor[lane..][0..count]);
        if (m.f.block_preds.items.len != 0) {
            for (part, lane..) |*id, byte| {
                if (id.* == NONE) id.* = m.incoming(key, byte);
            }
        } else if (m.f.insts.items(.op)[inst.lhs] == .stack_alloc) {
            for (part) |*id| {
                if (id.* == NONE) id.* = UNWRITTEN;
            }
        }
        k += count;
    }
    return writers;
}

// Follow only transparent predecessors. A common reaching definition lies
// on every path from entry to the load, so its operand dominates the use.
// A cycle contributes only definitions reached from outside or on a backedge.
fn incoming(m: *Memory, key: Key, lane: usize) Id {
    m.epoch += 1;
    m.visits[0].block = key.block;
    m.visits[key.block].seen = m.epoch;
    var count: usize = 1;
    var writer: Id = NONE;
    var saw_entry = false;
    var conflict = false;
    while (count != 0) {
        count -= 1;
        const block = m.visits[count].block;
        const preds = m.f.predsOf(block);
        if (block == 0 or preds.len == 0) saw_entry = true;
        if (m.fuel <= preds.len) {
            // An incomplete walk cannot prove a dead store anywhere.
            m.fuel = 0;
            return NONE;
        }
        m.fuel -= preds.len + 1;
        for (preds) |p| {
            if (m.words.getPtr(.{ .block = p, .slot = key.slot, .word = key.word })) |w| {
                const id = w.exit[lane];
                if (id != NONE) {
                    if (writer == NONE) writer = id;
                    if (id != writer) {
                        m.live.set(id);
                        conflict = true;
                    }
                    continue;
                }
            }
            if (m.visits[p].seen == m.epoch) continue;
            m.visits[p].seen = m.epoch;
            m.visits[count].block = p;
            count += 1;
        }
    }
    if (!conflict and !saw_entry) return writer;
    if (!conflict and writer == NONE and saw_entry and m.f.insts.items(.op)[key.slot] == .stack_alloc) return UNWRITTEN;
    if (writer != NONE) m.live.set(writer);
    return NONE;
}

pub fn retain(m: *Memory, writers: [16]Id) void {
    for (writers) |id| {
        if (id != NONE and id != UNWRITTEN) {
            m.live.set(id);
        }
    }
}

pub fn discard(m: *Memory) bool {
    if (m.fuel == 0) return false;
    return sweep(m.f, m.tracked, m.live);
}

pub fn sweep(f: *ssa.Function, tracked: Bits, live: ?Bits) bool {
    var changed = false;
    for (f.insts.items(.op), f.insts.items(.lhs), 0..) |op, ptr, i| {
        if (!op.isStore() or !tracked.get(ptr)) continue;
        // An exclusive argument is still visible to the caller on exit.
        if (f.insts.items(.op)[ptr] != .stack_alloc) continue;
        if (live) |bits| if (bits.get(i)) continue;
        f.insts.set(i, .{ .op = .nop, .ty = .void });
        changed = true;
    }
    return changed;
}

/// At a loop header the entry version survives only if no backedge can
/// reach it with a new definition. Union all store ranges, including
/// conditional writes. Opaque effects or a full window lose the proof.
pub const LoopWrites = struct {
    pub const max_defs = 32;
    pub const max_calls = 16;

    defs: [max_defs]Access = undefined,
    len: usize = 0,
    calls: [max_calls]Id = undefined,
    call_len: usize = 0,
    opaque_writes: bool = false,
    barrier: bool = false,

    pub fn isReadOnly(writes: *const LoopWrites) bool {
        return writes.len == 0 and writes.call_len == 0 and !writes.opaque_writes and !writes.barrier;
    }

    pub fn collect(
        f: *const ssa.Function,
        members: []const u32,
        callees: ssa.CalleeFacts,
        module: ?*const ssa.Module,
    ) ?LoopWrites {
        var writes = LoopWrites{};
        const ops = f.insts.items(.op);
        const auxs = f.insts.items(.aux);
        for (members) |b| {
            const blk = f.blocks.items[b];
            for (blk.inst_start + 1..blk.inst_end - 1) |i| {
                const op = ops[i];
                if (op == .memchr) continue;
                if (op == .call and ssa.Attributes.movable(callees, f, i)) continue;
                if (!op.isSideEffecting()) continue;
                if (op == .call) {
                    const target = auxs[i];
                    if (target < callees.len and (callees[target].readonly or callees[target].noreturn_)) continue;
                    if (Access.ofCall(f, i, callees, module)) |addr| {
                        writes.addDef(f, addr);
                    } else {
                        writes.opaque_writes = true;
                        if (writes.call_len < max_calls) {
                            writes.calls[writes.call_len] = @intCast(i);
                            writes.call_len += 1;
                        } else {
                            writes.barrier = true;
                        }
                    }
                    continue;
                }
                if (op == .call_indirect) {
                    if (isReadOnlyLibrary(module, f, i)) continue;
                    if (Access.ofCall(f, i, callees, module)) |addr| {
                        writes.addDef(f, addr);
                    } else {
                        // Private objects never escape to unknown indirect calls, so they survive opaque indirect
                        // calls.
                        writes.opaque_writes = true;
                    }
                    continue;
                }
                if (!op.isStore()) return null;
                const store = f.insts.get(i);
                writes.addDef(f, Access.init(f, store.lhs, store.aux, op.accessWidth()));
            }
        }
        return writes;
    }

    fn addDef(writes: *LoopWrites, f: *const ssa.Function, addr: Access) void {
        if (writes.barrier) return;
        for (writes.defs[0..writes.len]) |*old| {
            if (old.covers(addr, f)) return;
            if (addr.covers(old.*, f)) {
                old.* = addr;
                return;
            }
        }
        if (writes.len == writes.defs.len) {
            writes.opaque_writes = true;
            writes.barrier = true;
            return;
        }
        writes.defs[writes.len] = addr;
        writes.len += 1;
    }

    pub fn unchanged(
        writes: *const LoopWrites,
        f: *const ssa.Function,
        callees: ssa.CalleeFacts,
        private: *const Private,
        load: ssa.Inst,
    ) bool {
        if (writes.isReadOnly()) return true;
        if (writes.barrier) return false;
        const addr = Access.init(f, load.lhs, load.rhs, load.op.accessWidth());
        const is_alone = private.alone(f, addr);
        if (writes.opaque_writes) {
            if (!is_alone) return false;
            for (writes.calls[0..writes.call_len]) |call| {
                if (Private.clobberedByCall(f, callees, null, call, addr)) return false;
            }
        }
        for (writes.defs[0..writes.len]) |def| {
            if (!Private.sameRoot(f, def.origin.from, addr.origin.from) and
                (is_alone or private.alone(f, def))) continue;
            if (def.overlapsExact(addr, f)) return false;
        }
        return true;
    }
};

test "Place.of resolves chained single-root pointer phis and rejects mixed-base phis" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "phi_place", &.{ .ptr, .ptr, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    const p = try b.param(0);
    const q = try b.param(1);
    const n = try b.param(2);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const eight = try b.constU64(8);
    const p_borrow = try b.know(p, .{});
    b.insts.items(.rhs)[p_borrow] = @bitCast(ssa.Borrow{ .input = 0, .exclusive = true, .alignment = 8 });
    b.insts.items(.aux)[p_borrow] = 1;
    const q_borrow = try b.know(q, .{});
    b.insts.items(.rhs)[q_borrow] = @bitCast(ssa.Borrow{ .input = 1, .frozen = true, .alignment = 8, .bytes = 8 });
    b.insts.items(.aux)[q_borrow] = 1;
    try b.writeVar(0, entry, zero);
    try b.writeVar(1, entry, p_borrow);
    try b.writeVar(2, entry, try b.add(p_borrow, eight));
    try b.writeVar(3, entry, p_borrow);
    try b.jump(header);

    b.switchToBlock(header);
    const i = try b.readVar(0, header);
    const gap = try b.readVar(1, header);
    const right = try b.readVar(2, header);
    const mixed = try b.readVar(3, header);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);

    b.switchToBlock(body);
    try b.writeVar(0, body, try b.add(i, one));
    try b.writeVar(1, body, right);
    try b.writeVar(2, body, try b.add(right, eight));
    try b.writeVar(3, body, q_borrow);
    try b.jump(header);

    b.switchToBlock(exit);
    try b.ret(try b.add(try b.load64(gap, 0), try b.load64(mixed, 0)));
    for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
    var f = try b.finish();
    defer f.deinit(a);
    try ssa.validateFunc(a, &f, null);

    // Look up final post-finish IDs (SsaBuilder.finish inserts block markers and renumbers instructions).
    const ops = f.insts.items(.op);
    const entry_blk = f.blocks.items[entry];
    var borrows: [2]Id = undefined;
    var bn: usize = 0;
    for (entry_blk.inst_start..entry_blk.inst_end) |k| {
        if (ops[k] == .copy and ssa.Borrow.decode(f.insts.get(k)) != null) {
            borrows[bn] = @intCast(k);
            bn += 1;
        }
    }
    try t.expectEqual(@as(usize, 2), bn);
    const f_p_borrow = borrows[0];
    const f_q_borrow = borrows[1];

    const exit_blk = f.blocks.items[exit];
    var load_ptrs: [2]Id = undefined;
    var ln: usize = 0;
    for (exit_blk.inst_start..exit_blk.inst_end) |k| {
        if (ops[k] == .load64) {
            load_ptrs[ln] = f.insts.items(.lhs)[k];
            ln += 1;
        }
    }
    try t.expectEqual(@as(usize, 2), ln);
    const f_gap = load_ptrs[0];
    const f_mixed = load_ptrs[1];

    // Chained phis (`gap` <- `right` <- `p_borrow`) resolve to `p_borrow` with `known == false`
    // and separate cleanly from same-scope `q_borrow`.
    const gap_place = Place.of(&f, f_gap, false);
    try t.expectEqual(f_p_borrow, gap_place.from);
    try t.expect(!gap_place.known);
    const gap_acc = Access.init(&f, f_gap, 0, 8);
    const q_acc = Access.init(&f, f_q_borrow, 0, 8);
    try t.expect(!gap_acc.overlaps(q_acc, &f));

    // Mixed-base phi (`p_borrow` vs `q_borrow`) stays unresolved and conservatively overlaps.
    const mixed_place = Place.of(&f, f_mixed, false);
    try t.expectEqual(f_mixed, mixed_place.from);
    const mixed_acc = Access.init(&f, f_mixed, 0, 8);
    try t.expect(mixed_acc.overlaps(q_acc, &f));
}

test "Place.of recognizes scaled integer counter offsets and enclosing borrow scopes" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "scaled_counter_place", &.{ .ptr, .ptr, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    const p = try b.param(0);
    const q = try b.param(1);
    const n = try b.param(2);
    const zero = try b.constU64(0);
    const three = try b.constU64(3);
    const eight = try b.constU64(8);
    const p_borrow = try b.know(p, .{});
    b.insts.items(.rhs)[p_borrow] = @bitCast(ssa.Borrow{ .input = 0, .exclusive = true, .alignment = 8 });
    b.insts.items(.aux)[p_borrow] = 1;
    // Nested reborrow (e.g. slice::as_mut_ptr) inside scope 1.
    const p_inner = try b.know(p_borrow, .{});
    b.insts.items(.rhs)[p_inner] = @bitCast(ssa.Borrow{ .input = 0, .exclusive = true, .alignment = 8 });
    b.insts.items(.aux)[p_inner] = 2;
    // Reborrow hidden behind reinterpret + arithmetic must NOT inherit scope 1 separation.
    const reint_addr = try b.reinterpret(try b.add(try b.reinterpret(p_borrow, .u64), eight), .ptr);
    const p_reint_inner = try b.know(reint_addr, .{});
    b.insts.items(.rhs)[p_reint_inner] = @bitCast(ssa.Borrow{ .input = 0, .exclusive = true, .alignment = 8 });
    b.insts.items(.aux)[p_reint_inner] = 3;
    const q_borrow = try b.know(q, .{});
    b.insts.items(.rhs)[q_borrow] = @bitCast(ssa.Borrow{ .input = 1, .frozen = true, .alignment = 8, .bytes = 8 });
    b.insts.items(.aux)[q_borrow] = 1;
    try b.writeVar(0, entry, zero);
    try b.writeVar(1, entry, zero);
    try b.jump(header);

    b.switchToBlock(header);
    const count = try b.readVar(0, header);
    const acc = try b.readVar(1, header);
    try b.branch(try b.cmp(.cmp_ult, count, n), body, exit);

    b.switchToBlock(body);
    const step_bit = try b.cmp(.cmp_ult, count, n);
    const next_count = try b.add(count, step_bit);
    const good_addr = try b.add(p_inner, try b.shl(next_count, three));
    const bad_addr = try b.add(p_inner, try b.shl(try b.add(n, count), three));
    const v0 = try b.load64(good_addr, 0);
    const v1 = try b.load64(bad_addr, 0);
    const v2 = try b.load64(p_reint_inner, 0);
    try b.writeVar(0, body, next_count);
    try b.writeVar(1, body, try b.add(acc, try b.add(try b.add(v0, v1), v2)));
    try b.jump(header);

    b.switchToBlock(exit);
    try b.ret(acc);
    for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
    var f = try b.finish();
    defer f.deinit(a);
    try ssa.validateFunc(a, &f, null);

    const ops = f.insts.items(.op);
    const entry_blk = f.blocks.items[entry];
    var borrows: [4]Id = undefined;
    var bn: usize = 0;
    for (entry_blk.inst_start..entry_blk.inst_end) |k| {
        if (ops[k] == .copy and ssa.Borrow.decode(f.insts.get(k)) != null) {
            borrows[bn] = @intCast(k);
            bn += 1;
        }
    }
    try t.expectEqual(@as(usize, 4), bn);
    const f_p_inner = borrows[1];
    const f_p_reint_inner = borrows[2];
    const f_q_borrow = borrows[3];

    const body_blk = f.blocks.items[body];
    var loads: [3]Id = undefined;
    var ln: usize = 0;
    for (body_blk.inst_start..body_blk.inst_end) |k| {
        if (ops[k] == .load64) {
            loads[ln] = f.insts.items(.lhs)[k];
            ln += 1;
        }
    }
    try t.expectEqual(@as(usize, 3), ln);

    // Pure integer counter `count + cmp` shifted by 3 resolves to `p_inner`, and enclosing scope 1
    // separates `p_inner` (child of `p_borrow`) from `q_borrow`.
    const good_acc = Access.init(&f, loads[0], 0, 8);
    const q_acc = Access.init(&f, f_q_borrow, 0, 8);
    try t.expectEqual(f_p_inner, good_acc.root);
    try t.expect(!good_acc.overlaps(q_acc, &f));

    // Parameter-derived offset `(n + count) << 3` conservatively stays unresolved because `n` may carry an address.
    const bad_acc = Access.init(&f, loads[1], 0, 8);
    try t.expect(bad_acc.overlaps(q_acc, &f));

    // Inner borrow separated from `p_borrow` by `reinterpret -> add(8) -> reinterpret` must NOT inherit scope 1.
    const reint_acc = Access.init(&f, f_p_reint_inner, 0, 8);
    try t.expect(reint_acc.overlaps(q_acc, &f));
}

test "Private keeps single-root pointer-phi stack slots private and rejects mixed-root phis" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]bool{ false, true }) |mixed| {
        var b = try ssa.SsaBuilder.init(a, "phi_private", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        try b.declareVar(0, .u64);
        try b.declareVar(1, .ptr);

        b.switchToBlock(entry);
        const ext = try b.param(0);
        const n = try b.param(1);
        const slot = try b.stackAlloc(64, 8);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, slot);
        try b.jump(head);

        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const p = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);

        b.switchToBlock(body);
        try b.sealBlock(body);
        try b.store32(p, i, 0);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.writeVar(1, body, if (mixed) ext else try b.add(p, try b.constU64(4)));
        try b.jump(head);
        try b.sealBlock(head);

        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(try b.load32(slot, 0));

        var f = try b.finish();
        defer f.deinit(a);
        try ssa.validateFunc(a, &f, null);

        var priv = try Private.init(a, &f, &.{}, null);
        defer priv.locals.deinit(a);
        const slot_id: Id = @intCast(mem.findScalar(ssa.Op, f.insts.items(.op), .stack_alloc).?);
        try t.expectEqual(!mixed, priv.alone(&f, Access.init(&f, slot_id, 0, 4)));
    }
}

test "zeroExtended tracks copy, select, bitwise ops, depth bound, and rejects non-zero-extended arms" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "zero_ext", &.{ .ptr, .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const p = try b.param(0);
    const x = try b.param(1);
    const cond = try b.param(2);

    const l8 = try b.load8(p, 0);
    const l16 = try b.load16(p, 2);
    const l32 = try b.load32(p, 4);
    const c_ff = try b.constU64(0xff);
    const c_100 = try b.constU64(0x100);

    // Positive cases for width=4, width=2, width=1.
    const sel_ok32 = try b.select(.u64, cond, l32, l16);
    const sel_copy = try b.know(sel_ok32, .{});
    const and_ok16 = try b.bitAnd(x, l16);
    const or_ok8 = try b.bitOr(l8, c_ff);
    const xor_ok32 = try b.bitXor(sel_copy, and_ok16);
    // Depth-5 shared DAG chain: copy -> copy -> select -> bit_or -> bit_xor -> load8.
    const d1 = try b.bitXor(l8, c_ff);
    const d2 = try b.bitOr(d1, l8);
    const d3 = try b.select(.u64, cond, d2, l8);
    const d4 = try b.know(d3, .{});
    const d5 = try b.know(d4, .{});

    // Negative cases: one unproved arm or too-wide operand.
    const sel_bad = try b.select(.u64, cond, l32, x);
    const or_bad8 = try b.bitOr(l8, c_100);
    const xor_bad8 = try b.bitXor(l8, l16);
    const and_bad = try b.bitAnd(x, cond);

    // Anchor all values in the return sum so they stay live in the finished IR.
    var acc = try b.add(sel_copy, and_ok16);
    acc = try b.add(acc, or_ok8);
    acc = try b.add(acc, xor_ok32);
    acc = try b.add(acc, d4);
    acc = try b.add(acc, d5);
    acc = try b.add(acc, sel_bad);
    acc = try b.add(acc, or_bad8);
    acc = try b.add(acc, xor_bad8);
    acc = try b.add(acc, and_bad);
    try b.ret(acc);

    var f = try b.finish();
    defer f.deinit(a);
    try ssa.validateFunc(a, &f, null);

    // Collect post-finish IDs by matching the emitted ops in order.
    var sel_ids: [3]Id = undefined;
    var sel_n: usize = 0;
    var copy_ids: [3]Id = undefined;
    var copy_n: usize = 0;
    var and_ids: [2]Id = undefined;
    var and_n: usize = 0;
    var or_ids: [3]Id = undefined;
    var or_n: usize = 0;
    var xor_ids: [3]Id = undefined;
    var xor_n: usize = 0;
    for (f.insts.items(.op), 0..) |op, i| {
        const id: Id = @intCast(i);
        switch (op) {
            .select => {
                sel_ids[sel_n] = id;
                sel_n += 1;
            },
            .copy => {
                copy_ids[copy_n] = id;
                copy_n += 1;
            },
            .bit_and => {
                and_ids[and_n] = id;
                and_n += 1;
            },
            .bit_or => {
                or_ids[or_n] = id;
                or_n += 1;
            },
            .bit_xor => {
                xor_ids[xor_n] = id;
                xor_n += 1;
            },
            else => {},
        }
    }
    try t.expectEqual(@as(usize, 3), sel_n);
    try t.expectEqual(@as(usize, 3), copy_n);
    try t.expectEqual(@as(usize, 2), and_n);
    try t.expectEqual(@as(usize, 3), or_n);
    try t.expectEqual(@as(usize, 3), xor_n);

    // sel_ok32 = select(l32, l16): zero-extended to 4 bytes, not 2 bytes.
    try t.expect(zeroExtended(&f, sel_ids[0], 4));
    try t.expect(!zeroExtended(&f, sel_ids[0], 2));
    // sel_copy = copy(sel_ok32)
    try t.expect(zeroExtended(&f, copy_ids[0], 4));
    try t.expect(!zeroExtended(&f, copy_ids[0], 2));
    // and_ok16 = bit_and(x, l16): zero-extended to 2 and 4 bytes, not 1 byte.
    try t.expect(zeroExtended(&f, and_ids[0], 2));
    try t.expect(zeroExtended(&f, and_ids[0], 4));
    try t.expect(!zeroExtended(&f, and_ids[0], 1));
    // or_ok8 = bit_or(l8, 0xff): zero-extended to 1, 2, 4 bytes.
    try t.expect(zeroExtended(&f, or_ids[0], 1));
    try t.expect(zeroExtended(&f, or_ids[0], 2));
    // xor_ok32 = bit_xor(sel_copy, and_ok16): zero-extended to 4 bytes, not 2.
    try t.expect(zeroExtended(&f, xor_ids[0], 4));
    try t.expect(!zeroExtended(&f, xor_ids[0], 2));
    // Depth-5+ shared select/copy DAG succeeds via bounded deduplicated worklist.
    try t.expect(zeroExtended(&f, copy_ids[1], 1));
    try t.expect(zeroExtended(&f, copy_ids[2], 1));
    // Negative controls.
    try t.expect(!zeroExtended(&f, sel_ids[2], 4));
    try t.expect(!zeroExtended(&f, or_ids[2], 1));
    try t.expect(zeroExtended(&f, or_ids[2], 2));
    try t.expect(!zeroExtended(&f, xor_ids[2], 1));
    try t.expect(zeroExtended(&f, xor_ids[2], 2));
    try t.expect(!zeroExtended(&f, and_ids[1], 4));
    // Out-of-bounds and NONE value IDs return false cleanly.
    try t.expect(!zeroExtended(&f, NONE, 4));
    try t.expect(!zeroExtended(&f, @intCast(f.insts.len), 1));
}

test "zeroExtended recognizes comparisons and ror32" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "zero_ext_cmp_ror", &.{ .u64, .f64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const cmp_int = try b.cmp(.cmp_ult, x, try b.constU64(9));
    const cmp_flt = try b.cmp(.fcmp_lt, y, y);
    const r32 = try b.binop(.ror32, .u64, x, try b.constU64(7));
    try b.ret(try b.add(
        r32,
        try b.select(
            .u64,
            cmp_int,
            try b.constU64(1),
            try b.select(.u64, cmp_flt, try b.constU64(2), try b.constU64(3)),
        ),
    ));
    var f = try b.finish();
    defer f.deinit(a);
    try ssa.validateFunc(a, &f, null);

    const ops = f.insts.items(.op);
    const cmp_id: Id = @intCast(mem.findScalar(ssa.Op, ops, .cmp_ult).?);
    const fcmp_id: Id = @intCast(mem.findScalar(ssa.Op, ops, .fcmp_lt).?);
    const ror_id: Id = @intCast(mem.findScalar(ssa.Op, ops, .ror32).?);
    for ([_]u32{ 1, 2, 4 }) |w| {
        try t.expect(zeroExtended(&f, cmp_id, w));
        try t.expect(zeroExtended(&f, fcmp_id, w));
    }
    try t.expect(zeroExtended(&f, ror_id, 4));
    try t.expect(!zeroExtended(&f, ror_id, 2));
    try t.expect(!zeroExtended(&f, ror_id, 1));

    // Worklist budget exhaustion (> max_zero_ext_nodes) refuses cleanly.
    var b2 = try ssa.SsaBuilder.init(a, "zero_ext_limit", &.{.ptr}, .u64);
    defer b2.deinit();
    b2.switchToBlock(try b2.createBlock());
    const p2 = try b2.param(0);
    var cur = try b2.load8(p2, 0);
    for (0..max_zero_ext_nodes) |_| cur = try b2.know(cur, .{});
    try b2.ret(cur);
    var f2 = try b2.finish();
    defer f2.deinit(a);
    try ssa.validateFunc(a, &f2, null);
    const ret_val = f2.insts.items(.lhs)[f2.insts.len - 1];
    try t.expect(!zeroExtended(&f2, ret_val, 1));
}

test "Access.ofCall, Private, and LoopWrites track C-library call_indirect ranges and non-escape" {
    const t = std.testing;
    const a = t.allocator;

    // 1. Private escape tracking for memcpy/memmove/memset/memcmp/bcmp/strlen and negative escape controls.
    const EscCase = enum {
        memcpy_src,
        memcpy_dst_void,
        memcpy_dst_unused_ptr,
        memcpy_dst_ret_stored,
        memcpy_dst_ret_loaded,
        memmove_both_same,
        memset_dst_void,
        memset_val_ptr,
        memcpy_len_ptr,
        memcmp_args,
        bcmp_args,
        strlen_arg,
        unknown_extern,
    };
    for (std.enums.values(EscCase)) |case| {
        errdefer std.debug.print("esc case {t}\n", .{case});
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const sym_name: []const u8 = switch (case) {
            .memcpy_src,
            .memcpy_dst_void,
            .memcpy_dst_unused_ptr,
            .memcpy_dst_ret_stored,
            .memcpy_dst_ret_loaded,
            .memcpy_len_ptr,
            => "memcpy",
            .memmove_both_same => "memmove",
            .memset_dst_void, .memset_val_ptr => "memset",
            .memcmp_args => "memcmp",
            .bcmp_args => "bcmp",
            .strlen_arg => "strlen",
            .unknown_extern => "custom_copy",
        };
        const sym = try m.internExternSym(a, sym_name);
        var b = try ssa.SsaBuilder.init(a, "priv_lib", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const ext = try b.param(0);
        const n = try b.param(1);
        const slot = try b.stackAlloc(32, 8);
        const callee = try b.externAddr(sym);
        const eight = try b.constU64(8);
        var out_val = n;
        switch (case) {
            .memcpy_src => _ = try b.callIndirect(callee, .void, &.{ ext, slot, eight }),
            .memcpy_dst_void => _ = try b.callIndirect(callee, .void, &.{ slot, ext, eight }),
            .memcpy_dst_unused_ptr => _ = try b.callIndirect(callee, .ptr, &.{ slot, ext, eight }),
            .memcpy_dst_ret_stored => {
                const r = try b.callIndirect(callee, .ptr, &.{ slot, ext, eight });
                try b.store64(ext, r, 0);
            },
            .memcpy_dst_ret_loaded => {
                const r = try b.callIndirect(callee, .ptr, &.{ slot, ext, eight });
                out_val = try b.load64(r, 0);
            },
            .memmove_both_same => _ = try b.callIndirect(
                callee,
                .void,
                &.{ try b.add(slot, eight), slot, eight },
            ),
            .memset_dst_void => _ = try b.callIndirect(callee, .void, &.{ slot, try b.constU64(0), eight }),
            .memset_val_ptr => _ = try b.callIndirect(callee, .void, &.{ ext, slot, eight }),
            .memcpy_len_ptr => _ = try b.callIndirect(callee, .void, &.{ ext, ext, slot }),
            .memcmp_args, .bcmp_args => out_val = try b.callIndirect(callee, .u64, &.{ slot, ext, eight }),
            .strlen_arg => out_val = try b.callIndirect(callee, .u64, &.{slot}),
            .unknown_extern => _ = try b.callIndirect(callee, .void, &.{ ext, slot, eight }),
        }
        try b.ret(out_val);
        var f = try b.finish();
        defer f.deinit(a);
        try ssa.validateFunc(a, &f, null);

        var priv = try Private.init(a, &f, &.{}, &m);
        defer priv.locals.deinit(a);
        const slot_id: Id = @intCast(mem.findScalar(ssa.Op, f.insts.items(.op), .stack_alloc).?);
        const expect_private = switch (case) {
            .memcpy_src,
            .memcpy_dst_void,
            .memcpy_dst_unused_ptr,
            .memmove_both_same,
            .memset_dst_void,
            .memcmp_args,
            .bcmp_args,
            .strlen_arg,
            => true,
            .memcpy_dst_ret_stored,
            .memcpy_dst_ret_loaded,
            .memset_val_ptr,
            .memcpy_len_ptr,
            .unknown_extern,
            => false,
        };
        try t.expectEqual(expect_private, priv.alone(&f, Access.init(&f, slot_id, 0, 8)));

        // Verify `Access.ofCall` and `isReadOnlyLibrary` on the call_indirect instruction.
        const ci: usize = mem.findScalar(ssa.Op, f.insts.items(.op), .call_indirect).?;
        const want_ro = case == .memcmp_args or case == .bcmp_args or case == .strlen_arg;
        try t.expectEqual(want_ro, isReadOnlyLibrary(&m, &f, ci));
        const written = Access.ofCall(&f, ci, &.{}, &m);
        if (want_ro or case == .unknown_extern) {
            try t.expectEqual(@as(?Access, null), written);
        } else {
            try t.expect(written != null);
            if (case == .memcpy_dst_void or case == .memset_dst_void) {
                try t.expectEqual(@as(u32, 8), written.?.width);
                try t.expect(!written.?.overlapsExact(Access.init(&f, slot_id, 8, 8), &f));
                try t.expect(written.?.overlapsExact(Access.init(&f, slot_id, 0, 8), &f));
            }
        }
    }

    // 2. LoopWrites.collect recognizes read-only library calls and tracks write ranges of memcpy.
    for ([_]enum { ro_memcmp, ro_strlen, ro_zero_memcpy, wr_const_disjoint, wr_const_overlap, wr_dyn }{
        .ro_memcmp,
        .ro_strlen,
        .ro_zero_memcpy,
        .wr_const_disjoint,
        .wr_const_overlap,
        .wr_dyn,
    }) |case| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const sym_name: []const u8 = switch (case) {
            .ro_memcmp => "memcmp",
            .ro_strlen => "strlen",
            else => "memcpy",
        };
        const sym = try m.internExternSym(a, sym_name);
        var b = try ssa.SsaBuilder.init(a, "lw_lib", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        const ext = try b.param(0);
        const n = try b.param(1);
        const slot = try b.stackAlloc(32, 8);
        const callee = try b.externAddr(sym);
        switch (case) {
            .ro_memcmp => _ = try b.callIndirect(callee, .u64, &.{ slot, ext, n }),
            .ro_strlen => _ = try b.callIndirect(callee, .u64, &.{slot}),
            .ro_zero_memcpy => _ = try b.callIndirect(callee, .void, &.{ slot, ext, try b.constU64(0) }),
            .wr_const_disjoint => _ = try b.callIndirect(callee, .void, &.{ slot, ext, try b.constU64(8) }),
            .wr_const_overlap => _ = try b.callIndirect(callee, .void, &.{ slot, ext, try b.constU64(24) }),
            .wr_dyn => _ = try b.callIndirect(callee, .void, &.{ slot, ext, n }),
        }
        const loaded = try b.load64(slot, 16);
        try b.ret(loaded);
        var f = try b.finish();
        defer f.deinit(a);
        var priv = try Private.init(a, &f, &.{}, &m);
        defer priv.locals.deinit(a);
        const writes = LoopWrites.collect(&f, &.{0}, &.{}, &m).?;
        const load_idx = mem.findScalar(ssa.Op, f.insts.items(.op), .load64).?;
        const load_inst = f.insts.get(load_idx);
        const want_ro = case == .ro_memcmp or case == .ro_strlen or case == .ro_zero_memcpy;
        try t.expectEqual(want_ro, writes.isReadOnly());
        const want_unchanged = want_ro or case == .wr_const_disjoint;
        try t.expectEqual(want_unchanged, writes.unchanged(&f, &.{}, &priv, load_inst));
    }
}
