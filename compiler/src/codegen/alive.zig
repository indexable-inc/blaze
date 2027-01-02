//! Where each value is alive, exact to the half instruction and along the edges of the graph.
//!
//! An instruction has two moments. At the first it reads, at the second it writes. Two values can share a register if
//! they are never alive at the same moment, wherever their blocks stand. 32 instructions are the 64 bits of one word,
//! so the question is an `and`, and a value that lives long has one word for each 32 instructions.
//!
//! A phi is written before anything in its block runs, with all the others there, and reads at the very end of the
//! block before it. A parameter is written before the first instruction, with all the others.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa/mod.zig");
const Function = ssa.Function;
const NONE = ssa.NONE;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const mem = std.mem;
const heap = std.heap;

pub const Span = struct {
    /// The moments `64 * chunk` to `64 * chunk + 63`.
    chunk: u32,
    bits: u64,
};

/// The moment at which instruction `i` reads.
pub fn reads(i: u32) u32 {
    return 2 * i;
}

pub fn chunksOf(f: *const Function) usize {
    return f.insts.len / 32 + 1;
}

/// Whether the result may go where an operand dies. A call has moved its arguments away before it makes its result.
/// Other instructions may be several in the machine, of which an early one writes and a late one reads.
pub fn readsFirst(op: ssa.Op, comptime two_address: bool) bool {
    return switch (op) {
        .add,
        .sub,
        .mul,
        .bit_and,
        .bit_or,
        .bit_xor,
        .shl,
        .lsr,
        .asr,
        .ror,
        .ror32,
        .copy,
        .call,
        .call_indirect,
        => true,
        .fadd, .fsub, .fmul, .fdiv => two_address,
        else => false,
    };
}

/// A value that needs a place while it is alive.
fn placed(op: ssa.Op, ty: ssa.IrType) bool {
    return op.producesValue() and ty != .void and op != .stack_alloc and op != .argument_area;
}

const Use = struct { block: u32, end: u32, next: u32 };

pub const Alive = struct {
    /// Those of `v` are `spans[first[v]..first[v + 1]]`, in the order of the chunks. A phi that nothing reads has none.
    spans: []const Span,
    first: []const u32,
    count: []u32,
    /// The last one that was found, where there is one use the only one. For a phi input that is the phi.
    user: []u32,
    /// The highest number of an instruction that reads the value, or its own.
    last: []u32,
    /// The block of each instruction.
    home: []const u32,

    pub fn of(self: Alive, v: usize) []const Span {
        return self.spans[self.first[v]..self.first[v + 1]];
    }

    pub fn init(a: Allocator, f: *const Function) !Alive {
        return initWith(a, f, false, false);
    }

    pub fn initTwoAddress(a: Allocator, f: *const Function) !Alive {
        return initWith(a, f, true, false);
    }

    pub fn initNativeTwoAddress(a: Allocator, f: *const Function) !Alive {
        return initWith(a, f, true, true);
    }

    /// When `i` and `p = i - 1` form a same-block 64-bit unsigned add/sub overflow pair that native
    /// x86-64 instruction selection fuses into a single flag-producing `add`/`sub` (`selectOverflow`
    /// or `selectCarryChains`), returns the operand(s) read in hardware at `p` rather than `i` (both
    /// operands for commutative `add`, only `lhs` for non-commutative `sub`) so the sum/difference
    /// can coalesce with its dying input instead of forcing copies around the overflow check.
    fn fusedOverflowReadsAtPrev(f: *const Function, block_start: u32, i: u32) ?[2]u32 {
        if (i <= block_start + 1) return null;
        const p = i - 1;
        const ops = f.insts.items(.op);
        if (ops[p] != .add and ops[p] != .sub) return null;
        // Skip potential high limbs of a preceding multi-limb carry/borrow chain (`selectCarryChains`
        // may fold `p` into an earlier `.adds_adc`/`.subs_sbc`, leaving `i` unfolded).
        const scan_lo = if (p > block_start + 3) p - 3 else block_start + 1;
        for (scan_lo..p) |k| {
            switch (ops[k]) {
                .cmp_ult, .cmp_ule, .adds_c, .subs_b => return null,
                else => {},
            }
        }
        const g = ssa.overflow.unsignedAddSub(f, p, i) orelse return null;
        if (g.narrow32) return null;
        for ([_]u32{ g.a, g.b }) |v| {
            if (ops[v] == .stack_alloc or ops[v] == .argument_area) return null;
        }
        if (ops[g.a] == .const_u64 and ops[g.b] == .const_u64) return null;
        return if (g.is_sub) .{ g.a, NONE } else .{ g.a, g.b };
    }

    fn initWith(
        a: Allocator,
        f: *const Function,
        comptime two_address: bool,
        comptime fuse_overflow: bool,
    ) !Alive {
        const n = f.insts.len;
        const ops = f.insts.items(.op);
        const heads = try a.alloc(u32, n);
        @memset(heads, NONE);
        const count = try a.alloc(u32, n);
        @memset(count, 0);
        const user = try a.alloc(u32, n);
        @memset(user, NONE);
        const last = try a.alloc(u32, n);
        for (last, 0..) |*x, i| x.* = @intCast(i);
        var uses: ArrayListUnmanaged(Use) = .empty;
        const home = try a.alloc(u32, n);
        for (f.blocks.items, 0..) |block, b| {
            for (block.inst_start..block.inst_end) |i| {
                home[i] = @intCast(b);
                const fused_ovf: ?[2]u32 = if (fuse_overflow)
                    fusedOverflowReadsAtPrev(f, block.inst_start, @intCast(i))
                else
                    null;
                var inputs = f.operands(i);
                while (inputs.next()) |x| {
                    if (x.value < n) {
                        const from: u32 = x.block orelse @intCast(b);
                        const at: u32 = if (ops[i] == .phi) f.blocks.items[from].inst_end - 1 else @intCast(i);
                        const fused_at_prev = fused_ovf != null and
                            (x.value == fused_ovf.?[0] or x.value == fused_ovf.?[1]);
                        // What leaves a block reads until the edge is taken.
                        const end = if (fused_at_prev)
                            2 * (at - 1) + 1
                        else
                            2 * at + @as(u32, if (ops[i] != .phi and readsFirst(ops[i], two_address)) 1 else 2);
                        try uses.append(a, .{ .block = from, .end = end, .next = heads[x.value] });
                        heads[x.value] = @intCast(uses.items.len - 1);
                        count[x.value] +|= 1;
                        user[x.value] = @intCast(i);
                        last[x.value] = @max(last[x.value], at);
                    }
                }
            }
        }

        const first = try a.alloc(u32, n + 1);
        var walk: Walk = .{
            .f = f,
            .until = try a.alloc(u32, f.blocks.items.len),
            .into = try a.alloc(u32, f.blocks.items.len),
            .seen = try a.alloc(u32, f.blocks.items.len),
            .touched = try a.alloc(u32, f.blocks.items.len),
            .work = try a.alloc(u32, f.blocks.items.len),
        };
        @memset(walk.into, NONE);
        @memset(walk.seen, NONE);
        var spans: ArrayListUnmanaged(Span) = .empty;
        const loops_to_entry = f.predsOf(0).len != 0;
        for (ops, 0..) |op, i| {
            const v: u32 = @intCast(i);
            first[i] = @intCast(spans.items.len);
            if (!placed(op, f.insts.items(.ty)[i]) or (op == .phi and count[i] == 0)) continue;
            const block = f.blocks.items[home[i]];
            const start = switch (op) {
                .phi => 2 * block.inst_start,
                .param => 2 * f.blocks.items[0].inst_start,
                else => 2 * v + 1,
            };
            // The code before the first instruction makes a parameter, wherever its instruction stands, so it goes into
            // the first block like any other.
            const made = if (op != .param) home[i] else if (loops_to_entry) NONE else 0;
            try walk.value(a, &spans, first[i], v, made, start, uses.items, heads[i]);
        }
        first[n] = @intCast(spans.items.len);
        return .{ .spans = spans.items, .first = first, .count = count, .user = user, .last = last, .home = home };
    }
};

/// Backwards from the uses of one value to where it is made.
const Walk = struct {
    f: *const Function,
    until: []u32,
    into: []u32,
    seen: []u32,
    touched: []u32,
    work: []u32,
    len: usize = 0,
    open: usize = 0,

    fn touch(w: *Walk, v: u32, b: u32, end: u32) void {
        if (w.seen[b] != v) {
            w.seen[b] = v;
            w.until[b] = end;
            w.touched[w.len] = b;
            w.len += 1;
        } else w.until[b] = @max(w.until[b], end);
    }

    fn enters(w: *Walk, v: u32, b: u32, made: u32) void {
        if (b == made or w.into[b] == v) return;
        w.into[b] = v;
        w.work[w.open] = b;
        w.open += 1;
    }

    fn value(
        w: *Walk,
        a: Allocator,
        spans: *ArrayListUnmanaged(Span),
        first: u32,
        v: u32,
        made: u32,
        start: u32,
        uses: []const Use,
        head: u32,
    ) !void {
        const blocks = w.f.blocks.items;
        w.len = 0;
        w.open = 0;
        var at = head;
        while (at != NONE) : (at = uses[at].next) {
            w.touch(v, uses[at].block, uses[at].end);
            w.enters(v, uses[at].block, made);
        }
        while (w.open != 0) {
            w.open -= 1;
            for (w.f.predsOf(w.work[w.open])) |p| {
                w.touch(v, p, 2 * blocks[p].inst_end);
                w.enters(v, p, made);
            }
        }
        // It is written even if nothing reads it.
        if (w.len == 0) return add(a, spans, first, start, 2 * v + 2);
        mem.sort(u32, w.touched[0..w.len], blocks, before);
        for (w.touched[0..w.len]) |b| {
            const from = if (w.into[b] == v) 2 * blocks[b].inst_start else start;
            try add(a, spans, first, from, @max(w.until[b], from + 1));
        }
    }

    fn before(blocks: []const ssa.BlockInfo, x: u32, y: u32) bool {
        return blocks[x].inst_start < blocks[y].inst_start;
    }

    fn add(a: Allocator, spans: *ArrayListUnmanaged(Span), first: u32, start: u32, end: u32) !void {
        std.debug.assert(start < end);
        var at = start;
        while (at < end) {
            const chunk = at / 64;
            const stop = @min(end, 64 * (chunk + 1));
            const bits = (@as(u64, std.math.maxInt(u64)) >> @intCast(64 - (stop - at))) << @intCast(at % 64);
            at = stop;
            if (spans.items.len > first and spans.items[spans.items.len - 1].chunk == chunk) {
                spans.items[spans.items.len - 1].bits |= bits;
            } else try spans.append(a, .{ .chunk = chunk, .bits = bits });
        }
    }
};

/// Whether something in `x` and something in `y` are alive at once.
pub fn meet(x: []const Span, y: []const Span) bool {
    var i: usize = 0;
    var k: usize = 0;
    while (i < x.len and k < y.len) {
        if (x[i].chunk == y[k].chunk) {
            if (x[i].bits & y[k].bits != 0) return true;
            i += 1;
            k += 1;
        } else if (x[i].chunk < y[k].chunk) i += 1 else k += 1;
    }
    return false;
}

pub fn join(a: Allocator, x: []const Span, y: []const Span) ![]const Span {
    const all = try a.alloc(Span, x.len + y.len);
    var n: usize = 0;
    var i: usize = 0;
    var k: usize = 0;
    while (i < x.len or k < y.len) : (n += 1) {
        if (k == y.len or (i < x.len and x[i].chunk < y[k].chunk)) {
            all[n] = x[i];
            i += 1;
        } else if (i == x.len or y[k].chunk < x[i].chunk) {
            all[n] = y[k];
            k += 1;
        } else {
            all[n] = .{ .chunk = x[i].chunk, .bits = x[i].bits | y[k].bits };
            i += 1;
            k += 1;
        }
    }
    return all[0..n];
}

/// Merges sorted `src` spans into `dst` in place, growing `dst` geometrically only when needed.
pub fn joinInto(a: Allocator, dst: *ArrayListUnmanaged(Span), src: []const Span) Allocator.Error!void {
    if (src.len == 0) return;
    if (dst.items.len == 0 or dst.items[dst.items.len - 1].chunk < src[0].chunk) {
        return dst.appendSlice(a, src);
    }
    if (dst.items[dst.items.len - 1].chunk == src[0].chunk) {
        dst.items[dst.items.len - 1].bits |= src[0].bits;
        return dst.appendSlice(a, src[1..]);
    }
    const old_len = dst.items.len;
    var out_len: usize = 0;
    var i: usize = 0;
    var k: usize = 0;
    while (i < old_len and k < src.len) : (out_len += 1) {
        if (dst.items[i].chunk < src[k].chunk) {
            i += 1;
        } else if (src[k].chunk < dst.items[i].chunk) {
            k += 1;
        } else {
            i += 1;
            k += 1;
        }
    }
    out_len += (old_len - i) + (src.len - k);
    try dst.ensureTotalCapacity(a, out_len);
    dst.items.len = out_len;
    const out = dst.items;
    var wi = out_len;
    var di = old_len;
    var si = src.len;
    // Right-to-left merge is overlap-safe because the remaining union is never shorter than `di`.
    while (si > 0) {
        wi -= 1;
        std.debug.assert(wi >= di -| 1);
        if (di == 0 or src[si - 1].chunk > out[di - 1].chunk) {
            si -= 1;
            out[wi] = src[si];
        } else if (out[di - 1].chunk > src[si - 1].chunk) {
            di -= 1;
            out[wi] = out[di];
        } else {
            di -= 1;
            si -= 1;
            out[wi] = .{ .chunk = out[di].chunk, .bits = out[di].bits | src[si].bits };
        }
    }
    std.debug.assert(wi == di);
}

pub fn holds(spans: []const Span, moment: u32) bool {
    const k = std.sort.lowerBound(Span, spans, moment / 64, struct {
        fn order(chunk: u32, s: Span) std.math.Order {
            return std.math.order(chunk, s.chunk);
        }
    }.order);
    return k < spans.len and spans[k].chunk == moment / 64 and spans[k].bits >> @intCast(moment % 64) & 1 != 0;
}

test "a value is alive on the way to its uses and nowhere else" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "ways", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const y = try b.param(1);
    const sum = try b.add(x, y);
    try b.branch(y, left, right);
    b.switchToBlock(left);
    const twice = try b.mul(x, x);
    try b.ret(twice);
    b.switchToBlock(right);
    try b.ret(sum);
    const f = try b.finish();
    const alive = try Alive.init(a, &f);
    const ops = f.insts.items(.op);
    const p = mem.findScalar(ssa.Op, ops, .param).?;
    const s: u32 = @intCast(mem.findScalar(ssa.Op, ops, .add).?);
    const m: u32 = @intCast(mem.findScalar(ssa.Op, ops, .mul).?);
    const lefts = f.blocks.items[left];
    const rights = f.blocks.items[right];
    // `x` is read left alone, the sum right alone.
    try t.expect(holds(alive.of(p), reads(lefts.inst_start)));
    try t.expect(!holds(alive.of(p), reads(rights.inst_start)));
    try t.expect(!holds(alive.of(s), reads(lefts.inst_start)));
    try t.expect(holds(alive.of(s), reads(rights.inst_start)));
    // A product may go where its operand dies.
    try t.expect(!meet(alive.of(p), alive.of(m)));
    try t.expect(meet(alive.of(p), alive.of(s)));
    try t.expectEqual(1, @popCount(alive.of(m)[0].bits & @as(u64, 1) << @intCast(2 * m + 1)));
}

test "a parameter is alive from the start, also where its instruction stands in a later block" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "late", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const next = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const twice = try b.mul(x, x);
    try b.jump(next);
    b.switchToBlock(next);
    try b.ret(try b.add(twice, try b.param(1)));
    const f = try b.finish();
    const alive = try Alive.init(a, &f);
    const ops = f.insts.items(.op);
    const late: u32 = @intCast(mem.findScalarLast(ssa.Op, ops, .param).?);
    const made: u32 = @intCast(mem.findScalar(ssa.Op, ops, .mul).?);
    try t.expectEqual(next, alive.home[late]);
    for (2 * f.blocks.items[entry].inst_start..reads(f.blocks.items[next].inst_start) + 1) |moment| {
        try t.expect(holds(alive.of(late), @intCast(moment)));
    }
    // Else the product could take its register.
    try t.expect(meet(alive.of(late), alive.of(made)));
}

test "joinInto matches join and a dense reference table on random spans" {
    const t = std.testing;
    var prng = std.Random.DefaultPrng.init(0x5a17_c0de_1234_5678);
    const rand = prng.random();
    const max_chunks = 48;
    for (0..64) |_| {
        var acc: ArrayListUnmanaged(Span) = .empty;
        defer acc.deinit(t.allocator);
        var dense: [max_chunks]u64 = @splat(0);
        var ref_arena = heap.ArenaAllocator.init(t.allocator);
        defer ref_arena.deinit();
        var ref_spans: []const Span = &.{};
        for (0..24) |_| {
            var tmp: ArrayListUnmanaged(Span) = .empty;
            defer tmp.deinit(t.allocator);
            for (0..max_chunks) |c| {
                if (rand.uintLessThan(u8, 6) != 0) continue;
                const bits = rand.int(u64);
                if (bits == 0) continue;
                try tmp.append(t.allocator, .{ .chunk = @intCast(c), .bits = bits });
                dense[c] |= bits;
            }
            try joinInto(t.allocator, &acc, tmp.items);
            ref_spans = try join(ref_arena.allocator(), ref_spans, tmp.items);
            try t.expectEqualSlices(Span, ref_spans, acc.items);
        }
        var expected_len: usize = 0;
        for (dense, 0..) |bits, c| {
            if (bits == 0) continue;
            try t.expectEqual(@as(u32, @intCast(c)), acc.items[expected_len].chunk);
            try t.expectEqual(bits, acc.items[expected_len].bits);
            expected_len += 1;
        }
        try t.expectEqual(expected_len, acc.items.len);
    }
}

test "initNativeTwoAddress ends checked unsigned add/sub inputs at the arithmetic op" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 1. Checked unsigned add (`sum = add(x, c); ovf = cmp_ult(sum, x)`): `x` and `sum` do not interfere
    //    under `initNativeTwoAddress`, while `initTwoAddress` (SFI) keeps them interfering.
    {
        var b = try ssa.SsaBuilder.init(a, "ovf_add_coalesce", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const trap = try b.createBlock();
        const ok = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const x = try b.param(0);
        const c5 = try b.constU64(5);
        const sum = try b.add(x, c5);
        const ovf = try b.cmp(.cmp_ult, sum, x);
        try b.branch(ovf, trap, ok);
        b.switchToBlock(trap);
        try b.sealBlock(trap);
        try b.trap();
        b.switchToBlock(ok);
        try b.sealBlock(ok);
        try b.ret(sum);
        const f = try b.finish();

        const ops = f.insts.items(.op);
        const x_id: u32 = @intCast(mem.findScalar(ssa.Op, ops, .param).?);
        const sum_id: u32 = @intCast(mem.findScalar(ssa.Op, ops, .add).?);
        const native = try Alive.initNativeTwoAddress(a, &f);
        const sfi = try Alive.initTwoAddress(a, &f);
        try t.expect(!meet(native.of(x_id), native.of(sum_id)));
        try t.expect(meet(sfi.of(x_id), sfi.of(sum_id)));
        try t.expectEqual(@as(u32, 2), native.count[x_id]);
    }

    // 2. Checked unsigned sub (`diff = sub(x, y); ovf = cmp_ult(x, y)`): `x` (lhs) does not interfere with
    //    `diff`, while `y` (rhs) still interferes so `sub` never aliases its non-commutative rhs.
    {
        var b = try ssa.SsaBuilder.init(a, "ovf_sub_coalesce", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const trap = try b.createBlock();
        const ok = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        const diff = try b.sub(x, y);
        const ovf = try b.cmp(.cmp_ult, x, y);
        try b.branch(ovf, trap, ok);
        b.switchToBlock(trap);
        try b.sealBlock(trap);
        try b.trap();
        b.switchToBlock(ok);
        try b.sealBlock(ok);
        try b.ret(diff);
        const f = try b.finish();

        const ops = f.insts.items(.op);
        const x_id: u32 = @intCast(mem.findScalar(ssa.Op, ops, .param).?);
        const y_id: u32 = @intCast(mem.findScalarLast(ssa.Op, ops, .param).?);
        const diff_id: u32 = @intCast(mem.findScalar(ssa.Op, ops, .sub).?);
        const native = try Alive.initNativeTwoAddress(a, &f);
        try t.expect(!meet(native.of(x_id), native.of(diff_id)));
        try t.expect(meet(native.of(y_id), native.of(diff_id)));
    }

    // 3. High-limb checked add after a 128-bit carry chain (`lo = add(a_lo, b_lo); carry = cmp_ult(lo, a_lo);
    //    hi = add(a_hi, carry); hi_ovf = cmp_ult(hi, a_hi)`) MUST NOT shorten liveness, because
    //    `selectCarryChains` folds `hi` into `.adds_adc` and leaves `hi_ovf` unfolded.
    {
        var b = try ssa.SsaBuilder.init(a, "ovf_carry_guard", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const trap = try b.createBlock();
        const ok = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const a_lo = try b.param(0);
        const b_lo = try b.param(1);
        const a_hi = try b.param(2);
        const lo = try b.add(a_lo, b_lo);
        const carry = try b.cmp(.cmp_ult, lo, a_lo);
        const hi = try b.add(a_hi, carry);
        const hi_ovf = try b.cmp(.cmp_ult, hi, a_hi);
        try b.branch(hi_ovf, trap, ok);
        b.switchToBlock(trap);
        try b.sealBlock(trap);
        try b.trap();
        b.switchToBlock(ok);
        try b.sealBlock(ok);
        try b.ret(try b.bitXor(lo, hi));
        const f = try b.finish();

        const ops = f.insts.items(.op);
        const hi_id: u32 = @intCast(mem.findScalarLast(ssa.Op, ops, .add).?);
        const a_hi_id: u32 = f.insts.items(.lhs)[hi_id];
        const native = try Alive.initNativeTwoAddress(a, &f);
        try t.expect(meet(native.of(a_hi_id), native.of(hi_id)));
    }
}
