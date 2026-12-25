//! A word of a stack slot that some take whole and others by parts, as a value. A sum type is written so: the arm that
//! makes it stores the tag and the field, a move copies the word, and a match loads the word and cuts it apart. `mem2reg.zig`
//! needs every access to take a field whole, and `sroa.zig` one writer of each byte on all ways to a load.
//!
//! A narrow store puts its bits into the word that was there before, and a narrow load takes them out, so each way
//! through the function computes what memory would hold at its end. Bytes that nobody wrote since the slot was made are
//! nothing in particular, and are zero here. Later passes see the tag in the bits, which decides who asked for it.
//!
//! An access that lies in two words, as a struct of 4-aligned fields that a move takes eight bytes at a time, is a part
//! of each. It binds them: both become values, or both stay.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cost = @import("cost.zig");
const Bits = @import("../../fast/bitset.zig").Bitset;
const Plan = @import("rewrite.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;

const Access = struct {
    slot: Id,
    word: u32,
    at: Id,
    block: Block,

    fn less(_: void, x: Access, y: Access) bool {
        if (x.slot != y.slot) return x.slot < y.slot;
        return if (x.word != y.word) x.word < y.word else x.at < y.at;
    }
};

/// `tracked` holds the slots whose address goes nowhere but to loads and stores inside of them.
pub fn run(a: A, f: *F, tracked: Bits, scratch: A) !bool {
    if (f.blocks.items.len < 2 or f.predsOf(0).len != 0) return false;
    var arena = std.heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    const s = arena.allocator();
    const list = try find(s, f, tracked);
    if (list.len == 0) return false;
    const tree = try ssa.computeDominators(s, f);
    if (tree.rpo_order.len != f.blocks.items.len) return false;
    var w: Walk = .{
        .f = f,
        .a = s,
        .order = tree.rpo_order,
        .plan = .{ .a = s, .base = f.insts.len },
        .state = try s.alloc(State, f.blocks.items.len),
        .queue = try s.alloc(Block, f.blocks.items.len),
        .fuel = cost.slot_words * (f.insts.len + f.block_preds.items.len),
    };
    const inputs = f.phi_incomings.items.len;
    errdefer f.phi_incomings.shrinkRetainingCapacity(inputs);
    var first: usize = 0;
    while (first < list.len) {
        // Words that an access binds are next to each other, so they are one run of the list.
        var end = first;
        var words: usize = 0;
        var fit = true;
        while (true) {
            const all = same(list[end..]);
            end += all.len;
            words += 1;
            const kind = w.kindOf(all);
            fit = fit and kind.fits;
            if (!kind.bound) break;
        }
        const price = words * f.blocks.items.len;
        if (w.fuel < price) break;
        w.fuel -= price;
        while (first < end) {
            const all = same(list[first..end]);
            first += all.len;
            if (fit) try w.word(a, all);
        }
    }
    if (w.plan.edits.items.len == 0) return false;
    _ = try w.plan.commit(a, f);
    return true;
}

/// The accesses at the start of `list` that are to its first word.
fn same(list: []const Access) []const Access {
    for (list, 0..) |x, i| if (x.slot != list[0].slot or x.word != list[0].word) return list[0..i];
    return list;
}

/// The accesses of tracked slots, by word. One that lies in two words is in both.
fn find(s: A, f: *const F, tracked: Bits) ![]const Access {
    const ops = f.insts.items(.op);
    var list: std.ArrayList(Access) = .empty;
    for (f.blocks.items, 0..) |info, b| {
        for (info.inst_start + 1..info.inst_end) |i| {
            const x = f.insts.get(i);
            const width = x.op.accessWidth();
            if (width == 0 or !tracked.get(x.lhs) or ops[x.lhs] != .stack_alloc) continue;
            const from = offset(x);
            for (from / 8..(from + width - 1) / 8 + 1) |word| {
                try list.append(s, .{ .slot = x.lhs, .word = @intCast(word), .at = @intCast(i), .block = @intCast(b) });
            }
        }
    }
    std.mem.sort(Access, list.items, {}, Access.less);
    return list.items;
}

fn offset(x: ssa.Inst) u32 {
    return if (x.op.isStore()) x.aux else x.rhs;
}

/// Which bits of an access are in one word: `count` of them, after the `skip` that are in the word before, and where
/// they start in the word.
const Part = struct {
    skip: u32,
    shift: u32,
    count: u32,

    fn of(x: ssa.Inst, word: u32) Part {
        const bits: u32 = 8 * @as(u32, x.op.accessWidth());
        const start = offset(x) % 8 * 8;
        if (offset(x) / 8 != word) return .{ .skip = 64 - start, .shift = 0, .count = start + bits - 64 };
        return .{ .skip = 0, .shift = start, .count = @min(bits, 64 - start) };
    }

    fn mask(p: Part) u64 {
        return @as(u64, std.math.maxInt(u64)) >> @intCast(64 - p.count);
    }
};

const State = struct {
    /// Someone asks for the word as it is at the start.
    live: bool = false,
    /// The word at the end, or `NONE` while nobody asked.
    out: Id = NONE,
    phi: Id = NONE,
    /// Its accesses.
    first: u32 = 0,
    last: u32 = 0,
};

const Walk = struct {
    f: *F,
    a: A,
    order: []const Block,
    plan: Plan,
    state: []State,
    queue: []Block,
    fuel: usize,
    zero: Id = NONE,
    /// Loads that go on in the next word, and what they find in this one.
    begun: std.AutoHashMapUnmanaged(Id, Id) = .empty,

    /// `fits`: the word can be a value, and is one only here, as some store and some load are not all of one width.
    /// `bound`: some access goes on in the next word.
    fn kindOf(w: *const Walk, all: []const Access) struct { fits: bool, bound: bool } {
        const f = w.f;
        const tys = f.insts.items(.ty);
        var widths: u32 = 0;
        var stores: usize = 0;
        var shared = false;
        var bound = false;
        var plain = true;
        for (all) |access| {
            const x = f.insts.get(access.at);
            const width = x.op.accessWidth();
            const last = (offset(x) + width - 1) / 8;
            bound = bound or last > access.word;
            shared = shared or last != offset(x) / 8;
            const ty = if (x.op.isStore()) tys[x.rhs] else x.ty;
            // A whole float survives the bit reinterpretations in over, including its NaN payload.
            plain = plain and switch (ty) {
                .u64 => width <= 8,
                .ptr, .f64 => width == 8,
                .f32 => width == 4,
                else => false,
            };
            widths |= width;
            stores += @intFromBool(x.op.isStore());
        }
        return .{
            .fits = plain and (shared or (stores != 0 and stores != all.len and widths & (widths - 1) != 0)),
            .bound = bound,
        };
    }

    fn word(w: *Walk, a: A, all: []const Access) !void {
        const f = w.f;
        @memset(w.state, .{});
        const home = for (f.blocks.items, 0..) |info, b| {
            if (info.inst_start < all[0].slot and all[0].slot < info.inst_end) break @as(Block, @intCast(b));
        } else unreachable;
        var count: usize = 0;
        for (all, 0..) |access, i| {
            const s = &w.state[access.block];
            if (s.first == s.last) {
                s.first = @intCast(i);
                // Only a store of the whole word ends the one before it.
                const x = f.insts.get(access.at);
                if (access.block != home and !(x.op == .store64 and offset(x) % 8 == 0)) w.ask(access.block, &count);
            }
            s.last = @intCast(i + 1);
        }
        while (count != 0) {
            count -= 1;
            for (f.predsOf(w.queue[count])) |p| {
                if (p != home and w.state[p].first == w.state[p].last and !w.state[p].live) w.ask(p, &count);
            }
        }
        // Every way to an access goes past the place where the slot is made.
        std.debug.assert(home == 0 or !w.state[0].live);
        for (w.order) |b| {
            const s = &w.state[b];
            var v: Id = NONE;
            if (b == home) {
                v = try w.nothing();
            } else if (s.live) {
                const preds = f.predsOf(b);
                if (preds.len == 1) v = w.state[preds[0]].out else {
                    v = try w.plan.emit(.{
                        .op = .phi,
                        .ty = .u64,
                        .lhs = @intCast(f.phi_incomings.items.len),
                        .rhs = @intCast(preds.len),
                        .aux = b,
                    });
                    try w.plan.stage(f.blocks.items[b].inst_start + 1, .insert);
                    for (preds) |p| try f.phi_incomings.append(a, .{ .block = p, .value = NONE });
                    s.phi = v;
                }
            }
            for (all[s.first..s.last]) |access| v = try w.over(access.at, access.word, v);
            s.out = v;
        }
        for (w.state) |s| {
            if (s.phi != NONE) {
                const x = w.plan.code.items[s.phi - w.plan.base];
                for (f.phi_incomings.items[x.lhs..][0..x.rhs]) |*input| {
                    input.value = w.state[input.block].out;
                    std.debug.assert(input.value != NONE);
                }
            }
        }
    }

    fn ask(w: *Walk, b: Block, count: *usize) void {
        w.state[b].live = true;
        w.queue[count.*] = b;
        count.* += 1;
    }

    /// Word `number` after access `i`, which finds `v` there. New code goes where the access was, so that no phi of
    /// another word comes after it.
    fn over(w: *Walk, i: Id, number: u32, v: Id) !Id {
        const p = &w.plan;
        const x = w.f.insts.get(i);
        const part: Part = .of(x, number);
        const ends = part.skip + part.count == 8 * @as(u32, x.op.accessWidth());
        if (!x.op.isStore()) {
            if (!ends) {
                try w.begun.put(w.a, i, v);
                return v;
            }
            var bits = try w.cut(v, part);
            if (part.skip != 0) {
                const low = try w.cut(w.begun.get(i).?, .of(x, number - 1));
                bits = try p.binary(.bit_or, low, try p.immediate(.shl, bits, part.skip));
            }
            if (x.ty != .u64) bits = try p.emit(.{ .op = .reinterpret, .ty = x.ty, .lhs = bits });
            try p.replace(i, bits);
            return v;
        }
        const start = p.code.items.len;
        var new = x.rhs;
        if (w.f.insts.items(.ty)[new] != .u64) new = try p.emit(.{ .op = .reinterpret, .ty = .u64, .lhs = new });
        if (part.count != 64) {
            if (part.skip != 0) new = try p.immediate(.lsr, new, part.skip);
            // The shift leaves nothing else where the part goes to the end of the word.
            if (part.shift + part.count != 64) new = try p.immediate(.bit_and, new, part.mask());
            if (part.shift != 0) new = try p.immediate(.shl, new, part.shift);
            if (v != w.zero) {
                new = try p.binary(.bit_or, try p.immediate(.bit_and, v, ~(part.mask() << @intCast(part.shift))), new);
            }
        }
        // The next word takes the store away. What comes after it here is before every other code of the next place.
        if (ends) try p.replace(i, NONE) else if (p.code.items.len != start) try p.stage(i + 1, .insert);
        return new;
    }

    /// The bits of `part` out of the word `v`.
    fn cut(w: *Walk, v: Id, part: Part) !Id {
        const bits = if (part.shift == 0) v else try w.plan.immediate(.lsr, v, part.shift);
        return if (part.shift + part.count == 64) bits else w.plan.immediate(.bit_and, bits, part.mask());
    }

    fn nothing(w: *Walk) !Id {
        if (w.zero == NONE) {
            w.zero = try w.plan.emit(ssa.Inst.makeConst(.u64, 0));
            try w.plan.stage(w.f.blocks.items[0].inst_start + 1, .insert);
        }
        return w.zero;
    }
};

test "a sum type that two arms make, a move copies and a match cuts apart needs no memory and no second test" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "sum", &.{ .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const good = try b.createBlock();
    const bad = try b.createBlock();
    const both = try b.createBlock();
    const some = try b.createBlock();
    const none = try b.createBlock();
    b.switchToBlock(entry);
    const digit = try b.param(0);
    const place = try b.param(1);
    const tag = try b.constU64(0xff);
    const made = try b.stackAlloc(8, 8);
    try b.branch(try b.cmp(.cmp_ult, digit, try b.constU64(10)), good, bad);
    b.switchToBlock(good);
    try b.store8(made, digit, 1);
    try b.store8(made, tag, 0);
    try b.jump(both);
    b.switchToBlock(bad);
    try b.store64(made, try b.shl(place, try b.constU64(8)), 0);
    try b.jump(both);
    b.switchToBlock(both);
    const word = try b.load64(made, 0);
    try b.branch(try b.cmp(.cmp_eq, try b.bitAnd(word, tag), tag), some, none);
    b.switchToBlock(some);
    try b.ret(try b.load8(made, 1));
    b.switchToBlock(none);
    try b.ret(try b.call(0, .u64, &.{word}));
    var f = try b.finish();
    defer f.deinit(a);
    _ = try @import("pipeline.zig").optimizeFunc(a, &f);
    try ssa.validateFunc(a, &f, null);
    var branches: usize = 0;
    for (f.insts.items(.op)) |op| {
        try t.expect(op != .stack_alloc and op.accessWidth() == 0);
        branches += @intFromBool(op == .branch);
    }
    try t.expectEqual(1, branches);
    // The digit comes out as it went in, and only the word of the other arm is shifted.
    try t.expectEqual(1, std.mem.countScalar(ssa.Op, f.insts.items(.op), .shl));
    try t.expectEqual(null, std.mem.findScalar(ssa.Op, f.insts.items(.op), .lsr));
}

test "a word of floats keeps all bits and only promotes full-width float accesses" {
    const t = std.testing;
    const a = t.allocator;
    const m: ssa.Module = .{};
    for ([_]ssa.IrType{ .f32, .f64 }) |ty| {
        for ([_]bool{ false, true }) |halves| {
            var b = try ssa.SsaBuilder.init(a, "bits", &.{.u64}, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            const exit = try b.createBlock();
            b.switchToBlock(entry);
            const bits = try b.param(0);
            const slot = try b.stackAlloc(16, 8);
            const shift = try b.constU64(32);
            if (halves) {
                try b.store32(slot, try b.reinterpret(bits, ty), 0);
                try b.store32(slot, try b.reinterpret(try b.lsr(bits, shift), ty), 4);
            } else {
                // A double at offset four spans two stack words.
                try b.store64(slot, try b.reinterpret(bits, ty), 4);
            }
            try b.jump(exit);
            b.switchToBlock(exit);
            if (halves) {
                try b.ret(try b.load64(slot, 0));
            } else {
                const low = try b.load32(slot, 4);
                const high = try b.load32(slot, 8);
                try b.ret(try b.bitOr(low, try b.shl(high, shift)));
            }
            var f = try b.finish();
            defer f.deinit(a);
            var tracked = try Bits.init(a, f.insts.len);
            defer tracked.deinit(a);
            @import("store_forward.zig").EscapeScan.direct(&f, tracked);
            const exact = halves == (ty == .f32);
            try t.expectEqual(exact, try run(a, &f, tracked, a));
            try ssa.validateFunc(a, &f, null);
            if (!exact) continue;
            for (f.insts.items(.op)) |op| try t.expectEqual(0, op.accessWidth());
            // Negative zero and noncanonical NaNs must survive even the split access.
            for ([_]u64{ 0x80000000_7fa12345, 0x80000000_00000000, 0x7ff00000_00000001 }) |word| {
                var interp = ssa.Interp.init(a, &m, .{});
                try t.expectEqual(word, try (try interp.run(&f, &.{.{ .word = word }})).bits());
            }
        }
    }
}

test "a word is a value, also with an access across its end, but not in a slot that a call sees" {
    const t = std.testing;
    const a = t.allocator;
    for (0..3) |case| {
        var b = try ssa.SsaBuilder.init(a, "stays", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const other = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const slot = try b.stackAlloc(16, 8);
        try b.store64(slot, x, 0);
        try b.store64(slot, x, 8);
        try b.branch(x, other, exit);
        b.switchToBlock(other);
        try b.store8(slot, try b.param(1), 3);
        if (case == 1) try b.store32(slot, x, 6);
        if (case == 2) _ = try b.call(0, .u64, &.{slot});
        try b.jump(exit);
        b.switchToBlock(exit);
        try b.ret(try b.load64(slot, 0));
        var f = try b.finish();
        defer f.deinit(a);
        var tracked = try Bits.init(a, f.insts.len);
        defer tracked.deinit(a);
        @import("store_forward.zig").EscapeScan.direct(&f, tracked);
        try t.expectEqual(case != 2, try run(a, &f, tracked, a));
        try ssa.validateFunc(a, &f, null);
        const accesses = for (f.insts.items(.op)) |op| {
            if (op.accessWidth() != 0) break true;
        } else false;
        // Without the access across the end, only the first word has two widths.
        if (case == 1) try t.expect(!accesses);
    }
}
