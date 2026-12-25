//! Mathematical integers a body computes, interned, and what is known about
//! them at one point. A term is a value, never a variable, so a fact about it
//! is not invalidated by an assignment. An operation's term is its exact
//! result: every operation is proved to fit or has a check that stops the
//! program, so whatever comes after it runs only when it did fit.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;

/// Holds the product of two 129-bit values.
pub const N = i264;
/// Past every value of a type, so sums of two stay finite.
const inf: N = 1 << 200;

pub const Id = enum(u32) { _ };
pub const Kind = enum(u8) {
    int,
    /// Unknown value made at statement `a` for node `b`.
    free,
    /// Value of node `b` on entry to block `a`.
    phi,
    /// A constant of the program that is not evaluated here.
    constant,
    /// Length of the slice behind pointer `a`; `fat` is a pointer whose length is `a`.
    len,
    fat,
    add,
    sub,
    mul,
    div,
    rem,
    shl,
    shr,
    bit_and,
    bit_or,
    bit_xor,
    lt,
    le,
    eq,
    not,
    both,
    /// Whether the `add` (and so on) of `a` and `b` leaves the type.
    overflow_add,
    overflow_sub,
    overflow_mul,
    overflow_shl,
    overflow_shr,
    /// `start..end` and `start..=end`, also after steps of the iterator.
    open,
    closed,
    /// Result of `next` on range `a` at statement `b`; its discriminant; its payload.
    next,
    next_tag,
    next_item,
};

const Key = struct { kind: Kind, a: u32 = 0, b: u32 = 0, lo: i130, hi: i130 };
pub const Term = Key;

pub const Bound = struct { t: Id, lo: N, hi: N };
/// `a - b <= k`.
pub const Gap = struct { a: Id, b: Id, k: N };

/// `t != v`, for a value inside the range of `t`.
pub const Hole = struct { t: Id, v: N };

/// Facts beyond the terms' own ranges. More than `limit` are dropped, which is
/// always sound.
pub const Facts = struct {
    bounds: ArrayList(Bound) = .empty,
    gaps: ArrayList(Gap) = .empty,
    holes: ArrayList(Hole) = .empty,
    const limit = 48;

    pub fn same(f: Facts, o: Facts) bool {
        if (f.bounds.items.len != o.bounds.items.len or
            f.gaps.items.len != o.gaps.items.len or
            f.holes.items.len != o.holes.items.len)
        {
            return false;
        }
        for (f.holes.items, o.holes.items) |x, y| if (!std.meta.eql(x, y)) return false;
        for (f.bounds.items, o.bounds.items) |x, y| if (!std.meta.eql(x, y)) return false;
        for (f.gaps.items, o.gaps.items) |x, y| if (!std.meta.eql(x, y)) return false;
        return true;
    }

    pub fn clone(f: Facts, a: A) !Facts {
        return .{ .bounds = try f.bounds.clone(a), .gaps = try f.gaps.clone(a), .holes = try f.holes.clone(a) };
    }
};

pub const Range = struct { lo: N, hi: N };

pub const Terms = struct {
    a: A,
    rows: ArrayList(Term) = .empty,
    index: IdMap(Key, Id) = .empty,
    /// Steps left for one question. Running out answers "unknown".
    fuel: u32 = 0,
    /// Steps left for all questions together.
    left: u64 = std.math.maxInt(u64),
    /// Reuse storage across questions. Only Query.valid grants a read.
    intervals: [64]struct { id: Id, depth: u32, steps: u32, value: Range } = undefined,

    pub fn get(s: *const Terms, id: Id) Term {
        return s.rows.items[@backingInt(id)];
    }

    pub fn make(s: *Terms, k: Key) !Id {
        const e = try s.index.getOrPut(s.a, k);
        if (!e.found_existing) {
            e.value_ptr.* = @fromBackingInt(std.math.cast(u32, s.rows.items.len) orelse return error.TooManyTerms);
            try s.rows.append(s.a, k);
        }
        return e.value_ptr.*;
    }

    pub fn int(s: *Terms, v: i130) !Id {
        return s.make(.{ .kind = .int, .lo = v, .hi = v });
    }

    pub fn op(s: *Terms, kind: Kind, x: Id, y: Id, lo: i130, hi: i130) !Id {
        const a = s.get(x);
        const b = s.get(y);
        if (a.kind == .int and b.kind == .int) {
            const v = exact(kind, a.lo, b.lo);
            if (v) |r| if (r >= lo and r <= hi) return s.int(@intCast(r));
        }
        if (b.kind == .int and b.lo == 0 and (kind == .add or kind == .sub)) return x;
        if (a.kind == .int and a.lo == 0 and kind == .add) return y;
        return s.make(.{ .kind = kind, .a = @backingInt(x), .b = @backingInt(y), .lo = lo, .hi = hi });
    }

    pub fn truth(s: *Terms, kind: Kind, x: Id, y: Id) !Id {
        return s.make(.{ .kind = kind, .a = @backingInt(x), .b = @backingInt(y), .lo = 0, .hi = 1 });
    }

    fn exact(kind: Kind, a: N, b: N) ?N {
        return switch (kind) {
            .add => a + b,
            .sub => a - b,
            .mul => a * b,
            .div => if (b == 0) null else @divTrunc(a, b),
            .rem => if (b == 0) null else @rem(a, b),
            .bit_xor => a ^ b,
            .bit_and => a & b,
            .bit_or => a | b,
            else => null,
        };
    }

    fn binary(k: Kind) bool {
        return switch (k) {
            .add,
            .sub,
            .mul,
            .div,
            .rem,
            .shl,
            .shr,
            .bit_and,
            .bit_or,
            .bit_xor,
            .lt,
            .le,
            .eq,
            .both,
            .overflow_add,
            .overflow_sub,
            .overflow_mul,
            .overflow_shl,
            .overflow_shr,
            .open,
            .closed,
            => true,
            .int, .free, .phi, .constant, .len, .fat, .not, .next, .next_tag, .next_item => false,
        };
    }

    fn step(s: *Terms) bool {
        if (s.fuel == 0 or s.left == 0) return false;
        s.fuel -= 1;
        s.left -= 1;
        return true;
    }

    /// Whether the value may come from a phi of `block`.
    pub fn mentions(s: *Terms, id: Id, block: u32) bool {
        if (!s.step()) return true;
        const t = s.get(id);
        if (t.kind == .phi) return t.a == block;
        if (binary(t.kind)) return s.mentions(@fromBackingInt(t.a), block) or s.mentions(@fromBackingInt(t.b), block);
        return switch (t.kind) {
            .len, .fat, .not, .next, .next_tag, .next_item => s.mentions(@fromBackingInt(t.a), block),
            else => false,
        };
    }

    pub fn ask(s: *Terms) void {
        s.fuel = 4000;
    }

    /// A query and all its subqueries read one unchanged set of facts.
    const Query = struct {
        facts: *const Facts,
        valid: u64 = 0,
    };

    /// Every value `id` can have where `f` holds.
    pub fn range(s: *Terms, f: *const Facts, id: Id, depth: u32) Range {
        var q = Query{ .facts = f };
        return s.interval(&q, id, depth);
    }

    fn interval(s: *Terms, q: *Query, id: Id, depth: u32) Range {
        const t = s.get(id);
        var r: Range = .{ .lo = t.lo, .hi = t.hi };
        if (t.kind == .int or depth == 0 or !s.step()) return r;
        // Following a gap asks in both directions. The same term and
        // remaining depth have the same answer until the facts change.
        const slot: u6 = @truncate(@backingInt(id) +% depth *% 13);
        const bit = @as(u64, 1) << slot;
        const previous = &s.intervals[slot];
        const before = s.fuel;
        // The first visit already cost a step. If either budget runs out
        // part way through the rest, walk it to get the same partial proof.
        if (q.valid & bit != 0 and previous.id == id and previous.depth == depth and
            previous.steps <= before and previous.steps <= s.left)
        {
            s.fuel -= previous.steps;
            s.left -= previous.steps;
            return previous.value;
        }
        for (q.facts.bounds.items) |b| {
            if (b.t == id) {
                r.lo = @max(r.lo, b.lo);
                r.hi = @min(r.hi, b.hi);
            }
        }
        for (q.facts.gaps.items) |x| {
            if (x.a == id) r.hi = @min(r.hi, s.interval(q, x.b, depth - 1).hi + x.k);
            if (x.b == id) r.lo = @max(r.lo, s.interval(q, x.a, depth - 1).lo - x.k);
        }
        if (s.compute(q, t, depth)) |c| {
            r.lo = @max(r.lo, c.lo);
            r.hi = @min(r.hi, c.hi);
        }
        // An exhausted search may have used a type bound instead of a fact.
        if (s.fuel != 0 and s.left != 0) {
            previous.* = .{ .id = id, .depth = depth, .steps = before - s.fuel, .value = r };
            q.valid |= bit;
        }
        return r;
    }

    fn compute(s: *Terms, q: *Query, t: Term, depth: u32) ?Range {
        const kind: Kind = switch (t.kind) {
            .add, .sub, .mul, .div, .rem, .shl, .shr, .bit_and, .bit_or, .bit_xor => t.kind,
            else => return null,
        };
        return s.arithmetic(q, kind, @fromBackingInt(t.a), @fromBackingInt(t.b), depth);
    }

    /// The exact result of an operation, before any type limits it.
    pub fn result(s: *Terms, f: *const Facts, kind: Kind, x: Id, y: Id, depth: u32) ?Range {
        var q = Query{ .facts = f };
        return s.arithmetic(&q, kind, x, y, depth);
    }

    fn arithmetic(s: *Terms, q: *Query, kind: Kind, x: Id, y: Id, depth: u32) ?Range {
        const a = s.interval(q, x, depth - 1);
        const b = s.interval(q, y, depth - 1);
        if (a.lo > a.hi or b.lo > b.hi) return null;
        return switch (kind) {
            .add => .{ .lo = a.lo + b.lo, .hi = @min(a.hi + b.hi, s.midpoint(q, x, y, depth)) },
            .sub => .{
                .lo = @max(a.lo - b.hi, -s.distance(q, y, x, depth - 1)),
                .hi = @min(a.hi - b.lo, s.distance(q, x, y, depth - 1)),
            },
            .mul => corners(.{ a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi }),
            .div => if (b.lo <= 0)
                null
            else
                corners(.{
                    @divTrunc(a.lo, b.lo),
                    @divTrunc(a.lo, b.hi),
                    @divTrunc(a.hi, b.lo),
                    @divTrunc(a.hi, b.hi),
                }),
            .rem => if (b.lo <= 0)
                null
            else
                .{ .lo = if (a.lo >= 0) 0 else @max(a.lo, 1 - b.hi), .hi = if (a.hi <= 0) 0 else @min(a.hi, b.hi - 1) },
            .shr => if (b.lo < 0 or b.hi > 127)
                null
            else
                corners(.{ shift(a.lo, b.lo), shift(a.lo, b.hi), shift(a.hi, b.lo), shift(a.hi, b.hi) }),
            .shl => if (b.lo < 0 or b.hi > 127)
                null
            else
                corners(.{ a.lo * power(b.lo), a.lo * power(b.hi), a.hi * power(b.lo), a.hi * power(b.hi) }),
            .bit_and => if (a.lo >= 0 and b.lo >= 0)
                .{ .lo = 0, .hi = @min(a.hi, b.hi) }
            else if (b.lo >= 0)
                .{ .lo = 0, .hi = b.hi }
            else if (a.lo >= 0)
                .{ .lo = 0, .hi = a.hi }
            else
                null,
            .bit_or => if (a.lo < 0 or b.lo < 0) null else .{ .lo = @max(a.lo, b.lo), .hi = ones(@max(a.hi, b.hi)) },
            .bit_xor => if (a.lo < 0 or b.lo < 0) null else .{ .lo = 0, .hi = ones(@max(a.hi, b.hi)) },
            else => null,
        };
    }

    fn power(n: N) N {
        return @as(N, 1) << @intCast(n);
    }

    fn shift(v: N, n: N) N {
        return v >> @intCast(n);
    }

    fn ones(v: N) N {
        var r: N = 0;
        while (r < v) r = r * 2 + 1;
        return r;
    }

    fn corners(v: [4]N) Range {
        return .{ .lo = @min(v[0], v[1], v[2], v[3]), .hi = @max(v[0], v[1], v[2], v[3]) };
    }

    /// `h` when `y` is at most `h - x`, as in `lo + (hi - lo) / 2`.
    fn rest(s: *Terms, q: *Query, x: Id, y: Id, depth: u32) ?struct { top: Id, strict: bool } {
        var t = s.get(y);
        var strict = false;
        if (t.kind == .div or t.kind == .shr) {
            const by = s.interval(q, @fromBackingInt(t.b), depth -| 1);
            const inner: Id = @fromBackingInt(t.a);
            const v = s.interval(q, inner, depth -| 1);
            if (v.lo < 0 or by.lo < @as(N, if (t.kind == .div) 1 else 0)) return null;
            strict = v.lo >= 1 and by.lo >= @as(N, if (t.kind == .div) 2 else 1);
            t = s.get(inner);
        }
        if (t.kind != .sub or t.b != @backingInt(x)) return null;
        return .{ .top = @fromBackingInt(t.a), .strict = strict };
    }

    fn midpoint(s: *Terms, q: *Query, x: Id, y: Id, depth: u32) N {
        const r = s.rest(q, x, y, depth) orelse s.rest(q, y, x, depth) orelse return inf;
        return s.interval(q, r.top, depth - 1).hi - @intFromBool(r.strict);
    }

    /// The smallest known `k` with `x - y <= k`.
    pub fn gap(s: *Terms, f: *const Facts, x: Id, y: Id, depth: u32) N {
        var q = Query{ .facts = f };
        return s.distance(&q, x, y, depth);
    }

    fn distance(s: *Terms, q: *Query, x: Id, y: Id, depth: u32) N {
        if (x == y) return 0;
        const rx = s.interval(q, x, @min(depth, 2));
        const ry = s.interval(q, y, @min(depth, 2));
        var k = rx.hi - ry.lo;
        if (depth == 0 or !s.step()) return k;
        for (q.facts.gaps.items) |e| {
            if (e.a == x) {
                k = @min(k, e.k + s.distance(q, e.b, y, depth - 1));
            }
        }
        const a = s.get(x);
        const al: Id = @fromBackingInt(a.a);
        const ar: Id = @fromBackingInt(a.b);
        switch (a.kind) {
            .add => {
                k = @min(k, s.distance(q, al, y, depth - 1) + s.interval(q, ar, depth - 1).hi);
                k = @min(k, s.distance(q, ar, y, depth - 1) + s.interval(q, al, depth - 1).hi);
                if (s.rest(q, al, ar, depth) orelse s.rest(q, ar, al, depth)) |r|
                    k = @min(k, s.distance(q, r.top, y, depth - 1) - @intFromBool(r.strict));
            },
            .sub => k = @min(k, s.distance(q, al, y, depth - 1) - s.interval(q, ar, depth - 1).lo),
            .rem => if (s.interval(q, ar, depth - 1).lo > 0) {
                k = @min(k, s.distance(q, ar, y, depth - 1) - 1);
                if (s.interval(q, al, depth - 1).lo >= 0) k = @min(k, s.distance(q, al, y, depth - 1));
            },
            .div => if (s.interval(q, al, depth - 1).lo >= 0 and s.interval(q, ar, depth - 1).lo >= 1) {
                k = @min(
                    k,
                    s.distance(q, al, y, depth - 1) - @intFromBool(s.interval(q, al, depth - 1).lo >= 1 and
                        s.interval(q, ar, depth - 1).lo >= 2),
                );
            },
            .shr => if (s.interval(q, al, depth - 1).lo >= 0) {
                k = @min(k, s.distance(q, al, y, depth - 1));
            },
            .bit_and => {
                if (s.interval(q, al, depth - 1).lo >= 0) k = @min(k, s.distance(q, al, y, depth - 1));
                if (s.interval(q, ar, depth - 1).lo >= 0) k = @min(k, s.distance(q, ar, y, depth - 1));
            },
            else => {},
        }
        const b = s.get(y);
        const bl: Id = @fromBackingInt(b.a);
        const br: Id = @fromBackingInt(b.b);
        switch (b.kind) {
            .add => {
                k = @min(k, s.distance(q, x, bl, depth - 1) - s.interval(q, br, depth - 1).lo);
                k = @min(k, s.distance(q, x, br, depth - 1) - s.interval(q, bl, depth - 1).lo);
            },
            .sub => k = @min(k, s.distance(q, x, bl, depth - 1) + s.interval(q, br, depth - 1).hi),
            else => {},
        }
        return k;
    }

    pub const deep = 6;

    /// Whether every result of `t` lies in the type, or none does.
    fn fits(s: *Terms, f: *const Facts, t: Term) ?bool {
        const a: Id = @fromBackingInt(t.a);
        const b: Id = @fromBackingInt(t.b);
        switch (t.kind) {
            // The bits shifted out are not a fault; the distance is.
            .overflow_shl, .overflow_shr => {
                return within(s.range(f, b, deep), t);
            },
            else => {},
        }
        const r = s.result(f, switch (t.kind) {
            .overflow_add => .add,
            .overflow_sub => .sub,
            .overflow_mul => .mul,
            else => return null,
        }, a, b, deep) orelse return null;
        return within(r, t);
    }

    fn within(r: Range, t: Term) ?bool {
        // Facts that contradict each other belong to code that never runs.
        if (r.lo > r.hi) return null;
        if (r.lo >= t.lo and r.hi <= t.hi) return true;
        return if (r.hi < t.lo or r.lo > t.hi) false else null;
    }

    /// The truth of a condition, when it is known.
    pub fn decide(s: *Terms, f: *const Facts, id: Id) ?bool {
        const t = s.get(id);
        const a: Id = @fromBackingInt(t.a);
        const b: Id = @fromBackingInt(t.b);
        switch (t.kind) {
            .not => return !(s.decide(f, a) orelse return null),
            .both => {
                const x = s.decide(f, a);
                const y = s.decide(f, b);
                if (x == false or y == false) return false;
                return if (x == true and y == true) true else null;
            },
            .overflow_add, .overflow_sub, .overflow_mul, .overflow_shl, .overflow_shr => return !(s.fits(f, t) orelse
                return null),
            .lt, .le => {
                const strict = @intFromBool(t.kind == .lt);
                if (s.gap(f, a, b, deep) <= -@as(N, strict)) return true;
                if (s.gap(f, b, a, deep) <= -@as(N, 1 - strict)) return false;
                return null;
            },
            .eq => {
                const less = s.gap(f, a, b, deep);
                const more = s.gap(f, b, a, deep);
                if (less < 0 or more < 0) return false;
                if (less == 0 and more == 0) return true;
                const r = s.range(f, a, deep);
                const o = s.range(f, b, deep);
                if (r.lo > o.hi or r.hi < o.lo) return false;
                return if (o.lo == o.hi and hole(f, a, o.lo) or r.lo == r.hi and hole(f, b, r.lo)) false else null;
            },
            else => {
                const r = s.range(f, id, deep);
                if (r.lo > 0 or r.hi < 0) return true;
                return if (r.lo == 0 and r.hi == 0) false else null;
            },
        }
    }

    fn hole(f: *const Facts, id: Id, v: N) bool {
        for (f.holes.items) |h| if (h.t == id and h.v == v) return true;
        return false;
    }

    /// Whether `id` is known not to be `v`.
    pub fn misses(s: *Terms, f: *const Facts, id: Id, v: N) bool {
        const r = s.range(f, id, deep);
        return v < r.lo or v > r.hi or hole(f, id, v);
    }

    pub fn bound(s: *Terms, f: *Facts, id: Id, lo: N, hi: N) !void {
        if (s.get(id).kind == .int) return;
        for (f.bounds.items) |*b| {
            if (b.t == id) {
                b.lo = @max(b.lo, lo);
                b.hi = @min(b.hi, hi);
                return;
            }
        }
        if (f.bounds.items.len == Facts.limit) _ = f.bounds.orderedRemove(0);
        try f.bounds.append(s.a, .{ .t = id, .lo = lo, .hi = hi });
    }

    pub fn apart(s: *Terms, f: *Facts, a: Id, b: Id, k: N) !void {
        if (a == b) return;
        const x = s.get(a);
        const y = s.get(b);
        if (x.kind == .int and y.kind == .int) return;
        if (y.kind == .int) return s.bound(f, a, x.lo, y.lo + k);
        if (x.kind == .int) return s.bound(f, b, x.lo - k, y.hi);
        for (f.gaps.items) |*g_| {
            if (g_.a == a and g_.b == b) {
                g_.k = @min(g_.k, k);
                return;
            }
        }
        if (f.gaps.items.len == Facts.limit) _ = f.gaps.orderedRemove(0);
        try f.gaps.append(s.a, .{ .a = a, .b = b, .k = k });
    }

    /// The truth of a comparison of two numbers.
    fn settled(s: *const Terms, t: Term) ?bool {
        const x = s.get(@fromBackingInt(t.a));
        const y = s.get(@fromBackingInt(t.b));
        if (x.kind != .int or y.kind != .int) return null;
        return switch (t.kind) {
            .lt => x.lo < y.lo,
            .le => x.lo <= y.lo,
            .eq => x.lo == y.lo,
            else => null,
        };
    }

    /// Adds what `id == value` says. False when it cannot happen.
    pub fn assume(s: *Terms, f: *Facts, id: Id, value: N, same: bool) anyerror!bool {
        const t = s.get(id);
        const a: Id = @fromBackingInt(t.a);
        const b: Id = @fromBackingInt(t.b);
        const yes = (value != 0) == same;
        // Two orders can exclude each other where no range is empty.
        if (t.kind == .lt or t.kind == .le or t.kind == .eq) {
            if (s.decide(f, id)) |known| if (known != yes) return false;
            s.ask();
        }
        switch (t.kind) {
            .not => return s.assume(f, a, 0, yes),
            .both => {
                if (yes) return try s.assume(f, a, 0, false) and try s.assume(f, b, 0, false);
                return true;
            },
            .lt, .le => {
                if (s.settled(t)) |known| return known == yes;
                const strict = @intFromBool(t.kind == .lt);
                if (yes) try s.apart(f, a, b, -@as(N, strict)) else try s.apart(f, b, a, -@as(N, 1 - strict));
            },
            .eq => if (s.settled(t)) |known| return known == yes else if (yes) {
                try s.apart(f, a, b, 0);
                try s.apart(f, b, a, 0);
            } else {
                if (s.get(b).kind == .int) return s.differs(f, a, s.get(b).lo);
                if (s.get(a).kind == .int) return s.differs(f, b, s.get(a).lo);
                if (s.gap(f, a, b, 2) == 0) {
                    try s.apart(f, a, b, -1);
                } else if (s.gap(f, b, a, 2) == 0) {
                    try s.apart(f, b, a, -1);
                }
            },
            .overflow_add, .overflow_sub, .overflow_mul, .overflow_shl, .overflow_shr => return true,
            .next_tag => if (yes and (value == 1 or !same)) {
                const r = s.get(@fromBackingInt(s.get(a).a));
                const item = try s.nextItem(a);
                try s.apart(f, @fromBackingInt(r.a), item, 0);
                try s.apart(f, item, @fromBackingInt(r.b), if (r.kind == .open) -1 else 0);
            },
            else => {
                if (!same) return s.differs(f, id, value);
                const r = s.range(f, id, 3);
                if (value < r.lo or value > r.hi) return false;
                try s.bound(f, id, value, value);
            },
        }
        if (t.kind == .lt or t.kind == .le or t.kind == .eq) {
            const x = s.range(f, a, 3);
            const y = s.range(f, b, 3);
            return x.lo <= x.hi and y.lo <= y.hi;
        }
        return true;
    }

    /// `of` is a `next` over a range of integers whose type the start gives.
    pub fn nextItem(s: *Terms, of: Id) !Id {
        const r = s.get(@fromBackingInt(s.get(of).a));
        const x = s.get(@fromBackingInt(r.a));
        const y = s.get(@fromBackingInt(r.b));
        return s.make(.{ .kind = .next_item, .a = @backingInt(of), .lo = @min(x.lo, y.lo), .hi = @max(x.hi, y.hi) });
    }

    fn differs(s: *Terms, f: *Facts, id: Id, value: N) !bool {
        const r = s.range(f, id, 3);
        if (r.lo == value and r.hi == value) return false;
        if (r.lo == value) {
            try s.bound(f, id, value + 1, r.hi);
        } else if (r.hi == value) {
            try s.bound(f, id, r.lo, value - 1);
        } else if (!s.misses(f, id, value)) {
            if (f.holes.items.len == Facts.limit) _ = f.holes.orderedRemove(0);
            try f.holes.append(s.a, .{ .t = id, .v = value });
        }
        return true;
    }
};
