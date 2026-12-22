//! Proves that no access conflicts with a live loan, and that the lifetimes of
//! the caller relate only as the signature promises. `constrain.zig` gives each
//! region of the body a node; a node gets the loans and the caller's lifetimes
//! that reach it. A loan is live while a local that could hold it is. One that
//! the caller could keep is live from its borrow until its path is overwritten.
//!
//! The sets are too large where a local is reused, so a conflict here is no
//! fault. `borrow.zig` then decides with exact origins, or names the gap.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const g = @import("../graph.zig");
const ty = @import("../../types/ty.zig");
const Shapes = @import("shapes.zig").Shapes;
const constrain = @import("constrain.zig");
const solve = @import("../../types/solve/root.zig");
const Fault = @import("../fault.zig").Fault;
const T = ty.Term;
const A = std.mem.Allocator;

pub const Proof = struct {
    loans: enum {
        accepted,
        /// Two accesses could overlap.
        conflict,
        /// The same, or a constraint fails, in a way that exact origins do not follow.
        stored,
    } = .accepted,
    /// Lifetimes of the caller: `annotated` and `returned` say where the first
    /// failure is, and `regions.zig` can still prove some of those exactly.
    lifetimes: enum { held, returned, annotated, broken } = .held,
    /// The language refuses the body too.
    fault: ?Fault = null,
};

const Node = constrain.Node;
const none = std.math.maxInt(Node);
const Link = struct { to: u32, next: u32, guess: bool = false };
const Loan = struct { root: u32, path: u32, through: bool, kind: g.BorrowKind, dest: g.Local, region: Node };
const Access = enum { read, move, shared, reserve, exclusive, write, live, dead, use, activate, returned, issue };
/// For `issue`, `path` is the loan.
const Event = struct { local: g.Local, access: Access, path: u32, kill: bool = false };

const Step = struct { parent: u32, reference: bool = false, offset: bool = false };
const Key = struct { parent: u32, step: u32, offset: bool = false };
const deref_step = std.math.maxInt(u32);
const element_step = deref_step - 1;

const Counts = struct {
    total: u32 = 0,
    exclusive: u32 = 0,
    reserved: u32 = 0,

    fn add(n: *Counts, c: Counts) void {
        n.total += c.total;
        n.exclusive += c.exclusive;
        n.reserved += c.reserved;
    }
    fn take(n: *Counts, c: Counts) void {
        n.total -= c.total;
        n.exclusive -= c.exclusive;
        n.reserved -= c.reserved;
    }
};
const Totals = struct {
    exact: Counts = .{},
    deep: Counts = .{},
    shallow: Counts = .{},
    /// Below the constant offsets of an element. The rest of `deep` could be at any of them.
    offsets: Counts = .{},
};
const Block = struct { pred: u32 = none, first: u32 = 0, end: u32 = 0, seen: bool = false, queued: bool = false };

fn Analysis(comptime Q: type) type {
    return struct {
        const S = @This();
        a: A,
        ts: ty.Types,
        q: Q,
        b: *const g.Body,
        shapes: Shapes,
        c: constrain.Constraints(Q),
        blocks: []Block,
        steps: std.ArrayList(Step) = .empty,
        paths: IdMap(Key, u32) = .empty,
        loans: std.ArrayList(Loan) = .empty,
        /// Set inclusions by source.
        heads: []u32 = &.{},
        flows: std.ArrayList(Link) = .empty,
        places: std.ArrayList(@FieldType(constrain.Edge, "at")) = .empty,
        fault: ?Fault = null,
        /// Places written through a pointer.
        stores: std.ArrayList(T) = .empty,
        edges: std.ArrayList(Link) = .empty,
        events: std.ArrayList(Event) = .empty,
        work: std.ArrayList(u32) = .empty,
        sets: []u64 = &.{},
        width: usize = 0,
        /// The loans each local could hold and the caller cannot keep.
        held: []u64 = &.{},
        words: usize = 0,
        /// Loans that the caller could keep.
        pinned: []u64 = &.{},
        undecided: bool = false,
        queued: []bool = &.{},
        span: usize = 0,
        promised: []u64 = &.{},
        slots: []u32 = &.{},
        /// The two-phase loan each local was created with.
        reserved: []u32 = &.{},
        current: u32 = 0,

        fn child(s: *S, parent: u32, step: u32, reference: bool) !u32 {
            return s.under(.{ .parent = parent, .step = step }, reference);
        }
        fn under(s: *S, key: Key, reference: bool) !u32 {
            const entry = try s.paths.getOrPut(s.a, key);
            if (!entry.found_existing) {
                entry.value_ptr.* = @intCast(s.steps.items.len);
                try s.steps.append(s.a, .{ .parent = key.parent, .reference = reference, .offset = key.offset });
            }
            return entry.value_ptr.*;
        }

        /// The path of a place. Reads its indices on the way.
        fn path(s: *S, p: g.Place) !u32 {
            var at: u32 = @backingInt(p.local);
            var t = s.shapes.local(p.local);
            for (s.b.projection(p)) |x| {
                switch (x) {
                    .deref => at = try s.child(at, deref_step, s.ts.tag(t) != .adt),
                    .field => |f| {
                        const overlaps = switch (s.ts.get(t)) {
                            .adt => |v| (try s.q.adt(v.def)).kind == .union_,
                            else => false,
                        };
                        if (!overlaps) at = try s.child(at, f.index, false);
                    },
                    .index => |l| {
                        try s.event(l, .read);
                        at = try s.child(at, element_step, false);
                    },
                    .constant_index => |c| {
                        at = try s.child(at, element_step, false);
                        if (!c.from_end) at = try s.under(.{ .parent = at, .step = c.offset, .offset = true }, false);
                    },
                    .subslice => at = try s.child(at, element_step, false),
                    .downcast => {},
                }
                t = try s.shapes.step(t, x);
            }
            return at;
        }

        fn event(s: *S, l: g.Local, access: Access) !void {
            const kill = switch (access) {
                .write, .live, .dead => true,
                else => false,
            };
            try s.events.append(s.a, .{ .local = l, .access = access, .path = @backingInt(l), .kill = kill });
        }
        fn touch(s: *S, p: g.Place, access: Access) !void {
            if (p.path.len == 0) return s.event(p.local, access);
            const at = try s.path(p);
            // A store into a field needs no loan the rest of the value holds.
            if (access == .write) for (s.b.projection(p)) |x| {
                if (x == .deref) try s.event(p.local, .use);
            };
            try s.events.append(s.a, .{ .local = p.local, .access = access, .path = at });
        }
        fn read(s: *S, op: g.Operand) !void {
            switch (op) {
                .constant => {},
                .copy => |p| try s.touch(p, .read),
                .move => |p| try s.touch(p, .move),
            }
        }

        fn borrow(s: *S, at: usize, dest: g.Place, kind: g.BorrowKind, p: g.Place) !void {
            const to = try s.path(p);
            try s.events.append(s.a, .{ .local = p.local, .path = to, .access = switch (kind) {
                .shared, .fake => .shared,
                .two_phase => .reserve,
                .mutable, .unique_capture => .exclusive,
            } });
            // Below a shared reference nothing can change, and nobody checks a raw pointer.
            var through = false;
            var t = s.shapes.local(p.local);
            var free = false;
            for (s.b.projection(p)) |x| {
                if (x == .deref) switch (s.ts.get(t)) {
                    .ref => |v| {
                        through = true;
                        free = v.mutability == .not;
                    },
                    .ptr => free = true,
                    else => {},
                };
                if (free) return;
                t = try s.shapes.step(t, x);
            }
            const id: u32 = @intCast(s.loans.items.len);
            try s.loans.append(s.a, .{ .root = @backingInt(p.local), .path = to, .through = through, .kind = kind, .dest = dest.local, .region = s.c.borrows[at] orelse return error.GapBorrowType });
            try s.events.append(s.a, .{ .local = p.local, .path = id, .access = .issue });
        }

        fn assign(s: *S, at: usize, dest: g.Place, rv: g.Rvalue) !void {
            switch (rv) {
                .ref => |r| try s.borrow(at, dest, r.kind, r.place),
                .raw_ref => |r| try s.touch(r.place, if (r.mutability == .mut) .exclusive else .shared),
                .discriminant => |p| try s.touch(p, .read),
                .size_of, .align_of, .runtime_check, .thread_local => {},
                .use => |op| try s.read(op),
                .cast => |v| try s.read(v.value),
                .unary => |v| try s.read(v.value),
                .repeat => |v| try s.read(v.value),
                inline .binary, .checked, .unchecked => |v| {
                    try s.read(v.lhs);
                    try s.read(v.rhs);
                },
                .aggregate => |v| for (s.b.operands[v.fields.start..][0..v.fields.len]) |op| try s.read(op),
            }
            for (s.b.projection(dest)) |x| if (x == .deref) {
                try s.stores.append(s.a, try s.c.place(dest));
                break;
            };
            try s.touch(dest, .write);
        }

        fn call(s: *S, callee: g.Operand, args: []const g.Operand) !void {
            try s.read(callee);
            for (args) |op| switch (op) {
                .copy, .move => |p| if (p.path.len == 0) try s.event(p.local, .activate),
                .constant => {},
            };
            for (args) |op| try s.read(op);
        }

        fn edge(s: *S, to: g.Block) !void {
            const block = &s.blocks[@backingInt(to)];
            try s.edges.append(s.a, .{ .to = s.current, .next = block.pred });
            block.pred = @intCast(s.edges.items.len - 1);
            if (!block.seen) {
                block.seen = true;
                try s.work.append(s.a, @backingInt(to));
            }
        }
        fn unwind(s: *S, u: g.Unwind) !void {
            if (u == .cleanup) try s.edge(u.cleanup);
        }

        fn collect(s: *S, block: g.BlockInfo) !void {
            const r = block.statements;
            for (s.b.statements[r.start..][0..r.len], r.start..) |st, at| switch (st) {
                .assign => |v| try s.assign(at, v.place, v.value),
                .storage_live => |l| try s.event(l, .live),
                .storage_dead => |l| try s.event(l, .dead),
                .assume => |op| try s.read(op),
                .fake_read => |f| try s.touch(f.place, .read),
                .set_discriminant => |v| try s.touch(v.place, .write),
                .copy_nonoverlapping => |v| {
                    try s.read(v.from);
                    try s.read(v.to);
                    try s.read(v.count);
                },
                .mention => |p| try s.event(p.local, .use),
                .ascribe => {},
            };
            switch (block.terminator) {
                .goto => |to| try s.edge(to),
                .switch_int => |v| {
                    try s.read(v.value);
                    for (s.b.targets[v.targets.start..][0..v.targets.len]) |to| try s.edge(to.block);
                    if (v.otherwise) |to| try s.edge(to);
                },
                .assert => |v| {
                    try s.read(v.cond);
                    try s.edge(v.target);
                    try s.unwind(v.unwind);
                },
                .call => |v| {
                    try s.call(v.callee, s.b.operands[v.args.start..][0..v.args.len]);
                    try s.touch(v.dest, .write);
                    if (v.target) |to| try s.edge(to);
                    try s.unwind(v.unwind);
                },
                .drop => |v| {
                    try s.touch(v.place, if (v.with == null and v.place.path.len != 0) .write else .move);
                    // Neither side holds a loan: `teardown.zig` refuses the rest.
                    if (v.with) |w| if (w == .call) try s.touch(w.call.context, if (w.call.by) |kind| (if (kind == .mutable) .exclusive else .shared) else .read);
                    try s.edge(v.target);
                    try s.unwind(v.unwind);
                },
                .false_edge => |v| {
                    try s.edge(v.real);
                    try s.edge(v.imaginary);
                },
                .false_unwind => |v| {
                    try s.edge(v.real);
                    try s.unwind(v.unwind);
                },
                // What the caller can reach through an argument is pinned.
                .return_ => try s.event(.ret, .returned),
                .unwind_resume, .unwind_terminate, .unreachable_ => {},
                // The transform stores live loans in the coroutine itself.
                .yield => |v| {
                    s.undecided = true;
                    try s.read(v.value);
                    try s.touch(v.resume_arg, .write);
                    try s.edge(v.resume_at);
                    if (v.on_drop) |to| try s.edge(to);
                },
                .tail_call => |v| {
                    s.undecided = true;
                    try s.call(v.callee, s.b.operands[v.args.start..][0..v.args.len]);
                },
                .asm_ => |v| {
                    s.undecided = true;
                    for (s.b.targets[v.targets.start..][0..v.targets.len]) |to| try s.edge(to.block);
                    try s.unwind(v.unwind);
                },
            }
        }

        fn set(s: *S, n: Node) []u64 {
            return s.sets[@as(usize, n) * s.width ..][0..s.width];
        }
        fn escapes(s: *S, l: u32) bool {
            for (s.holding(l), 0..) |word, i| {
                var w = word;
                while (w != 0) : (w &= w - 1) if (!s.loans.items[64 * i + @ctz(w)].through) return true;
            }
            return false;
        }
        fn holding(s: *S, l: u32) []u64 {
            return s.held[@as(usize, l) * s.words ..][0..s.words];
        }

        fn prepare(s: *S) !void {
            const rigid = s.c.rigid.items;
            s.width = (s.loans.items.len + rigid.len + 63) / 64;
            const size = try std.math.mul(usize, s.width, s.c.nodes);
            // One loan per word of a large body: refuse before it turns quadratic.
            if (size > 1 << 23) return error.GapLoanCount;
            s.heads = try s.a.alloc(u32, s.c.nodes);
            @memset(s.heads, none);
            s.sets = try s.a.alloc(u64, size);
            @memset(s.sets, 0);
            s.queued = try s.a.alloc(bool, s.c.nodes);
            @memset(s.queued, false);
            for (s.loans.items, 0..) |loan, i| try s.start(loan.region, i);
            for (rigid, s.loans.items.len..) |r, i| try s.start(r.node, i);
        }
        fn start(s: *S, n: Node, bit: usize) !void {
            s.set(n)[bit / 64] |= @as(u64, 1) << @truncate(bit);
            try s.wake(n);
        }
        fn wake(s: *S, n: Node) !void {
            if (s.queued[n]) return;
            s.queued[n] = true;
            try s.work.append(s.a, n);
        }

        /// Sets only grow, so later constraints continue from the earlier ones.
        fn add(s: *S, edges: []const constrain.Edge) !void {
            for (edges) |e| {
                try s.flows.append(s.a, .{ .to = e.to, .next = s.heads[e.from], .guess = e.guess });
                try s.places.append(s.a, e.at);
                s.heads[e.from] = @intCast(s.flows.items.len - 1);
                try s.wake(e.from);
            }
            while (s.work.pop()) |n| {
                s.queued[n] = false;
                const from = s.set(n);
                var next = s.heads[n];
                while (next != none) {
                    const link = s.flows.items[next];
                    next = link.next;
                    var changed = false;
                    for (s.set(link.to), from) |*to, word| {
                        changed = changed or word & ~to.* != 0;
                        to.* |= word;
                    }
                    if (changed) try s.wake(link.to);
                }
            }
        }

        /// What the signature promises, closed: row `i` has each lifetime that
        /// outlives rigid `i`. The last row is `'static`.
        fn promises(s: *S) !void {
            const n = s.c.rigid.items.len;
            s.span = (n + 63) / 64;
            if (n > 2048) return error.GapUniversalRegionCount;
            s.promised = try s.a.alloc(u64, (n + 1) * s.span);
            @memset(s.promised, 0);
            var index: IdMap(Node, usize) = .empty;
            try index.put(s.a, constrain.static, n);
            for (s.c.rigid.items, 0..) |r, i| {
                if (r.node != constrain.unknown) try index.put(s.a, r.node, i);
                s.promise(i)[i / 64] |= @as(u64, 1) << @truncate(i);
            }
            for (s.c.known.items) |e| {
                const from = index.get(e.from) orelse continue;
                const to = index.get(e.to) orelse continue;
                if (from != n) s.promise(to)[from / 64] |= @as(u64, 1) << @truncate(from);
            }
            // Whatever outlives 'static outlives everything.
            for (0..2) |_| {
                for (0..n) |k| for (0..n + 1) |i| if (s.promise(i)[k / 64] >> @truncate(k) & 1 != 0) {
                    for (s.promise(i), s.promise(k)) |*to, word| to.* |= word;
                };
                for (0..n) |i| if (s.c.rigid.items[i].node != constrain.unknown) {
                    for (s.promise(i), s.promise(n)) |*to, word| to.* |= word;
                };
            }
        }
        /// The constraint that let `from` into `to`, or into any rigid node.
        fn blame(s: *S, code: @FieldType(Fault, "code"), from: Node, to: ?Node) !void {
            if (s.fault != null or s.c.vague) return;
            const by = try s.a.alloc(u32, s.c.nodes);
            @memset(by, none);
            var ends: IdMap(Node, void) = .empty;
            if (to) |n| try ends.put(s.a, n, {}) else {
                try ends.put(s.a, constrain.static, {});
                for (s.c.rigid.items) |r| if (r.placeholder) return else try ends.put(s.a, r.node, {});
            }
            var queue: std.ArrayList(Node) = .empty;
            try queue.append(s.a, from);
            var i: usize = 0;
            while (i < queue.items.len) : (i += 1) {
                const n = queue.items[i];
                if (ends.contains(n) and i != 0) {
                    s.fault = .{ .code = code, .origin = s.places.items[by[n]] };
                    return;
                }
                var next = s.heads[n];
                while (next != none) : (next = s.flows.items[next].next) {
                    const m = s.flows.items[next].to;
                    if (m == from or by[m] != none or s.flows.items[next].guess) continue;
                    by[m] = next;
                    try queue.append(s.a, m);
                }
            }
        }
        fn promise(s: *S, i: usize) []u64 {
            return s.promised[i * s.span ..][0..s.span];
        }

        /// Whether each lifetime of the caller got only what may outlive it.
        fn holdsAll(s: *S) !bool {
            const rigid = s.c.rigid.items;
            const loans = s.loans.items.len;
            for (0..rigid.len + 1) |i| {
                const row = s.set(if (i == rigid.len) constrain.static else rigid[i].node);
                for (0..rigid.len) |j| {
                    const bit = loans + j;
                    if (row[bit / 64] >> @truncate(bit) & 1 == 0) continue;
                    if (s.promise(i)[j / 64] >> @truncate(j) & 1 != 0) continue;
                    const to: constrain.Rigid = if (i == rigid.len) .{ .node = constrain.static } else rigid[i];
                    if (!rigid[j].placeholder and !to.placeholder) try s.blame(.lifetime, rigid[j].node, to.node);
                    return false;
                }
            }
            // A placeholder is any lifetime, so nothing older can depend on it.
            var last: usize = rigid.len;
            while (last != 0 and !rigid[last - 1].placeholder) last -= 1;
            if (last == 0) return true;
            const mask = try s.a.alloc(u64, s.width);
            @memset(mask, 0);
            for (rigid, loans..) |r, bit| if (r.placeholder) {
                mask[bit / 64] |= @as(u64, 1) << @truncate(bit);
            };
            var next: usize = 0;
            for (0..rigid[last - 1].node) |n| {
                while (rigid[next].node <= n) : (next += 1) if (rigid[next].placeholder) {
                    const bit = loans + next;
                    mask[bit / 64] &= ~(@as(u64, 1) << @truncate(bit));
                };
                for (s.set(@intCast(n)), mask) |word, m| if (word & m != 0) return false;
            }
            return true;
        }

        /// Collects what each local holds. False: a loan reaches something that no loan may.
        fn assignLoans(s: *S) !bool {
            s.words = (s.loans.items.len + 63) / 64;
            s.pinned = try s.a.alloc(u64, s.words);
            @memset(s.pinned, 0);
            s.held = try s.a.alloc(u64, s.words * s.b.locals.len);
            @memset(s.held, 0);
            var ok = true;
            for (0..s.c.rigid.items.len + 1) |i| {
                const r: constrain.Rigid = if (i == s.c.rigid.items.len) .{ .node = constrain.static } else s.c.rigid.items[i];
                for (s.pinned, s.set(r.node)[0..s.words], 0..) |*to, word, k| {
                    const loans = s.loanBits(k, word);
                    if (loans != 0 and (r.placeholder or r.node == constrain.unknown)) ok = false;
                    to.* |= loans;
                }
            }
            for (s.pinned, 0..) |word, i| {
                var w = word;
                while (w != 0) : (w &= w - 1) {
                    const loan = s.loans.items[64 * i + @ctz(w)];
                    if (loan.through) continue;
                    try s.blame(.dangling, loan.region, null);
                    ok = false;
                }
            }
            for (s.c.locals, 0..) |t, l| for (try s.c.all(t)) |p| {
                for (s.holding(@intCast(l)), s.set(p.node)[0..s.words], s.pinned, 0..) |*to, word, pin, k| to.* |= s.loanBits(k, word) & ~pin;
            };
            return ok;
        }

        /// Whether a store below a reference could have put a loan there.
        fn storing(s: *S) !bool {
            const mine = try s.a.alloc(u64, s.words);
            const others = try s.a.alloc(u64, s.words);
            for (s.stores.items) |t| for (try s.c.all(t)) |p| for (s.set(p.node)[0..s.words], 0..) |word, i| {
                if (s.loanBits(i, word) != 0) return true;
            };
            for (s.c.calls.items) |c| {
                if (!s.blocks[c.block].seen) continue;
                for (c.args, 0..) |t, i| {
                    @memset(mine, 0);
                    for (try s.c.all(t)) |p| if (p.way == .exact) for (mine, s.set(p.node)[0..s.words]) |*to, word| {
                        to.* |= word;
                    };
                    var some: u64 = 0;
                    for (mine, 0..) |word, k| some |= s.loanBits(k, word);
                    if (some == 0) continue;
                    @memset(others, 0);
                    for (c.args, 0..) |other, j| if (i != j) for (try s.c.all(other)) |p| for (others, s.set(p.node)[0..s.words]) |*to, word| {
                        to.* |= word;
                    };
                    for (mine, others, 0..) |a, b, k| if (s.loanBits(k, a & b) != 0) return true;
                }
            }
            return false;
        }
        fn loanBits(s: *S, i: usize, word: u64) u64 {
            const left = s.loans.items.len - 64 * i;
            return if (left >= 64) word else word & (@as(u64, 1) << @truncate(left)) - 1;
        }

        /// Checks the pinned loans forward, from each borrow to the write that
        /// replaces the reference it went through.
        fn forward(s: *S) !bool {
            var any: u64 = 0;
            for (s.pinned) |word| any |= word;
            if (any == 0) return true;
            const n = s.words;
            const roots = try s.a.alloc(u32, s.b.locals.len);
            @memset(roots, none);
            const next = try s.a.alloc(u32, s.loans.items.len);
            for (s.loans.items, next, 0..) |loan, *link, i| if (s.pinned[i / 64] >> @truncate(i) & 1 != 0) {
                link.* = roots[loan.root];
                roots[loan.root] = @intCast(i);
            };
            const size = try std.math.mul(usize, n, s.blocks.len);
            const in = try s.a.alloc(u64, size);
            @memset(in, 0);
            const outs = try s.a.alloc(u64, size);
            const state = try s.a.alloc(u64, n);
            var changed = true;
            while (changed) {
                changed = false;
                for (s.blocks, 0..) |block, b| {
                    if (!block.seen) continue;
                    @memcpy(state, in[b * n ..][0..n]);
                    _ = s.advance(block, state, roots, next, null);
                    @memcpy(outs[b * n ..][0..n], state);
                }
                for (s.blocks, 0..) |block, b| {
                    var link = block.pred;
                    while (link != none) : (link = s.edges.items[link].next) {
                        for (in[b * n ..][0..n], outs[s.edges.items[link].to * n ..][0..n]) |*to, word| {
                            changed = changed or word & ~to.* != 0;
                            to.* |= word;
                        }
                    }
                }
            }
            const totals = try s.a.alloc(Totals, s.steps.items.len);
            @memset(totals, .{});
            for (s.blocks, 0..) |block, b| {
                if (!block.seen) continue;
                @memcpy(state, in[b * n ..][0..n]);
                s.toggle(totals, state, none, true);
                if (!s.advance(block, state, roots, next, totals)) return false;
                s.toggle(totals, state, none, false);
            }
            return true;
        }
        fn advance(s: *S, block: Block, state: []u64, roots: []const u32, next: []const u32, counters: ?[]Totals) bool {
            for (s.events.items[block.first..block.end]) |ev| {
                if (counters) |totals| if (!s.permits(totals, ev)) return false;
                if (ev.access == .issue) {
                    const i = ev.path;
                    const mask = @as(u64, 1) << @truncate(i);
                    if (s.pinned[i / 64] & mask == 0 or state[i / 64] & mask != 0) continue;
                    state[i / 64] |= mask;
                    if (counters) |totals| s.tally(totals, i, none, true);
                } else if (ev.kill) {
                    var i = roots[@backingInt(ev.local)];
                    while (i != none) : (i = next[i]) {
                        const mask = @as(u64, 1) << @truncate(i);
                        if (state[i / 64] & mask == 0) continue;
                        state[i / 64] ^= mask;
                        if (counters) |totals| s.tally(totals, i, none, false);
                    }
                }
            }
            return true;
        }

        fn count(c: *Counts, exclusive: bool, reserved: bool, plus: bool) void {
            const d: u32 = if (plus) 1 else std.math.maxInt(u32);
            c.total +%= d;
            if (reserved) c.reserved +%= d else if (exclusive) c.exclusive +%= d;
        }

        fn toggle(s: *S, totals: []Totals, loans: []const u64, l: u32, plus: bool) void {
            for (loans, 0..) |word, i| {
                var w = word;
                while (w != 0) : (w &= w - 1) s.tally(totals, @intCast(64 * i + @ctz(w)), l, plus);
            }
        }
        fn tally(s: *S, totals: []Totals, id: u32, l: u32, plus: bool) void {
            const loan = s.loans.items[id];
            const exclusive = loan.kind != .shared and loan.kind != .fake;
            // Until the temporary is used, a two-phase loan only reads.
            const reserved = loan.kind == .two_phase and @backingInt(loan.dest) == l;
            var at = loan.path;
            var shallow = true;
            count(&totals[at].exact, exclusive, reserved, plus);
            while (at != none) {
                count(&totals[at].deep, exclusive, reserved, plus);
                if (shallow) count(&totals[at].shallow, exclusive, reserved, plus);
                const step = s.steps.items[at];
                if (step.reference) shallow = false;
                at = step.parent;
                if (step.offset) count(&totals[at].offsets, exclusive, reserved, plus);
            }
        }

        fn overlap(s: *S, totals: []const Totals, at: u32, shallow: bool) Counts {
            var n = if (shallow) totals[at].shallow else totals[at].deep;
            var step = s.steps.items[at];
            while (step.parent != none) {
                const up = totals[step.parent];
                n.add(up.exact);
                // `x[i].1` can be a part of `x[0]`.
                if (step.offset) {
                    n.add(up.deep);
                    n.take(up.exact);
                    n.take(up.offsets);
                } else n.add(up.offsets);
                step = s.steps.items[step.parent];
            }
            return n;
        }

        /// Runs a block backwards. With counters it also checks each access.
        fn replay(s: *S, block: Block, live: []u64, counters: ?[]Totals) bool {
            var i = block.end;
            while (i != block.first) {
                i -= 1;
                const ev = s.events.items[i];
                const l = @backingInt(ev.local);
                const slot = s.slots[l];
                const uses = switch (ev.access) {
                    .write => false,
                    .live, .dead, .activate, .issue => false,
                    else => true,
                };
                if (slot != none and (uses or ev.kill)) {
                    const mask = @as(u64, 1) << @truncate(slot);
                    const word = &live[slot / 64];
                    if ((word.* & mask != 0) != uses) {
                        word.* ^= mask;
                        if (counters) |c| s.toggle(c, s.holding(l), l, uses);
                    }
                }
                const totals = counters orelse continue;
                if (uses or ev.access == .activate) {
                    const id = s.reserved[l];
                    if (id != none and s.overlap(totals, s.loans.items[id].path, false).total > 1) return false;
                }
                if (ev.access == .returned and s.escapes(l)) return false;
                if (!s.permits(totals, ev)) return false;
            }
            return true;
        }
        fn permits(s: *S, totals: []const Totals, ev: Event) bool {
            return switch (ev.access) {
                .use, .activate, .issue, .returned => true,
                .read, .shared => s.overlap(totals, ev.path, false).exclusive == 0,
                .reserve => blk: {
                    const n = s.overlap(totals, ev.path, false);
                    break :blk n.exclusive + n.reserved == 0;
                },
                .exclusive, .move => s.overlap(totals, ev.path, false).total == 0,
                .write, .live, .dead => s.overlap(totals, ev.path, true).total == 0,
            };
        }

        fn run(s: *S) !Proof {
            try s.c.run();
            for (s.b.locals) |_| try s.steps.append(s.a, .{ .parent = none });
            s.blocks[0].seen = true;
            try s.work.append(s.a, 0);
            while (s.work.pop()) |i| {
                s.current = i;
                s.blocks[i].first = @intCast(s.events.items.len);
                try s.collect(s.b.blocks[i]);
                s.blocks[i].end = @intCast(s.events.items.len);
            }
            try s.prepare();
            try s.promises();
            var proof: Proof = .{};
            try s.add(s.c.hard.items);
            if (!try s.holdsAll()) proof.lifetimes = .broken;
            if (s.c.ascribed.items.len != 0) {
                try s.add(s.c.ascribed.items);
                if (proof.lifetimes == .held and !try s.holdsAll()) proof.lifetimes = .annotated;
            }
            proof.loans = try s.judge();
            try s.add(s.c.returned.items);
            if (proof.lifetimes == .held and !try s.holdsAll()) proof.lifetimes = .returned;
            proof.fault = s.fault;
            return proof;
        }

        fn judge(s: *S) !@FieldType(Proof, "loans") {
            if (!try s.assignLoans()) return .stored;
            if (s.loans.items.len == 0) return .accepted;
            if (!try s.forward()) return .stored;
            if (!s.undecided and try s.carried()) return .accepted;
            return if (try s.storing()) .stored else .conflict;
        }

        fn carried(s: *S) !bool {
            s.slots = try s.a.alloc(u32, s.b.locals.len);
            s.reserved = try s.a.alloc(u32, s.b.locals.len);
            @memset(s.reserved, none);
            for (s.loans.items, 0..) |loan, i| if (loan.kind == .two_phase) {
                const slot = &s.reserved[@backingInt(loan.dest)];
                if (slot.* != none) return false;
                slot.* = @intCast(i);
            };
            var carriers: std.ArrayList(u32) = .empty;
            for (s.slots, 0..) |*slot, i| {
                slot.* = none;
                for (s.holding(@intCast(i))) |word| {
                    if (word != 0) break;
                } else continue;
                slot.* = @intCast(carriers.items.len);
                try carriers.append(s.a, @intCast(i));
            }
            return s.check(carriers.items);
        }

        fn check(s: *S, carriers: []const u32) !bool {
            const width = (carriers.len + 63) / 64;
            const out = try s.a.alloc(u64, try std.math.mul(usize, width, s.blocks.len));
            @memset(out, 0);
            const state = try s.a.alloc(u64, width);
            for (s.blocks, 0..) |*block, i| if (block.seen) {
                block.queued = true;
                try s.work.append(s.a, @intCast(i));
            };
            while (s.work.pop()) |i| {
                const block = &s.blocks[i];
                block.queued = false;
                @memcpy(state, out[i * width ..][0..width]);
                _ = s.replay(block.*, state, null);
                var next = block.pred;
                while (next != none) {
                    const link = s.edges.items[next];
                    next = link.next;
                    var changed = false;
                    for (out[link.to * width ..][0..width], state) |*to, word| {
                        changed = changed or word & ~to.* != 0;
                        to.* |= word;
                    }
                    if (changed and !s.blocks[link.to].queued) {
                        s.blocks[link.to].queued = true;
                        try s.work.append(s.a, link.to);
                    }
                }
            }
            const totals = try s.a.alloc(Totals, s.steps.items.len);
            @memset(totals, .{});
            for (s.blocks, 0..) |block, i| {
                if (!block.seen) continue;
                @memcpy(state, out[i * width ..][0..width]);
                s.seed(totals, carriers, state, true);
                if (!s.replay(block, state, totals)) return false;
                s.seed(totals, carriers, state, false);
            }
            return true;
        }
        fn seed(s: *S, totals: []Totals, carriers: []const u32, state: []const u64, plus: bool) void {
            for (state, 0..) |word, i| {
                var w = word;
                while (w != 0) : (w &= w - 1) {
                    const l = carriers[64 * i + @ctz(w)];
                    s.toggle(totals, s.holding(l), l, plus);
                }
            }
        }
    };
}

/// `args` instantiate the owner; `paid` gets the outlives predicates that the
/// constraints cover, and is null when the body owes none.
pub fn prove(a: A, types: ty.Types, q: anytype, cache: *solve.Cache, b: *const g.Body, args: ty.List, coroutine: bool, paid: ?*constrain.Paid) !Proof {
    var ts = types;
    if (ts.local == null) {
        ts.local = try a.create(ty.Types.Local);
        try ts.local.?.init(a);
    }
    const blocks = try a.alloc(Block, b.blocks.len);
    @memset(blocks, .{});
    var s: Analysis(@TypeOf(q)) = .{
        .a = a,
        .ts = ts,
        .q = q,
        .b = b,
        .shapes = .{ .a = a, .ts = ts, .b = b },
        .c = .{ .a = a, .ts = ts, .q = q, .cache = cache, .b = b, .at = b.blocks[0].origin, .args = args, .coroutine = coroutine, .paid = paid, .table = .init(a, ts) },
        .blocks = blocks,
    };
    s.c.table.erased = true;
    // Without a region nothing can fail.
    if (paid == null) for (b.locals) |l| {
        if (!try s.c.quiet(l.ty)) break;
    } else return .{};
    return s.run();
}
